"""Unsigned instruction builders for the local Genesis LP custody profile.

Surplus and payment amounts use quote atoms. Stakes use COIN atoms. The
settlement program invokes credit_net by CPI with its own PDA signer.
This module never loads keys or sends transactions.
"""
from dataclasses import dataclass
from struct import pack, unpack

from solders.instruction import AccountMeta, Instruction
from solders.pubkey import Pubkey
from solders.token.associated import get_associated_token_address as ata

LP = Pubkey.from_bytes(bytes([76]) * 32)
CORE_SETTLEMENT = Pubkey.from_bytes(bytes([78]) * 32)  # Local accounting adapter fixture.
GOV = Pubkey.from_bytes(bytes([71]) * 32)
ESC = Pubkey.from_bytes(bytes([69]) * 32)
TOKEN = Pubkey.from_string('TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA')
SYS = Pubkey.default()

# Allocate the book, campaign, receipt and order under LP and the proposal under GOV.
BOOK_SIZE = 336
CAMPAIGN_SIZE = 80
RECEIPT_SIZE = 80
ORDER_SIZE = 120
PROPOSAL_SIZE = 144


def _check_threshold(threshold_bps: int) -> None:
    if type(threshold_bps) is not int or not 1 <= threshold_bps <= 10_000:
        raise ValueError('threshold_bps must be an integer from 1 to 10,000')


def required_stake(supply: int, threshold_bps: int) -> int:
    """Quote the minimum COIN atoms for admission, rounding up exactly once."""
    _check_threshold(threshold_bps)
    if type(supply) is not int or not 0 <= supply < 2**64:
        raise ValueError('COIN supply must fit in a u64')
    return (supply * threshold_bps + 9_999) // 10_000


def _pda(program: Pubkey, tag: bytes, *keys: Pubkey) -> Pubkey:
    return Pubkey.find_program_address([tag, *map(bytes, keys)], program)[0]


def _a(key: Pubkey, flags: str = '') -> AccountMeta:
    return AccountMeta(key, 's' in flags, 'w' in flags)


def lp_authority(book: Pubkey) -> Pubkey:
    """Derive the DAO's LP before registering the Genesis allocation."""
    return _pda(LP, b'glp1', book)


def stake_authority(campaign: Pubkey) -> Pubkey:
    return _pda(LP, b'stk1', campaign)


@dataclass(frozen=True)
class LPBalances:
    phase: int
    elected_coin: int
    quote_target: int
    committed_quote: int
    pending_surplus: int
    first_vote: int
    current_proposal: Pubkey
    recovered_coin: int
    recovered_quote: int
    threshold_bps: int
    active_campaign: Pubkey | None

    @property
    def reusable(self) -> bool:
        """Both legs are back. Admission still requires a qualified live proposal."""
        return self.phase == 2 and self.recovered_coin > 0 and self.recovered_quote > 0

    @property
    def quote_gap(self) -> int:
        return self.quote_target - self.committed_quote if self.phase == 1 else 0


@dataclass(frozen=True)
class StakeReceipt:
    campaign: Pubkey
    supporter: Pubkey
    amount: int
    consumed: bool

    @classmethod
    def decode(cls, data: bytes) -> 'StakeReceipt':
        """Decode the data of an LP-owned receipt supplied by the caller."""
        if len(data) != RECEIPT_SIZE:
            raise ValueError('unexpected receipt size')
        tag, campaign, supporter, amount = unpack('<Q32s32sQ', data)
        if tag not in (0x31504352, 0x32504352):  # RCP1, RCP2
            raise ValueError('unexpected receipt tag')
        return cls(Pubkey.from_bytes(campaign), Pubkey.from_bytes(supporter),
                   amount, tag == 0x32504352)


@dataclass(frozen=True)
class GenesisLP:
    book: Pubkey
    cfg: Pubkey
    realm: Pubkey
    proposal: Pubkey  # Initial decision, distinct from later expense votes.
    settlement_program: Pubkey
    coin: Pubkey
    quote: Pubkey

    @property
    def lp(self) -> Pubkey:
        return lp_authority(self.book)

    @property
    def market(self) -> Pubkey:
        return self.market_for(self.proposal)

    def market_for(self, proposal: Pubkey) -> Pubkey:
        return _pda(GOV, b'futm', self.realm, proposal)

    @property
    def vault_authority(self) -> Pubkey:
        return _pda(GOV, b'futv', self.realm)

    def read_book(self, owner: Pubkey, data: bytes) -> LPBalances:
        """Decode the expected book, keeping recovered capital separate from net income."""
        if owner != LP or len(data) != BOOK_SIZE:
            raise ValueError('unexpected custody book owner or size')
        keys = (self.cfg, self.realm, self.proposal, self.settlement_program, self.coin, self.quote)
        if data[:200] != pack('<Q', 0x31504C47) + b''.join(map(bytes, keys)):
            raise ValueError('book does not match this Genesis configuration')
        phase, coin, goal, committed, pending, cutoff, vote, base, quote, bps, campaign = unpack(
            '<6Q32s3Q32s', data[200:])
        _check_threshold(bps)
        if phase > 2 or committed > goal:
            raise ValueError('invalid custody book counters')
        active = Pubkey.from_bytes(campaign) if phase == 2 and campaign != bytes(self.cfg) else None
        return LPBalances(phase, coin, goal, committed, pending, cutoff,
                          Pubkey.from_bytes(vote), base, quote, bps, active)

    def initialize(self, threshold_bps: int) -> Instruction:
        _check_threshold(threshold_bps)
        return Instruction(LP, pack('<BQ', 0, threshold_bps), [
            _a(self.book, 'sw'), _a(self.cfg), _a(self.realm), _a(self.proposal),
            _a(self.settlement_program), _a(self.lp)])

    def claim(self, plan: Pubkey, escrow_vault: Pubkey | None = None) -> Instruction:
        auth = _pda(ESC, b'GEN1', self.cfg)
        vault = escrow_vault if escrow_vault is not None else ata(auth, self.coin)
        return Instruction(LP, bytes([1]), [
            _a(self.book, 'w'), _a(self.cfg, 'w'), _a(plan, 'w'), _a(self.lp),
            _a(self.coin), _a(vault, 'w'), _a(auth), _a(ata(self.lp, self.coin), 'w'),
            _a(TOKEN), _a(ESC)])

    def credit_net(self, core_market: Pubkey, source: Pubkey, amount: int) -> Instruction:
        """Build the inner CPI for a settlement of newly available net surplus."""
        authority = self.settlement_authority(core_market)
        return Instruction(LP, pack('<BQ', 2, amount), [
            _a(self.book, 'w'), _a(self.cfg), _a(self.settlement_program),
            _a(authority, 's'), _a(source, 'w'), _a(self.quote), _a(self.lp),
            _a(ata(self.lp, self.quote), 'w'), _a(TOKEN)])

    def settlement_authority(self, core_market: Pubkey) -> Pubkey:
        return _pda(self.settlement_program, b'net1', self.cfg, core_market)

    def settle_core_net(self, core: Pubkey, dex: Pubkey, core_market: Pubkey,
                        insurance_pool: Pubkey, reward_recipient: Pubkey,
                        net_amount: int) -> Instruction:
        """The current Core reward recipient attests to the net amount by signing.

        Use CORE_SETTLEMENT as settlement_program for the local Core adapter.
        Create the transit and LP quote ATAs before the first settlement.
        """
        if not 0 < net_amount < 2**64:
            raise ValueError("Core settlement requires a positive net amount in quote atoms")
        authority = self.settlement_authority(core_market)
        return Instruction(self.settlement_program, pack('<BQ', 0, net_amount), [
            _a(self.book, 'w'), _a(self.cfg), _a(self.settlement_program), _a(authority),
            _a(ata(authority, self.quote), 'w'), _a(self.quote), _a(self.lp),
            _a(ata(self.lp, self.quote), 'w'), _a(TOKEN), _a(LP),
            _a(insurance_pool), _a(dex), _a(core_market, 'w'), _a(reward_recipient, 's'),
            _a(_pda(core, b'dvlt', dex), 'w'), _a(core)])

    def launch(self, base_vault: Pubkey | None = None, quote_vault: Pubkey | None = None,
               *, proposal: Pubkey | None = None, campaign: Pubkey | None = None) -> Instruction:
        """Use Genesis for the first launch. Later launches need their own campaign."""
        selected = self.proposal if proposal is None else proposal
        if selected == self.proposal:
            if campaign is not None:
                raise ValueError('the first market uses the Genesis configuration')
            admission = self.cfg
        else:
            if campaign is None:
                raise ValueError('a later proposal requires a campaign')
            admission = campaign
        if base_vault is None:
            base_vault = ata(self.vault_authority, self.coin)
        if quote_vault is None:
            quote_vault = ata(self.vault_authority, self.quote)
        return Instruction(LP, bytes([3]), [
            _a(self.book, 'w'), _a(self.realm), _a(selected), _a(self.lp, 'w'),
            _a(self.market_for(selected), 'w'), _a(self.coin), _a(self.quote),
            _a(ata(self.lp, self.coin), 'w'), _a(ata(self.lp, self.quote), 'w'),
            _a(base_vault, 'w'), _a(quote_vault, 'w'), _a(TOKEN), _a(SYS), _a(GOV),
            _a(admission)])

    def _propose(self, proposal: Pubkey, data: bytes) -> Instruction:
        """Hermit op 1. The fresh 144-byte proposal account signs this instruction."""
        return Instruction(GOV, data, [
            _a(self.realm, 'w'), _a(proposal, 'sw'), _a(self.coin)])

    def propose(self, proposal: Pubkey, action_kind: int, target_kind: int, new_value: int,
                target_key: Pubkey, receipt_program: Pubkey) -> Instruction:
        """Create a Hermit proposal independently of its campaign and launch."""
        data = pack('<BBBQ32s32s', 1, action_kind, target_kind, new_value,
                    bytes(target_key), bytes(receipt_program))
        return self._propose(proposal, data)

    def propose_and_launch(self, action_kind: int, target_kind: int, new_value: int,
                           target_key: Pubkey, receipt_program: Pubkey,
                           base_vault: Pubkey | None = None,
                           quote_vault: Pubkey | None = None) -> tuple[Instruction, Instruction]:
        """Include both instructions in the same transaction, after account creation."""
        first = self.propose(self.proposal, action_kind, target_kind, new_value,
                             target_key, receipt_program)
        return first, self.launch(base_vault, quote_vault)

    def _redeem(self, op: int, mint: Pubkey, vault: Pubkey | None,
                proposal: Pubkey | None) -> Instruction:
        selected = self.proposal if proposal is None else proposal
        source = vault if vault is not None else ata(self.vault_authority, mint)
        return Instruction(LP, bytes([op]), [
            _a(self.book, 'w'), _a(self.realm), _a(selected), _a(self.lp),
            _a(self.market_for(selected), 'w'), _a(ata(self.lp, mint), 'w'), _a(mint),
            _a(source, 'w'), _a(self.vault_authority), _a(TOKEN), _a(GOV)])

    def redeem_base(self, base_vault: Pubkey | None = None, *,
                    proposal: Pubkey | None = None) -> Instruction:
        return self._redeem(4, self.coin, base_vault, proposal)

    def redeem_quote(self, quote_vault: Pubkey | None = None, *,
                     proposal: Pubkey | None = None) -> Instruction:
        return self._redeem(5, self.quote, quote_vault, proposal)

    def create_order(self, order: Pubkey, destination: Pubkey, amount: int) -> Instruction:
        """Bind a new order to the recipient's quote token account and amount."""
        return Instruction(LP, pack('<BQ', 6, amount), [
            _a(self.book), _a(self.realm), _a(order, 'sw'), _a(destination)])

    def expense_vote_data(self, order: Pubkey, amount: int) -> bytes:
        """Hermit CreateProposal data committing to this order, amount and LP."""
        return pack('<BBBQ32s32s', 1, 0, 255, amount, bytes(order), bytes(self.lp))

    def propose_expense(self, vote: Pubkey, order: Pubkey, amount: int) -> Instruction:
        """Create a later decision for a registered order. Funding that market is separate."""
        return self._propose(vote, self.expense_vote_data(order, amount))

    def execute_order(self, order: Pubkey, vote: Pubkey, destination: Pubkey) -> Instruction:
        return Instruction(LP, bytes([7]), [
            _a(self.book, 'w'), _a(self.realm), _a(order, 'w'), _a(vote), _a(self.lp),
            _a(self.quote), _a(ata(self.lp, self.quote), 'w'), _a(destination, 'w'), _a(TOKEN)])

    def open_campaign(self, proposal: Pubkey, campaign: Pubkey) -> Instruction:
        """Register a fresh, preallocated LP-owned campaign for a later proposal."""
        return Instruction(LP, bytes([8]), [
            _a(self.book), _a(self.realm), _a(proposal), _a(campaign, 'sw')])

    def _stake_accounts(self, campaign: Pubkey, receipt: Pubkey, supporter: Pubkey,
                        wallet: Pubkey | None, *, fresh: bool) -> list[AccountMeta]:
        authority = stake_authority(campaign)
        account = ata(supporter, self.coin) if wallet is None else wallet
        return [_a(self.book), _a(campaign, 'w'), _a(receipt, 'sw' if fresh else 'w'),
                _a(supporter, 's'), _a(self.coin), _a(account, 'w'), _a(authority),
                _a(ata(authority, self.coin), 'w'), _a(TOKEN)]

    def pledge(self, campaign: Pubkey, receipt: Pubkey, supporter: Pubkey,
               amount: int, wallet: Pubkey | None = None) -> Instruction:
        """Preallocate a fresh LP-owned receipt and create the stake vault ATA first."""
        if type(amount) is not int or not 0 < amount < 2**64:
            raise ValueError('stake must be a positive u64 amount in COIN atoms')
        accounts = self._stake_accounts(campaign, receipt, supporter, wallet, fresh=True)
        return Instruction(LP, pack('<BQ', 9, amount), accounts)

    def refund(self, proposal: Pubkey, campaign: Pubkey, receipt: Pubkey,
               supporter: Pubkey, wallet: Pubkey | None = None) -> Instruction:
        """Include the canonical market PDA even if the market was never opened."""
        accounts = self._stake_accounts(campaign, receipt, supporter, wallet, fresh=False)
        accounts.extend([_a(self.market_for(proposal)), _a(self.lp)])
        return Instruction(LP, bytes([10]), accounts)
