"""Signed local GenesisEscrow election, refundable quote and fixed COIN replay.

All protocol state is initialized through transactions. The quote pool models
refundable voting principal only. It does not seed the later DAO's spot pool.
No RPC, persistent keys, user wallet, or external account snapshots.
"""
import argparse
from pathlib import Path
from struct import pack, unpack, unpack_from

import solders
from solders.system_program import transfer
from solders.token.associated import get_associated_token_address as ata

from bridge import (ROOT, SYS, TOKEN, Instruction, Keypair, Pubkey, a, addr,
                    check, create, fresh_vm, read, send, set_time)
from distribution_spl import ATA, DECIMALS, parse_trace


U = 10**DECIMALS
PRINCIPAL = (40_000 * U, 25_000 * U, 35_000 * U)
LP_COIN, QUOTE_FLOOR = 100_000 * U, 10_000 * U
START, WINDOW, DELAY, DURATION = 10_000, 10, 30, 50


def word(data, offset):
    return unpack_from("<Q", data, offset)[0]


def key_order(pubkey):
    # Matches the four little-endian comparisons in Escrow.increasing.
    return unpack("<4Q", bytes(pubkey))


class Escrow:
    config_size = 256
    ballot_size = 128

    def setup_data(self):
        return pack("<B3Q", 0, WINDOW, DELAY, DURATION)

    def __init__(self, supply, amounts):
        self.vm, self.payer = fresh_vm()
        check(self.vm.get_clock().slot == START, "unexpected initial slot")
        self.program = Pubkey.new_unique()
        self.vm.add_program(self.program, (ROOT / "build/GenesisEscrow.so").read_bytes())
        self.supply = supply
        self.amounts = amounts
        self.signers = {i: Keypair() for i in amounts}
        self.order = sorted(amounts, key=lambda i: key_order(self.signers[i].pubkey()))
        self.voters = [Keypair() for _ in PRINCIPAL]
        cfg = Keypair()
        self.cfg = cfg.pubkey()
        create(self.vm, self.payer, cfg, self.config_size, self.program)
        self.auth = addr(self.program, b"GEN1", self.cfg)
        self.coin, issuer = self.mint()
        self.vault = self.account(self.auth, self.coin)
        self.coin_accounts = {i: self.account(k.pubkey(), self.coin)
                              for i, k in self.signers.items()}
        self.quote, self.quote_issuer = self.mint()
        self.quote_vault = self.account(self.auth, self.quote)
        for who, qty in zip(self.voters, PRINCIPAL, strict=True):
            dest = self.account(who.pubkey(), self.quote)
            self.mint_to(self.quote, self.quote_issuer, dest, qty)
        self.mint_to(self.coin, issuer, self.vault, self.supply)
        self.fixed_accounts = [a(self.cfg, "sw"), a(self.coin), a(self.vault),
                               a(self.auth), a(self.quote), a(self.quote_vault), a(TOKEN)]
        setup = self.setup_data()
        self.ix("refuse COIN with active mint authority", setup, self.fixed_accounts, cfg,
                refuse=True)
        revoke = Instruction(TOKEN, bytes([6, 0, 0]), [a(self.coin, "w"), a(issuer.pubkey(), "s")])
        send(self.vm, self.payer, revoke, "revoke COIN mint authority", issuer, verbose=False)
        self.mint_to(self.coin, issuer, self.vault, 1, refuse=True)
        self.verify_coin(set(), 0)
        self.ix("initialize fixed COIN and empty quote vaults", setup, self.fixed_accounts, cfg)
        data = self.config()
        check(data[16:144] == b"".join(map(bytes, [self.coin, self.vault, self.quote,
                                                    self.quote_vault])), "vault binding")
        check(unpack_from("<5Q", data, 144) ==
              (supply, START + WINDOW, START + DELAY, START + DELAY + WINDOW, DURATION),
              "Genesis schedule")

    def ix(self, label, data, metas, *signers, refuse=False, cpi=None, verbose=True):
        keys = [meta.pubkey for meta in metas]
        check(len(keys) == len(set(keys)), "expected distinct accounts in " + label)
        before = {k: self.vm.get_account(k) for k in keys} if refuse else {}
        result = send(self.vm, self.payer, Instruction(self.program, data, metas), label,
                      *signers, refuse=refuse, require_cpi=cpi, verbose=verbose)
        check(all(self.vm.get_account(k) == v for k, v in before.items()),
              "non-atomic refusal in " + label)
        return result

    def warp(self, slot):
        check(slot >= self.vm.get_clock().slot, "clock cannot go backwards")
        set_time(self.vm, slot, 2300 + (slot - START) * 2 // 5)

    def config(self):
        return read(self.vm, self.cfg, b"CFG1", self.config_size, self.program)

    def mint(self):
        mint, issuer = Keypair(), Keypair()
        create(self.vm, self.payer, mint, 82, TOKEN)
        data = bytes([20, DECIMALS]) + bytes(issuer.pubkey()) + bytes(1)
        send(self.vm, self.payer, Instruction(TOKEN, data, [a(mint.pubkey(), "w")]),
             "InitializeMint2", verbose=False)
        return mint.pubkey(), issuer

    def mint_to(self, mint, issuer, dest, amount, refuse=False):
        data = pack("<BQB", 14, amount, DECIMALS)
        metas = [a(mint, "w"), a(dest, "w"), a(issuer.pubkey(), "s")]
        meta = send(self.vm, self.payer, Instruction(TOKEN, data, metas), "MintToChecked", issuer,
                    refuse=refuse, verbose=False)
        if refuse:
            check("custom program error: 0x5" in "\n".join(meta.logs()), "expected fixed supply")

    def account(self, owner, mint):
        dest = ata(owner, mint)
        metas = [a(self.payer.pubkey(), "sw"), a(dest, "w"), a(owner), a(mint), a(SYS), a(TOKEN)]
        send(self.vm, self.payer, Instruction(ATA, bytes([1]), metas), "create ATA", verbose=False)
        return dest

    def balance(self, owner, mint):
        data = read(self.vm, ata(owner, mint), bytes(mint) + bytes(owner), 165, TOKEN)
        check(data[108] == 1 and data[72:76] == bytes(4), "unusable token account")
        return word(data, 64)

    def verify_coin(self, paid, burned):
        mint = read(self.vm, self.coin, bytes(4), 82, TOKEN)
        check(mint[44:50] == bytes([DECIMALS, 1, 0, 0, 0, 0]), "fixed COIN mint settings")
        actual = {i: self.balance(k.pubkey(), self.coin) for i, k in self.signers.items()}
        check(actual == {i: qty if i in paid else 0 for i, qty in self.amounts.items()},
              "recipient balances")
        check(self.balance(self.auth, self.coin) + sum(actual.values()) ==
              word(mint, 36) == self.supply - burned, "COIN conservation")

    def propose(self, amounts, voluntary, *, treasury_lp=False):
        p, creator = Keypair(), Keypair()
        key = p.pubkey()
        cap = len(amounts)
        create(self.vm, self.payer, p, 176 + cap * 48, self.program)
        provider = self.signers[3].pubkey()
        check(not (voluntary and treasury_lp), "select one LP mode")
        mode = 2 if treasury_lp else int(voluntary)
        terms = (pack("<Q32s4Q", mode, bytes(provider), self.order.index(3), LP_COIN,
                      QUOTE_FLOOR, 0) if mode else bytes(72))
        self.ix(("register competing no-LP plan", "register voluntary LP terms",
                 "register treasury LP terms")[mode],
                pack("<BQ", 1, cap) + terms,
                [a(self.cfg), a(key, "sw"), a(creator.pubkey(), "s")], p, creator)
        metas = [a(self.cfg), a(key, "w"), a(creator.pubkey(), "s")]
        expected = bytearray()
        for index, i in enumerate(self.order):
            entry = bytes(self.signers[i].pubkey()) + pack("<Q", amounts[i])
            if index == cap - 1:
                self.ix("reject incomplete supply on final append",
                        bytes([2]) + entry[:32] + pack("<Q", amounts[i] - 1),
                        metas, creator, refuse=True)
            self.ix("append allocation", bytes([2]) + entry, metas, creator, verbose=False)
            expected.extend(entry + bytes(8))
        raw = read(self.vm, key, b"PLN1", 176 + cap * 48, self.program)
        check(raw[8:72] == bytes(self.cfg) + bytes(creator.pubkey()) and
              unpack_from("<4Q", raw, 72) == (cap, cap, self.supply, 0) and
              raw[104:176] == terms and raw[176:] == expected, "stored terms or allocation")
        self.ix("reject changes to completed plan", bytes([2]) + entry, metas, creator, refuse=True)
        return key

    def ballot(self, who):
        return addr(self.program, b"BAL1", self.cfg, who.pubkey())

    def open_ballot(self, who):
        ballot = self.ballot(who)
        rent = self.vm.minimum_balance_for_rent_exemption(self.ballot_size)
        ix = transfer(dict(from_pubkey=self.payer.pubkey(), to_pubkey=ballot, lamports=rent))
        send(self.vm, self.payer, ix, "pre-fund ballot rent", verbose=False)
        metas = [a(self.cfg), a(ballot, "w"), a(who.pubkey(), "s"), a(SYS)]
        self.ix("PDA allocates and assigns ballot", bytes([3]), metas, who, cpi=SYS)
        data = read(self.vm, ballot, b"BAL1", self.ballot_size, self.program)
        check(data[8:72] == bytes(self.cfg) + bytes(who.pubkey()), "wrong voter")

    def move(self, op, who, amount, label, refuse=False, plan=None, destination=None,
             failed_cpi=False):
        coin = op == 9
        subject = plan if coin else self.ballot(who)
        mint, vault = (self.coin, self.vault) if coin else (self.quote, self.quote_vault)
        dest = destination if destination is not None else ata(who.pubkey(), mint)
        metas = [a(self.cfg, "w"), a(subject, "w"), a(who.pubkey(), "s"), a(mint),
                 a(vault, "w"), a(self.auth), a(TOKEN), a(dest, "w")]
        self.ix(label, pack("<BQ", op, amount), metas, who, refuse=refuse,
                cpi=TOKEN if not refuse or failed_cpi else None)

    def vote(self, who, plan, nonce, amount, label, refuse=False):
        data = pack("<BQ", 7, nonce) if amount is None else pack("<BQQ", 6, nonce, amount)
        metas = [a(self.cfg, "w"), a(self.ballot(who), "w"), a(who.pubkey(), "s"), a(plan, "w")]
        self.ix(label, data, metas, who, refuse=refuse)

    def trigger(self, plan, label, refuse=False):
        self.ix(label, bytes([8]), [a(self.cfg, "w"), a(plan)], refuse=refuse)

    def expire(self, label, refuse=False, burn=False):
        metas = [a(self.cfg, "w"), a(self.coin, "w"), a(self.vault, "w"), a(self.auth), a(TOKEN)]
        self.ix(label, bytes([10]), metas, refuse=refuse, cpi=TOKEN if burn else None)

    def elect(self):
        primary = self.propose(self.amounts, True)
        alternative = self.propose({1: 500_000 * U, 2: 400_000 * U, 3: 100_000 * U}, False)
        votes = list(zip(self.voters, PRINCIPAL, (primary, primary, alternative), strict=True))
        for who, qty, _ in votes:
            self.open_ballot(who)
            self.move(4, who, qty, "signed principal deposit")
            check(self.balance(who.pubkey(), self.quote) == 0, "principal still at voter")
        first, weight, _ = votes[0]
        self.move(4, first, 1, "failed SPL deposit rolls back principal", refuse=True, failed_cpi=True)
        self.vote(first, primary, 0, weight - 1, "reject incorrect principal", refuse=True)
        for who, qty, plan in votes:
            self.vote(who, plan, 0, qty, "signed principal ballot")
        self.vote(first, alternative, 0, weight, "reject switch without retraction", refuse=True)
        self.vote(first, primary, 0, weight, "refresh signed weight without double counting")
        self.vote(first, primary, 0, weight, "reject stale nonce", refuse=True)
        self.move(5, first, 1, "reject withdrawal while backing", refuse=True)
        check(word(self.config(), 184) == word(self.config(), 192) ==
              self.balance(self.auth, self.quote) == sum(PRINCIPAL), "quote principal or turnout")
        for plan, qty in [(primary, 65_000 * U), (alternative, 35_000 * U)]:
            check(word(self.vm.get_account(plan).data, 96) == qty, "unexpected plan support")
        self.trigger(primary, "reject premature seal", refuse=True)
        self.warp(START + DELAY)
        self.vote(first, primary, 1, weight, "reject new vote at cutoff", refuse=True)
        self.trigger(alternative, "reject minority plan", refuse=True)
        self.trigger(primary, "seal 65,000 vs 35,000 with full turnout")
        self.trigger(primary, "reject second seal", refuse=True)
        data = self.config()
        check(word(data, 8) == 1 and data[200:232] == bytes(primary) and
              word(data, 232) == START + DELAY + DURATION, "wrong winner or deadline")
        for i, (who, qty, plan) in enumerate(votes):
            self.vote(who, plan, int(i == 0), None, "retract sealed ballot")
            self.move(5, who, qty, "refund all voting principal")
            check(self.balance(who.pubkey(), self.quote) == qty, "wrong quote refund")
        check(word(self.config(), 184) == word(self.config(), 192) ==
              self.balance(self.auth, self.quote) == 0, "remaining vote liability")
        check(self.config()[200:232] == bytes(primary), "retractions changed the selected plan")
        return primary, alternative

    def distribute(self, claims, burn):
        plan, loser = self.elect()
        first = claims[0]
        who = self.signers[first]
        other = self.signers[claims[1]]
        index = self.order.index(first)
        self.move(9, who, index, "reject losing plan claim", True, loser)
        self.move(9, other, index, "reject other signer", True, plan)
        self.move(9, who, index, "reject unrelated destination", True, plan,
                  self.coin_accounts[claims[1]])
        paid = set()
        for i in claims:
            idx = self.order.index(i)
            self.move(9, self.signers[i], idx, f"recipient {i} claims through escrow PDA", plan=plan)
            paid.add(i)
            self.verify_coin(paid, 0)
            check(word(self.config(), 240) == sum(self.amounts[n] for n in paid) and
                  word(self.vm.get_account(plan).data, 176 + idx * 48 + 40) == 1,
                  "claim counter or receipt")
        self.move(9, who, index, "reject duplicate claim", True, plan)
        self.expire("reject early burn", refuse=True)
        check(self.balance(self.auth, self.coin) == burn, "unclaimed balance differs from Lean trace")
        self.warp(START + DELAY + DURATION)
        if burn:
            remaining = next(i for i in self.order if i not in paid)
            self.move(9, self.signers[remaining], self.order.index(remaining),
                      "reject unpaid recipient at exclusive deadline", True, plan)
        self.expire("close escrow at deadline", burn=bool(burn))
        self.expire("reject repeated closure", refuse=True)
        self.verify_coin(paid, burn)
        data = self.config()
        check(word(data, 8) == 2 and unpack_from("<2Q", data, 240) == (self.supply - burn, burn)
              and self.balance(self.auth, self.coin) == 0, "terminal accounting")
        print(f"PASS  GenesisEscrow paid {self.supply - burn}, burned {burn}, "
              "both vaults empty, all voting principal returned (base units)")


def full_bank(trace: Path):
    """Validate both independent banks, returning the full-claim bank for DAO integration."""
    check(solders.__version__ == "0.29.0", "requires solders==0.29.0")
    supply, amounts, cases = parse_trace(trace.read_text(encoding="utf-8-sig"))
    full = None
    for claims, burn in cases:
        bank = Escrow(supply, amounts)
        bank.distribute(claims, burn)
        if not burn:
            full = bank
    check(full is not None, "missing all-claimed scenario")
    return full


def run(trace: Path):
    bank = full_bank(trace)
    return bank.vm, bank.payer, bank.coin, bank.signers


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace", type=Path)
    run(parser.parse_args().trace)
