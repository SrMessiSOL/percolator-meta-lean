"""Ordinary signed swaps in two synthetic histories, without injected TWAP fields.

Uses the same pinned ELFs as settlement.py. Source account orders are in
metaDAOproject/programs@2671486a2ee34f11c7e55c0b2042c7185c7ed27f under
programs/futarchy/src/instructions/conditional_swap.rs and
programs/conditional_vault/src/instructions/common.rs.
"""
from struct import pack, unpack_from

from solders.compute_budget import set_compute_unit_limit
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.pubkey import Pubkey
from solders.token import ID as TOKEN
from solders.token.associated import get_associated_token_address as ata
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata

from settlement import DURATION, PRICE, RESERVE, START, STAKE, VAULT, disc, require


def address(program, *seeds):
    return Pubkey.find_program_address([bytes(s) for s in seeds], program)[0]


class Asset:
    """Canonical conditional accounts for one underlying asset."""

    def __init__(self, token, question, mint, dao, trader, initial):
        self.mint = mint
        self.vault = address(VAULT, b"conditional_vault", question, mint)
        self.backing = ata(self.vault, mint)
        self.underlying = ata(dao, mint)
        self.trader = token(trader, mint, initial)
        self.initial = initial
        self.mints = [address(VAULT, b"conditional_token", self.vault, bytes([i])) for i in range(2)]
        self.dao_tokens = [ata(dao, m) for m in self.mints]
        self.trader_tokens = [token(trader, m, 0) for m in self.mints]


class TradeHistory:
    """Only the initial quote balance is supplied to the synthetic trader."""

    def __init__(self, vm, payer, fut, dao, prop, question, base, quote, token):
        self.vm, self.payer, self.fut = vm, payer, fut
        self.dao, self.prop, self.question = dao, prop, question
        self.trader = Keypair()
        self.who = self.trader.pubkey()
        self.fe = address(fut, b"__event_authority")
        self.ve = address(VAULT, b"__event_authority")
        self.base = Asset(token, question, base, dao, self.who, 0)
        self.quote = Asset(token, question, quote, dao, self.who, 200_000)

    def amount(self, key, offset=64):
        return unpack_from("<Q", self.vm.get_account(key).data, offset)[0]

    def send(self, program, name, keys, readonly, params=b""):
        metas = [AccountMeta(k, k == self.who, k not in readonly) for k in keys]
        ix = Instruction(program, disc("global:" + name) + params, metas)
        tx = Transaction.new_signed_with_payer(
            [set_compute_unit_limit(600_000), ix], self.payer.pubkey(),
            [self.payer, self.trader], self.vm.latest_blockhash())
        require(len(bytes(tx)) <= 1232, f"{name} too large: {len(bytes(tx))} bytes")
        require(tx.verify_with_results() == [True, True], "invalid test signature")
        result = self.vm.send_transaction(tx)
        if isinstance(result, FailedTransactionMetadata):
            raise AssertionError(f"{name}: {result.err()}\n" + "\n".join(result.meta().logs()))
        require(f"Program {program} invoke [1]" in result.logs(), f"{name} missing invocation")
        return result.compute_units_consumed()

    def interact(self, asset, name, params=b""):
        keys = [self.question, asset.vault, asset.backing, self.who, asset.trader,
                TOKEN, self.ve, VAULT, *asset.mints, *asset.trader_tokens]
        readonly = {self.question, self.who, TOKEN, self.ve, VAULT}
        self.send(VAULT, name, keys, readonly, params)

    def check_collateral(self):
        for asset in (self.quote, self.base):
            backing = self.amount(asset.backing)
            total = self.amount(asset.trader) + self.amount(asset.underlying) + backing
            require(total == asset.initial + 2 * RESERVE, "underlying balance changed")
            for i in (0, 1):
                supply = self.amount(asset.mints[i], 36)
                held = self.amount(asset.dao_tokens[i]) + self.amount(asset.trader_tokens[i])
                require(supply == held == backing, "conditional supply, balances or backing differ")

    def verify_observations(self, before, now, *, prior_weighted=False):
        """Recompute both expected updates using pre-swap reserves and the elapsed clock."""
        after = self.vm.get_account(self.dao).data
        for off in (141, 273):
            def wide(data, delta):
                return int.from_bytes(data[off + delta:off + delta + 16], "little")

            last = unpack_from("<q", before, off + 16)[0]
            quote, base = unpack_from("<2Q", before, off + 100)
            price = quote * PRICE // base
            prior = wide(before, 48)
            step = wide(before, 64)
            obs = min(prior + step, max(prior - step, price))
            # The newer program weights elapsed time by the previous observation.
            # Both layouts hold the pool creation time at 24 and the start delay at 96.
            created = unpack_from("<q", before, off + 24)[0]
            delay = unpack_from("<I", before, off + 96)[0]
            elapsed = max(0, now - max(last, created + delay))
            expected = wide(before, 0) + (prior if prior_weighted else obs) * elapsed
            require(unpack_from("<q", after, off + 16)[0] == now, "missing oracle update")
            require(wide(after, 0) == expected and wide(after, 48) == obs,
                    "oracle differs from the independent cumulative observation")

    def swap(self, outcome, quantity):
        b, q = self.base, self.quote
        source, dest = q.trader_tokens[outcome], b.trader_tokens[outcome]
        before = self.amount(source), self.amount(dest)
        keys = [self.dao, b.underlying, q.underlying, self.prop,
                b.dao_tokens[1], q.dao_tokens[1], b.dao_tokens[0], q.dao_tokens[0],
                self.who, source, dest, b.vault, b.backing, q.vault, q.backing,
                b.mints[1], b.mints[0], q.mints[1], q.mints[0], VAULT, self.ve,
                self.question, TOKEN, self.fe, self.fut]
        readonly = {self.prop, self.who, VAULT, self.ve, self.question, TOKEN, self.fe, self.fut}
        # Market variants: Spot 0, Pass 1, Fail 2. SwapType::Buy is 0.
        params = pack("<BBQQ", 1 if outcome else 2, 0, quantity, 1)
        used = self.send(self.fut, "conditional_swap", keys, readonly, params)
        require(self.amount(source) == before[0] - quantity and self.amount(dest) > before[1],
                "swap did not spend conditional quote for conditional base")
        self.check_collateral()
        return used

    def run(self, expected_pass):
        self.interact(self.quote, "split_tokens", pack("<Q", self.quote.initial))
        self.check_collateral()
        require(self.amount(self.quote.trader) == 0 and all(
            self.amount(k) == self.quote.initial for k in self.quote.trader_tokens),
            "split did not issue a complete set")
        # Two mirrored, fixed histories. Each contains trades on both sides.
        # Unix time drives Futarchy. Slots follow the separate local adapter
        # fixture's interval and are not a wall-clock throughput estimate.
        series = (1, 0, 1, 1, 0, 1, 1, 1)
        costs = []
        for i, side in enumerate(series, 1):
            self.vm.warp_to_slot(11_000 + 1000 * i // len(series))
            clock = self.vm.get_clock()
            clock.unix_timestamp = START + DURATION * i // len(series)
            self.vm.set_clock(clock)
            self.vm.expire_blockhash()
            before = self.vm.get_account(self.dao).data
            costs.append(self.swap(side if expected_pass else 1 - side, 20_000))
            self.verify_observations(before, clock.unix_timestamp)
        live = self.vm.get_account(self.dao).data
        observations = []
        for off in (141, 273):
            end, begin = unpack_from("<qq", live, off + 16)
            require(begin == START and end == START + DURATION, "incomplete oracle window")
            observations.append(int.from_bytes(live[off:off + 16], "little") // DURATION)
        yes, no = observations
        require((yes > no * 10_300 // 10_000) == expected_pass, f"unexpected TWAP pair {yes}, {no}")
        print(f"PASS  trader collateral split, {len(costs)} signed conditional swaps, "
              f"{min(costs)}-{max(costs)} CU per swap, TWAPs {yes} / {no}")
        return yes, no

    def redeem(self, passed):
        """Check the DAO's redemption, then redeem the trader's balances."""
        data = self.vm.get_account(self.dao).data
        quote, base, quote_fee, base_fee = unpack_from("<4Q", data, 109)
        for asset, reserve, fee in ((self.base, base, base_fee), (self.quote, quote, quote_fee)):
            claim = self.amount(asset.trader_tokens[int(passed)])
            dao_balance = self.amount(asset.underlying)
            require(dao_balance == reserve + fee, "spot reserve plus fee mismatch")
            require(self.amount(asset.backing) == claim, "unredeemed balance mismatch")
            require(all(self.amount(k) == 0 for k in asset.dao_tokens), "DAO tokens not burned")
            self.interact(asset, "redeem_tokens")
            require(self.amount(asset.trader) == claim, "incorrect trader payout")
            require(dao_balance + claim == 2 * RESERVE + asset.initial, "asset conservation failed")
            require(self.amount(asset.backing) == 0, "remaining vault collateral")
            require(all(self.amount(k) == 0 for k in asset.trader_tokens), "remaining claims")
            require(all(self.amount(k, 36) == 0 for k in asset.mints), "remaining conditional supply")
        retained = self.amount(ata(self.prop, self.base.mint))
        require(retained == STAKE, "proposal stake changed during trading")
        for asset, reserved in ((self.base, retained), (self.quote, 0)):
            liquid = self.amount(asset.underlying) + self.amount(asset.trader)
            require(liquid + reserved == self.amount(asset.mint, 36), "underlying supply mismatch")
        print("PASS  post-redemption raw balances (base, quote)",
              "trader", (self.amount(self.base.trader), self.amount(self.quote.trader)),
              "DAO AMM", (self.amount(self.base.underlying), self.amount(self.quote.underlying)),
              "stake", retained)
