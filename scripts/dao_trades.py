"""Local signed Conditional Vault setup and market history for Genesis amounts.

The trader receives only synthetic quote. Its base must come from the pool.
All conditional supply, collateral and oracle updates come from the programs.
"""
from struct import pack, unpack_from

from solders.token.associated import get_associated_token_address as ata

from bridge import SYS, TOKEN, Instruction, a, addr, check, send, set_time
from create_dao import ATA
from settlement import VAULT, DURATION, disc
from trade_history import TradeHistory


def prepare(vm, payer, prop, qid, question, base, quote):
    from dao_liquidity import create_ata
    event = [a(addr(VAULT, b"__event_authority")), a(VAULT)]
    signed = a(payer.pubkey(), "sw")
    data = disc("global:initialize_question") + qid + bytes(prop) + b"\x02"
    send(vm, payer, Instruction(VAULT, data, [a(question, "w"), signed, a(SYS), *event]),
         "Conditional Vault creates question")

    def side(mint):
        cv = addr(VAULT, b"conditional_vault", question, mint)
        fail, win = [addr(VAULT, b"conditional_token", cv, bytes([i])) for i in range(2)]
        create_ata(vm, payer, cv, mint)
        # The devnet vault can also create its underlying ATA on demand.
        keys = [a(cv, "w"), a(question), a(mint), a(ata(cv, mint), "w"), signed, a(TOKEN),
                a(ATA), a(SYS), *event, a(fail, "w"), a(win, "w")]
        send(vm, payer, Instruction(VAULT, disc("global:initialize_conditional_vault"), keys),
             "Conditional Vault creates vault and outcome mints")
        return cv, win, fail

    return side(base), side(quote)


class History(TradeHistory):
    def __init__(self, context, prop):
        from dao_liquidity import create_ata
        vm, payer, fut, _, dao, _, base, quote, *_ = context
        question = addr(VAULT, b"question", bytes([42]) * 32, prop, b"\x02")

        def token(owner, mint, amount):
            create_ata(vm, payer, owner, mint)
            return ata(owner, mint)

        super().__init__(vm, payer, fut, dao, prop, question, base, quote, token)
        self.quote.initial = 1_000 * 10**6
        accounts = [a(quote, "w"), a(self.quote.trader, "w"), a(payer.pubkey(), "s")]
        send(vm, payer, Instruction(TOKEN, pack("<BQ", 7, self.quote.initial), accounts),
             "fund local trader with mock quote only")
        self.assets = self.base, self.quote
        self.totals = {asset: self.amount(asset.underlying) + asset.initial for asset in self.assets}

    def check_collateral(self):
        for asset in self.assets:
            backing = self.amount(asset.backing)
            check(backing + self.amount(asset.underlying) + self.amount(asset.trader)
                  == self.totals[asset], "collateral mismatch")
            for i, mint in enumerate(asset.mints):
                held = self.amount(asset.dao_tokens[i]) + self.amount(asset.trader_tokens[i])
                check(held == backing == self.amount(mint, 36), "conditional supply mismatch")

    def play(self, *, typed=False):
        self.interact(self.quote, "split_tokens", pack("<Q", self.quote.initial))
        self.check_collateral()
        start = self.vm.get_clock()
        proposal = self.vm.get_account(self.prop).data
        duration = unpack_from("<I", proposal, 182)[0]
        threshold = unpack_from("<h", proposal, 347)[0] if typed else 300
        initial = self.vm.get_account(self.dao).data
        delays = [unpack_from("<I", initial, k + 96)[0] for k in (141, 273)]
        delay = delays[0]
        check(delays[1] == delay and (duration, delay, threshold) == (
            (864000, 86400, 1000) if typed else (DURATION, 0, 300)), "unexpected proposal terms")
        print(f"PASS  duration {duration}s, TWAP delay {delay}s, threshold {threshold} bps")
        series = (1, 0, 1, 1, 0, 1, 1, 1)
        for i, side in enumerate(series, 1):
            now = start.unix_timestamp + i * duration // len(series)
            set_time(self.vm, start.slot + 2 * (now - start.unix_timestamp), now)
            self.vm.expire_blockhash()
            before = self.vm.get_account(self.dao).data
            self.swap(side, 100 * 10**6)
            self.verify_observations(before, now, prior_weighted=typed)
        live = self.vm.get_account(self.dao).data
        yes, no = [int.from_bytes(live[k:k+16], "little") // (duration - delay) for k in (141, 273)]
        print("PASS  eight signed swaps, observed TWAPs", yes, no)
        return yes > no * (10_000 + threshold) // 10_000

    def collect(self):
        quote, base, qfee, bfee = unpack_from("<4Q", self.vm.get_account(self.dao).data, 109)
        for asset, reserve, fee in [(self.base, base, bfee), (self.quote, quote, qfee)]:
            check(self.amount(asset.underlying) == reserve + fee, "AMM balance mismatch")
            self.interact(asset, "redeem_tokens")
            check(self.amount(asset.backing) == 0 and all(
                self.amount(mint, 36) == 0 for mint in asset.mints), "unredeemed collateral")
        self.check_collateral()
        return (base, quote), (bfee, qfee), self.who
