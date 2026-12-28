"""Signed Genesis, Insurance, Percolator and SPL Token tests in local LiteSVM.

Voting weight uses nominal quote. Redemption uses receipt shares and market
cash. The impairment case changes the local market fixture explicitly and
does not model a trade, liquidation, or a mainnet transaction.
"""
import argparse
from pathlib import Path
from struct import pack, unpack_from

import solders
from solders.token.associated import get_associated_token_address as ata

from bridge import TOKEN, Keypair, a, check, create, read
from distribution_spl import parse_trace
from escrow_trace import DELAY, DURATION, PRINCIPAL, START, U, WINDOW, Escrow, word
from insurance_bank import LOCKED, RECEIPT_SIZE, setup, simulate_loss


class InsuredGenesis(Escrow):
    config_size = 384
    ballot_size = 160

    def __init__(self, supply, amounts, delay=0, *, fee_bps=0, reward_recipient=None):
        self.fee_bps, self.reward_recipient = fee_bps, reward_recipient
        self.delay = delay
        super().__init__(supply, amounts)

    def setup_data(self):
        self.bank = setup(self.vm, self.payer, self.quote, cooldown=0, delay=self.delay,
                          fee_bps=self.fee_bps, reward_recipient=self.reward_recipient)
        self.ins, self.core, self.pool, self.dex, self.market, self.core_vault = self.bank
        self.receipts = {}
        self.binding = b"".join(map(bytes, (self.ins, self.core, self.pool, self.market)))
        return pack("<B3Q", 11, WINDOW, DELAY, DURATION) + self.binding

    def pool_state(self):
        pool = read(self.vm, self.pool, b"INSP", 168, self.ins)
        market = read(self.vm, self.market, b"MKTP", 456, self.core)
        vault = read(self.vm, self.core_vault, bytes(self.quote) + bytes(self.core_vault), 165, TOKEN)
        shares, cash, buffer = word(pool, 16), word(market, 368), word(market, 392)
        check(self.config()[256:] == self.binding, "insurance configuration changed")
        check(pool[24:152] == b"".join(map(bytes, (self.core, self.dex, self.market, self.quote)))
              and market[112:144] == bytes(self.pool) and word(market, 8) == word(pool, 160),
              "pool does not control this market")
        check(word(vault, 64) == cash + buffer and word(market, 384) == 0,
              "expected only insurance and buffer in this test's Core vault")
        check(self.balance(self.auth, self.quote) == 0, "quote stranded in Genesis transit vault")
        return shares, cash, buffer

    def position(self, who):
        key = self.receipts[who.pubkey()].pubkey()
        ballot = read(self.vm, self.ballot(who), b"BAL1", self.ballot_size, self.program)
        receipt = read(self.vm, key, b"INSR", RECEIPT_SIZE, self.ins)
        check(ballot[128:160] == bytes(key), "receipt not bound to ballot")
        check(receipt[16:80] == bytes(self.pool) + bytes(self.auth), "wrong receipt owner or pool")
        return word(ballot, 72), word(ballot, 80), word(receipt, 8)

    def insured(self, who, data, label, *, first=False, refuse=False, receipt=None, dest=None):
        owner = who.pubkey()
        if first and owner not in self.receipts:
            key = Keypair()
            create(self.vm, self.payer, key, RECEIPT_SIZE, self.ins)
            self.receipts[owner] = key
        key = self.receipts[owner]
        accounts = [a(self.cfg, "w"), a(self.ballot(who), "w"), a(owner, "s"), a(self.quote),
                    a(self.quote_vault, "w"), a(self.auth), a(TOKEN),
                    a(dest or ata(owner, self.quote), "w"), a(self.ins), a(self.core),
                    a(self.pool, "w"), a(self.dex, "w"), a(self.market, "w"),
                    a(self.core_vault, "w"), a(receipt or key.pubkey(), "sw" if first else "w")]
        signers = [who, key] if first else [who]
        meta = self.ix(label, data, accounts, *signers, refuse=refuse,
                       cpi=None if refuse else self.ins)
        if refuse and first:
            logs = meta.logs()
            check(f"Program {TOKEN} invoke [2]" in logs and f"Program {self.ins} invoke [2]" in logs
                  and "custom program error: 0x1fe" in "\n".join(logs),
                  "expected Insurance minSharesNotMet after SPL transfer")
        if not refuse and data[0] in (12, 13):
            logs = meta.logs()
            check(f"Program {self.core} invoke [3]" in logs and f"Program {TOKEN} invoke [4]" in logs,
                  "missing nested Insurance, Core and SPL Token execution")

    def election(self, loss, *, during=None, treasury_lp=False):
        primary = self.propose(self.amounts, not treasury_lp, treasury_lp=treasury_lp)
        other = self.propose({1: 500_000 * U, 2: 400_000 * U, 3: 100_000 * U}, False)
        votes = list(zip(self.voters, PRINCIPAL, (primary, primary, other), strict=True))
        check(self.pool_state() == (0, 0, 0), "expected fresh, empty pool")
        first = self.voters[0]
        nominal = 0
        for i, (who, qty, plan) in enumerate(votes):
            self.open_ballot(who)
            shares = qty - (LOCKED if i == 0 else 0)
            if i == 0:
                self.move(4, who, 1, "reject ordinary deposit on insured config", refuse=True)
                self.vote(who, plan, 0, 0, "reject vote without principal", refuse=True)
                self.insured(who, pack("<BQQ", 12, qty, shares + 1),
                             "roll back transit transfer and ballot on minimum shares failure",
                             first=True, refuse=True)
            top_up = U if i == 1 else 0
            self.insured(who, pack("<BQQ", 12, qty - top_up, shares - top_up),
                         "signed insurance deposit", first=True)
            if top_up:
                self.insured(who, pack("<BQQ", 12, top_up, top_up), "add to the same receipt")
            nominal += qty
            check(self.position(who) == (qty, 0, shares) and self.balance(who.pubkey(), self.quote) == 0,
                  "deposit did not convert quote to the expected shares")
            check(self.pool_state() == (nominal, nominal, 0), "wrong market cash or total shares")
            if i == 0:
                self.move(5, who, 1, "reject ordinary withdrawal on insured config", refuse=True)
                self.vote(who, plan, 0, shares, "reject shares as nominal vote weight", refuse=True)
            self.vote(who, plan, 0, qty, "vote with nominal deposited amount")
            check(self.position(who) == (qty, qty, shares), "incorrect recorded vote")
            check(unpack_from("<2Q", self.config(), 184) == (nominal, nominal), "wrong live principal")

        self.insured(first, pack("<BQ", 13, 1), "reject redemption with active vote", refuse=True)
        for plan, weight in ((primary, 65_000 * U), (other, 35_000 * U)):
            check(word(self.vm.get_account(plan).data, 96) == weight, "wrong nominal plan support")
        if during is not None:
            during()
            check(START <= self.vm.get_clock().slot < START + DELAY, "activity outside Genesis")
        if loss:
            simulate_loss(self.vm, self.bank, loss)
        check(self.pool_state() == (nominal, nominal - loss, loss), "incorrect insurance balance")
        self.warp(START + DELAY)
        self.trigger(other, "reject minority plan", refuse=True)
        self.trigger(primary, "seal 65,000 vs 35,000 nominal principal")
        check(self.config()[200:232] == bytes(primary), "wrong sealed plan")
        return votes

    def queue_exit(self, who, shares, payout, cancel):
        ticket = self.receipts[who.pubkey()].pubkey()

        def request_state():
            receipt = read(self.vm, ticket, b"INSR", RECEIPT_SIZE, self.ins)
            return tuple(word(receipt, off) for off in (88, 96, 112))

        self.insured(who, pack("<BQ", 13, 1), "reject delayed exit without request", refuse=True)
        self.insured(who, bytes([15]), "request all receipt shares")
        unlock = self.vm.get_clock().slot + self.delay
        check(request_state() == (shares, unlock, payout), "wrong withdrawal request")
        if cancel:
            self.insured(who, bytes([16]), "cancel request")
            check(request_state() == (0, 0, 0), "request survived cancellation")
            self.warp(self.vm.get_clock().slot + 1)
            self.insured(who, bytes([15]), "re-request all receipt shares")
            unlock = self.vm.get_clock().slot + self.delay
            check(request_state() == (shares, unlock, payout), "replacement request kept old deadline")
        self.warp(unlock - 1)
        self.insured(who, pack("<BQ", 13, 1), "reject one slot before unlock", refuse=True)
        self.warp(unlock)

    def redeem(self, votes, loss):
        nominal = sum(PRINCIPAL)
        refunded = []
        for i, (who, qty, plan) in enumerate(votes):
            self.vote(who, plan, 0, None, "retract vote without changing award")
            principal, support, shares = self.position(who)
            check((principal, support) == (qty, 0), "lost principal or stale vote")
            total, cash, buffer = self.pool_state()
            payout = shares * cash // total
            redeem = pack("<BQ", 13, max(1, payout))
            if self.delay:
                self.queue_exit(who, shares, payout, cancel=(i == 0))
            if payout:
                if i == 0:
                    other = self.voters[1].pubkey()
                    self.insured(who, redeem, "reject a different voter's receipt", refuse=True,
                                 receipt=self.receipts[other].pubkey())
                    self.insured(who, redeem, "reject a different voter's destination", refuse=True,
                                 dest=ata(other, self.quote))
                    self.insured(who, bytes([14]), "reject forfeit of valuable shares", refuse=True)
                self.insured(who, pack("<BQ", 13, payout + 1), "reject excessive minimum payout",
                             refuse=True)
                self.insured(who, redeem, f"redeem receipt for {payout} quote atoms")
            else:
                check(cash == 0, "expected complete impairment")
                self.insured(who, redeem, "reject withdrawal with no cash", refuse=True)
                self.insured(who, bytes([14]), "retire worthless receipt without payment")
            self.insured(who, redeem, "reject repeated exit", refuse=True)
            nominal -= qty
            refunded.append(self.balance(who.pubkey(), self.quote))
            check(refunded[-1] == payout and self.position(who) == (0, 0, 0), "wrong owner settlement")
            check(self.pool_state() == (total - shares, cash - payout, buffer), "pool accounting")
            check(unpack_from("<2Q", self.config(), 184) == (nominal, nominal),
                  "exit did not retire the exact nominal vote principal")
        total, cash, buffer = self.pool_state()
        check(total == LOCKED and buffer == loss and sum(refunded) + cash + buffer == sum(PRINCIPAL),
              "quote conservation or locked shares")
        check(self.config()[200:232] == bytes(votes[0][2]), "redemption changed the sealed plan")
        if not loss:
            check(refunded == [PRINCIPAL[0] - LOCKED, *PRINCIPAL[1:]] and cash == LOCKED,
                  "only the first depositor should pay for locked shares")
        print(f"PASS  quote atoms to owners {refunded}, insurance cash {cash}, buffer {buffer}, "
              f"permanently locked shares {total}")

    def exercise(self, loss):
        coin_before = self.vm.get_account(self.coin)
        quote_before = self.vm.get_account(self.quote)
        votes = self.election(loss)
        self.redeem(votes, loss)
        self.verify_coin(set(), 0)
        plan = votes[0][2]
        paid = set()
        for recipient, signer in self.signers.items():
            self.move(9, signer, self.order.index(recipient), f"claim COIN for recipient {recipient}",
                      plan=plan)
            paid.add(recipient)
            self.verify_coin(paid, 0)
        self.warp(START + DELAY + DURATION)
        self.expire("close fully claimed fixed supply")
        check(unpack_from("<2Q", self.config(), 240) == (self.supply, 0)
              and word(self.config(), 8) == 2, "incorrect distribution closure")
        check(self.vm.get_account(self.coin) == coin_before and self.vm.get_account(self.quote) == quote_before,
              "a token mint changed")
        self.verify_coin(paid, 0)
        print("PASS  all fixed COIN awarded through the original mint, no quote used for LP")

    def exercise_tie(self):
        """A missed election still allows owners to redeem the impaired receipts."""
        plans = (self.propose(self.amounts, True),
                 self.propose({1: 500_000 * U, 2: 400_000 * U, 3: 100_000 * U}, False))
        stake = 25_000 * U
        loss = 2 * stake // 5
        votes = list(zip(self.voters[:2], plans, (stake - LOCKED, stake), strict=True))
        for who, plan, shares in votes:
            self.open_ballot(who)
            self.insured(who, pack("<BQQ", 12, stake, shares), "deposit 25,000 quote", first=True)
            self.vote(who, plan, 0, stake, "back rival plan with 25,000 nominal quote")
            check(self.position(who) == (stake, stake, shares), "incorrect tied position")

        def unsealed(support):
            cfg = self.config()
            check(word(cfg, 8) == 0 and cfg[200:256] == bytes(56), "unexpected award or closure")
            check(unpack_from("<2Q", cfg, 184) == (sum(support), sum(support)), "wrong turnout")
            check(tuple(word(self.vm.get_account(p).data, 96) for p in plans) == support,
                  "incorrect nominal support")
            self.verify_coin(set(), 0)

        self.warp(START + DELAY)
        simulate_loss(self.vm, self.bank, loss)
        check(self.pool_state() == (2 * stake, 2 * stake - loss, loss), "wrong impaired pool")
        cutoff = START + DELAY + WINDOW
        for slot in (START + DELAY, cutoff - 1):
            self.warp(slot)
            unsealed((stake, stake))
            for who, plan, _ in votes:
                self.trigger(plan, "reject 50/50 seal despite unequal receipt shares", refuse=True)
                self.insured(who, pack("<BQ", 13, 1), "reject exit while voting", refuse=True)

        self.warp(cutoff)
        payouts = []
        for i, (who, plan, shares) in enumerate(votes):
            self.vote(who, plan, 0, None, "retract after trigger window")
            payout = shares * 4 // 5
            self.insured(who, pack("<BQ", 13, payout), f"redeem impaired receipt for {payout} atoms")
            check(self.position(who) == (0, 0, 0) and
                  self.balance(who.pubkey(), self.quote) == PRINCIPAL[i] - stake + payout,
                  "wrong post-tie redemption")
            payouts.append(payout)
            if i == 0:
                unsealed((0, stake))
                self.trigger(plans[1], "reject late seal with all remaining votes", refuse=True)

        check(self.pool_state() == (LOCKED, 2 * stake - loss - sum(payouts), loss),
              "wrong residual pool after tied election")
        self.warp(cutoff + DURATION + 1)
        for plan in plans:
            self.move(9, self.signers[1], self.order.index(1), "reject unsealed claim",
                      plan=plan, refuse=True)
        self.expire("reject burn without a winner", refuse=True)
        unsealed((0, 0))
        print(f"PASS  insured tie, owners redeemed {payouts} quote atoms, all COIN stays in escrow")


def run(trace: Path):
    check(solders.__version__ == "0.29.0", "requires solders==0.29.0")
    supply, amounts, _ = parse_trace(trace.read_text(encoding="utf-8-sig"))
    print("Signed local Genesis and Insurance with the full Percolator Core. Mock quote only.")
    ordinary = InsuredGenesis(supply, amounts)
    ordinary.exercise(loss=0)
    InsuredGenesis(supply, amounts, delay=3).exercise(loss=sum(PRINCIPAL) // 5)
    InsuredGenesis(supply, amounts).exercise(loss=sum(PRINCIPAL))
    InsuredGenesis(supply, amounts).exercise_tie()
    return ordinary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace", type=Path)
    run(parser.parse_args().trace)
