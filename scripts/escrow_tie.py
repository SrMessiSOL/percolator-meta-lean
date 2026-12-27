"""Run a tied GenesisEscrow election and two owner refunds in signed local LiteSVM."""
import argparse
from pathlib import Path
from struct import unpack_from

import solders

from bridge import check
from distribution_spl import parse_trace
from escrow_trace import DELAY, DURATION, START, U, WINDOW, Escrow, word


def run(trace: Path):
    check(solders.__version__ == "0.29.0", "requires solders==0.29.0")
    supply, amounts, _ = parse_trace(trace.read_text(encoding="utf-8-sig"))
    bank = Escrow(supply, amounts)
    plans = (bank.propose(amounts, True),
             bank.propose({1: 500_000 * U, 2: 400_000 * U, 3: 100_000 * U}, False))
    voters = bank.voters[:2]
    stake = 25_000 * U
    original = [bank.balance(who.pubkey(), bank.quote) for who in voters]
    for who, plan in zip(voters, plans, strict=True):
        bank.open_ballot(who)
        bank.move(4, who, stake, "deposit 25,000 quote")
        bank.vote(who, plan, 0, stake, "back one of two rival plans")

    def verify_unsealed(support):
        data = bank.config()
        check(word(data, 8) == 0 and data[200:] == bytes(56),
              "unexpected seal, winner, deadline, payment or burn")
        live = sum(support)
        check(unpack_from("<2Q", data, 184) == (live, live), "expected full turnout")
        check(bank.balance(bank.auth, bank.quote) == live, "wrong outstanding quote")
        for i, plan in enumerate(plans):
            check(word(bank.vm.get_account(plan).data, 96) == support[i], "wrong plan support")
            check(bank.balance(voters[i].pubkey(), bank.quote) == original[i] - support[i],
                  "wrong voter balance")
        bank.verify_coin(set(), 0)

    verify_unsealed((stake, stake))
    end = START + DELAY
    cutoff = end + WINDOW
    for slot in (end, cutoff - 1):
        bank.warp(slot)
        for i, plan in enumerate(plans, 1):
            bank.trigger(plan, f"reject tied plan {i} at slot {slot} with full turnout", refuse=True)

    # Retraction alone would leave turnout at 50%. Also refund the first stake
    # so the remaining plan passes both strict majorities at the exclusive cutoff.
    bank.warp(cutoff)
    for i, (who, plan) in enumerate(zip(voters, plans, strict=True), 1):
        bank.move(5, who, stake, "reject withdrawal before retraction", refuse=True)
        bank.vote(who, plan, 0, None, f"owner {i} retracts after trigger window")
        bank.move(5, who, stake, f"owner {i} recovers principal without config signature")
        if i == 1:
            verify_unsealed((0, stake))
            bank.trigger(plans[1], "reject late seal with 100% of remaining principal", refuse=True)

    verify_unsealed((0, 0))
    bank.warp(cutoff + DURATION + 1)
    for plan in plans:
        bank.move(9, bank.signers[1], bank.order.index(1), "reject claim on unsealed plan",
                  refuse=True, plan=plan)
    bank.expire("reject burn without a sealed plan", refuse=True)
    verify_unsealed((0, 0))
    print("PASS  50/50 tie, all voting principal refunded, fixed COIN supply stays in escrow")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace", type=Path)
    run(parser.parse_args().trace)
