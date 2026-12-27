"""Local check of voluntary Genesis handoff to MetaDAO, using one bank per trace.

Signed SPL and Futarchy instructions use disposable signers. Lean supplies the
allocation, claim and expiry decisions. An ephemeral signer stands in for
Genesis escrow. The LP and staker each control their own tokens. Neither the
DAO nor an insurance pool supplies their funds. The quote token is a local
six-decimal stand-in for USDC. The global Squads config, active proposal and
conditional vault setup are fixtures as documented in genesis_flow.py.
"""
import argparse
from pathlib import Path
from struct import unpack_from

import solders
from solders.token.associated import get_associated_token_address as ata

from bridge import TOKEN, addr, check, read
from create_dao import initialize
from distribution_spl import parse_trace, replay
from genesis_flow import U, test
from settlement import disc


def handoff(supply, amounts, claims, burn):
    vm, payer, coin, signers = replay(supply, amounts, claims, burn)
    before = vm.get_account(coin)
    context = initialize(vm, payer, coin)
    bank, _, fut, _, dao, _, base, quote, ba, qa = context
    check(bank is vm and base == coin and quote != coin, "unexpected bank or mint")
    users = {i: signer.pubkey() for i, signer in signers.items()}
    check(len({*users.values(), dao, payer.pubkey()}) == 5, "roles must be distinct")

    def balance(owner, mint):
        account = read(vm, ata(owner, mint), bytes(mint) + bytes(owner), 165, TOKEN)
        return unpack_from("<Q", account, 64)[0]

    blocked = 3 not in claims
    initial = {i: amounts[i] if i in claims else 0 for i in amounts}
    check({i: balance(owner, base) for i, owner in users.items()} == initial,
          "DAO setup altered the recipient balances")
    check(ba == ata(dao, coin) and qa == ata(dao, quote), "unexpected AMM token accounts")
    prop = test(False, context=context, lp_signer=signers[3], staker_signer=signers[1],
                expect_blocked=blocked)
    check(vm.get_account(coin) == before, "fixed COIN mint changed during handoff")
    issued = unpack_from("<Q", before.data, 36)[0]
    check(issued == supply - burn and before.data[:4] == bytes(4), "unexpected final supply")

    position = addr(fut, b"amm_position", dao, users[3])
    held = {i: balance(owner, coin) for i, owner in users.items()}
    spot = balance(dao, coin), balance(dao, quote)
    quoted = balance(users[3], quote)
    if blocked:
        check(prop is None and vm.get_account(position) is None, "unexpected funded position")
        check(held == initial and spot == (0, 0) and quoted == 10_000 * U,
              "failed deposit changed source or pool balances")
        staked = 0
        print("PASS  recipient 3 had no COIN. Deposit rolled back, spot empty, mock USDC retained.")
    else:
        check(prop is not None, "expected a launched proposal")
        lp = read(vm, position, disc("account:AmmPosition"), 88, fut)
        check(lp[8:72] == bytes(dao) + bytes(users[3]), "recipient 3 does not own the position")
        check(spot == (100_000 * U, 10_000 * U) and quoted == 0, "wrong deposited amounts")
        staked = balance(prop, coin)
        check(staked == 100 * U and held == {1: 599_900 * U, 2: 250_000 * U, 3: 50_000 * U},
              "unexpected balances after voluntary funding and stake")
        print("PASS  recipient 3 owns the LP for 100,000 COIN and 10,000 mock USDC.")
        print("PASS  recipient 1 separately staked 100 COIN. Decision markets opened.")
    check(sum(held.values()) + spot[0] + staked == issued, "COIN conservation failed")
    check(quoted + spot[1] == 10_000 * U, "quote conservation failed")
    print(f"PASS  same fixed mint, {issued // U:,} COIN accounted for, no further issuance")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("trace", type=Path, help="distribution JSON from Lean")
    args = cli.parse_args()
    check(solders.__version__ == "0.29.0", "requires solders==0.29.0")
    supply, amounts, scenarios = parse_trace(args.trace.read_text(encoding="utf-8-sig"))
    print("Signed local LiteSVM. Lean decides claims and expiry. Escrow uses a temporary signer.")
    print("Voluntary LP and stake from separate recipients. No DAO-controlled LP or insurance funds.")
    print("Synthetic USDC, Squads configuration, active proposal and conditional vault fixtures.")
    for claims, burn in scenarios:
        handoff(supply, amounts, claims, burn)


if __name__ == "__main__":
    main()
