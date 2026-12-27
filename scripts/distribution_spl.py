"""Replay a Lean distribution trace through SPL Token in a signed local LiteSVM.

The Lean model decides eligibility, timing and expiry. This only checks token
effects. An ephemeral signer stands in for escrow authority. No on-chain
distribution program enforces these decisions in this test. No RPC or wallet.
"""
import argparse
import json
from pathlib import Path
from struct import pack, unpack_from

import solders
from solders.instruction import Instruction
from solders.keypair import Keypair
from solders.pubkey import Pubkey
from solders.token.associated import get_associated_token_address

from bridge import SYS, TOKEN, a, check, create, fresh_vm, read, send

ATA = Pubkey.from_string("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL")
DECIMALS = 6
SUPPLY = 1_000_000 * 10**DECIMALS
PERCENT = {1: 60, 2: 25, 3: 15}


def unique_object(pairs):
    obj = dict(pairs)
    check(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def uint(value):
    # bool is a subclass of int, but is never a token amount or identifier.
    check(type(value) is int and 0 <= value < 2**64, "expected unsigned 64-bit integer")
    return value


def fields(obj, keys):
    check(type(obj) is dict and obj.keys() == set(keys), f"expected fields {keys}")


def parse_trace(raw):
    data = json.loads(raw, object_pairs_hook=unique_object)
    fields(data, ("supply", "entries", "scenarios"))
    supply = uint(data["supply"])
    check(supply == SUPPLY, "expected exactly 1,000,000 tokens at six decimals")
    entries = data["entries"]
    check(type(entries) is list and len(entries) == 3, "expected three allocations")
    amounts = {}
    for entry in entries:
        fields(entry, ("recipient", "amount"))
        recipient = uint(entry["recipient"])
        check(recipient in PERCENT and recipient not in amounts, "unknown or repeated recipient")
        amount = uint(entry["amount"])
        check(amount * 100 == supply * PERCENT[recipient], "incorrect allocation")
        amounts[recipient] = amount
    check(sum(amounts.values()) == supply, "supply is not fully allocated")

    scenarios = data["scenarios"]
    check(type(scenarios) is list and len(scenarios) == 2, "expected two scenarios")
    expected = {(1, 2), (1, 2, 3)}
    cases = []
    for scenario in scenarios:
        fields(scenario, ("claimed", "burn"))
        check(type(scenario["claimed"]) is list, "claimed must be a list")
        claims = tuple(uint(i) for i in scenario["claimed"])
        key = tuple(sorted(claims))
        check(key in expected, "unexpected, repeated or incomplete claim scenario")
        expected.remove(key)
        burn = uint(scenario["burn"])
        check(sum(amounts[i] for i in claims) + burn == supply, "wrong residual burn")
        cases.append((claims, burn))
    return supply, amounts, cases


def replay(supply, amounts, claims, burn):
    # Each scenario starts with a new bank, mint, escrow and recipient accounts.
    vm, payer = fresh_vm()
    mint, issuer, escrow = Keypair(), Keypair(), Keypair()
    coin = mint.pubkey()
    create(vm, payer, mint, 82, TOKEN)
    init = bytes([20, DECIMALS]) + bytes(issuer.pubkey()) + b"\0"  # InitializeMint2, no freeze
    send(vm, payer, Instruction(TOKEN, init, [a(coin, "w")]), "InitializeMint2", verbose=False)

    def account(owner):
        key = get_associated_token_address(owner, coin)
        metas = [a(payer.pubkey(), "sw"), a(key, "w"), a(owner), a(coin), a(SYS), a(TOKEN)]
        send(vm, payer, Instruction(ATA, b"\1", metas), "create ATA", verbose=False)
        return key, owner

    def balance(pair):
        key, owner = pair
        data = read(vm, key, bytes(coin) + bytes(owner), 165, TOKEN)
        check(data[108] == 1 and data[72:76] == bytes(4), "inactive or delegated token account")
        return unpack_from("<Q", data, 64)[0]

    vault = account(escrow.pubkey())
    source = vault[0]
    signers = {i: Keypair() for i in amounts}
    recipients = {i: account(signer.pubkey()) for i, signer in signers.items()}
    paid = set()

    def verify(burned=0):
        data = read(vm, coin, bytes(4), 82, TOKEN)  # No mint authority.
        check(data[44:50] == bytes([DECIMALS, 1, 0, 0, 0, 0]), "wrong decimals or freeze authority")
        current = unpack_from("<Q", data, 36)[0]
        actual = {i: balance(pair) for i, pair in recipients.items()}
        check(actual == {i: amounts[i] if i in paid else 0 for i in amounts}, "recipient mismatch")
        check(balance(vault) + sum(actual.values()) == current == supply - burned,
              "mint supply or escrow balance mismatch")

    def issue(quantity):
        return Instruction(TOKEN, pack("<BQB", 14, quantity, DECIMALS),
                           [a(coin, "w"), a(source, "w"), a(issuer.pubkey(), "s")])

    send(vm, payer, issue(supply), "MintToChecked", issuer, verbose=False)
    check(balance(vault) == supply, "initial supply did not reach escrow")
    revoke = Instruction(TOKEN, bytes([6, 0, 0]), [a(coin, "w"), a(issuer.pubkey(), "s")])
    send(vm, payer, revoke, "revoke MintTokens authority", issuer, verbose=False)
    verify()
    before = vm.get_account(coin), vm.get_account(source)
    meta = send(vm, payer, issue(1), "additional issuance refused", issuer, refuse=True, verbose=False)
    check("custom program error: 0x5" in "\n".join(meta.logs()), "expected SPL FixedSupply")
    check(before == (vm.get_account(coin), vm.get_account(source)), "failed mint changed state")

    for i in claims:
        metas = [a(source, "w"), a(coin), a(recipients[i][0], "w"), a(escrow.pubkey(), "s")]
        transfer = Instruction(TOKEN, pack("<BQB", 12, amounts[i], DECIMALS), metas)
        send(vm, payer, transfer, f"TransferChecked recipient {i}", escrow, verbose=False)
        paid.add(i)
        verify()
    check(balance(vault) == burn, "trace burn does not equal unclaimed balance")
    if burn:
        metas = [a(source, "w"), a(coin, "w"), a(escrow.pubkey(), "s")]
        destroy = Instruction(TOKEN, pack("<BQB", 15, burn, DECIMALS), metas)
        send(vm, payer, destroy, "BurnChecked unclaimed balance", escrow, verbose=False)
    verify(burn)
    check(balance(vault) == 0, "escrow not empty")
    print(f"PASS  fixed supply, claims {list(claims)}, burned {burn}, "
          f"remaining supply {supply - burn}, escrow 0 (raw units)")
    return vm, payer, coin, signers


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("trace", type=Path, help="distribution JSON from Lean")
    args = cli.parse_args()
    check(solders.__version__ == "0.29.0", "requires solders==0.29.0")
    supply, amounts, cases = parse_trace(args.trace.read_text(encoding="utf-8-sig"))
    print("Offline SPL token effects only. Lean specifies claims and expiry. "
          "An ephemeral signer represents escrow, with no on-chain distribution logic.")
    for claims, burn in cases:
        replay(supply, amounts, claims, burn)


if __name__ == "__main__":
    main()
