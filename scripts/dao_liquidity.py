"""A signed local handoff from a voluntary LP to a Squads-owned position.

In metaDAOproject/programs@2671486a2ee34f11c7e55c0b2042c7185c7ed27f,
programs/futarchy/src/instructions/provide_liquidity.rs derives the account
from params.position_authority but records liquidity_provider.key() inside.
withdraw_liquidity.rs requires both the address and stored authority to match.
Here the provider and position owner always match. A temporary external LP
funds the initial market. Its owner can decline the subsequent donation.

Fixtures: global Squads config, replacement for the permissionless executor,
mock USDC. With --trades, real conditional account creation and signed
swaps replace the default empty vault and accumulated TWAP fixtures. No RPC.
The CLI uses distribution_spl's disposable escrow signer. run() can instead
continue from an existing local bank after all three Genesis claims.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack_from

import solders
from solders.compute_budget import set_compute_unit_limit
from solders.system_program import transfer
from solders.token.associated import get_associated_token_address as ata

from bridge import (Account, FailedTransactionMetadata, Instruction, Keypair, Pubkey,
                    SYS, TOKEN, Transaction, a, addr, check, read, send, set_time)
from create_dao import ATA, initialize
from distribution_spl import parse_trace, replay
from genesis_flow import U, test
from settlement import BUILD, DURATION, ELFS, PRICE, VAULT, disc, u128

BASE, QUOTE = 100_000 * U, 10_000 * U
LP = QUOTE * 10**9
PERMISSIONLESS = Pubkey.from_string("EP3SoC2SvR3d4c2eXVBvhEMWSr2j3YtoCY3UMiQV7BPD")


def fixture_executor(vm, multisig, sq, dao, executor):
    """Replace only the hardcoded Initiate + Execute member in this local bank."""
    account = vm.get_account(multisig)
    data = account.data
    expected = sorted([bytes(dao) + b"\x06", bytes(PERMISSIONLESS) + b"\x05"])
    check(account.owner == sq and data[:72] == disc("account:Multisig") + 2 * bytes(dao)
          and data[72:95] == b"\x01" + bytes(22) and data[96:100] == pack("<I", 2)
          and data[100:166] == b"".join(expected), "unexpected initial Squads roles")
    members = sorted([bytes(dao) + b"\x06", bytes(executor) + b"\x05"])
    vm.set_account(multisig, Account(account.lamports, data[:100] + b"".join(members)
                                     + data[166:], sq, False, account.rent_epoch))


def signed(vm, payer, label, instructions, *others, refuse=False):
    tx = Transaction.new_signed_with_payer(
        [set_compute_unit_limit(700_000), *instructions], payer.pubkey(),
        [payer, *others], vm.latest_blockhash())
    check(all(tx.verify_with_results()) and len(bytes(tx)) <= 1232, "invalid " + label)
    before = {m.pubkey: vm.get_account(m.pubkey) for ix in instructions for m in ix.accounts
              if m.is_writable and m.pubkey != payer.pubkey()} if refuse else {}
    result = vm.send_transaction(tx)
    failed = isinstance(result, FailedTransactionMetadata)
    meta = result.meta() if failed else result
    if failed != refuse:
        raise AssertionError(label + "\n" + "\n".join(meta.logs()[-20:]))
    check(all(vm.get_account(k) == v for k, v in before.items()), "non-atomic refusal")
    print(f"PASS  {label} ({meta.compute_units_consumed()} CU)")
    return meta.logs()


def queue(context, executor, index, vault, inner):
    """Create a real Squads v4 vault transaction and an active proposal for one CPI."""
    vm, payer, fut, sq, _, ms, *_ = context
    tx = addr(sq, b"multisig", ms, b"transaction", pack("<Q", index))
    proposal = addr(sq, b"multisig", ms, b"transaction", pack("<Q", index), b"proposal")
    check(inner.program_id == fut and {m.pubkey for m in inner.accounts if m.is_signer}
          == {vault}, "vault must be the only inner signer")
    writable = list(dict.fromkeys(m.pubkey for m in inner.accounts if m.is_writable))
    readonly = list(dict.fromkeys(m.pubkey for m in inner.accounts if m.pubkey not in writable))
    keys = [vault] + [key for key in writable + readonly if key != vault]
    if fut not in keys:  # The callee can require an exact account list excluding itself.
        keys.append(fut)
    indices = bytes(keys.index(m.pubkey) for m in inner.accounts)
    msg = (bytes([1, int(vault in writable), len(writable) - int(vault in writable), len(keys)])
           + b"".join(map(bytes, keys)) + bytes([1, keys.index(fut), len(indices)]) + indices
           + pack("<H", len(inner.data)) + inner.data + bytes(1))
    data = disc("global:vault_transaction_create") + pack("<BBI", 0, 0, len(msg)) + msg + bytes(1)
    roles = [a(executor.pubkey(), "s"), a(payer.pubkey(), "sw"), a(SYS)]
    send(vm, payer, Instruction(sq, data, [a(ms, "w"), a(tx, "w"), *roles]),
         "Squads queues vault transaction", executor)
    data = disc("global:proposal_create") + pack("<QB", index, 0)
    send(vm, payer, Instruction(sq, data, [a(ms), a(proposal, "w"), *roles]),
         "Squads opens proposal", executor)
    check(vm.get_account(proposal).data[48] == 1, "proposal not active")
    metas = [a(ms), a(proposal, "w"), a(tx), a(executor.pubkey(), "s")]
    metas.extend(a(key, "w" if key in writable else "") for key in keys)
    return proposal, Instruction(sq, disc("global:vault_transaction_execute"), metas)


def settle(context, proposal, squad, trades, *, typed=False):
    """Futarchy decides and votes using either signed history or fixture observations."""
    vm, payer, fut, sq, dao, ms, base, quote, ba, qa = context
    data = vm.get_account(proposal).data
    check(data[52] == 1 and data[186:218] == bytes(squad), "wrong pending market")
    question = Pubkey.from_bytes(data[150:182])
    bv, qv = [addr(VAULT, b"conditional_vault", question, mint) for mint in (base, quote)]
    pb, pq, fb, fq = [Pubkey.from_bytes(data[i:i+32]) for i in (218, 250, 282, 314)]
    passed = True
    if trades:
        from dao_trades import History
        history = History(context, proposal)
        passed = history.play(typed=typed)
        check(passed == (not typed), "unexpected outcome for the recorded swap series")
    else:
        for vault, mint in [(bv, base), (qv, quote)]:
            create_ata(vm, payer, vault, mint)
        start = unpack_from("<q", data, 44)[0]
        end = start + DURATION
        live = vm.get_account(dao)
        observed = bytearray(live.data)
        for offset, twap in [(141, PRICE * 105 // 1000), (273, PRICE // 10)]:
            check(unpack_from("<q", observed, offset + 24)[0] == start, "wrong TWAP epoch")
            observed[offset:offset+24] = u128(twap * DURATION) + pack("<q", end)
        vm.set_account(dao, Account(live.lamports, bytes(observed), fut, False, live.rent_epoch))
        set_time(vm, vm.get_clock().slot + DURATION * 2, end)
    ve, fe = [addr(owner, b"__event_authority") for owner in (VAULT, fut)]
    keys = [proposal, dao, question, squad, ms, sq, *[ata(dao, m) for m in (pb, pq, fb, fq)],
            ba, qa, VAULT, ve, TOKEN, qv, ata(qv, quote), pq, fq, pb, fb, bv, ata(bv, base), fe, fut]
    metas = [a(k, "" if k in (ms, sq, VAULT, ve, TOKEN, fe, fut) else "w") for k in keys]
    finalize = Instruction(fut, disc("global:finalize_proposal"), metas)
    logs = signed(vm, payer, "Futarchy settlement and DAO vote", [finalize])
    s = vm.get_account(squad).data
    voters = (pack("<I", 1) + bytes(dao) + bytes(8) if passed
              else bytes(4) + pack("<I", 1) + bytes(dao) + bytes(4))
    check(f"Program {sq} invoke [2]" in logs and s[48] == (3 if passed else 2)
          and s[58:102] == voters and vm.get_account(proposal).data[52] == (2 if passed else 3),
          "missing DAO vote or incorrect outcome")
    print("PASS  proposal approved by DAO" if passed else "PASS  proposal rejected by DAO")
    check(vm.get_account(dao).data[8] == 0, "expected spot pool after settlement")
    return history.collect() if trades else ((BASE, QUOTE), (0, 0), None)


def create_ata(vm, payer, owner, mint):
    dest = ata(owner, mint)
    metas = [a(payer.pubkey(), "sw"), a(dest, "w"), a(owner), a(mint), a(SYS), a(TOKEN)]
    send(vm, payer, Instruction(ATA, b"\x01", metas), "create ATA", verbose=False)


def run(vm, payer, coin, signers, *, trades=False, devnet_snapshot=False):
    """Continue from an all-claimed distribution using the original mint and bank."""
    original = vm.get_account(coin)
    check(unpack_from("<Q", original.data, 36)[0] == 1_000_000 * U, "expected all claims")
    if devnet_snapshot:
        check(trades, "the recorded devnet case requires signed swaps")
        from devnet_dao import initialize as initialize_snapshot
        from devnet_replay import load
        context = initialize_snapshot(vm, payer, coin)
        elf = load("conditional_vault")
    else:
        context = initialize(vm, payer, coin)
        elf = (BUILD / "conditional_vault.so").read_bytes()
        check(sha256(elf).hexdigest() == ELFS["conditional_vault"], "unexpected vault program")
    _, _, fut, sq, dao, ms, base, quote, ba, qa = context
    vault = addr(sq, b"multisig", ms, b"vault", b"\0")
    check(base == coin and vm.get_account(dao).data[326:422] == bytes(ms) + bytes(vault)
          + bytes(coin), "not the DAO's Squads vault")
    vm.add_program(VAULT, elf)
    executor = Keypair()
    fixture_executor(vm, ms, sq, dao, executor.pubkey())
    staker, contributor = signers[1], signers[3]
    who, lp = staker.pubkey(), contributor.pubkey()
    check(len({who, lp, vault, signers[2].pubkey(), executor.pubkey(), payer.pubkey()}) == 6,
          "roles must be separate")
    send(vm, payer, transfer(dict(from_pubkey=payer.pubkey(), to_pubkey=vault,
                                 lamports=5_000_000)), "local rent funding", verbose=False)
    for mint in (base, quote):
        create_ata(vm, payer, vault, mint)
    event = addr(fut, b"__event_authority")

    def position(owner):
        return addr(fut, b"amm_position", dao, owner)

    def units(owner):
        raw = read(vm, position(owner), disc("account:AmmPosition") + bytes(dao)
                   + bytes(owner), 88, fut)
        return int.from_bytes(raw[72:88], "little")

    def balance(owner, mint):
        raw = read(vm, ata(owner, mint), bytes(mint) + bytes(owner), 165, TOKEN)
        return unpack_from("<Q", raw, 64)[0]

    def pair(owner):
        return balance(owner, base), balance(owner, quote)

    def liquidity(owner, withdraw=False):
        metas = [a(dao, "w"), a(owner, "s"), a(ata(owner, base), "w"), a(ata(owner, quote), "w")]
        if withdraw:
            # Test-only redemption floors for these two deterministic histories.
            minimum = (94_500 * U, QUOTE) if trades else (BASE, QUOTE)
            data = disc("global:withdraw_liquidity") + u128(LP) + pack("<QQ", *minimum)
        else:
            metas += [a(owner, "sw"), a(SYS)]
            data = disc("global:provide_liquidity") + pack("<QQ", QUOTE, BASE) + u128(0) + bytes(owner)
        metas += [a(ba, "w"), a(qa, "w"), a(position(owner), "w"), a(TOKEN), a(event), a(fut)]
        return Instruction(fut, data, metas)

    def donate(mint, amount):
        accounts = [a(ata(lp, mint), "w"), a(mint), a(ata(vault, mint), "w"), a(lp, "s")]
        return Instruction(TOKEN, pack("<BQB", 12, amount, 6), accounts)

    print("Offline fixtures: mock USDC, global config, disposable Initiate/Execute member,")
    prepare = None
    if trades:
        from dao_trades import prepare
        print("signed vault creation and trades under a simulated clock. Only the DAO votes.")
    else:
        print("empty conditional accounts and synthetic TWAP observations. Only the DAO votes.")
    s1, provide = queue(context, executor, 1, vault, liquidity(vault))
    p1 = test(False, context=context, lp_signer=contributor, staker_signer=staker,
              active_proposal=s1, prepare_vaults=prepare, typed=devnet_snapshot)
    check(units(lp) == LP and pair(lp) == (50_000 * U, 0) and pair(vault) == (0, 0)
          and vm.get_account(position(vault)) is None, "expected external first LP")
    (b, q), fees, trader1 = settle(context, p1, s1, trades, typed=devnet_snapshot)
    if devnet_snapshot:
        logs = signed(vm, payer, "Squads rejects execution after failed decision",
                      [provide], executor, refuse=True)
        check(f"Program {sq} invoke [1]" in logs and f"Program {fut} invoke [2]" not in logs,
              "refusal did not come from Squads")
        check(units(lp) == LP and vm.get_account(position(vault)) is None
              and pair(vault) == (0, 0) and pair(dao) == (b + fees[0], q + fees[1])
              and vm.get_account(coin) == original, "failed decision changed custody")
        print("PASS  no handoff, voluntary provider retains the LP, no DAO-owned second market")
        return context, vault
    # The signed donation still contributes exactly BASE and QUOTE. Any base
    # shortfall comes only from recipient 3's remaining allocation.
    retained = (50_000 * U + b - BASE, q - QUOTE)
    check(retained[0] >= 0 and retained[1] >= 0, "contributor lacks the required assets")
    print("PASS  contributor top-up in raw COIN units", BASE - b, "quote retained", q - QUOTE)
    # Withdraw, voluntarily donate both assets, and execute the DAO deposit atomically.
    # Only the original provider authorizes the gift. A vote cannot seize their LP.
    actions = [liquidity(lp, True), donate(base, BASE), donate(quote, QUOTE), provide]
    short = [*actions[:2], donate(quote, QUOTE - 1), provide]
    logs = signed(vm, payer, "short quote rolls back withdrawal, donation and vote execution",
                  short, contributor, executor, refuse=True)
    check(f"Program {fut} invoke [2]" in logs and "insufficient funds" in "\n".join(logs),
          "expected an underfunded vault deposit")
    logs = signed(vm, payer, "atomic handoff to vault via Squads", actions, contributor, executor)
    check(f"Program {fut} invoke [2]" in logs and vm.get_account(s1).data[48] == 5,
          "missing Squads-signed deposit")
    check(units(lp) == 0 and units(vault) == LP and pair(lp) == retained
          and pair(vault) == (0, 0) and pair(dao) == (BASE + fees[0], QUOTE + fees[1]),
          "incorrect handoff")
    stake = addr(fut, b"stake", p1, who)
    metas = [a(p1, "w"), a(dao, "w"), a(ata(who, base), "w"), a(ata(p1, base), "w"),
             a(stake, "w"), a(who, "s"), a(TOKEN), a(ATA), a(event), a(fut)]
    unstake = Instruction(fut, disc("global:unstake_from_proposal") + pack("<Q", 100 * U), metas)
    send(vm, payer, unstake, "recipient 1 recovers 100 COIN to stake again", staker)
    check(balance(who, base) == 600_000 * U and balance(p1, base) == 0, "stake not released")
    s2, redeem = queue(context, executor, 2, vault, liquidity(vault, True))
    p2 = test(False, context=context, funded_position=position(vault), staker_signer=staker,
              active_proposal=s2, prepare_vaults=prepare, typed=devnet_snapshot)
    check(units(vault) == LP and units(lp) == 0, "second market lost DAO ownership")
    print("PASS  second decision market launched entirely from the DAO-owned LP")
    logs = signed(vm, payer, "Squads rejects redemption before approval",
                  [redeem], executor, refuse=True)
    check(f"Program {sq} invoke [1]" in logs and f"Program {fut} invoke [2]" not in logs,
          "pre-approval refusal must occur in Squads")
    redeemed, fees, trader2 = settle(context, p2, s2, trades)
    logs = signed(vm, payer, "Squads redeems LP into its vault", [redeem], executor)
    check(f"Program {fut} invoke [2]" in logs and vm.get_account(s2).data[48] == 5,
          "missing Squads-signed withdrawal")
    check(pair(vault) == redeemed and pair(dao) == fees and units(vault) == units(lp) == 0,
          "redemption did not reach the treasury")
    check(pair(lp) == retained and balance(who, base) == 599_900 * U
          and balance(signers[2].pubkey(), base) == 250_000 * U and balance(p2, base) == 100 * U
          and vm.get_account(coin) == original, "fixed supply or user balances changed")
    check(vm.get_account(dao).data[109:125] == bytes(16), "remaining spot reserves")
    holders = [lp, dao, vault]
    if trades:
        holders.extend([trader1, trader2])
        print("PASS  final trader balances (raw COIN, mock USDC)", pair(trader1), pair(trader2))
    for mint, owners in [(base, holders + [who, signers[2].pubkey(), p1, p2]), (quote, holders)]:
        supply = unpack_from("<Q", vm.get_account(mint).data, 36)[0]
        check(sum(balance(owner, mint) for owner in owners) == supply, "unaccounted final supply")
    print("PASS  treasury and AMM fees (raw COIN, mock USDC)", redeemed, fees)
    return context, vault


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace", type=Path, help="distribution JSON from Lean")
    parser.add_argument("--trades", action="store_true", help="create vaults and observe signed swaps")
    args = parser.parse_args()
    check(solders.__version__ == "0.29.0", "requires solders==0.29.0")
    supply, amounts, cases = parse_trace(args.trace.read_text(encoding="utf-8-sig"))
    print("All-claimed case. The CLI uses a local escrow signer for the distribution.")
    claims, burn = next(case for case in cases if case[1] == 0)
    run(*replay(supply, amounts, claims, burn), trades=args.trades)


if __name__ == "__main__":
    main()
