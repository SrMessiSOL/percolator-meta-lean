"""Finalize a synthetic pending proposal with the pinned MetaDAO and vault ELFs.

Only local LiteSVM. The initial DAO, conditional vaults and assets are fixtures.
By default this starts from funded conditional balances and synthetic TWAPs.
With run_launch=True, the pinned program initializes the proposal, stakes and
launches from a spot pool. Add run_trades=True to obtain both TWAPs from real
signed swaps under a simulated clock, without writing to the oracle fields.
The program chooses the outcome, redeems and calls Squads on PASS.
"""
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack_from

from solders.account import Account
from solders.compute_budget import set_compute_unit_limit
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.token import ID as TOKEN
from solders.token.associated import get_associated_token_address as ata
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata

BUILD = Path(__file__).resolve().parents[1] / "build"
VAULT = Pubkey.from_string("VLTX1ishMBbcX3rdBWGssxawAo1Q2X2qxYFYqiGodVg")
# metaDAOproject/programs @ 2671486a2ee34f11c7e55c0b2042c7185c7ed27f
# Both files are under verifiable-builds/ in that tree.
ELFS = {
    "futarchy": "085fd650747e7c1a0dc15f3d455f60edf165ed08faab744b2b99efe99960497a",
    "conditional_vault": "56ea40c49b55972dd30f58ae37b632cc76db0e529218f4adb3ab7b45a407492a",
}
START, DURATION = 3010, 86_400
NOW = START + DURATION
PRICE = 10**12
RESERVE = 1_000_000
STAKE = 100


def require(test, reason):
    if not test:
        raise AssertionError(reason)


def disc(name):
    return sha256(name.encode()).digest()[:8]


def u128(value):
    return value.to_bytes(16, "little")


def pool(twap):
    """Fixed synthetic accumulated price, zero observation delay and zero fees."""
    oracle = (u128(twap * DURATION) + pack("<qq", NOW, START)
              + u128(PRICE) + u128(PRICE) + u128(PRICE // 50) + u128(PRICE) + pack("<I", 0))
    return oracle + pack("<4Q", RESERVE, RESERVE, 0, 0)


def _launch(vm, payer, fut, dao, prop, squad, question, base, bv, qv, pbm, pq, fb, fq,
            pba, pqa, fba, fqa, fe, token, number):
    """Real initialize, stake and launch instructions. Threshold tests use one transaction each."""
    system = Pubkey.default()
    associated = Pubkey.from_string("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL")
    pk = payer.pubkey()

    def call(op, accounts, payload=b"", other=None, reject=None):
        metas = [AccountMeta(k, "s" in flags, "w" in flags) for k, flags in accounts]
        metas.extend((AccountMeta(fe, False, False), AccountMeta(fut, False, False)))
        ix = Instruction(fut, disc("global:" + op) + payload, metas)
        signers = [payer] if other is None else [payer, other]
        tx = Transaction.new_signed_with_payer([ix], pk, signers, vm.latest_blockhash())
        require(len(bytes(tx)) <= 1232 and all(tx.verify_with_results()), f"invalid {op} test transaction")
        before = {k: vm.get_account(k) for k, flags in accounts if "w" in flags and k != pk}
        result = vm.send_transaction(tx)
        if isinstance(result, FailedTransactionMetadata):
            logs = "\n".join(result.meta().logs())
            if not reject or "Error Code: " + reject not in logs:
                raise AssertionError(f"{op}: {result.err()}\n{logs}")
            require(all(vm.get_account(k) == v for k, v in before.items()), f"{op} failed rollback")
            return
        require(reject is None, f"{op} expected {reject}")
        print(f"PASS  {op} ({result.compute_units_consumed()} CU)")

    call("initialize_proposal", [(prop, "w"), (squad, ""), (dao, "w"), (question, ""),
                                  (qv, ""), (bv, ""), (pk, "s"), (pk, "sw"), (system, "")])
    draft = vm.get_account(prop).data
    require(draft[52:61] == bytes(9) and unpack_from("<I", draft, 8)[0] == number, "wrong draft")
    staker = Keypair()
    who = staker.pubkey()
    src = token(who, base, STAKE)
    dst = token(prop, base, 0)
    position = Pubkey.find_program_address([b"stake", bytes(prop), bytes(who)], fut)[0]
    stake = [(prop, "w"), (dao, "w"), (src, "w"), (dst, "w"), (position, "w"),
             (who, "s"), (pk, "sw"), (TOKEN, ""), (associated, ""), (system, "")]
    launch = [(prop, "w"), (bv, ""), (qv, ""), (pbm, ""), (pq, ""), (fb, ""), (fq, ""),
              (dao, "w"), (pk, "sw"), (pba, "w"), (pqa, "w"), (fba, "w"), (fqa, "w"),
              (system, ""), (TOKEN, ""), (associated, "")]
    call("stake_to_proposal", stake, pack("<Q", STAKE - 1), staker)
    call("launch_proposal", launch, reject="InsufficientStakeToLaunch")
    call("stake_to_proposal", stake, pack("<Q", 1), staker)
    require(unpack_from("<Q", vm.get_account(prop).data, 53)[0] == STAKE
            and unpack_from("<Q", vm.get_account(dst).data, 64)[0] == STAKE,
            "stake or proposal token balance does not match")

    # Negative controls vary one spot accounting reserve. Restore the exact
    # original DAO before the positive case. No deposits are changed here.
    original = vm.get_account(dao)
    require(original.data[8] == 0 and unpack_from("<2Q", original.data, 109) == (2 * RESERVE,) * 2,
            "expected a fully funded spot-only DAO")
    for offset in (109, 117):
        short = original.data[:offset] + pack("<Q", 2 * RESERVE - 1) + original.data[offset + 8:]
        vm.set_account(dao, Account(original.lamports, short, fut, False, original.rent_epoch))
        try:
            call("launch_proposal", launch, reject="InsufficientLiquidity")
        finally:
            vm.set_account(dao, original)
    print("PASS  launch rejected stake, quote or base short by one raw unit")
    call("launch_proposal", launch)
    live = vm.get_account(dao).data
    require(vm.get_account(prop).data[52] == 1 and live[8] == 1, "expected pending proposal")
    for i in range(3):
        require(unpack_from("<2Q", live, 109 + i * 132) == (RESERVE, RESERVE),
                "incorrect spot or conditional reserves")
    print("PASS  50% of each spot reserve backs both conditional outcomes")


def settle(vm: LiteSVM, fixture: dict[str, bytes], executor: Pubkey,
           payer: Keypair, passed: bool, *, run_launch=False, provide=None, run_trades=False, number=7):
    """Use a fresh bank with an active Squads proposal and its multisig.

    run_launch=True expects an unused Futarchy proposal address. Pass
    bootstrap.provide to fund an initially empty spot pool through Futarchy.
    Otherwise the opening spot balance is part of the synthetic state.
    With run_trades=True, passed selects which fixed trade history to play
    and the expected outcome. It does not supply the result to Futarchy.
    """
    for target, program in (("futarchy", Pubkey.from_bytes(fixture["metaOwner"])),
                            ("conditional_vault", VAULT)):
        elf = (BUILD / f"{target}.so").read_bytes()
        require(sha256(elf).hexdigest() == ELFS[target], f"unexpected {target} artifact")
        vm.add_program(program, elf)

    def put(address, owner, data):
        vm.set_account(address, Account(20_000_000, data, owner))

    def pda(program, *seeds):
        return Pubkey.find_program_address([bytes(s) for s in seeds], program)

    def token(owner, mint, amount):
        account = ata(owner, mint)
        # SPL Token account. Amount at 64, initialized state at 108.
        data = bytes(mint) + bytes(owner) + pack("<Q", amount) + bytes(36) + b"\1" + bytes(56)
        put(account, TOKEN, data)
        return account

    def set_time(slot, now):
        vm.warp_to_slot(slot)
        clock = vm.get_clock()
        clock.unix_timestamp = now
        vm.set_clock(clock)

    require(run_launch or not run_trades, "trade history needs run_launch=True")
    require(run_launch or provide is None, "liquidity callback needs run_launch=True")
    if run_launch:
        set_time(11_000, START)
    else:
        set_time(12_000, NOW)
    fut, sq, dao, prop, squad, vault = (Pubkey.from_bytes(fixture[k]) for k in (
        "metaOwner", "squadsOwner", "dao", "futarchy", "squads", "vault"))
    m, _ = pda(sq, b"multisig", b"multisig", dao)
    creator = fixture.get("daoCreator", bytes([7]) * 32)
    dao_key, db = pda(fut, b"dao", creator, pack("<Q", 1))
    prop_key, pb = pda(fut, b"proposal", squad)
    require(dao_key == dao and prop_key == prop, "unexpected fixture PDA")
    active = vm.get_account(squad).data
    require(active[48] == 1 and active[58:70] == bytes(12), "expected an active, unvoted proposal")
    qid = bytes([42]) * 32
    question, _ = pda(VAULT, b"question", qid, prop, b"\2")
    put(question, VAULT, disc("account:Question") + qid + bytes(prop) + pack("<4I", 2, 0, 0, 0))

    def side(n):
        raw = bytes([n]) * 32
        mint = Pubkey.from_bytes(raw)
        cv, cb = pda(VAULT, b"conditional_vault", question, mint)
        # Launch changes AMM accounting. Tokens remain in the DAO's spot
        # accounts until a conditional trade needs a split.
        conditional_amount = 0 if run_launch else RESERVE
        spot_amount = (0 if provide else 2 * RESERVE) if run_launch else RESERVE
        underlying = token(cv, mint, conditional_amount)
        fail, win = (pda(VAULT, b"conditional_token", cv, bytes([i]))[0] for i in range(2))
        put(cv, VAULT, disc("account:ConditionalVault") + bytes(question) + raw
            + bytes(underlying) + pack("<I", 2) + bytes(fail) + bytes(win) + pack("<BBQ", cb, 6, 1))
        for conditional in (fail, win):
            put(conditional, TOKEN, pack("<I32sQBB", 1, bytes(cv), conditional_amount, 6, 1) + bytes(36))
        return (mint, cv, underlying, fail, win, token(dao, mint, spot_amount),
                token(dao, fail, conditional_amount), token(dao, win, conditional_amount))

    base, bv, bu, fb, pbm, ba, fba, pba = side(21)
    quote, qv, qu, fq, pq, qa, fqa, pqa = side(22)
    if not run_trades:
        # The original precomputed-observation fixture.
        pass_twap = PRICE * (105 if passed else 100) // 100
        fail_twap = PRICE
    pairs = bytes(base) + bytes(quote) + bytes(ba) + bytes(qa)
    if run_launch:
        # PoolState::Spot uses one pool. Reserve space for two more when it
        # becomes PoolState::Futarchy. Anchor account size remains fixed.
        amount = 0 if provide else 2 * RESERVE
        spot = (u128(0) + pack("<qq", START, START) + u128(PRICE) + u128(PRICE)
                + u128(PRICE // 50) + u128(PRICE) + pack("<I4Q", 0, amount, amount, 0, 0))
        amm = bytes(1) + spot + u128(amount * 10**9) + pairs
        count = number - 1
        policy = pack("<IQQQQB", 0, RESERVE, RESERVE, STAKE, 20, 0) + bytes(264)
    else:
        amm = bytes([1]) + pool(PRICE) + pool(pass_twap) + pool(PRICE) + u128(2 * RESERVE) + pairs
        count = number
        policy = pack("<IQQQQB", 0, 1, 1, 1, 20, 0)
    dao_data = (disc("account:Dao") + amm + pack("<Q32sB", 1, creator, db)
                + bytes(m) + bytes(vault) + bytes(base) + bytes(quote) + pack("<IHI", count, 300, DURATION)
                + u128(PRICE) + u128(PRICE // 50) + policy + bytes(332))
    put(dao, fut, dao_data)
    ve = pda(VAULT, b"__event_authority")[0]
    fe = pda(fut, b"__event_authority")[0]
    if run_launch:
        if run_trades:
            from trade_history import TradeHistory
            treasury_before = vm.get_account(vault)
            history = TradeHistory(vm, payer, fut, dao, prop, question, base, quote, token)
            # Match the fixture's funding for the LP, staker and trader.
            for mint, extra in ((base, STAKE), (quote, history.quote.initial)):
                put(mint, TOKEN, bytes(36) + pack("<QBB", 2 * RESERVE + extra, 6, 1) + bytes(36))
        if provide:
            position = provide(vm, payer, fut, dao, base, quote, ba, qa, 2 * RESERVE)
            lp_before = vm.get_account(position)
        _launch(vm, payer, fut, dao, prop, squad, question, base, bv, qv, pbm, pq, fb, fq,
                pba, pqa, fba, fqa, fe, token, number)
        pending = vm.get_account(prop).data
        require(pending[53:117] == bytes(bv) + bytes(qv)
                and pending[117:150] == bytes(dao) + bytes([pb])
                and pending[186:218] == bytes(squad), "proposal bindings changed")
        if run_trades:
            pass_twap, fail_twap = history.run(passed)
        else:
            # Simulation boundary. Advance time and replace only the accumulated
            # observation and update timestamp in the two conditional oracles.
            live = vm.get_account(dao)
            updated = bytearray(live.data)
            for offset, average in ((141, pass_twap), (273, PRICE)):
                require(unpack_from("<q", updated, offset + 24)[0] == START, "unexpected launch time")
                updated[offset:offset + 24] = u128(average * DURATION) + pack("<q", NOW)
            vm.set_account(dao, Account(live.lamports, bytes(updated), fut, False, live.rent_epoch))
            set_time(12_000, NOW)
    else:
        pending = (disc("account:Proposal") + pack("<I32sqB", number, bytes(executor), START, 1)
                   + bytes(bv) + bytes(qv) + bytes(dao) + bytes([pb]) + bytes(question)
                   + pack("<I", DURATION) + bytes(squad) + bytes(pbm) + bytes(pq)
                   + bytes(fb) + bytes(fq) + bytes(8))
        put(prop, fut, pending)
    require(len(pending) == 354, "unexpected proposal layout")
    # FinalizeProposal, followed by Anchor event CPI accounts.
    keys = [prop, dao, question, squad, m, sq, pba, pqa, fba, fqa, ba, qa, VAULT,
            ve, TOKEN, qv, qu, pq, fq, pbm, fb, bv, bu, fe, fut]
    readonly = {m, sq, VAULT, ve, TOKEN, fe, fut}
    ix = Instruction(fut, disc("global:finalize_proposal"),
                     [AccountMeta(k, False, k not in readonly) for k in keys])
    tx = Transaction.new_signed_with_payer(
        [set_compute_unit_limit(600_000), ix], payer.pubkey(), [payer], vm.latest_blockhash())
    require(tx.verify_with_results() == [True], "invalid synthetic payer signature")
    require(len(bytes(tx)) <= 1232, "oversized finalize transaction")
    result = vm.send_transaction(tx)
    if isinstance(result, FailedTransactionMetadata):
        raise AssertionError(f"Futarchy finalize {result.err()}\n" + "\n".join(result.meta().logs()))

    logs = result.logs()
    require(f"Program {VAULT} invoke [2]" in logs, "missing Conditional Vault CPI")
    require(any(f'Program {sq} invoke [2]' in line for line in logs) == passed,
            'unexpected Squads CPI path')
    require(vm.get_account(dao).data[8] == 0, 'AMM did not return to spot')
    if run_launch:
        spot_data = vm.get_account(dao).data
        if not run_trades:
            require(unpack_from("<2Q", spot_data, 109) == (2 * RESERVE,) * 2, "spot not restored")
        require(spot_data[141:157] == u128(2 * RESERVE * 10**9), "LP total changed")
        if provide:
            require(lp_before is not None and vm.get_account(position) == lp_before,
                    "liquidity position changed")
    expected = bytearray(pending)
    expected[52] = 2 if passed else 3
    require(vm.get_account(prop).data == bytes(expected), "incorrect finalized proposal")
    resolved = unpack_from("<3I", vm.get_account(question).data, 76)
    require(resolved == (int(not passed), int(passed), 1), "unexpected payout")
    after = vm.get_account(squad).data
    if passed:
        require(after[48] == 3 and after[58:94] == pack("<I", 1) + bytes(dao),
                "expected Squads approval by the DAO")
    else:
        require(after == active, "failed proposal changed Squads")
    if run_trades:
        history.redeem(passed)
        require(vm.get_account(vault) == treasury_before, "Squads treasury changed during settlement")
    else:
        for account in (pba, pqa, fba, fqa, bu, qu, ba, qa):
            want = 2 * RESERVE if account in (ba, qa) else 0
            require(unpack_from("<Q", vm.get_account(account).data, 64)[0] == want, "redeem mismatch")
        for conditional in (pbm, pq, fb, fq):
            require(unpack_from("<Q", vm.get_account(conditional).data, 36)[0] == 0,
                    "conditional token supply not burned")
    source = "observed" if run_trades else "synthetic"
    print(f"PASS  Futarchy {'PASS' if passed else 'FAIL'}: {source} TWAP {pass_twap} vs "
          f"{fail_twap} + 300 bps, Squads status {after[48]}, {result.compute_units_consumed()} CU")
    return result
