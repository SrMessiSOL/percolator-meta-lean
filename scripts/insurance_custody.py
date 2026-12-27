"""Signed Squads -> subledger -> TWAP -> v16 custody and live owner returns.

Use the pinned Rust controller and TWAP init to set up identical banks. Squads
uses one disposable test member instead of a live DAO. Its program approves and
executes real proposals, including the seven-day clock check. No RPC.
"""
import argparse
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from struct import pack

from bridge import (Instruction, Keypair, Pubkey, SYS, TOKEN, a, addr, check,
                    load, send, set_time)
from dao_liquidity import queue
from insurance_v16 import (CAPITAL, ENGINE, ROOT, START, SUB, Fixture, amount,
                          put, read, token, u64, wide)
from market_sbf import CONTROLLER
from settlement import disc

TWAP = Pubkey.from_string('TwapBuyBurn11111111111111111111111111111111')
SQUADS = Pubkey.from_string('SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf')
WEEK = 7 * 86400
ROLES = (1214, 1246, 1558)


def prepare(engine, rust, twap, controller, policy):
    f = Fixture(engine, rust, policy)
    vm, payer = f.bank(rust)
    vm.add_program(CONTROLLER, controller)
    vm.add_program(TWAP, twap)
    f.member = Keypair()
    member = f.member.pubkey()
    f.ms, bump = Pubkey.find_program_address([b'multisig', b'multisig', bytes(member)], SQUADS)
    f.squad = addr(SQUADS, b'multisig', f.ms, b'vault', bytes(1))
    put(vm, f.ms, disc('account:Multisig') + bytes(member)*2
        + pack('<HIQQBBI', 1, WEEK, 0, 0, 0, bump, 1) + bytes(member) + bytes([7]) + bytes(32),
        SQUADS)
    put(vm, f.squad, b'', SYS)
    put(vm, member, b'', SYS)
    ctrl = addr(CONTROLLER, b'market-controller', f.squad, f.market, ENGINE)
    retired = addr(CONTROLLER, b'retired-market', ENGINE, f.market)
    # Replay from the pre-grant Rust market. The controller takes custody first.
    vm.set_account(f.market, f.before_setup[f.market])
    roles = [a(f.squad), a(payer.pubkey(), 's'), a(ctrl), a(f.market, 'w'),
             a(ENGINE), a(retired)]
    send(vm, payer, Instruction(CONTROLLER, bytes([3]), roles), 'donate lifecycle control',
         require_cpi=ENGINE, verbose=False)
    slab = vm.get_account(f.market).data
    check(slab[16:48] == bytes(ctrl) and all(slab[i:i+32] == bytes(ctrl) for i in ROLES),
          'controller did not receive initial roles')
    f.ctrl, f.controller = ctrl, controller
    f.transit = token(vm, f.mint, ctrl)
    coin = Pubkey.from_bytes(vm.get_account(f.pool).data[208:240])
    f.cfg = addr(TWAP, b'twap_config', f.market, f.ms, coin, ENGINE)
    f.auth = addr(TWAP, b'market-0-twap', f.cfg)
    roles = [a(payer.pubkey(), 'sw'), a(coin), a(f.market), a(f.cfg, 'w'), a(f.ms),
             a(member), a(ENGINE), a(SYS)]
    send(vm, payer, Instruction(TWAP, bytes([0]), roles), 'initialize TWAP config',
         require_cpi=SYS, verbose=False)
    f.keys += [f.squad, f.ms, member, f.cfg, f.auth, f.transit]
    f.snapshot.update({k: vm.get_account(k) for k in (f.squad, f.ms, member, f.cfg, f.market, f.transit)})
    f.fees = vm.get_account(payer.pubkey())
    return f


def replay(f, sub, twap, policy):
    vm, payer = f.bank(sub)
    vm.add_program(SQUADS, load('squads'))
    vm.add_program(TWAP, twap)
    vm.add_program(CONTROLLER, f.controller)
    index = 0
    records = []
    set_time(vm, START-1, 2300)

    def execute(label, ix, *signers, reject=False, calls=(), proposal=None):
        watched = f.keys + ([proposal] if proposal else [])
        before = [vm.get_account(k) for k in watched]
        # Tag 16 with an owner exit rotates custody and redeems in the same
        # transaction. Give both implementations the same explicit CU budget.
        owner_exit = ix.program_id == TWAP and ix.data[0] == 16 and len(ix.data) == 17
        meta = send(vm, payer, ix, label, *signers, refuse=reject, verbose=False,
                    cu_limit=400_000 if owner_exit else None)
        after = [vm.get_account(k) for k in watched]
        if reject:
            check(before == after, label + ': rejection changed accounts')
        elif proposal:
            check(before[-1].data[48] == 3 and after[-1].data[48] == 5, label + ': execution status')
        for key, depth, count in calls:
            check(meta.logs().count(f'Program {key} invoke [{depth}]') == count,
                  label + ': unexpected CPI count ' + str(key))
        records.append((label, reject, ix, before, after))

    def propose(label, inner, reject=False, calls=(), early=False):
        nonlocal index
        index += 1
        ctx = (vm, payer, inner.program_id, SQUADS, None, f.ms)
        with redirect_stdout(StringIO()):
            proposal, run = queue(ctx, f.member, index, f.squad, inner)
        vote = Instruction(SQUADS, disc('global:proposal_approve') + bytes(1),
                           [a(f.ms), a(f.member.pubkey(), 'sw'), a(proposal, 'w')])
        send(vm, payer, vote, 'approve custody proposal', f.member, verbose=False)
        if early:
            execute('Squads timelock', run, f.member, reject=True, proposal=proposal,
                    calls=[(SUB, 2, 0)])
        set_time(vm, START+index-1, 2300+index*(WEEK+1))
        execute(label, run, f.member, reject=reject, proposal=proposal,
                calls=[(inner.program_id, 2, 1), *calls])

    def check_roles(expected):
        slab = vm.get_account(f.market).data
        check(all(slab[i:i+32] == bytes(expected) for i in ROLES), 'incorrect v16 role rotation')

    def check_config(principal, floor, pending):
        raw = vm.get_account(f.cfg).data
        check(wide(raw, 173) == floor and raw[225:267] == bytes(f.pool) + u64(principal)
              + bytes([1, pending]), 'wrong TWAP floor, principal, binding, mode or pending flag')

    def handoff(signed=False, authority=None, program=TWAP):
        roles = [a(f.squad, 's' if signed else ''), a(f.pool), a(f.cfg, 'w'),
                 a(authority or f.auth), a(f.market, 'w'), a(ENGINE), a(program)]
        return Instruction(SUB, bytes([8]), roles)

    def recovery(signed=False, who=None, qty=0, slot=START):
        roles = [a(f.squad, 's' if signed else ''), a(f.cfg, 'w'), a(f.auth),
                 a(f.pool, 'w'), a(f.market, 'w'), a(ENGINE), a(SUB)]
        data = bytes([16])
        if who is not None:
            roles += [a(f.owners[who].pubkey(), 's'), a(f.positions[who], 'w'),
                      a(f.tokens[who], 'w'), a(f.holding, 'w'), a(f.vault, 'w'),
                      a(f.authority), a(TOKEN)]
            data += u64(qty) + u64(slot)
        return Instruction(TWAP, data, roles)

    if policy:
        # Create a real reserve before any deposits via the signed controller,
        # so the final owner exit leaves positive unowned pricing shares.
        roles = [a(f.owners[1].pubkey(), 's'), a(f.squad), a(f.ctrl), a(f.market, 'w'),
                 a(f.tokens[1], 'w'), a(f.transit, 'w'), a(f.vault, 'w'), a(ENGINE), a(TOKEN)]
        execute('donate seven atoms', Instruction(CONTROLLER, bytes([4])+u64(7), roles),
                f.owners[1], calls=[(ENGINE, 2, 1)])
        check(amount(vm, f.vault) == 7 and amount(vm, f.transit) == 0, 'failed donation')
    roles = [a(f.squad, 's'), a(f.ctrl), a(f.pool), a(f.market, 'w'), a(ENGINE), a(SUB)]
    propose('grant Genesis pool', Instruction(CONTROLLER, bytes([2]), roles),
            calls=[(SUB, 3, 1), (ENGINE, 4, 3)])
    check_roles(f.pool)
    execute('first deposit', f.instruction(0, 4, 61), f.owners[0])
    execute('wrong TWAP', handoff(program=TOKEN), reject=True, calls=[(TOKEN, 2, 0)])
    if policy:
        propose('outstanding surplus claim', handoff(True), reject=True, calls=[(TWAP, 3, 0)])
        execute('clear final surplus claim', f.instruction(0, 5, 61), f.owners[0])
        check(amount(vm, f.tokens[0]) == CAPITAL and amount(vm, f.vault) == 7
              and wide(vm.get_account(f.pool).data, 192) == 7_000_000, 'unowned reserve')
        propose('cleared surplus handoff', handoff(True), calls=[(TWAP, 3, 1), (ENGINE, 4, 3)])
        check_roles(f.auth)
        check_config(0, 0, 0)
        return records

    execute('second deposit', f.instruction(1, 4, 40), f.owners[1])
    execute('unsigned first handoff', handoff(), reject=True, calls=[(TWAP, 2, 1)])
    propose('wrong receiver PDA', handoff(True, f.authority), reject=True,
            calls=[(TWAP, 3, 1), (ENGINE, 4, 0)])
    propose('first handoff', handoff(True), calls=[(TWAP, 3, 1), (ENGINE, 4, 3)], early=True)
    check_roles(f.auth)
    check_config(101, 101, 0)
    execute('no live public return', recovery(), reject=True)
    exit_ix = recovery(who=0, qty=61)
    roles = exit_ix.accounts
    roles[7] = a(f.owners[0].pubkey())
    execute('no unsigned owner exit', Instruction(TWAP, exit_ix.data, roles),
            reject=True, calls=[(SUB, 2, 0)])
    roles = exit_ix.accounts
    roles[9] = a(f.tokens[1], 'w')
    execute('reject redirected destination', Instruction(TWAP, exit_ix.data, roles),
            f.owners[0], reject=True, calls=[(SUB, 2, 2), (ENGINE, 3, 3)])
    execute('direct pool withdrawal during custody', f.instruction(0, 5, 61),
            f.owners[0], reject=True)
    # Exercise a u128 borrow on re-handoff and preserve the full retained buffer.
    raised = 2**64 + 7
    propose('raise protected floor', Instruction(TWAP, bytes([4])+raised.to_bytes(16, 'little'),
            [a(f.squad, 's'), a(f.cfg, 'w')]))
    check_config(101, raised, 0)
    for label, qty, slot in [('stale principal', 60, START), ('stale tenure', 61, START+1)]:
        execute(label, recovery(who=0, qty=qty, slot=slot), f.owners[0], reject=True,
                calls=[(SUB, 2, 2), (ENGINE, 3, 3)])
    check_roles(f.auth)
    execute('first owner returns and exits', recovery(who=0, qty=61), f.owners[0],
            calls=[(SUB, 2, 2)])
    check_roles(f.pool)
    check_config(101, raised, 1)
    check(amount(vm, f.tokens[0]) == CAPITAL and amount(vm, f.vault) == 40, 'first payout')
    execute('public re-handoff', handoff(), calls=[(TWAP, 2, 1), (ENGINE, 3, 3)])
    check_roles(f.auth)
    check_config(40, raised-61, 0)
    execute('duplicate re-handoff', handoff(), reject=True)
    execute('last owner returns and exits', recovery(who=1, qty=40), f.owners[1],
            calls=[(SUB, 2, 2)])
    check_roles(f.pool)
    check(amount(vm, f.tokens[1]) == CAPITAL and amount(vm, f.vault) == 0, 'second payout')
    execute('zero-principal re-handoff', handoff(), calls=[(TWAP, 2, 1), (ENGINE, 3, 3)])
    check_roles(f.auth)
    check_config(0, raised-101, 0)
    propose('Squads recovery', recovery(True), calls=[(SUB, 3, 1), (ENGINE, 4, 3)])
    check_roles(f.pool)
    execute('no unsigned resume after Squads recovery', handoff(), reject=True)
    return records


def run(directory, reference_only):
    engine, rust, twap, ctrl = (read(directory/(name+'.so')) for name in (
        'percolator_prog', 'subledger_program', 'twap_program', 'market_controller_program'))
    if not reference_only:
        lean = read(ROOT/'build'/'InsurancePool.so')
        receiver = read(ROOT/'build'/'Twap.so')
    for policy in (0, 1):
        f = prepare(engine, rust, twap, ctrl, policy)
        expected = replay(f, rust, twap, policy)
        if not reference_only:
            actual = replay(f, lean, receiver, policy)
            check(len(actual) == len(expected), 'record count mismatch')
            for x, y in zip(expected, actual):
                check(x == y, 'custody mismatch at ' + x[0])
        status = 'Rust only' if reference_only else 'matching Lean and Rust'
        print(f'PASS  custody policy {policy}: {len(expected)} {status} records, '
              f'refused {sum(row[1] for row in expected)}')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('directory', type=Path, help='Rust v16 and meta ELF directory')
    cli.add_argument('--reference-only', action='store_true')
    args = cli.parse_args()
    run(args.directory, args.reference_only)
