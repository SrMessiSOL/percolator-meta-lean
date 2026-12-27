"""Offline compatibility checks for Rust TWAP InitConfig and signed custody.

The first multisig is created by the pinned Futarchy and Squads programs with
local mints and a fixture Squads global config. Later layouts are synthetic.
Only the separate one-member test authorities exercise the full custody path.
"""
import argparse
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from struct import pack

from bridge import Account, DIGEST, Instruction, SYS, a, addr, check, send
from create_dao import initialize
from dao_liquidity import PERMISSIONLESS
from insurance_custody import ENGINE, ROOT, SQUADS, TWAP, WEEK, prepare, read, replay


def initializer(f, rust_twap):
    with redirect_stdout(StringIO()):
        vm, payer, fut, sq, dao, ms, coin, *_ = initialize()
    vm.add_program(TWAP, rust_twap)
    vm.add_program(ENGINE, f.engine)
    vm.set_account(f.market, f.snapshot[f.market])
    original = vm.get_account(ms)
    raw = original.data
    pair = b''.join(sorted((bytes(dao)+b'\x06', bytes(PERMISSIONLESS)+b'\x05')))
    check(sq == SQUADS and original.owner == sq and vm.get_account(dao).owner == fut,
          'unexpected program identity')
    check(raw[40:72] == bytes(dao) and raw[72:95] == b'\x01' + bytes(22)
          and raw[96:100] == pack('<I', 2) and raw[100:166] == pair, 'unexpected DAO layout')
    cfg = addr(TWAP, b'twap_config', f.market, ms, coin, ENGINE)
    roles = [a(payer.pubkey(), 'sw'), a(coin), a(f.market), a(cfg, 'w'), a(ms),
             a(dao), a(ENGINE), a(SYS)]
    ix = Instruction(TWAP, bytes([0]), roles)

    def attempt(label, account=None, ok=False):
        if account is not None:
            vm.set_account(ms, account)
        check(vm.get_account(cfg) is None, 'config already exists')
        before = [vm.get_account(k) for k in (ms, dao, coin, f.market)]
        meta = send(vm, payer, ix, label, refuse=not ok, require_cpi=SYS if ok else None,
                    verbose=False)
        check(before == [vm.get_account(k) for k in (ms, dao, coin, f.market)], label)
        result = vm.get_account(cfg)
        if ok:
            check(result.owner == TWAP and len(result.data) == 272
                  and result.data[104:168] == bytes(ms) + bytes(dao), 'wrong authority binding')
        else:
            check(result is None and not any('invoke [2]' in line for line in meta.logs()),
                  label + ' did not fail before creation')
            reason = ('Provided owner is not allowed' if vm.get_account(ms).owner != sq
                      else 'invalid account data for instruction')
            check(f'Program {TWAP} failed: {reason}' in meta.logs(), label + ': unexpected failure')
        print('PASS  Rust InitConfig', 'accept' if ok else 'reject', '-', label)

    def layout(delay=WEEK, permission=7, authority=dao, member=dao, owner=sq):
        # Keep the actual create key, bump and zero transaction counters.
        data = (raw[:40] + bytes(authority) + raw[72:74] + pack('<I', delay)
                + raw[78:96] + pack('<I', 1) + bytes(member) + bytes([permission])
                + bytes(len(raw)-133))
        return Account(original.lamports, data, owner)

    other = f.member.pubkey()
    attempt('fresh local MetaDAO multisig, two members, delay 0')
    attempt('synthetic two members, delay 604800',
            Account(original.lamports, raw[:74]+pack('<I', WEEK)+raw[78:], sq))
    extra = b''.join(sorted((bytes(dao)+b'\x07', bytes(PERMISSIONLESS)+b'\x05')))
    attempt('synthetic two members, DAO has all permissions, delay 604800',
            Account(original.lamports, raw[:74]+pack('<I', WEEK)+raw[78:100]+extra+raw[166:], sq))
    attempt('synthetic 1 of 1, delay 604799', layout(WEEK-1))
    attempt('synthetic 1 of 1, vote and execute only', layout(permission=6))
    attempt('synthetic 1 of 1, different config authority', layout(authority=other))
    attempt('synthetic 1 of 1, different member', layout(member=other))
    attempt('synthetic 1 of 1, wrong multisig owner', layout(owner=SYS))
    attempt('synthetic 1 of 1, same DAO, all permissions, delay 604800', layout(), True)
    return dao


def run(directory):
    engine, sub, twap, ctrl = (read(directory/(name+'.so')) for name in (
        'percolator_prog', 'subledger_program', 'twap_program', 'market_controller_program'))
    pool, receiver = (read(ROOT/'build'/(name+'.so')) for name in ('InsurancePool', 'Twap'))
    print('futarchy.so  sha256='+DIGEST['futarchy'])
    print('squads.so  sha256='+DIGEST['squads'])
    print('Offline signed LiteSVM. Local mints, simulated Squads global config and clock.')
    seen = set()
    for label in ('A', 'B'):
        with redirect_stdout(StringIO()):
            f = prepare(engine, sub, twap, ctrl, 0)
        if not seen:
            seen.add(initializer(f, twap))
        member = f.member.pubkey()
        check(member not in seen and f.snapshot[member].owner == SYS, 'expected distinct test key')
        seen.add(member)
        check(f.snapshot[f.cfg].data[104:168] == bytes(f.ms)+bytes(member), 'wrong config')
        expected = replay(f, sub, twap, 0)
        actual = replay(f, pool, receiver, 0)
        check(expected == actual and len(actual) == 22, 'custody mismatch for '+label)
        print(f'PASS  authority {label}, disposable signer, synthetic Squads 1 of 1, delay 604800')
        print('      Rust InitConfig accepted. Rust and Lean matched 22 custody records, '
              f'{sum(row[1] for row in actual)} rejected.')
    print('The 22 cases are repeated per key. Only Rust initializes TWAP. No alternative DAO program voted.')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('directory', type=Path, help='Rust v16 and meta ELF directory')
    run(cli.parse_args().directory)
