"""Signed Rust/Lean TWAP InitConfig and custody comparisons. No RPC.

Futarchy and Squads create the first multisig in LiteSVM, using test mints
and a synthetic Squads global config. Other multisig layouts are synthetic.
The two independent custody replays use disposable one-member authorities.
"""
import argparse
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from struct import pack

from bridge import (Account, DIGEST, Instruction, Pubkey, SYS, TOKEN, a, check,
                    fresh_vm, send)
from create_dao import initialize
from dao_liquidity import PERMISSIONLESS
from insurance_custody import ENGINE, ROOT, SQUADS, TWAP, WEEK, prepare, read, replay


def compare_init(f, programs, payer, coin, ms, dao, inputs, matrix):
    """Clone instruction accounts. An independent fee payer isolates the rent debit."""
    cfg, bump = Pubkey.find_program_address(
        [b'twap_config', *map(bytes, (f.market, ms, coin, ENGINE))], TWAP)
    _, auth_bump = Pubkey.find_program_address([b'market-0-twap', bytes(cfg)], TWAP)
    original = inputs[ms]
    raw = original.data
    other = f.owners[0].pubkey()
    rent = fresh_vm()[0].minimum_balance_for_rent_exemption(272)
    total = accepted = 0

    def attempt(label, account=None, *, ok=False, prefund=0, signed=True, budget=100_000_000,
                address=cfg, system=SYS, payload=b'\0', initial_owner=SYS, repeat=False,
                named=dao, readonly=False, accounts=8):
        nonlocal total, accepted
        expected = (b'TWAPCFG1' + b''.join(map(bytes, (coin, f.market, ENGINE, ms, named)))
                    + pack('<HBBB', 8000, 0, bump, auth_bump) + bytes([255])*16 + bytes(83))
        flags = ('s' if signed else '') + ('' if readonly else 'w')
        roles = [a(payer.pubkey(), flags), a(coin), a(f.market), a(address, 'w'),
                 a(ms), a(named), a(ENGINE), a(system)]
        extras = [*f.tokens, *f.positions, *(k.pubkey() for k in f.owners)][:max(0, accounts-8)]
        ix = Instruction(TWAP, payload, roles[:accounts] + [a(k) for k in extras])
        state = {**inputs, ms: original if account is None else account,
                 payer.pubkey(): Account(budget, b'', SYS)}
        if prefund:
            state[address] = Account(prefund, b'', initial_owner)
        state.update({k: f.snapshot[k] for k in extras})
        watched = [*inputs, *extras, payer.pubkey(), address]
        observations = []
        for program in programs:
            vm, fees = fresh_vm()
            vm.add_program(TWAP, program)
            vm.add_program(ENGINE, f.engine)
            for key, value in state.items():
                vm.set_account(key, value)

            def snapshot():
                return [vm.get_account(k) for k in watched]

            before = snapshot()
            meta = send(vm, fees, ix, label, *([payer] if signed else []), refuse=not ok,
                        require_cpi=SYS if ok else None, verbose=False)
            after = snapshot()
            if ok:
                result = after[-1]
                check(after[:-2] == before[:-2], label + ': input changed')
                check(result.owner == TWAP and result.data == expected and not result.executable,
                      label + ': wrong 272-byte config or metadata')
                check(result.lamports == max(rent, prefund)
                      and after[-2].lamports == budget - max(0, rent-prefund), label + ': rent')
                if repeat:
                    send(vm, fees, ix, 'repeat '+label, payer, refuse=True, verbose=False)
                    check(after == snapshot(), label + ': repeat changed accounts')
            else:
                check(after == before, label + ': refusal changed accounts')
                check(not any('exceeded CUs' in x or 'Access violation' in x
                              for x in meta.logs()), label + ': runtime fault')
            observations.append((before, after))
        check(observations[0] == observations[1], label + ': different Rust and Lean accounts')
        total += 1 + int(repeat)
        accepted += int(ok)
        suffix = ' (repeat refused)' if repeat else ''
        print('PASS  InitConfig', 'accept' if ok else 'reject', '-', label + suffix)
        return observations[-1][1][-1]

    def layout(delay=WEEK, permission=7, authority=dao, member=dao, owner=SQUADS,
               threshold=1, collector=b'\0'):
        data = (raw[:40] + bytes(authority) + pack('<HI', threshold, delay) + raw[78:94]
                + collector + raw[95:96] + pack('<I', 1) + bytes(member) + bytes([permission]))
        return Account(original.lamports, data, owner)

    if not matrix:
        return attempt('disposable authority, 1 of 1, delay 604800', ok=True)
    pair = b''.join(sorted((bytes(dao)+b'\x06', bytes(PERMISSIONLESS)+b'\x05')))
    check(original.owner == SQUADS and raw[40:72] == bytes(dao) and raw[72:95] == b'\x01'+bytes(22)
          and raw[96:100] == pack('<I', 2) and raw[100:166] == pair, 'unexpected fresh DAO layout')
    attempt('fresh local MetaDAO multisig, two members, delay 0')
    attempt('synthetic two members, delay 604800',
            Account(original.lamports, raw[:74]+pack('<I', WEEK)+raw[78:], SQUADS))
    extra = b''.join(sorted((bytes(dao)+b'\x07', bytes(PERMISSIONLESS)+b'\x05')))
    attempt('two members, DAO has all permissions, delay 604800',
            Account(original.lamports, raw[:74]+pack('<I', WEEK)+raw[78:100]+extra+raw[166:], SQUADS))
    attempt('1 of 1, delay 604799', layout(WEEK-1))
    attempt('vote and execute only', layout(permission=6))
    attempt('different config authority', layout(authority=other))
    attempt('different member', layout(member=other))
    attempt('wrong multisig owner', layout(owner=SYS))
    attempt('threshold two', layout(threshold=2))
    attempt('invalid collector option', layout(collector=b'\x02'))
    valid = layout()
    collector = layout(WEEK+1, collector=b'\x01'+bytes(other))
    for name, data in [('wrong discriminator', b'X'+valid.data[1:]),
                       ('short header', raw[:77]), ('missing collector', valid.data[:94]),
                       ('truncated member', valid.data[:-1]),
                       ('truncated collector layout', collector.data[:-1])]:
        attempt(name, Account(original.lamports, data, SQUADS))
    attempt('missing payer signature', valid, signed=False)
    attempt('wrong config PDA', valid, address=other)
    attempt('wrong system program', valid, system=TOKEN)
    attempt('missing system account', valid, accounts=7)
    attempt('trailing payload', valid, payload=b'\0\0')
    attempt('payer below rent', valid, budget=rent-1)
    attempt('prefunded foreign-owned PDA', valid, prefund=1, initial_owner=TOKEN)
    attempt('1 of 1, same DAO, delay 604800', valid, ok=True, repeat=True)
    attempt('optional collector, delay 604801', collector, ok=True)
    for prefund in (1, rent, rent+123):
        attempt(f'prefunded {prefund} lamports', valid, prefund=prefund, ok=True)
    attempt('fully prefunded, readonly payer', valid, prefund=rent, readonly=True, ok=True)
    same = layout(authority=payer.pubkey(), member=payer.pubkey())
    attempt('named authority is payer', same, named=payer.pubkey(), ok=True)
    for count in (9, 14):
        attempt(f'{count} accounts including unused trailing accounts', valid, accounts=count, ok=True)
    print(f'PASS  InitConfig matrix, {total} matching records, {accepted} accepted, '
          f'{total-accepted} rejected, rent floor {rent} lamports')


def run(directory, reference_only):
    engine, sub, twap, ctrl = (read(directory/(name+'.so')) for name in (
        'percolator_prog', 'subledger_program', 'twap_program', 'market_controller_program'))
    if reference_only:
        pool, receiver = sub, twap
        print('Rust-only control run. No Lean comparisons.')
    else:
        pool, receiver = (read(ROOT/'build'/(name+'.so')) for name in ('InsurancePool', 'Twap'))
        print('Comparing Rust and Lean. Rejections compare rollback, not error numbers.')
    print('futarchy.so  sha256='+DIGEST['futarchy'])
    print('squads.so  sha256='+DIGEST['squads'])
    print('Offline signed LiteSVM. Local mints, simulated Squads global config and clock.')
    with redirect_stdout(StringIO()):
        vm, payer, fut, sq, dao, ms, coin, *_ = initialize()
    check(sq == SQUADS and vm.get_account(dao).owner == fut, 'unexpected program identity')
    seen = {dao}
    for label in ('A', 'B'):
        with redirect_stdout(StringIO()):
            f = prepare(engine, sub, twap, ctrl, 0)
        if label == 'A':
            inputs = {k: vm.get_account(k) for k in (ms, dao, coin)}
            inputs[f.market] = f.snapshot[f.market]
            compare_init(f, (twap, receiver), payer, coin, ms, dao, inputs, True)
        member = f.member.pubkey()
        check(member not in seen and f.snapshot[member].owner == SYS, 'expected distinct test key')
        seen.add(member)
        base = Pubkey.from_bytes(f.snapshot[f.pool].data[208:240])
        inputs = {k: f.snapshot[k] for k in (f.ms, member, base, f.market)}
        candidate = compare_init(f, (twap, receiver), f.creator, base, f.ms, member, inputs, False)
        check(candidate == f.snapshot[f.cfg], 'different config from custody fixture')
        expected = replay(f, sub, twap, 0)
        f.snapshot[f.cfg] = candidate
        actual = replay(f, pool, receiver, 0)
        check(expected == actual and len(actual) == 22, 'custody mismatch for '+label)
        print(f'PASS  authority {label}, synthetic Squads 1 of 1, 22 matching custody records, '
              f'{sum(row[1] for row in actual)} rejected.')
    print('The 22 custody cases repeat per key. No alternative DAO program voted.')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('directory', type=Path, help='Rust v16 and meta ELF directory')
    cli.add_argument('--reference-only', action='store_true', help='exercise the Rust baseline twice')
    args = cli.parse_args()
    run(args.directory, args.reference_only)
