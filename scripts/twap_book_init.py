"""Signed Squads -> TWAP InitBook, comparing two independent LiteSVM banks.

Each bank creates its config through tag 0. The one-member multisig, mints,
token accounts and any pre-funded addresses are fixtures. No RPC or wallet.
"""
import argparse
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from struct import pack

from bridge import (Account, Instruction, Keypair, LiteSVM, Pubkey, ROOT, SYS,
                    TOKEN, a, addr, check, load, public, send, set_time)
from dao_liquidity import queue
from insurance_custody import SQUADS, TWAP, WEEK
from insurance_v16 import ATA, ENGINE, put, read, u64
from settlement import disc
from twap_policy import COIN, MARKET, USD
from twap_sbf import le

SIZE, MAX, FEE = 5996, 2**64-1, 2**63+7
CE, SETTLEMENT, HOLDING, SINK = range(4)


def initialize(binary, payer, member):
    vm = LiteSVM().with_sigverify(True).with_transaction_history(0)
    vm.add_program(TWAP, binary)
    vm.add_program(SQUADS, load('squads'))
    vm.set_account(payer.pubkey(), Account(1_000_000_000, b'', SYS))
    set_time(vm, 10000, 2300)
    dao = member.pubkey()
    ms, bump = Pubkey.find_program_address([b'multisig', b'multisig', bytes(dao)], SQUADS)
    vault = addr(SQUADS, b'multisig', ms, b'vault', bytes(1))
    put(vm, ms, disc('account:Multisig') + bytes(dao)*2
        + pack('<HIQQBBI', 1, WEEK, 0, 0, 0, bump, 1) + bytes(dao) + bytes([7]) + bytes(32),
        SQUADS)
    put(vm, dao, b'', SYS)
    for mint in (COIN, USD):
        put(vm, mint, bytes(44) + bytes([6, 1]) + bytes(36), TOKEN)
    cfg = addr(TWAP, b'twap_config', MARKET, ms, COIN, ENGINE)
    roles = [a(payer.pubkey(), 'sw'), a(COIN), a(MARKET), a(cfg, 'w'), a(ms),
             a(dao), a(ENGINE), a(SYS)]
    send(vm, payer, Instruction(TWAP, bytes([0]), roles), 'InitConfig', require_cpi=SYS, verbose=False)
    config = vm.get_account(cfg)
    check(config.owner == TWAP and config.data[:40] == b'TWAPCFG1'+bytes(COIN), 'config creation')
    auth = addr(TWAP, b'market-0-twap', cfg)
    book, book_bump = Pubkey.find_program_address([b'twap_book', bytes(cfg)], TWAP)
    escrow, escrow_bump = Pubkey.find_program_address([b'twap_book_escrow', bytes(cfg)], TWAP)
    return vm, dao, ms, vault, cfg, auth, book, book_bump, escrow, escrow_bump


def replay(binary, payer, member):
    vm, dao, ms, vault, cfg, auth, book, book_bump, escrow, escrow_bump = initialize(binary, payer, member)
    rent = vm.minimum_balance_for_rent_exemption(SIZE)
    rows = []
    index = 0

    def case(label, *, ok=False, mode=1, cutoff_delta=None, prefund=0, budget=100_000_000,
             num=2**122+13, den=2**111+19, length=400, same_mint=False, shared=False,
             alias=None, missing=False, edit=None, wrong_owner=None, wrong_account=None,
             extra=b'', early=False, repeat=False, unsigned=False):
        nonlocal index
        index += int(not unsigned)
        slot = 10000 + index
        end = slot + length
        cutoff = MAX if cutoff_delta is None else end + cutoff_delta
        data = bytes([5]) + le(num) + le(den) + pack('<QBQ', length, mode, FEE)
        if cutoff_delta is not None:
            data += u64(cutoff)
        collateral = COIN if same_mint else USD
        mints = (COIN, collateral, collateral, COIN)
        owners = (escrow, escrow, auth, vault)
        keys = [addr(ATA, owner, TOKEN, mint) for owner, mint in zip(owners, mints)]
        if same_mint and not shared:
            keys[SETTLEMENT] = public(209)  # Separate account for the same owner and mint.
        for i, key in enumerate(keys):
            raw = bytearray(165)
            raw[:64] = bytes(mints[i]) + bytes(owners[i])
            raw[108] = 1
            if edit and edit[0] == i:
                _, offset, value = edit
                raw[offset:offset+len(value)] = value
            put(vm, key, raw, SYS if wrong_owner == i else TOKEN)
        if alias is not None:
            keys[SINK] = keys[alias]
        if not repeat:
            vm.set_account(book, Account(prefund, b'', SYS))
        vm.set_account(vault, Account(budget, b'', SYS))
        roles = [a(vault, 'w' if unsigned else 'sw'), a(cfg), a(book, 'w'), a(escrow),
                 *map(a, keys[:3]), a(COIN), a(collateral), a(SYS)]
        if mode == 1 and not missing:
            roles.append(a(keys[SINK]))
        if wrong_account is not None:
            roles[wrong_account] = a(public(210), 'w' if wrong_account == 2 else '')
        inner = Instruction(TWAP, data + extra, roles)
        watched = [book, vault, cfg, ms, COIN, USD, *keys]
        if wrong_account is not None:
            watched.append(public(210))
        if unsigned:
            run, signers = inner, ()
        else:
            ctx = (vm, payer, TWAP, SQUADS, dao, ms)
            with redirect_stdout(StringIO()):
                proposal, run = queue(ctx, member, index, vault, inner)
            vote = Instruction(SQUADS, disc('global:proposal_approve')+bytes(1),
                               [a(ms), a(dao, 'sw'), a(proposal, 'w')])
            send(vm, payer, vote, 'approve '+label, member, verbose=False)
            check(vm.get_account(proposal).data[48] == 3, label+' approval')
            watched += [run.accounts[2].pubkey, proposal]
            signers = (member,)

        def snapshot():
            return [vm.get_account(k) for k in watched]

        before = snapshot()
        now = 2300 + index*(WEEK+1)
        if early:
            set_time(vm, slot, now-2)
            meta = send(vm, payer, run, 'timelock', member, refuse=True, verbose=False)
            check(f'Program {TWAP} invoke [2]' not in meta.logs()
                  and snapshot() == before, 'timelock failed')
            rows.append(('timelock', False, run, before, snapshot()))
        set_time(vm, slot, now)
        meta = send(vm, payer, run, label, *signers, refuse=not ok, verbose=False,
                    require_cpi=None if unsigned else TWAP)
        after = snapshot()
        if ok:
            sink = keys[SINK] if mode else SYS
            expected = (b'TWAPBOK1' + b''.join(map(bytes, (cfg, COIN, collateral, *keys[:2], sink)))
                        + le(num) + le(den) + pack('<QQBBBB', length, end, 0, mode, book_bump, escrow_bump)
                        + bytes(keys[HOLDING]) + u64(FEE) + u64(cutoff if mode else MAX) + bytes(SIZE-300))
            check(after[0].data == expected and after[0].owner == TWAP
                  and not after[0].executable, label+' book bytes')
            check(after[0].lamports == max(rent, prefund)
                  and after[1].lamports == budget-max(0, rent-prefund), label+' rent')
            check(after[2:-1] == before[2:-1] and after[-1].data[48] == 5, label+' side effects')
            check(meta.logs().count(f'Program {SYS} invoke [3]') == 2+int(prefund < rent),
                  label+' system CPIs')
        else:
            check(before == after, label+' changed state on refusal')
            check(any(line.startswith(f'Program {TWAP} failed: ') for line in meta.logs())
                  and not any('exceeded CUs' in x or 'Access violation' in x
                              or 'failed to complete' in x for x in meta.logs()), label+' runtime fault')
        rows.append((label, ok, run, before, after))

    case('burn', ok=True, mode=0, early=True)
    case('repeat initialization', mode=0, repeat=True)
    case('burn ignores cutoff', ok=True, mode=0, cutoff_delta=-1)
    case('send no cutoff', ok=True)
    case('send cutoff at end', ok=True, cutoff_delta=0, prefund=1)
    case('send cutoff after end', ok=True, cutoff_delta=73, prefund=rent+99)
    case('cutoff before round end', cutoff_delta=-1)
    case('zero numerator', ok=True, num=0)
    case('maximum round length', ok=True, length=2**63-1)
    case('zero denominator', den=0)
    case('zero duration', length=0)
    case('duration overflow', length=2**63)
    case('unknown mode', mode=2)
    case('trailing byte', extra=b'X')
    case('missing sink', missing=True)
    case('insufficient rent', budget=1_000_000)
    case('unsigned vault', unsigned=True)
    for slot, name in [(2, 'book'), (3, 'escrow'), (7, 'coin'), (9, 'system')]:
        case('wrong '+name, wrong_account=slot)
    case('same mints', same_mint=True, ok=True)
    case('shared escrow', same_mint=True, shared=True, ok=True)
    for i, name in enumerate(('coin escrow', 'settlement', 'holding', 'sink')):
        case(name+' non-SPL', wrong_owner=i)
        case(name+' wrong mint', edit=(i, 0, bytes(MARKET)))
        case(name+' frozen', edit=(i, 108, bytes([2])))
        case(name+' close authority', edit=(i, 129, pack('<I', 1)+bytes(dao)))
        case(name+' nonempty', edit=(i, 64, u64(1)), ok=i in (HOLDING, SINK))
        # Rust permits delegated custody accounts at InitBook, but requires a clean sink.
        delegated = pack('<I', 1) + bytes(dao) + bytes([1]) + bytes(12) + u64(1)
        case(name+' delegate', edit=(i, 72, delegated), ok=i != SINK)
        if i != SINK:
            case(name+' wrong authority', edit=(i, 32, bytes(dao)))
            case(name+' aliases sink', same_mint=True, alias=i)
    return rows


def lifecycle(binary, payer, member):
    """Run all three approvals in one bank without replacing the config or book."""
    vm, dao, ms, vault, cfg, auth, book, _, escrow, _ = initialize(binary, payer, member)
    vm.set_account(vault, Account(200_000_000, b'', SYS))
    ce, settlement, holding, sink, savings = map(public, range(218, 223))
    for key, owner, mint in [(ce, escrow, COIN), (settlement, escrow, USD), (holding, auth, USD),
                             (sink, vault, COIN), (savings, auth, USD)]:
        raw = bytearray(165)
        raw[:64] = bytes(mint) + bytes(owner)
        raw[108] = 1
        put(vm, key, raw, TOKEN)
    states = []
    watched = [cfg, book, vault, ms, ce, settlement, holding, sink, savings]
    ctx = (vm, payer, TWAP, SQUADS, dao, ms)

    def execute(index, data, roles):
        with redirect_stdout(StringIO()):
            proposal, run = queue(ctx, member, index, vault, Instruction(TWAP, data, roles))
        vote = Instruction(SQUADS, disc('global:proposal_approve')+bytes(1),
                           [a(ms), a(dao, 'sw'), a(proposal, 'w')])
        send(vm, payer, vote, 'approve policy', member, verbose=False)

        def snapshot():
            return [vm.get_account(k) for k in [*watched, proposal]]

        before = snapshot()
        release = 2300 + index * WEEK
        set_time(vm, 10000+index, release-1)
        meta = send(vm, payer, run, 'one second early', member, refuse=True, verbose=False)
        check(f'Program {TWAP} invoke [2]' not in meta.logs() and snapshot() == before,
              'early attempt reached TWAP or changed accounts')
        set_time(vm, 10000+index, release)
        send(vm, payer, run, 'exact timelock', member, require_cpi=TWAP, verbose=False)
        after = snapshot()
        check(before[-1].data[48] == 3 and after[-1].data[48] == 5, 'proposal status')
        check(before[3:-1] == after[3:-1], 'custody or multisig changed')
        if index > 1:
            check(after[2] == before[2], 'unexpected rent debit')
        states.append(after)

    execute(1, bytes([5])+le(3)+le(4)+pack('<QBQ', 400, 0, 50),
            [a(vault, 'sw'), a(cfg), a(book, 'w'), a(escrow), a(ce), a(settlement),
             a(holding), a(COIN), a(USD), a(SYS)])
    execute(2, bytes([14])+pack('<HH', 2000, 7200), [a(vault, 's'), a(cfg, 'w'), a(savings)])
    execute(3, bytes([10, 1])+u64(12000), [a(vault, 's'), a(cfg), a(book, 'w'), a(sink)])
    check(states[0][1] == states[1][1] and states[1][0] == states[2][0], 'unexpected write')
    check(states[2][0].data[189:225] == pack('<HH', 2000, 7200)+bytes(savings), 'wrong split')
    check(states[2][1].data[168:200] == bytes(sink) and states[2][1].data[249] == 1
          and states[2][1].data[292:300] == u64(12000), 'wrong COIN destination')
    return states


def compare(rust, candidate, reference_only):
    payer, member = Keypair(), Keypair()
    reference = replay(rust, payer, member)
    actual = replay(candidate, payer, member)
    for left, right in zip(reference, actual, strict=True):
        check(left == right, left[0]+' differs between banks')
    accepted = sum(row[1] for row in reference)
    pair = 'Rust/Rust' if reference_only else 'Rust/Lean'
    print(f'PASS  TWAP InitBook (tag 5) {pair} {len(reference)} signed comparisons, '
          f'{accepted} applied, {len(reference)-accepted} refused, including one Squads timelock')
    check(lifecycle(rust, payer, member) == lifecycle(candidate, payer, member), 'lifecycle mismatch')
    print(f'PASS  {pair} continuous TWAP tags 0, 5, 14, 10. Squads refused all three at 604799 '
          'seconds and executed at 604800. Matching accounts and vault rent.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, help='directory containing Rust twap_program.so')
    parser.add_argument('--reference-only', action='store_true', help='replay Rust against itself')
    args = parser.parse_args()
    rust = read(args.directory/'twap_program.so')
    compare(rust, rust if args.reference_only else read(ROOT/'build'/'Twap.so'), args.reference_only)
