"""Compare TWAP policy setters under actual Squads v4 vault signatures.

Each local LiteSVM bank gets the same disposable member, seven-day multisig
fixture, and preloaded config, book and SPL token bytes. Only the TWAP ELF
changes. Check acceptance, proposal status, account bytes and atomic rollback.
No wallet, RPC, token transfers, or assumptions about the numeric error codes.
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
from twap_sbf import PACKED, book, config, le

MARKET, COIN, USD, POOL, ESCROW, SETTLE, HOLD, OLD = map(public, range(201, 209))
NAMES = {10: 'SetCoinSink', 14: 'SetEconomics'}


def replace(raw, offset, value):
    raw[offset:offset+len(value)] = value


def alternate_bumps(cfg, canonical):
    """Both a valid stored bump different from find_program_address and an invalid one."""
    good = bad = None
    for bump in range(256):
        if bump == canonical:
            continue
        try:
            key = Pubkey.create_program_address([b'market-0-twap', bytes(cfg), bytes([bump])], TWAP)
            good = bump, key
        except Exception as exc:
            # solders 0.29 raises PubkeyError but does not export that class.
            if type(exc).__name__ != 'PubkeyError':
                raise
            bad = bump
        if good is not None and bad is not None:
            return good, bad
    raise AssertionError('could not construct authority fixtures')


def replay(binary, payer, member):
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
    put(vm, vault, b'', SYS)
    cfg, cfg_bump = Pubkey.find_program_address(
        [b'twap_config', bytes(MARKET), bytes(ms), bytes(COIN), bytes(ENGINE)], TWAP)
    auth, auth_bump = Pubkey.find_program_address([b'market-0-twap', bytes(cfg)], TWAP)
    bk, bk_bump = Pubkey.find_program_address([b'twap_book', bytes(cfg)], TWAP)
    _, escrow_bump = Pubkey.find_program_address([b'twap_book_escrow', bytes(cfg)], TWAP)
    savings, treasury = addr(ATA, auth, TOKEN, USD), addr(ATA, vault, TOKEN, COIN)
    index = 0
    rows = []

    def case(label, data, key, reject=False, *, size=272, book_len=5996, cfg_edit=None,
             book_edit=None, token_edit=None, token_size=165, token_owner=TOKEN,
             config_owner=TWAP, book_owner=TWAP, unsigned=False):
        nonlocal index
        tag = data[0]
        econ = tag == 14
        label = NAMES[tag] + ' ' + label
        c = config(ms, max(size, 232))
        c[8:168] = b''.join(map(bytes, (COIN, MARKET, ENGINE, ms, dao)))
        c[171:173] = bytes([cfg_bump, auth_bump])
        c[193:225] = bytes(OLD)
        if size >= 264:
            c[225:257] = bytes(POOL)
        if size >= 272:
            c[257:267] = pack('<QBB', 1707, 1, 0)
            c[272:] = b'X' * (size-272)
        if cfg_edit:
            replace(c, *cfg_edit)
        c = c[:size]
        b = book()
        b[8:200] = b''.join(map(bytes, (cfg, COIN, USD, ESCROW, SETTLE, OLD)))
        b[200:252] = le(3) + le(4) + pack('<QQBBBB', 400, 10400, 0, 1, bk_bump, escrow_bump)
        b[252:284] = bytes(HOLD)
        b[292:300] = u64(11111)
        if book_edit:
            replace(b, *book_edit)
        b = b[:book_len]
        put(vm, cfg, c, config_owner)
        put(vm, bk, b, book_owner)
        if key is not None and key not in (SYS, vault):
            raw = bytearray(bytes(USD if econ else COIN) + bytes(auth if econ else vault)
                            + u64(37) + bytes(36) + b'\x01' + bytes(56))
            if token_edit:
                replace(raw, *token_edit)
            put(vm, key, raw[:token_size].ljust(token_size, b'\0'), token_owner)

        roles = [a(vault, '' if unsigned else 's'), a(cfg, 'w' if econ else '')]
        if not econ:
            roles.append(a(bk, 'w'))
        if key is not None:
            roles.append(a(key))
        inner = Instruction(TWAP, data, roles)
        watched = [cfg, bk, ms, vault]
        if key is not None and key != vault:
            watched.append(key)
        if unsigned:
            run, signers = inner, ()
        else:
            index += 1
            ctx = (vm, payer, TWAP, SQUADS, dao, ms)
            with redirect_stdout(StringIO()):
                proposal, run = queue(ctx, member, index, vault, inner)
            vote = Instruction(SQUADS, disc('global:proposal_approve') + bytes(1),
                               [a(ms), a(dao, 'sw'), a(proposal, 'w')])
            send(vm, payer, vote, 'approve ' + label, member, verbose=False)
            check(vm.get_account(proposal).data[48] == 3, label + ' approval')
            set_time(vm, 10000+index, 2300+index*(WEEK+1))
            watched += [run.accounts[2].pubkey, proposal]
            signers = (member,)

        before = [vm.get_account(k) for k in watched]
        meta = send(vm, payer, run, label, *signers, refuse=reject, verbose=False,
                    require_cpi=None if unsigned else TWAP)
        after = [vm.get_account(k) for k in watched]
        if reject:
            check(any(line.startswith(f'Program {TWAP} failed: ') for line in meta.logs()),
                  label + ' refusal did not originate in TWAP')
            check(not any('exceeded CUs' in line or 'Access violation' in line
                          or 'failed to complete' in line for line in meta.logs()), label + ' runtime fault')
            check(before == after, label + ' changed state on refusal')
        else:
            target = 0 if econ else 1
            if econ:
                # Keep the external and buyback carries, reset just the auction split.
                c[189:225] = data[1:] + bytes(key)
                off = {232: 225, 264: 257}.get(size, 267)
                c[off:off+5] = le(PACKED % 100_000_000, 5)
                if size < 272:
                    c[-2:] = bytes(2)
            else:
                b[249] = data[1]
                b[168:200] = bytes(key) if data[1] else bytes(32)
                b[292:300] = data[2:] if data[1] and len(data) == 10 else u64(2**64-1)
            check(after[target].data == bytes(c if econ else b)
                  and after[target].owner == TWAP and after[target].lamports == before[target].lamports,
                  label + ' wrong setter writes')
            check(after[-1].data[48] == 5 and all(after[i] == before[i] for i in range(len(watched)-1)
                  if i != target), label + ' unexpected side effect or proposal status')
        rows.append((tag, label, reject, inner, run, before, after))

    send_mode, burn = bytes([10, 1]), bytes([10, 0])
    economics = bytes([14]) + pack('<HH', 4000, 10000)
    for size in (232, 264, 272, 280):
        case(f'full split config {size}', economics, savings, size=size)
        case(f'send config {size}', send_mode, treasury, size=size)
    case('zero share default key', bytes([14])+bytes(4), SYS)
    case('zero share duplicate vault', bytes([14])+bytes(4), vault)
    case('zero share ignores SPL state', bytes([14])+pack('<HH', 0, 731), savings, token_owner=SYS)
    case('positive share default key', economics, SYS, True)
    case('savings above residual', bytes([14])+pack('<HH', 4001, 0), savings, True)
    case('u16 addition widened', bytes([14])+pack('<HH', 65535, 0), savings, True)
    case('buyback over 100%', bytes([14])+pack('<HH', 1, 10001), savings, True)
    case('authority mismatch', economics, savings, True, token_edit=(32, bytes(vault)))
    # At configuration time only the authority is checked. Execute checks the savings mint.
    case('different savings mint', economics, savings, token_edit=(0, bytes(COIN)))
    (alternate, owner), invalid = alternate_bumps(cfg, auth_bump)
    case('stored authority bump', economics, addr(ATA, owner, TOKEN, USD),
         cfg_edit=(172, bytes([alternate])), token_edit=(32, bytes(owner)))
    case('invalid authority bump', economics, savings, True, cfg_edit=(172, bytes([invalid])))
    case('burn', burn, None)
    case('burn ignores cutoff and sink', burn+u64(13), treasury, token_owner=SYS)
    case('cutoff before round end', send_mode+u64(0), treasury)
    case('large cutoff', send_mode+u64(2**63+17), treasury)
    case('unknown mode', bytes([10, 2]), treasury, True)
    case('coin mint mismatch', send_mode, treasury, True, token_edit=(0, bytes(USD)))
    case('unrelated recipient owner', send_mode, treasury, token_edit=(32, bytes(OLD)))
    for key, label in [(ESCROW, 'escrow'), (SETTLE, 'settlement'), (HOLD, 'holding')]:
        case('custody alias ' + label, send_mode, key, True)
    case('legacy pre-cutoff book', send_mode, treasury, True, book_len=5988)
    case('wrong config binding', burn, None, True, book_edit=(8, bytes(OLD)))
    case('wrong book owner', burn, None, True, book_owner=SYS)

    for data, key in [(send_mode, treasury), (economics, savings)]:
        case('unsigned vault', data, key, True, unsigned=True)
        case('wrong multisig', data, key, True, cfg_edit=(104, bytes(OLD)))
        case('wrong config owner', data, key, True, config_owner=SYS)
        case('exit-only config', data, key, True, size=200)
        case('short instruction', data[:-1], key, True)
        case('overlong instruction', data+b'X', key, True)
        case('missing sink', data, None, True)
        case('non-SPL sink', data, key, True, token_owner=SYS)
        case('short token account', data, key, True, token_size=164)
        case('long token account', data, key, True, token_size=166)
        case('valid native option', data, key, token_edit=(109, pack('<IQ', 1, 42)))
        for label, off, value in [
            ('uninitialized', 108, b'\0'), ('frozen', 108, b'\x02'),
            ('delegate', 72, pack('<I', 1)), ('delegated amount', 121, u64(2**63)),
            ('close authority', 129, pack('<I', 1)), ('invalid native option', 109, pack('<I', 256)),
            ('invalid delegate option', 72, pack('<I', 256)), ('invalid close option', 129, pack('<I', 256))
        ]:
            case(label, data, key, True, token_edit=(off, value))
    return rows


def compare(rust, lean):
    payer, member = Keypair(), Keypair()
    reference = replay(rust, payer, member)
    actual = replay(lean, payer, member)
    for left, right in zip(reference, actual, strict=True):
        check(left == right, left[1] + ' differs between Rust and Lean')
    for tag, name in NAMES.items():
        outcomes = [row[2] for row in reference if row[0] == tag]
        print(f'PASS  TWAP {name} (tag {tag}) {len(outcomes)} signed comparisons, '
              f'{outcomes.count(False)} applied, {sum(outcomes)} refused')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, help='directory containing Rust twap_program.so')
    rust_file = parser.parse_args().directory / 'twap_program.so'
    lean_file = ROOT / 'build' / 'Twap.so'
    compare(read(rust_file), read(lean_file))
