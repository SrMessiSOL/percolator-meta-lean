"""Signed Distribution replays. Each run checks an independent byte-level
expectation, including rent and rollback. Paired runs also compare inner calls.
All keys are disposable and both LiteSVM banks use the same SPL Token program.
"""
import argparse
from pathlib import Path
from struct import pack, unpack_from

from solders.transaction_status import InstructionErrorCustom, TransactionErrorInstructionError

from bridge import (FailedTransactionMetadata, Instruction, Keypair, LiteSVM, Pubkey,
                    ROOT, SYS, TOKEN, Transaction, a, addr, check, public)
from genesis_lifecycle import DIST, Err, MAX64, REJECTIONS, account, edit
from insurance_v16 import read, u64

MINT, VAULT, DST, OTHER = map(public, range(110, 114))
SUPPLY, WINDOW, SEAL = 1_000_000_000_001, 50, 100
END = SEAL + WINDOW
ID = 2**56 + 101
NAMES = ('InitConfig', 'CreateProposal', 'AppendEntries', 'SealWinner', 'Claim', 'BurnUnclaimed')


def entry(who, amount):
    return bytes(who) + u64(amount)


def batch(entries):
    return b'\x02' + pack('<I', len(entries)) + b''.join(entry(*row) for row in entries)


def token(owner, amount):
    return account(bytes(MINT) + entry(owner, amount) + bytes(36) + b'\x01' + bytes(56), TOKEN)


def changed(old, data):
    return account(data, old.owner, old.lamports)


class Runner:
    def __init__(self, programs):
        self.fee, self.authority, self.creator, self.person = [Keypair() for _ in range(4)]
        self.rows = [[] for _ in NAMES]
        self.banks = {}
        for name, binary in programs.items():
            vm = LiteSVM().with_sigverify(True).with_transaction_history(0)
            vm.add_program(DIST, binary)
            vm.set_account(self.fee.pubkey(), account(lamports=10**9))
            self.banks[name] = vm
        self.rent = next(iter(self.banks.values())).minimum_balance_for_rent_exemption

    def send(self, tag, label, metas, data, slot, initial, writes, calls):
        pay = self.fee.pubkey()
        signers = [self.fee] + [kp for kp in (self.creator, self.authority, self.person)
                                if any(m.is_signer and m.pubkey == kp.pubkey() for m in metas)]
        tx = Transaction.new_signed_with_payer(
            [Instruction(DIST, data, metas)], pay, signers, next(iter(self.banks.values())).latest_blockhash())
        check(all(tx.verify_with_results()) and len(bytes(tx)) <= 1232, label + ' invalid transaction')
        keys = tx.message.account_keys
        for name, vm in self.banks.items():
            ctx = f'{name} {NAMES[tag]} {label}'
            vm.warp_to_slot(slot)
            for key, state in initial.items():
                vm.set_account(key, state)
            expected = {key: vm.get_account(key) for key in keys}
            expected.update(writes or {})
            result = vm.send_transaction(tx)
            failed = isinstance(result, FailedTransactionMetadata)
            meta = result.meta() if failed else result
            check(f'Program {DIST} invoke [1]' in meta.logs(), f'{ctx} did not execute')
            if failed != (writes is None):
                raise AssertionError(f'{ctx} unexpected outcome {result}')
            if failed:
                err = result.err()
                check(isinstance(err, TransactionErrorInstructionError) and
                      (isinstance(err.err, InstructionErrorCustom) or err.err in REJECTIONS or
                       err.err == Err.UninitializedAccount or
                       (err.err == Err.ReadonlyDataModified and 'read-only' in label)),
                      f'{ctx} unexpected runtime fault {err}')
            expected[pay] = account(lamports=expected[pay].lamports - meta.fee())
            for key, want in expected.items():
                got = vm.get_account(key)
                if want != got:
                    if want is not None and got is not None and want.data != got.data:
                        i = next((i for i, pair in enumerate(zip(want.data, got.data)) if pair[0] != pair[1]),
                                 min(len(want.data), len(got.data)))
                        raise AssertionError(f'{ctx} {key} byte {i}, expected {want.data[i:i+12].hex()}, '
                                             f'got {got.data[i:i+12].hex()}')
                    raise AssertionError(f'{ctx} {key} account or rent mismatch')
            actual = []
            for group in meta.inner_instructions():
                for inner in group:
                    sub = inner.instruction()
                    actual.append((keys[sub.program_id_index], bytes(sub.data), [keys[i] for i in sub.accounts]))
            if calls is None:
                calls = actual
            check(actual == calls, f'{ctx} CPI mismatch {actual} != {calls}')
        self.rows[tag].append(writes is not None)


class Fixture:
    def __init__(self, runner, *, seeds='window', window=WINDOW, supply=SUPPLY, capacity=3,
                 sealed=False, entries=(), same_authority=False):
        self.runner = runner
        self.creator, self.person = runner.creator.pubkey(), runner.person.pubkey()
        self.auth = self.creator if same_authority else runner.authority.pubkey()
        parts = [b'dist_config', bytes(MINT), bytes(self.auth), u64(window)]
        count = {'window': 4, 'authority': 3, 'mint': 2}[seeds]
        self.cfg, bump = Pubkey.find_program_address(parts[:count], DIST)
        self.prop = addr(DIST, b'dist_proposal', self.cfg, u64(ID))
        self.dest, self.vault, self.mint = DST, VAULT, MINT
        self.entries = list(entries)
        self.capacity = capacity
        self.window, self.supply = window, supply
        self.state = {
            self.auth: account(), self.creator: account(lamports=20_000_000_000), self.person: account(),
            OTHER: account(), MINT: account(bytes(36) + u64(supply) + b'\x06\x01' + bytes(36), TOKEN),
            VAULT: token(self.cfg, supply), DST: token(self.person, 0),
            self.cfg: account(b'DISTCFG1' + bytes(MINT) + bytes(VAULT) + bytes(self.auth) +
                              pack('<QQ', window, supply) + (bytes(self.prop) + u64(SEAL) if sealed else bytes(40))
                              + bytes([bump]) + bytes(7), DIST),
            self.prop: account(self.proposal(entries, sealed), DIST,
                               max(10_000_000, runner.rent(104 + 40 * min(capacity, 10000)))),
        }
        self.fresh = True

    def proposal(self, entries, sealed=False):
        return (b'DISTPRP1' + bytes(self.cfg) + u64(ID) + bytes(self.creator)
                + pack('<IIQB', self.capacity, len(entries), sum(x[1] for x in entries), sealed) + bytes(7)
                + b''.join(entry(*row) for row in entries))

    def data(self, key):
        return self.state[key].data

    def corrupt(self, mutate=None, trim=None, foreign=None):
        if mutate:
            name, i, v = mutate
            key = getattr(self, name)
            self.state[key] = changed(self.state[key], edit(self.data(key), i, v))
        if trim:
            name, size = trim
            key = getattr(self, name)
            self.state[key] = changed(self.state[key], self.data(key)[:size])
        if foreign:
            key = getattr(self, foreign)
            self.state[key] = account(self.data(key), OTHER)

    def send(self, tag, label, data, slot, writes=None, calls=None, *, unsigned=False, missing=False,
             extra=False, readonly=(), substitute=None, **corrupt):
        keys = [
            [self.creator, MINT, self.cfg, VAULT, self.auth, SYS],
            [self.creator, self.cfg, self.prop, SYS],
            [self.creator, self.cfg, self.prop],
            [self.auth, self.cfg, self.prop],
            [self.person, self.cfg, self.prop, VAULT, DST, TOKEN],
            [self.creator, self.cfg, VAULT, MINT, TOKEN],
        ][tag]
        writable = [(0, 2), (0, 2), (2,), (1, 2), (2, 3, 4), (2, 3)][tag]
        if substitute:
            i, key = substitute
            keys[i] = getattr(self, key) if isinstance(key, str) else key
        if extra:
            keys.append(OTHER)
        if missing:
            keys.pop()
        self.corrupt(**corrupt)
        metas = [a(key, ('s' if i == 0 and not unsigned else '') +
                   ('w' if i in writable and i not in readonly else '')) for i, key in enumerate(keys)]
        self.runner.send(tag, label, metas, data, slot, self.state if self.fresh else {}, writes, calls)
        self.fresh = False
        self.state.update(writes or {})

    def create(self, tag, label, ok, *, funded=0, existing=False, payload=None, **kwargs):
        key = self.cfg if tag == 0 else self.prop
        data = self.data(key) if tag == 0 else self.proposal([])
        if not existing:
            self.state[key] = account(lamports=funded)
        space = 168 if tag == 0 else 104 + self.capacity * 40
        due = max(0, self.runner.rent(space) - funded) if ok else 0
        writes = {key: account(data, DIST, funded + due),
                  self.creator: account(lamports=self.state[self.creator].lamports - due)}
        calls = [(SYS, pack('<IQ', 2, due), [self.creator, key])] if due else []
        calls += [(SYS, pack('<IQ', 8, len(data)), [key]), (SYS, pack('<I', 1) + bytes(DIST), [key])]
        if payload is None:
            payload = pack('<BQQ', 0, self.window, self.supply) if tag == 0 else pack('<BQI', 1, ID, self.capacity)
        self.send(tag, label, payload, 10 + tag, writes if ok else None, calls if ok else None, **kwargs)


def creation(r, tag):
    def case(label, ok=False, *, seeds='window', window=WINDOW, supply=SUPPLY, capacity=3,
             sealed=False, same_authority=False, **meta):
        f = Fixture(r, seeds=seeds, window=window, supply=supply, capacity=capacity,
                    sealed=sealed, same_authority=same_authority)
        f.create(tag, label, ok, **meta)

    case('canonical PDA', True)
    case('prefunded dust', True, funded=1_000_000)
    case('read-only fully funded', True, funded=10_000_000, readonly=(0,))
    case('trailing account', True, extra=True)
    case('unsigned', unsigned=True)
    case('missing', missing=True)
    case('existing', existing=True)
    case('address', substitute=(2, OTHER))
    case('short', payload=bytes([tag]) + bytes(15 if tag == 0 else 11))
    case('long', payload=bytes([tag]) + bytes(17 if tag == 0 else 13))
    if tag == 0:
        case('same authority and payer', True, same_authority=True)
        case('maximum supply', True, supply=MAX64)
        case('maximum window', True, window=MAX64)
        case('minimum window and supply', True, window=1, supply=1)
        case('vault surplus', True, mutate=('vault', 64, u64(SUPPLY + 1)))
        case('authority seeds', seeds='authority')
        case('zero window', window=0)
        case('zero supply', supply=0)
        case('system', substitute=(5, OTHER))
        case('short mint', trim=('mint', 81))
        case('short vault', trim=('vault', 164))
        case('mint owner', foreign='mint')
        case('vault owner', foreign='vault')
        for offset, value in [(0, 1), (0, 2), (36, u64(SUPPLY + 1)), (45, 0), (45, 2), (46, 1)]:
            case(f'mint {offset} {value}', mutate=('mint', offset, value))
        for offset, value in [(0, bytes(OTHER)), (32, bytes(OTHER)), (64, u64(SUPPLY - 1)),
                              (72, 2), (108, 0), (108, 2), (109, 2), (129, 2)]:
            case(f'vault {offset}', mutate=('vault', offset, value))
    else:
        case('minimum capacity', True, capacity=1)
        case('maximum capacity', True, capacity=10_000)
        case('maximum capacity partial funding', True, capacity=10_000, funded=8_000_000)
        case('zero capacity', capacity=0)
        case('capacity limit', capacity=10_001)
        case('sealed', sealed=True)
        case('config owner', foreign='cfg')
        case('config length', trim=('cfg', 167))
        case('config header', mutate=('cfg', 0, 0))
        case('config trailing padding', True, mutate=('cfg', 161, 15))


def append(f, label, rows, ok, payload=None, **meta):
    writes = None
    if ok:
        f.entries.extend(rows)
        data = f.proposal(f.entries)
        writes = {f.prop: changed(f.state[f.prop], data + f.data(f.prop)[len(data):])}
    f.send(2, label, batch(rows) if payload is None else payload, 20, writes, [], **meta)


def appending(r):
    person = r.person.pubkey()

    def case(label, ok=False, *, existing=(), rows=((person, 42),), supply=SUPPLY, capacity=3,
             padding=False, **meta):
        f = Fixture(r, entries=existing, supply=supply, capacity=capacity)
        if padding:
            f.state[f.prop] = changed(f.state[f.prop], edit(f.data(f.prop), 97, 17) + bytes([77]) * 90)
        append(f, label, rows, ok, **meta)

    case('first', True)
    case('zero count', True, rows=())
    case('exact capacity and supply', True, rows=[(person, 4), (OTHER, 6), (person, SUPPLY - 10)])
    case('prior rows', True, existing=[(OTHER, 7)], extra=True)
    case('preserve trailing bytes', True, padding=True)
    case('large transaction', True, capacity=22, rows=[(public(i + 1), i + 1) for i in range(22)])
    case('last available row', True, capacity=10_000, existing=[(OTHER, 1)] * 9_999)
    case('maximum amount', True, supply=MAX64, rows=[(person, MAX64)])
    case('missing proposal', missing=True)
    case('unsigned', unsigned=True)
    case('different creator', substitute=(0, 'person'))
    case('config owner', foreign='cfg')
    case('proposal owner', foreign='prop')
    case('config short', trim=('cfg', 167))
    case('proposal short', trim=('prop', 103))
    case('header sealed', mutate=('prop', 96, 1))
    case('header malformed', mutate=('prop', 96, 2))
    case('config sealed', mutate=('cfg', 120, 1))
    case('config binding', mutate=('prop', 8, bytes(OTHER)))
    case('creator binding', mutate=('prop', 48, bytes(OTHER)))
    case('bad header', mutate=('prop', 0, 0))
    case('bad config', mutate=('cfg', 0, 0))
    case('entry count overflow', mutate=('prop', 84, bytes([255]) * 4))
    case('capacity exceeded', capacity=1, existing=[(person, 1)])
    case('zero recipient', rows=[(person, 10), (SYS, 10)])
    case('zero amount', rows=[(person, 1), (OTHER, 0)])
    case('sum exceeds supply', existing=[(OTHER, SUPPLY - 40)])
    case('sum overflows', existing=[(OTHER, MAX64 - 40)], supply=MAX64)
    case('late sum overflow', rows=[(person, MAX64), (person, 1)], supply=MAX64)
    case('count missing', payload=b'\x02')
    case('declared too many', payload=pack('<BI', 2, 2) + entry(person, 5))
    case('declared too few', payload=pack('<BI', 2, 0) + entry(person, 1))
    case('trailing byte', payload=batch([(person, 1)]) + b'\0')


def seal(f, label, ok, slot=SEAL, payload=b'\x03', **meta):
    writes = None
    if ok:
        cfg = edit(f.data(f.cfg), 120, bytes(f.prop) + u64(slot))
        prop = edit(f.data(f.prop), 96, u64(1))
        writes = {f.cfg: changed(f.state[f.cfg], edit(cfg, 161, bytes(7))),
                  f.prop: changed(f.state[f.prop], prop)}
    f.send(3, label, payload, slot, writes, [], **meta)


def sealing(r):
    def case(label, ok=False, *, entries=((OTHER, SUPPLY),), sealed=False, pad=False, **meta):
        f = Fixture(r, entries=entries, sealed=sealed)
        if pad:
            for key, offset in ((f.cfg, 161), (f.prop, 97)):
                f.state[key] = changed(f.state[key], edit(f.data(key), offset, 0xa5) + bytes([0x8a]) * 8)
        seal(f, label, ok, **meta)

    # The decider is pluggable. Direct Distribution accepts a partial list,
    # while Genesis Vote imposes the additional 100% gate at registration.
    case('authority', True)
    case('partial amount and capacity', True, entries=[(OTHER, SUPPLY // 2)])
    case('unallocated final entry', True, entries=[(OTHER, 1), (r.person.pubkey(), 3)])
    case('already marked proposal with open config', True, mutate=('prop', 96, 1))
    case('padding and extension', True, pad=True)
    case('high slot and extra account', True, slot=2**40, extra=True)
    case('unsigned', unsigned=True)
    case('wrong signer', substitute=(0, 'creator'))
    case('missing', missing=True)
    case('trailing payload', payload=b'\x03\0')
    case('empty list', entries=[])
    case('sealed config', sealed=True)
    case('supply exceeded', entries=[(OTHER, SUPPLY + 1)])
    case('read-only proposal', readonly=(2,))
    case('read-only config', readonly=(1,))
    for name, size in [('prop', 103), ('cfg', 167)]:
        case(name + ' owner', foreign=name)
        case(name + ' length', trim=(name, size))
        case(name + ' magic', mutate=(name, 0, 0))
    case('wrong config', mutate=('prop', 8, bytes(OTHER)))
    case('bad sealed byte', mutate=('prop', 96, 2))


def amount(f, key, offset=64):
    return unpack_from('<Q', f.data(key), offset)[0]


def set_amount(f, key, value, offset=64):
    return changed(f.state[key], edit(f.data(key), offset, u64(value)))


def claim(f, label, ok, *, slot=SEAL, index=0, payload=None, cpi_failure=False, **meta):
    offset = 104 + 40 * index + 32
    writes, calls = None, []
    if ok or cpi_failure:
        qty = amount(f, f.prop, offset)
        calls.append((TOKEN, b'\x03' + u64(qty), [VAULT, DST, f.cfg]))
        if ok:
            writes = {f.prop: set_amount(f, f.prop, 0, offset), VAULT: set_amount(f, VAULT, amount(f, VAULT) - qty),
                      DST: set_amount(f, DST, amount(f, DST) + qty)}
    f.send(4, label, pack('<BI', 4, index) if payload is None else payload, slot, writes, calls, **meta)


def claiming(r):
    def case(label, ok=False, *, seeds='window', window=WINDOW, supply=SUPPLY, sealed=True, qty=230,
             prior=0, wrong_bump=False, mutate=None, trim=None, foreign=None, **meta):
        entries = [(OTHER, 1)] * prior + [(r.person.pubkey(), qty)]
        f = Fixture(r, seeds=seeds, window=window, supply=supply, sealed=sealed, capacity=len(entries),
                    entries=entries)
        if wrong_bump:
            f.corrupt(('cfg', 160, f.data(f.cfg)[160] ^ 1))
        f.corrupt(mutate, trim, foreign)
        claim(f, label, ok, **meta)

    case('non-ATA token destination', True)
    case('authority seeds', True, seeds='authority')
    case('last open slot', True, slot=END - 1, extra=True)
    case('saturated deadline', True, window=MAX64, slot=2**40)
    case('full supply', True, supply=MAX64, qty=MAX64)
    case('second entry', True, prior=1, index=1)
    case('last entry', True, prior=9999, index=9999)
    case('existing destination balance', True, mutate=('dest', 64, u64(19)))
    # Synthetic records distinguish a winner-key check from an extra
    # proposal-header check. No legitimate creator can change a sealed list.
    case('config identifies winner', True, mutate=('prop', 96, 0))
    case('config identifies winner despite header key', True, mutate=('prop', 8, bytes(OTHER)))
    case('window closed', slot=END)
    case('past deadline', slot=END + 1)
    case('unsealed', sealed=False)
    case('claimed', qty=0)
    case('missing', missing=True)
    case('no signature', unsigned=True)
    case('index at count', index=1)
    case('maximum index', index=2**32 - 1)
    case('wrong recipient', substitute=(0, 'creator'))
    case('wrong vault', substitute=(3, OTHER))
    case('wrong token program', substitute=(5, SYS))
    case('losing proposal', mutate=('cfg', 120, bytes(OTHER)))
    case('wrong bump', wrong_bump=True)
    case('wrong legacy bump', seeds='authority', wrong_bump=True)
    case('unsupported mint-only seeds', seeds='mint')
    case('bad sealed byte', mutate=('prop', 96, 2))
    case('short index', payload=b'\x04' + bytes(3))
    case('long index', payload=b'\x04' + bytes(5))
    for name, size in [('cfg', 167), ('prop', 103), ('dest', 164)]:
        case(name + ' owner', foreign=name)
        case(name + ' length', trim=(name, size))
    for name in ('cfg', 'prop'):
        case(name + ' magic', mutate=(name, 0, 0))
    for i, value in [(0, bytes(OTHER)), (32, bytes(OTHER)), (72, 2), (108, 0), (108, 2), (109, 2), (129, 2)]:
        case(f'destination {i}', mutate=('dest', i, value))
    case('failed token transfer shortfall', cpi_failure=True, mutate=('vault', 64, u64(229)))
    case('failed token transfer frozen', cpi_failure=True, mutate=('vault', 108, 2))
    case('failed token transfer owner', cpi_failure=True, mutate=('vault', 32, bytes(OTHER)))


def burn(f, label, ok, *, slot=END, payload=b'\x05', cpi_failure=False, **meta):
    writes, calls = None, []
    if ok or cpi_failure:
        qty = amount(f, VAULT)
        if qty:
            calls.append((TOKEN, b'\x08' + u64(qty), [VAULT, MINT, f.cfg]))
        if ok:
            writes = ({VAULT: set_amount(f, VAULT, 0), MINT: set_amount(f, MINT, amount(f, MINT, 36) - qty, 36)}
                      if qty else {})
    f.send(5, label, payload, slot, writes, calls, **meta)


def burning(r):
    def case(label, ok=False, *, seeds='window', window=WINDOW, supply=SUPPLY, sealed=True, qty=None,
             wrong_bump=False, mutate=None, trim=None, foreign=None, **meta):
        f = Fixture(r, seeds=seeds, window=window, supply=supply, sealed=sealed)
        if qty is not None:
            f.state[VAULT] = token(f.cfg, qty)
        if wrong_bump:
            f.corrupt(('cfg', 160, f.data(f.cfg)[160] ^ 1))
        f.corrupt(mutate, trim, foreign)
        burn(f, label, ok, **meta)

    case('at deadline', True)
    case('after deadline', True, slot=END + 1, extra=True)
    case('any signer', True, qty=57, substitute=(0, 'person'))
    case('authority seeds', True, seeds='authority', qty=1)
    case('maximum supply', True, supply=MAX64)
    case('empty', True, qty=0)
    case('empty read-only', True, qty=0, readonly=(2, 3))
    case('empty no signature from config', True, qty=0, wrong_bump=True)
    case('early', slot=END - 1)
    case('saturated deadline', window=MAX64, slot=2**40)
    case('unsealed', sealed=False)
    case('wrong bump', wrong_bump=True)
    case('wrong legacy bump', seeds='authority', wrong_bump=True)
    case('unsupported mint-only seeds', seeds='mint')
    case('no signature', unsigned=True)
    case('missing', missing=True)
    case('trailing payload', payload=b'\x05\0')
    case('wrong vault', substitute=(2, OTHER))
    case('wrong mint', substitute=(3, OTHER))
    case('wrong token program', substitute=(4, SYS))
    case('bad config', mutate=('cfg', 0, 0))
    for name, size in [('cfg', 167), ('vault', 164)]:
        case(name + ' owner', foreign=name)
        case(name + ' length', trim=(name, size))
    for i, value in [(0, bytes(OTHER)), (72, 2), (108, 0), (108, 3), (109, 2), (129, 2)]:
        case(f'vault {i}', mutate=('vault', i, value))
    case('failed burn owner', cpi_failure=True, mutate=('vault', 32, bytes(OTHER)))
    case('failed burn frozen', cpi_failure=True, mutate=('vault', 108, 2))


def lifecycle(r):
    """Use one live set of accounts per bank all the way through the second burn."""
    f = Fixture(r)
    # InitConfig does not involve the future proposal. Reset the address
    # before starting and let CreateProposal fund it through System.
    f.state[f.prop] = account(lamports=0)
    f.create(0, 'chain initialize', True)
    f.create(1, 'chain proposal', True)
    append(f, 'chain first batch', [(f.person, 200), (OTHER, SUPPLY - 300)], True)
    append(f, 'chain excess', [(f.person, 101)], False)
    append(f, 'chain second batch', [(f.person, 100)], True)
    claim(f, 'chain before seal', False, slot=SEAL - 1)
    seal(f, 'chain seal', True)
    seal(f, 'chain cannot reseal', False)
    claim(f, 'chain first claim', True)
    claim(f, 'chain double claim', False)
    claim(f, 'chain other recipient', False, index=1)
    burn(f, 'chain early burn', False, slot=END - 1)
    claim(f, 'chain same person different index', True, index=2, slot=END - 1)
    claim(f, 'chain too late', False, index=2, slot=END)
    burn(f, 'chain burn unclaimed', True)
    burn(f, 'chain repeat empty burn', True, slot=END + 1)
    check(amount(f, DST) == amount(f, MINT, 36) == 300 and amount(f, VAULT) == 0,
          'distribution expected balances')


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('directory', type=Path, help='directory containing distribution_program.so')
    cli.add_argument('--tag', type=int, choices=range(len(NAMES)))
    cli.add_argument('--lean', type=Path, default=ROOT/'build'/'Distribution.so')
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument('--reference-only', action='store_true')
    mode.add_argument('--lean-only', action='store_true')
    args = cli.parse_args()
    programs = {}
    if not args.lean_only:
        programs['Rust'] = read(args.directory/'distribution_program.so')
    if not args.reference_only:
        programs['Lean'] = read(args.lean)
    r = Runner(programs)
    profile = '/'.join(programs)
    for tag, fn in enumerate((lambda x: creation(x, 0), lambda x: creation(x, 1),
                              appending, sealing, claiming, burning)):
        if args.tag is None or args.tag == tag:
            fn(r)
            rows = r.rows[tag]
            print(f'PASS  Distribution {NAMES[tag]} (tag {tag}) {profile} {len(rows)} signed cases, '
                  f'{sum(rows)} accepted, {len(rows)-sum(rows)} rejected')
    if args.tag is None:
        before = sum(map(len, r.rows))
        lifecycle(r)
        total = sum(map(len, r.rows))
        accepted = sum(map(sum, r.rows))
        print(f'PASS  Distribution lifecycle {total-before} signed transactions without resetting state')
        print(f'PASS  Distribution {profile} {total} total, {accepted} accepted, {total-accepted} rejected, '
              'accounts, rollback and CPI traces checked')


if __name__ == '__main__':
    main()
