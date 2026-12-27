"""Replay Genesis Vote 0, 2, 3, 4, 7 against signed LiteSVM transactions.

By default only Genesis Vote varies. --lean-distribution also changes the
Distribution CPI target in the Lean bank. Both VMs execute Rust Subledger.
Isolated tag 7 cases use a disposable pool signer.
The continuous lifecycle uses a canonical pool PDA signed by Rust Subledger.
"""
import argparse
from pathlib import Path
from struct import pack

from solders.transaction_status import (InstructionErrorCustom, InstructionErrorFieldless as Err,
                                        TransactionErrorInstructionError)

from bridge import (Account, FailedTransactionMetadata, Instruction, Keypair, LiteSVM,
                    Pubkey, ROOT, SYS, TOKEN, Transaction, a, addr, check, public)
from insurance_v16 import ATA, SUB, VOTE, read, u64
from market_v16 import ENGINE, SIZE

DIST = Pubkey.from_string('D1str1but1on11111111111111111111111111111111')
MINT, COLLATERAL, VAULT, RESERVED, OTHER = map(public, range(81, 86))
START, DELAY, WINDOW = 101, 10_000, 400
END, REFUND = START + DELAY, START + DELAY + WINDOW
MAX64, MAX128 = 2**64 - 1, 2**128 - 1
SUPPLY = 1_000_000_000_000_001
NAMES = {0: 'InitConfig', 2: 'RegisterProposal', 3: 'Vote',
         4: 'Trigger', 7: 'RetireTerminalBallot'}
REJECTIONS = (
    Err.InvalidInstructionData, Err.InvalidAccountData, Err.IllegalOwner, Err.InvalidSeeds,
    Err.InvalidArgument, Err.NotEnoughAccountKeys, Err.IncorrectProgramId, Err.InvalidAccountOwner,
    Err.AccountDataTooSmall, Err.MissingRequiredSignature, Err.AccountAlreadyInitialized,
    Err.ArithmeticOverflow, Err.InsufficientFunds,
)


def wide(value):
    return value.to_bytes(16, 'little')


def edit(data, offset, replacement):
    if isinstance(replacement, int):
        replacement = bytes([replacement])
    return data[:offset] + bytes(replacement) + data[offset+len(bytes(replacement)):]


def account(data=b'', owner=SYS, lamports=10_000_000):
    return Account(lamports, data, owner)


class Runner:
    def __init__(self, programs, directory, lean_distribution=None):
        self.fee, self.user, self.pool = Keypair(), Keypair(), Keypair()
        self.banks = {}
        self.rows = {tag: [] for tag in NAMES}
        sub = read(directory/'subledger_program.so')
        rust_dist = read(directory/'distribution_program.so')
        for name, binary in programs.items():
            dist = read(lean_distribution) if name == 'Lean' and lean_distribution else rust_dist
            vm = LiteSVM().with_sigverify(True).with_transaction_history(0)
            for program, elf in [(SUB, sub), (DIST, dist), (VOTE, binary)]:
                vm.add_program(program, elf)
            vm.set_account(self.fee.pubkey(), account(lamports=1_000_000_000))
            self.banks[name] = vm
        self.first = next(iter(self.banks.values()))

    def send(self, tag, label, slot, payload, metas, initial, writes, cpis, *, program=VOTE):
        ix = Instruction(program, payload, metas)
        pay = self.fee.pubkey()
        signers = [self.fee] + [s for s in (self.user, self.pool)
                                if any(m.pubkey == s.pubkey() and m.is_signer for m in metas)]
        tx = Transaction.new_signed_with_payer([ix], pay, signers, self.first.latest_blockhash())
        check(all(tx.verify_with_results()) and len(bytes(tx)) <= 1232, label + ' invalid transaction')
        keys = tx.message.account_keys
        reference_calls = None
        for name, vm in self.banks.items():
            context = f'{name} {NAMES[tag]} {label}'
            vm.warp_to_slot(slot)
            if initial is not None:
                for key, state in initial.items():
                    vm.set_account(key, state)
            expected = {k: vm.get_account(k) for k in keys}
            expected.update(writes or {})
            result = vm.send_transaction(tx)
            failed = isinstance(result, FailedTransactionMetadata)
            meta = result.meta() if failed else result
            logs = meta.logs()
            depth = 1 if program == VOTE else 2
            if f'Program {VOTE} invoke [{depth}]' not in logs:
                raise AssertionError(f'{context} did not reach Genesis {result}')
            if failed != (writes is None):
                raise AssertionError(f'{context} unexpected outcome {result}')
            if failed:
                error = result.err()
                check(isinstance(error, TransactionErrorInstructionError) and
                      (isinstance(error.err, InstructionErrorCustom) or error.err in REJECTIONS),
                      f'{context} unexpected runtime fault {error}')
            # The fee payer is distinct from the rent payer. Fees accrue even on rollback.
            expected[pay] = account(lamports=expected[pay].lamports - meta.fee())
            for key, want in expected.items():
                got = vm.get_account(key)
                if want is not None and got is not None and want.data != got.data:
                    i = next((i for i, pair in enumerate(zip(want.data, got.data)) if pair[0] != pair[1]),
                             min(len(want.data), len(got.data)))
                    raise AssertionError(f'{context} {key} byte {i}: expected {want.data[i:i+16].hex()}, '
                                         f'got {got.data[i:i+16].hex()}')
                if want != got:
                    raise AssertionError(f'{context} {key} expected {want}, got {got}')
            actual = []
            for group in meta.inner_instructions():
                for inner in group:
                    sub = inner.instruction()
                    actual.append((keys[sub.program_id_index], bytes(sub.data),
                                   [keys[i] for i in sub.accounts]))
            if reference_calls is None:
                reference_calls = actual
            else:
                check(actual == reference_calls, f'{context} CPI trace {actual} != Rust {reference_calls}')
            if cpis is not None:
                check(actual == cpis, f'{context} CPI sequence {actual} != {cpis}')
        self.rows[tag].append(writes is not None)


class Fixture:
    def __init__(self, runner, *, start=START, delay=DELAY, window=WINDOW,
                 legacy=0, mint_only=False, reserve=RESERVED, market=None):
        self.runner = runner
        self.user, self.pool = runner.user.pubkey(), runner.pool.pubkey()
        if market is not None:
            self.pool, pool_bump = Pubkey.find_program_address(
                [b'subledger_pool', bytes(COLLATERAL), u64(0), bytes(market), bytes(ENGINE),
                 bytes(MINT), bytes(1), bytes(1), u64(window), u64(start), u64(delay)], SUB)
        seeds = [b'gv_config', bytes(MINT)]
        if not mint_only:
            seeds.append(bytes(self.pool))
        if not legacy:
            seeds.extend([u64(delay), u64(start)])
        self.cfg, self.bump = Pubkey.find_program_address(seeds, VOTE)
        self.dc, dist_bump = Pubkey.find_program_address(
            [b'dist_config', bytes(MINT), bytes(self.cfg), u64(50)], DIST)
        self.dp, _ = Pubkey.find_program_address([b'dist_proposal', bytes(self.dc), u64(1)], DIST)
        self.pv, _ = Pubkey.find_program_address(
            [b'gv_proposal', bytes(self.cfg), bytes(self.dp)], VOTE)
        self.ballot, _ = Pubkey.find_program_address(
            [b'gv_ballot', bytes(self.cfg), bytes(self.user)], VOTE)
        self.pos, _ = Pubkey.find_program_address(
            [b'subledger_position', bytes(self.pool), bytes(self.user)], SUB)
        self.reserve = reserve
        self.schedule = pack('<QQ', delay, start)
        config = (b'GVCONFG1' + bytes(MINT) + bytes(DIST) + bytes(self.dc) + bytes(SUB)
                  + bytes(self.pool) + bytes(reserve) + bytes(32)
                  + pack('<BQQQ', self.bump, (start+delay) & MAX64, delay, start) + bytes(7))
        if legacy:
            config = edit(config[:legacy], 224 if legacy == 232 else 232, self.bump)
        pool = (b'SUBPOOL1' + bytes(COLLATERAL) + u64(0) + bytes(VAULT) + u64(100) + bytes(8)
                + bytes(public(87)) + bytes(public(88)) + bytes(self.cfg) + wide(100) + bytes(MINT)
                + pack('<QQQQ', (start+window) & MAX64, window, start, delay))
        if market is not None:
            pool = edit(edit(pool, 89, pool_bump), 96, bytes(market) + bytes(ENGINE))
        dc = (b'DISTCFG1' + bytes(MINT) + bytes(VAULT) + bytes(self.cfg)
              + pack('<QQ', 50, SUPPLY) + bytes(40) + bytes([dist_bump]) + bytes(7))
        dp = (b'DISTPRP1' + bytes(self.dc) + u64(1) + bytes(self.user)
              + pack('<IIQ', 1, 1, SUPPLY) + bytes(8) + bytes(self.user) + u64(SUPPLY) + bytes(8))
        pv = (b'GVPROPV1' + bytes(self.cfg) + bytes(self.dp) + bytes(25)
              + pack('<IQ', 1, SUPPLY) + bytes(3))
        pos = b'SUBPOS01' + bytes(self.pool) + bytes(self.user) + u64(60) + bytes(24) + wide(60)
        self.state = {
            self.user: account(), MINT: account(), RESERVED: account(), OTHER: account(),
            self.cfg: account(config, VOTE), self.pool: account(pool, SUB),
            self.dc: account(dc, DIST), self.dp: account(dp, DIST), self.pv: account(pv, VOTE),
            self.pos: account(pos, SUB), self.ballot: account(lamports=0),
        }

    def data(self, key):
        return self.state[key].data

    def put(self, key, data):
        prev = self.state[key]
        self.state[key] = account(data, prev.owner, prev.lamports)

    def change(self, key, offset, replacement):
        self.put(key, edit(self.data(key), offset, replacement))

    def corrupt(self, mutate, trim, foreign):
        if mutate:
            name, offset = mutate
            key = getattr(self, name)
            self.change(key, offset, self.data(key)[offset] ^ 1)
        if trim:
            name, size = trim
            key = getattr(self, name)
            self.put(key, self.data(key)[:size])
        if foreign:
            key = getattr(self, foreign)
            self.state[key] = account(self.data(key), OTHER)

    def create(self, key, data, funded=0):
        """Expected System transfer (if needed), Allocate and Assign, including rent."""
        self.state[key] = account(lamports=funded)
        size = len(data)
        shortfall = max(0, self.runner.first.minimum_balance_for_rent_exemption(size) - funded)
        writes = {key: account(data, VOTE, funded + shortfall),
                  self.user: account(lamports=self.state[self.user].lamports - shortfall)}
        cpis = []
        if shortfall:
            cpis.append((SYS, pack('<IQ', 2, shortfall), [self.user, key]))
        cpis.extend([(SYS, pack('<IQ', 8, size), [key]), (SYS, pack('<I', 1) + bytes(VOTE), [key])])
        return writes, cpis

    def run(self, tag, label, payload, slot, writes=None, cpis=None, *,
            unsigned=False, readonly=(), extra=False, missing=False, substitute=None, chained=False):
        keys = {
            0: [self.user, MINT, self.cfg, DIST, self.dc, SUB, self.pool, self.reserve, SYS],
            2: [self.user, self.cfg, self.pv, self.dp, self.dc, SYS],
            3: [self.user, self.cfg, self.ballot, self.pv, self.pos, self.pool, SYS, SUB],
            4: [self.user, self.cfg, self.pv, DIST, self.dc, self.dp, self.pool],
            7: [self.pool, self.cfg, self.user, self.ballot, self.pv],
        }[tag]
        writable = {0: (0, 2), 2: (0, 2), 3: (0, 1, 2, 3, 4), 4: (1, 2, 4, 5), 7: (1, 3, 4)}[tag]
        if substitute:
            idx, key = substitute
            keys[idx] = key
        if extra:
            keys.append(OTHER)
        if missing:
            keys.pop()
        metas = [a(key, ('s' if i == 0 and not unsigned else '') +
                   ('w' if i in writable and i not in readonly else '')) for i, key in enumerate(keys)]
        self.runner.send(tag, label, slot, payload, metas, None if chained else self.state, writes, cpis)


def initialization(runner):
    def case(label, ok=False, *, slot=START, short=False, schedule=None, reserve=RESERVED,
             funded=0, payload=None, mutate=None, trim=None, foreign=None, existing=False, **meta):
        start, delay = schedule or ((0, 38_880_000) if short else (START, DELAY))
        f = Fixture(runner, start=start, delay=delay, reserve=reserve)
        writes, cpis = f.create(f.cfg, f.data(f.cfg), funded)
        f.corrupt(mutate, trim, foreign)
        if existing:
            f.state[f.cfg] = writes[f.cfg]
        if payload is None:
            payload = b'\x00' if short else b'\x00' + f.schedule
        f.run(0, label, payload, slot, writes if ok else None, cpis if ok else None, **meta)

    case('default schedule', True, short=True)
    case('last open slot', True, slot=END-1)
    case('high slots', True, schedule=(2**47, 2**44+1))
    case('prefunded below rent', True, funded=1_000_000)
    case('prefunded read-only payer', True, funded=5_000_000, readonly=(0,))
    case('reserved System alias', True, reserve=SYS)
    case('extra account', True, extra=True)
    case('missing account', missing=True)
    case('already initialized', existing=True)
    case('payer signature', unsigned=True)
    case('noncanonical PDA', substitute=(2, OTHER))
    case('wrong program', substitute=(3, OTHER), foreign='dc')
    case('wrong system', substitute=(8, OTHER))
    case('zero delay', schedule=(START, 0), slot=0)
    case('overflow', schedule=(MAX64-1, 2))
    case('ended', slot=END)
    for size in (1, 8, 15, 17):
        case(f'schedule {size}', payload=bytes(1+size))
    for name, size, offsets in [('dc', 104, [0, 8, 103]), ('pool', 192, [7, 191])]:
        case(f'{name} minimum length', True, trim=(name, size))
        case(f'{name} short', trim=(name, size-1))
        case(f'{name} owner', foreign=name)
        for offset in offsets:
            case(f'{name} binding {offset}', mutate=(name, offset))


def registration(runner):
    def case(label, ok=False, *, payload=b'\x02', funded=0, mutate=None, trim=None, foreign=None,
             count=1, capacity=1, supply=SUPPLY, total=SUPPLY, existing=False, **meta):
        f = Fixture(runner)
        f.change(f.dp, 80, pack('<IIQ', capacity, count, total))
        f.change(f.dc, 112, u64(supply))
        f.change(f.pv, 97, pack('<IQ', count, total))
        writes, cpis = f.create(f.pv, f.data(f.pv), funded)
        f.corrupt(mutate, trim, foreign)
        if existing:
            f.state[f.pv] = writes[f.pv]
        f.run(2, label, payload, START, writes if ok else None, cpis if ok else None, **meta)

    case('100% allocated', True)
    case('trailing payload', True, payload=b'\x02\xff\xff')
    case('full integer widths', True, count=2**32-1, capacity=2**32-1, supply=MAX64, total=MAX64)
    case('prefunded below rent', True, funded=1_000_000)
    case('prefunded read-only payer', True, funded=5_000_000, readonly=(0,))
    case('extra account', True, extra=True)
    case('missing account', missing=True)
    case('already registered', existing=True)
    case('payer signature', unsigned=True)
    case('noncanonical PDA', substitute=(2, OTHER))
    case('config key', substitute=(4, OTHER))
    case('unfilled slot', capacity=2)
    case('capacity exceeded', count=2)
    case('empty proposal', count=0, capacity=0)
    case('underallocated', total=SUPPLY-1)
    case('overallocated', total=SUPPLY+1)
    for name, size, offsets in [('cfg', 264, [0, 72]), ('dc', 120, [0]), ('dp', 96, [7, 8, 79])]:
        case(f'{name} minimum length', True, trim=(name, size))
        case(f'{name} short', trim=(name, size-1))
        case(f'{name} owner', foreign=name)
        for offset in offsets:
            case(f'{name} binding {offset}', mutate=(name, offset))


def lock_cpi(f, locked):
    return SUB, bytes([6, locked]), [f.cfg, f.pool, f.pos, f.user]


def ballot_bytes(f, live, weight, principal, nonce):
    proposal = f.pv if live else SYS
    return (b'GVBALOT1' + bytes(f.user) + bytes(proposal) + wide(weight)
            + u64(principal) + u64(nonce) + bytes(16))


def tally(f, total, support, total_weight, support_weight):
    f.change(f.cfg, 200, u64(total) + wide(total_weight))
    f.change(f.pv, 72, wide(support_weight) + u64(support))


def voting(runner):
    def case(label, ok=False, *, live=False, retract=False, nonce=0, principal=60, prior=20,
             weight=20, total=70, support=40, total_w=70, support_w=40, slot=END-1,
             payload=None, empty=False, funded=0, executed=False, mutate=None, foreign=None,
             trim=None, failed_cpi=False, **meta):
        f = Fixture(runner)
        tally(f, total, support, total_w, support_w)
        f.change(f.pos, 72, u64(principal))
        f.change(f.pos, 97, live)
        f.change(f.cfg, 257, executed)
        f.change(f.pv, 96, executed)
        if not live:
            weight = prior = 0
        if live or empty:
            b = ballot_bytes(f, live, weight, prior, nonce)
            f.state[f.ballot] = account(edit(b, 104, 0xab), VOTE)
        f.change(f.cfg, 263, 19)
        f.change(f.pv, 111, 91)
        if payload is None:
            payload = b'\x03\x02' + u64(nonce) if retract else b'\x03\x01' + u64(nonce) + u64(principal)
        cpis, writes = None, None
        if ok:
            amount = 0 if retract else principal
            b = ballot_bytes(f, not retract, amount, amount, nonce + int(live))
            if live or empty:
                writes, cpis = {f.ballot: account(b, VOTE)}, []
            else:
                writes, cpis = f.create(f.ballot, b, funded)
            cfg = f.data(f.cfg)[:200] + u64(total-prior+amount) + wide(total_w-weight+amount)
            cfg += u64(100) + f.data(f.cfg)[232:259] + bytes(5)
            pv = f.data(f.pv)[:72] + wide(support_w-weight+amount) + u64(support-prior+amount)
            pv += f.data(f.pv)[96:109] + bytes(3)
            writes.update({f.cfg: account(cfg, VOTE), f.pv: account(pv, VOTE),
                           f.pos: account(edit(f.data(f.pos), 97, not retract), SUB)})
            cpis.append(lock_cpi(f, not retract))
        f.corrupt(mutate, trim, foreign)
        if failed_cpi:
            f.change(f.pool, 160, OTHER)
            cpis = [lock_cpi(f, not retract)]
        f.run(3, label, payload, slot, writes, cpis, **meta)

    case('first back', True)
    case('partially funded', True, funded=1_000_000)
    case('prepaid read-only voter', True, funded=5_000_000, readonly=(0,))
    case('inactive ballot', True, empty=True, nonce=8)
    case('refresh', True, live=True, nonce=7, extra=True)
    case('read-only signer refresh', True, live=True, readonly=(0,))
    case('back carries', True, total_w=MAX64, support_w=MAX64)
    case('principal max', True, principal=MAX64, total=0, support=0)
    case('retract borrows', True, retract=True, live=True, weight=2**64+30,
         total_w=2**66+5, support_w=2**65+10)
    case('retract without nonce', True, retract=True, live=True, payload=b'\x03\x02')
    case('retract post-seal', True, retract=True, live=True, executed=True, slot=REFUND, nonce=9)
    case('nonce max minus one', True, live=True, nonce=MAX64-1)
    case('zero principal', principal=0)
    case('back closed', slot=END)
    case('sealed', executed=True)
    case('unsigned', unsigned=True)
    case('missing program', missing=True)
    case('ballot PDA', substitute=(2, OTHER))
    case('position PDA', substitute=(4, OTHER))
    case('pool key', substitute=(5, OTHER))
    case('subledger key', substitute=(7, OTHER))
    case('retract absent ballot', retract=True)
    case('retract inactive ballot', retract=True, empty=True)
    case('stale retract', live=True, nonce=7, payload=b'\x03\x02'+u64(6))
    case('missing nonce', live=True, nonce=7, payload=b'\x03\x02')
    case('changed principal', payload=b'\x03\x01'+u64(0)+u64(59))
    # These fail before ballot creation. A matching final balance alone
    # cannot distinguish an early rejection from a rolled-back allocation.
    for name, offset in [('cfg', 0), ('pv', 0), ('pv', 8), ('pool', 0),
                         ('pos', 0), ('pos', 8), ('pos', 40)]:
        case(f'first backing {name} field {offset}', mutate=(name, offset))
    for name in ('cfg', 'pv', 'pos', 'pool'):
        case(f'first backing {name} owner', foreign=name)
    case('stale first nonce', payload=b'\x03\x01'+u64(1)+u64(60))
    case('late lock failure', live=True, failed_cpi=True)
    case('late unlock failure', live=True, retract=True, failed_cpi=True)
    for payload in (b'', b'\x01', b'\x00'+bytes(16), b'\x01'+bytes(15),
                    b'\x01'+bytes(17), b'\x02\x00', b'\x02'+bytes(9)):
        case(f'malformed {payload.hex()}', live=True, payload=b'\x03'+payload)
    for field in ('total', 'support', 'total_w', 'support_w'):
        case(field+' underflow', live=True, retract=True, **{field: 19})
        case(field+' overflow', **{field: MAX128 if field.endswith('_w') else MAX64})
    for retract in (False, True):
        case(f'nonce overflow retract={retract}', live=True, nonce=MAX64, retract=retract)
    for name, size, offsets in [('cfg', 264, [0, 104]), ('pv', 112, [0, 8]),
                                ('ballot', 120, [0, 8, 40]), ('pos', 97, [7, 8, 71]), ('pool', 88, [7])]:
        case(name+' owner', live=True, foreign=name)
        case(name+' short', live=True, trim=(name, size-1))
        for offset in offsets:
            case(f'{name} binding {offset}', live=True, mutate=(name, offset))
    legacy_retract(runner)


def legacy_retract(runner):
    def case(size, label, ok=False, *, mint_only=False, payload=b'\x03\x02', wrong_bump=False,
             wrong_size=False, cleared=False, wrong_vote=False, **meta):
        f = Fixture(runner, legacy=size, mint_only=mint_only)
        f.change(f.pos, 97, 1)
        end, length = (88, 112) if size == 232 else (96, 120)
        target = OTHER if wrong_vote else f.pv
        ballot = b'GVBALOT1' + bytes(f.user) + bytes(target) + bytes(range(72, length))
        expected = ballot[:40] + bytes(end-40) + ballot[end:]
        if wrong_bump:
            f.change(f.cfg, 224 if size == 232 else 232, f.bump ^ 1)
        if wrong_size:
            ballot += b'\x00'
        f.state[f.ballot] = account(expected if cleared else ballot, VOTE)
        writes = {f.ballot: account(expected, VOTE), f.pos: account(edit(f.data(f.pos), 97, 0), SUB)}
        f.run(3, f'legacy {size} {label}', payload, REFUND, writes if ok else None,
              [lock_cpi(f, 0)] if ok else None, **meta)

    for size in (232, 240, 248):
        case(size, 'unlock', True, readonly=(0, 1, 3))
        case(size, 'mint-only authority', size == 232, mint_only=True)
        case(size, 'bump', wrong_bump=True)
        case(size, 'ballot length', wrong_size=True)
        case(size, 'cleared', cleared=True)
        case(size, 'wrong target', wrong_vote=True)
        case(size, 'nonce supplied', payload=b'\x03\x02'+u64(0))
        case(size, 'back', payload=b'\x03\x01'+u64(0)+u64(60))


def seal_cpi(f):
    return DIST, b'\x03', [f.cfg, f.dc, f.dp]


def seal_writes(f, slot):
    cfg = f.data(f.cfg)[:257] + b'\x01' + bytes(6) + f.data(f.cfg)[264:]
    pv = edit(f.data(f.pv)[:109], 96, 1) + bytes(3) + f.data(f.pv)[112:]
    dc = edit(f.data(f.dc), 120, bytes(f.dp)+u64(slot))
    dp = edit(f.data(f.dp), 96, 1)
    return {f.cfg: account(cfg, VOTE, f.state[f.cfg].lamports),
            f.pv: account(pv, VOTE, f.state[f.pv].lamports),
            f.dc: account(dc, DIST), f.dp: account(dp, DIST)}


def schedule_cases(case):
    case('before end', slot=END-1)
    case('zero window', window=0)
    case('oversize window', window=DELAY+1)
    case('refund slot overflow', start=MAX64-DELAY, slot=MAX64)
    for offset in [0, 240, 248, 256, 264]:
        case(f'pool schedule {offset}', mutate=('pool', offset))


def trigger(runner):
    def case(label, ok=False, *, slot=END, start=START, window=WINDOW, payload=b'\x04',
             total=60, support=31, outstanding=100, cached=19, flags=(0, 0), executed=False,
             mutate=None, trim=None, foreign=None, seal_failure=False, extended=False, **meta):
        f = Fixture(runner, start=start, window=window)
        # Deliberately misleading weight mirrors and cached principal.
        tally(f, total, support, MAX128, 0)
        f.change(f.cfg, 224, u64(cached))
        f.change(f.cfg, 257, bytes(flags))
        f.change(f.pv, 96, executed)
        f.change(f.pool, 80, u64(outstanding))
        f.change(f.cfg, 259, 0xa5)
        f.change(f.pv, 109, 0x5a)
        if extended:
            for key in (f.pv, f.cfg):
                f.put(key, f.data(key)+b'\xef')
        f.corrupt(mutate, trim, foreign)
        f.run(4, label, payload, slot, seal_writes(f, slot) if ok else None,
              [seal_cpi(f)] if ok or seal_failure else [], **meta)

    case('at end', True)
    case('last trigger slot', True, slot=REFUND-1)
    case('maximum window', True, window=DELAY)
    case('high slot', True, start=2**40, slot=2**40+DELAY)
    case('single unit', True, total=1, support=1, outstanding=1, cached=MAX64)
    case('u64 principal widths', True, total=MAX64, support=2**63, outstanding=MAX64)
    case('strict majorities', True, total=51, support=26)
    case('extended accounts', True, extended=True, extra=True)
    case('quorum tie', total=50)
    case('majority tie', support=30)
    case('minority', support=29)
    case('stale cache', outstanding=121)
    case('full width tie', total=MAX64-1, support=2**63-1, outstanding=MAX64)
    case('refund boundary', slot=REFUND)
    case('signed cranker', unsigned=True)
    case('trailing data', payload=b'\x04\x00')
    case('missing account', missing=True)
    case('executed proposal', executed=True)
    for flags in [(0, 1), (1, 0), (1, 1), (2, 0), (0, 2)]:
        case(f'flags {flags}', flags=flags)
    for i in (3, 4, 5, 6):
        case(f'account binding {i}', substitute=(i, OTHER))
    for name, size in [('cfg', 264), ('pv', 112), ('pool', 272), ('dp', 96)]:
        case(name+' short', trim=(name, size-1))
        case(name+' owner', foreign=name, seal_failure=name == 'dp')
    for name, offset in [('cfg', 233), ('pv', 8), ('pv', 40), ('dp', 84), ('dp', 95)]:
        case(f'{name} field {offset}', mutate=(name, offset))
    # Genesis has written its flags when the Distribution program rejects.
    for name, offset in [('dc', 72), ('dc', 120), ('dp', 8)]:
        case(f'seal rollback {name} {offset}', mutate=(name, offset), seal_failure=True)
    schedule_cases(case)


def retire(runner):
    def case(label, ok=False, *, slot=REFUND, start=START, window=WINDOW, payload=b'\x07',
             flags=(0, 0), executed=False, ballot='live', support=40, total=70, weight=20,
             principal=20, total_w=70, support_w=40, nonce=8, mutate=None, trim=None,
             foreign=None, **meta):
        f = Fixture(runner, start=start, window=window)
        tally(f, total, support, total_w, support_w)
        f.change(f.cfg, 257, bytes(flags))
        f.change(f.pv, 96, executed)
        f.change(f.cfg, 263, 0xaa)
        f.change(f.pv, 111, 0xbb)
        live = ballot == 'live'
        if ballot != 'absent':
            b = ballot_bytes(f, live, weight if live else 0, principal if live else 0, nonce)
            f.state[f.ballot] = account(edit(b, 119, 0xcc), VOTE)
        f.corrupt(mutate, trim, foreign)
        writes = None
        if ok:
            # An executed proposal counts only when referenced by a live ballot.
            sealed = flags[0] or (live and executed)
            cfg = f.data(f.cfg)[:257] + bytes([sealed, not sealed]) + bytes(5)
            writes = {f.cfg: account(cfg, VOTE)}
            if live:
                cfg = edit(cfg, 200, u64(total-principal) + wide(total_w-weight))
                pv = edit(f.data(f.pv)[:109], 72, wide(support_w-weight)+u64(support-principal))
                writes.update({f.cfg: account(cfg, VOTE), f.pv: account(pv+bytes(3), VOTE),
                               f.ballot: account(ballot_bytes(f, False, 0, 0, nonce), VOTE)})
        f.run(7, label, payload, slot, writes, [], **meta)

    case('live ballot at refund boundary', True)
    case('live losing ballot after seal', True, slot=END, flags=(1, 0))
    case('legacy winning proposal', True, slot=END, executed=True)
    case('legacy evidence supersedes refund flag', True, flags=(0, 1), executed=True)
    case('nonce retained', True, nonce=MAX64, flags=(0, 1))
    case('wide borrow', True, total_w=2**67+1, support_w=2**66+2, weight=2**65+3)
    case('maximum principal', True, principal=MAX64, total=MAX64, support=MAX64)
    case('nonvoter', True, ballot='absent', readonly=(3, 4))
    case('absent ballot after seal', True, ballot='absent', slot=END, flags=(1, 0))
    case('inactive ballot and ignored proposal', True, ballot='inactive', foreign='pv', readonly=(3, 4))
    case('inactive ballot cannot prove execution', ballot='inactive', executed=True, slot=END)
    case('inactive ballot after fallback', True, ballot='inactive', flags=(0, 1))
    case('early refund', slot=REFUND-1)
    case('unsigned pool', unsigned=True)
    case('trailing data', payload=b'\x07\xff')
    case('missing account', missing=True)
    case('extra account', extra=True)
    case('empty ballot wrong program', ballot='absent', foreign='ballot')
    for i in (1, 3, 4):
        case(f'read-only live role {i}', readonly=(i,))
    for i in (2, 3, 4):
        case(f'wrong role {i}', substitute=(i, OTHER))
    for flags in [(1, 1), (0, 2), (2, 0)]:
        case(f'flags {flags}', flags=flags)
    for field in ('total', 'support', 'total_w', 'support_w'):
        case(field+' underflow', **{field: 19})
    for name, size, offsets in [('cfg', 264, [7, 8, 136, 232, 233]),
                                ('pv', 112, [7, 8, 40]), ('pool', 272, []),
                                ('ballot', 120, [7, 8, 40])]:
        case(name+' owner', foreign=name)
        case(name+' short', trim=(name, size-1))
        for offset in offsets:
            case(f'{name} binding {offset}', mutate=(name, offset))
    schedule_cases(case)


def lifecycle(runner, sealed):
    """No account resets between init, registration, votes, seal or fallback and return."""
    market = public(93 if sealed else 94)
    f = Fixture(runner, market=market)
    holding = addr(ATA, f.pool, TOKEN, COLLATERAL)
    owner_ata = addr(ATA, f.user, TOKEN, COLLATERAL)
    authority = addr(ENGINE, b'vault', market)
    # Preload the exact v16 fields read by percolator-accounting. The market
    # is resolved, has one slot, zero portfolios, and a complete insurance loss.
    # No Percolator or token transfer CPI is expected on a zero payout.
    slab = pack('<QHB', 0x5045524356313600, 16, 1).ljust(SIZE, b'\x00')
    for offset in (498, 745, 1058):  # max_market_slots, asset_slot_capacity, mode
        slab = edit(slab, offset, 1)
    f.state[market] = account(edit(slab, 1246, f.pool), ENGINE, 30_000_000)
    for key, owner in [(holding, f.pool), (owner_ata, f.user), (VAULT, authority)]:
        data = bytes(COLLATERAL) + bytes(owner) + bytes(44) + b'\x01' + bytes(56)
        f.state[key] = account(data, TOKEN)
    f.change(f.pool, 80, u64(60))
    f.change(f.pool, 192, wide(60_000_000))
    f.change(f.pos, 104, wide(60_000_000))

    def step(tag, label, payload, slot, writes, cpis):
        f.run(tag, label, payload, slot, writes, cpis, chained=tag != 0)
        f.state.update(writes or {})

    proposal = f.data(f.pv)
    f.state[f.pv] = account(lamports=0)
    step(0, 'chain init', b'\x00'+f.schedule, START-1, *f.create(f.cfg, f.data(f.cfg)))
    step(2, 'chain register', b'\x02', START, *f.create(f.pv, proposal))
    back = b'\x03\x01' + u64(0) + u64(60)
    writes, calls = f.create(f.ballot, ballot_bytes(f, True, 60, 60, 0))
    tally(f, 60, 60, 60, 60)
    f.change(f.cfg, 224, u64(60))
    f.change(f.pos, 97, 1)
    writes.update({key: f.state[key] for key in (f.cfg, f.pv, f.pos)})
    step(3, 'chain back', back, START+1, writes, calls+[lock_cpi(f, True)])
    f.change(f.ballot, 96, u64(1))
    step(3, 'chain refresh', back, END-1, {f.ballot: f.state[f.ballot]}, [lock_cpi(f, True)])
    step(3, 'chain stale retract', b'\x03\x02'+u64(0), END-1, None, [])
    if sealed:
        step(4, 'chain seal', b'\x04', END, seal_writes(f, END), [seal_cpi(f)])
        step(4, 'chain reseal', b'\x04', END, None, [])

    # Real Subledger tag 12 invokes Genesis Vote tag 7 with the pool PDA.
    roles = [a(f.user), a(f.pool, 'w'), a(f.pos, 'w'), a(owner_ata, 'w'), a(holding, 'w'),
             a(market, 'w'), a(VAULT, 'w'), a(authority), a(ENGINE), a(TOKEN),
             a(f.cfg, 'w'), a(f.ballot, 'w'), a(f.pv, 'w'), a(VOTE)]
    call = [(VOTE, b'\x07', [f.pool, f.cfg, f.user, f.ballot, f.pv])]
    if not sealed:
        runner.send(7, 'chain early return', REFUND-1, b'\x0c', roles, None, None, call, program=SUB)
    slot = END if sealed else REFUND
    tally(f, 0, 0, 0, 0)
    f.change(f.cfg, 258, not sealed)
    f.put(f.ballot, ballot_bytes(f, False, 0, 0, 1))
    f.change(f.pool, 80, u64(0))
    f.change(f.pool, 192, wide(0))
    f.change(f.pos, 72, u64(0)+u64(60)+b'\x01')
    # Terminal return slot is stored as slot + 1 in five bytes, zero means absent.
    f.change(f.pos, 97, b'\x00\x01'+(slot+1).to_bytes(5, 'little')+wide(0))
    writes = {key: f.state[key] for key in (f.pool, f.pos, f.cfg, f.ballot, f.pv)}
    runner.send(7, 'chain return', slot, b'\x0c', roles, None, writes, call, program=SUB)
    if not sealed:
        step(4, 'chain seal after return', b'\x04', slot, None, [])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('directory', type=Path, help='directory with Rust Genesis Vote, Subledger and Distribution ELFs')
    cli.add_argument('--tag', type=int, choices=NAMES)
    cli.add_argument('--lean', type=Path, default=ROOT/'build'/'GenesisVote.so')
    cli.add_argument('--lean-distribution', type=Path, help='alternate Distribution ELF for the Lean bank only')
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument('--reference-only', action='store_true')
    mode.add_argument('--lean-only', action='store_true')
    args = cli.parse_args()
    if args.reference_only and args.lean_distribution:
        cli.error('--lean-distribution requires a Lean bank')
    programs = {}
    if not args.lean_only:
        programs['Rust'] = read(args.directory/'genesis_vote_program.so')
    if not args.reference_only:
        programs['Lean'] = read(args.lean)
    runner = Runner(programs, args.directory, args.lean_distribution)
    for tag, func in [(0, initialization), (2, registration), (3, voting), (4, trigger), (7, retire)]:
        if args.tag is None or args.tag == tag:
            func(runner)
            rows = runner.rows[tag]
            print(f'PASS  Genesis {NAMES[tag]} (tag {tag}) {"/".join(programs)} {len(rows)} signed cases, '
                  f'{sum(rows)} accepted, {len(rows)-sum(rows)} rejected, accounts and rollback checked')
    if args.tag is None:
        before = sum(map(len, runner.rows.values()))
        lifecycle(runner, sealed=True)
        lifecycle(runner, sealed=False)
        total = sum(map(len, runner.rows.values()))
        accepted = sum(map(sum, runner.rows.values()))
        print(f'PASS  Genesis sealed and fallback lifecycles, {total-before} signed transactions, '
              'including Rust Subledger CPI to Genesis Vote for terminal retirement')
        print(f'PASS  Genesis {"/".join(programs)} {total} total, '
              f'{accepted} accepted, {total-accepted} rejected, CPI traces checked')


if __name__ == '__main__':
    main()
