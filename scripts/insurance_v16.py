"""Signed, account-by-account v16 insurance replay with disposable keys."""
import argparse
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack_from

from bridge import (Account, Instruction, Keypair, Pubkey, SYS, TOKEN, a, addr,
                    check, create, fresh_vm, send, set_time)
from market_v16 import ENGINE, SIZE, init
from replay_sbf import ROOT
from subledger_sbf import put

SUB = Pubkey.from_string('Sub1edger1111111111111111111111111111111111')
VOTE = Pubkey.from_string('GenesisVote11111111111111111111111111111111')
ATA = Pubkey.from_string('ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL')
START, WINDOW, DELAY = 9999, 100, 200
DEADLINE = START + WINDOW
CAPITAL = 100000
LARGE = (1 << 45) + 123  # At par, LARGE * 1_000_000 shares needs more than 64 bits.


def u64(x):
    return pack('<Q', x)


def amount(vm, key):
    return unpack_from('<Q', vm.get_account(key).data, 64)[0]


def wide(data, offset):
    return int.from_bytes(data[offset:offset+16], 'little')


def mint_key(vm, payer):
    mint = Keypair()
    create(vm, payer, mint, 82, TOKEN)
    init_mint = bytes([20, 6]) + bytes(payer.pubkey()) + bytes(1)
    send(vm, payer, Instruction(TOKEN, init_mint, [a(mint.pubkey(), 'w')]),
         'initialize SPL mint', verbose=False)
    return mint.pubkey()


def token(vm, mint, owner):
    # Canonical ATA address, initialized SPL Token account fixture with zero balance.
    key = addr(ATA, owner, TOKEN, mint)
    put(vm, key, bytes(mint) + bytes(owner) + bytes(44) + bytes([1]) + bytes(56), TOKEN)
    return key


def fund(vm, payer, mint, owner, units):
    vm.set_account(owner, Account(10_000_000, b'', SYS))
    account = token(vm, mint, owner)
    roles = [a(mint, 'w'), a(account, 'w'), a(payer.pubkey(), 's')]
    send(vm, payer, Instruction(TOKEN, bytes([7]) + u64(units), roles),
         'mint disposable collateral', verbose=False)
    return account


def initialize_market(vm, payer, market, mint):
    send(vm, payer, Instruction(ENGINE, init(1000),
         [a(payer.pubkey(), 's'), a(market, 'w'), a(mint)]), 'initialize Rust v16 market',
         verbose=False)


class Fixture:
    """Setup calls the original Rust programs, prior to either replay."""

    def __init__(self, engine, rust, policy=0):
        vm, payer = fresh_vm()
        set_time(vm, START-1, 2300)
        vm.add_program(ENGINE, engine)
        vm.add_program(SUB, rust)
        self.engine = engine
        mint, coin = mint_key(vm, payer), mint_key(vm, payer)
        market = Keypair()
        create(vm, payer, market, SIZE, ENGINE)
        self.market = market.pubkey()
        self.mint = mint
        self.empty_market = vm.get_account(self.market)
        admin = payer.pubkey()
        initialize_market(vm, payer, self.market, mint)
        self.authority = addr(ENGINE, b'vault', self.market)
        self.vault = token(vm, mint, self.authority)
        self.pool = addr(SUB, b'subledger_pool', mint, u64(0), self.market, ENGINE,
                         coin, bytes([policy]), bytes(1), u64(WINDOW), u64(START), u64(DELAY))
        vote = addr(VOTE, b'gv_config', coin, self.pool, u64(DELAY), u64(START))
        data = pack('<BQBQQQ', 3, 0, policy, WINDOW, START, DELAY)
        roles = [a(admin, 'sw'), a(mint), a(self.pool, 'w'), a(self.vault), a(self.market),
                 a(ENGINE), a(SYS), a(vote), a(coin)]
        self.creator = payer
        self.before_setup = {k: vm.get_account(k) for k in (admin, mint, coin, self.vault, self.market)}
        self.initialize = Instruction(SUB, data, roles)
        send(vm, payer, self.initialize, 'initialize Rust insurance pool')
        raw = vm.get_account(self.pool).data
        check(len(raw) == 272 and raw[240:272] == pack('<4Q', DEADLINE, WINDOW, START, DELAY),
              'incorrect deposit schedule')
        roles = [a(admin, 's'), a(self.pool), a(self.market, 'w'), a(ENGINE)]
        self.accept = Instruction(SUB, bytes([7]), roles)
        send(vm, payer, self.accept, 'grant pool custody', require_cpi=ENGINE)
        data = vm.get_account(self.market).data
        check(all(data[i:i+32] == bytes(self.pool) for i in (1214, 1246, 1558)),
              'asset 0 insurance authority, operator or admin was not rotated')
        self.holding = token(vm, mint, self.pool)
        self.owners = [Keypair(), Keypair()]
        self.positions, self.tokens = [], []
        for pair in self.owners:
            owner = pair.pubkey()
            pos = addr(SUB, b'subledger_position', self.pool, owner)
            put(vm, pos, b'SUBPOS01' + bytes(self.pool) + bytes(owner) + bytes(48), SUB)
            self.positions.append(pos)
            self.tokens.append(fund(vm, payer, mint, owner, CAPITAL))
        self.keys = [self.pool, self.market, self.holding, self.vault, mint, coin,
                     *self.positions, *self.tokens, *(x.pubkey() for x in self.owners)]
        self.snapshot = {k: vm.get_account(k) for k in self.keys}
        self.fees = vm.get_account(admin)

    def bank(self, binary, fresh=False):
        vm, _ = fresh_vm()
        vm.add_program(ENGINE, self.engine)
        vm.add_program(SUB, binary)
        # Use the same fee payer in both banks and exclude its transaction fees
        # from rollback checks. The position's owner pays any new account rent.
        vm.set_account(self.creator.pubkey(), self.fees)
        for key, state in self.snapshot.items():
            if not (fresh and key == self.positions[0]):
                vm.set_account(key, state)
        return vm, self.creator

    def instruction(self, who, tag, value, slot=None):
        metas = [a(self.owners[who].pubkey(), 'sw'), a(self.pool, 'w'), a(self.positions[who], 'w'),
                 a(self.tokens[who], 'w'), a(self.holding, 'w'), a(self.market, 'w'), a(self.vault, 'w')]
        metas += [a(ENGINE), a(TOKEN), a(SYS)] if tag == 4 else [a(self.authority), a(ENGINE), a(TOKEN)]
        return Instruction(SUB, bytes([tag]) + u64(value) + (b'' if slot is None else u64(slot)), metas)


def setup_bank(f, binary, continuous):
    vm, _ = fresh_vm()
    set_time(vm, START-1, 2300)
    vm.add_program(ENGINE, f.engine)
    vm.add_program(SUB, binary)
    for key, account in f.before_setup.items():
        vm.set_account(key, f.empty_market if continuous and key == f.market else account)
    if continuous:
        initialize_market(vm, f.creator, f.market, f.mint)
        check(vm.get_account(f.market) == f.before_setup[f.market], 'different starting market')
    keys = [f.pool, *f.before_setup]
    records = []

    def execute(label, ix, reject=False, cpi=None):
        before = [vm.get_account(key) for key in keys]
        meta = send(vm, f.creator, ix, label, refuse=reject, require_cpi=cpi, verbose=False)
        after = [vm.get_account(key) for key in keys]
        if reject:
            # Only the fee payer can lose lamports on a rejected transaction.
            check(before[0] == after[0] and before[2:] == after[2:], label + ': rollback')
        elif cpi == ENGINE:
            check(meta.logs().count(f'Program {ENGINE} invoke [2]') == 3, 'expected three role changes')
        records.append((label, START-1, reject, ix, before, after))

    if not continuous:
        roles = f.initialize.accounts
        roles[7] = a(f.owners[0].pubkey())
        execute('wrong Genesis vote authority', Instruction(SUB, f.initialize.data, roles), True)
        invalid = pack('<BQBQQQ', 3, 0, 0, 0, START, DELAY)
        execute('zero deposit window', Instruction(SUB, invalid, f.initialize.accounts), True)
    execute('create insurance pool', f.initialize, cpi=SYS)
    check(vm.get_account(f.pool) == f.snapshot[f.pool], 'wrong populated pool')
    if not continuous:
        execute('no duplicate pool', f.initialize, True)
    execute('accept custody', f.accept, cpi=ENGINE)
    check(vm.get_account(f.market) == f.snapshot[f.market], 'wrong v16 authority state')
    if not continuous:
        execute('old admin cannot repeat rotation', f.accept, True)
    return vm, records


def setup_replay(f, binary):
    return setup_bank(f, binary, False)[1]


def replay(f, binary, scenario):
    if scenario == 'setup':
        return setup_replay(f, binary)
    funds = [CAPITAL, CAPITAL]
    if scenario == 'continuous':
        vm, records = setup_bank(f, binary, True)
        payer = f.creator
        funds[0] = LARGE
        check(token(vm, f.mint, f.pool) == f.holding, 'wrong transit account')
        for i, pair in enumerate(f.owners):
            check(vm.get_account(f.positions[i]) is None, 'position already present')
            check(fund(vm, payer, f.mint, pair.pubkey(), funds[i]) == f.tokens[i], 'wrong owner account')
    else:
        vm, payer = f.bank(binary, fresh=scenario == 'fresh')
        records = []
    principal, withdrawn, last = [0, 0], [0, 0], [0, 0]

    def balances():
        total = sum(principal)
        raw = vm.get_account(f.pool).data
        check(raw[80:88] == u64(total) and wide(raw, 192) == total * 1_000_000,
              'unexpected principal or total shares')
        check(amount(vm, f.holding) == 0 and amount(vm, f.vault) == total,
              'transit or vault balance')
        slab = vm.get_account(f.market).data
        check(all(wide(slab, i) == total for i in (749, 765, 925)),
              'v16 vault, insurance or aggregate remaining did not track principal')
        check(wide(slab, 2201) == total//2 and wide(slab, 2217) == total-total//2
              and wide(slab, 2233) == wide(slab, 2249) == 0, 'long/short split')
        for i, key in enumerate(f.positions):
            check(amount(vm, f.tokens[i]) == funds[i] - principal[i], 'wrong owner token balance')
            pos = vm.get_account(key)
            if scenario == 'continuous' and not last[i]:
                check(pos is None, 'position created before owner deposited')
                continue
            check(pos is not None and pos.owner == SUB and len(pos.data) == 120, 'position account')
            expected = (b'SUBPOS01' + bytes(f.pool) + bytes(f.owners[i].pubkey())
                        + pack('<QQBQ', principal[i], withdrawn[i], int(last[i] and not principal[i]), last[i])
                        + bytes(7) + (principal[i] * 1_000_000).to_bytes(16, 'little'))
            check(pos.data == expected, 'wrong position state')

    def execute(label, slot, who, tag, qty, witness=None, *, reject=False, signed=True,
                destination=None, require_token=False):
        set_time(vm, slot, 2300 + slot - START)
        ix = f.instruction(who, tag, qty, witness)
        metas = ix.accounts
        if not signed:
            metas[0] = a(f.owners[who].pubkey(), 'w')
        if destination is not None:
            metas[3] = a(f.tokens[destination], 'w')
        ix = Instruction(SUB, ix.data, metas)
        before = [vm.get_account(k) for k in f.keys]
        signers = [f.owners[who]] if signed else []
        meta = send(vm, payer, ix, label, *signers, refuse=reject, verbose=False,
                    require_cpi=TOKEN if require_token else (None if reject else ENGINE))
        after = [vm.get_account(k) for k in f.keys]
        if reject:
            check(before == after, label + ': rejection changed state')
        else:
            logs = meta.logs()
            check(f'Program {TOKEN} invoke [2]' in logs and f'Program {TOKEN} invoke [3]' in logs,
                  label + ': missing SPL transfer')
            if tag == 4:
                principal[who] += qty
                last[who] = slot
            else:
                principal[who] -= qty
                withdrawn[who] += qty
            balances()
        records.append((label, slot, reject, ix, before, after))

    if scenario == 'continuous':
        execute('deposit beyond u64 shares', START, 0, 4, LARGE)
        check(wide(vm.get_account(f.positions[0]).data, 104) > 2**64, 'upper share word unused')
        execute('second new position', START+1, 1, 4, 1001)
        execute('partial redemption', START+2, 0, 5, 5)
        execute('second owner leaves', START+3, 1, 5, 1001)
        execute('first owner closes after deposit deadline', DEADLINE, 0, 13, LARGE-5, START)
    elif scenario == 'single':
        execute('even deposit', 10000, 0, 4, 200)
        execute('long-only one-atom debit', 10001, 0, 5, 1)
        execute('tag 5 full remaining exit', 10002, 0, 5, 199)
        execute('already withdrawn', 10002, 0, 5, 1, reject=True)
        execute('no re-entry on spent position', 10003, 0, 4, 1, reject=True)
    elif scenario == 'fresh':
        execute('short source rolls back new PDA', 10000, 0, 4, CAPITAL+1, reject=True,
                require_token=True)
        execute('create fresh position', 10000, 0, 4, 73)
        execute('redeem fresh position', 10001, 0, 13, 73, 10000)
    else:
        execute('window not open', START-1, 0, 4, 1, reject=True)
        execute('zero deposit', START, 0, 4, 0, reject=True)
        execute('missing deposit signature', START, 0, 4, 1, reject=True, signed=False)
        execute('insufficient SPL funds', START, 0, 4, CAPITAL+1, reject=True, require_token=True)
        execute('first open slot', START, 0, 4, 101)
        execute('top-up resets tenure', 10000, 0, 4, 1)
        execute('outdated tenure', 10000, 0, 13, 102, START, reject=True)
        execute('outdated principal', 10000, 0, 13, 101, 10000, reject=True)
        execute('last open slot', DEADLINE-1, 1, 4, 43)
        execute('window closed', DEADLINE, 1, 4, 1, reject=True)
        execute('zero exit', DEADLINE, 0, 5, 0, reject=True)
        execute('insufficient principal', DEADLINE, 0, 5, 103, reject=True)
        execute('missing exit signature', DEADLINE, 0, 5, 5, reject=True, signed=False)
        execute('other owner destination', DEADLINE, 0, 5, 5, reject=True, destination=1)
        # Seed only the vote lock bit to test its effect on the exit path.
        original = vm.get_account(f.positions[0])
        locked = bytearray(original.data)
        locked[97] = 1
        put(vm, f.positions[0], locked, SUB)
        execute('vote-locked exit', DEADLINE, 0, 5, 5, reject=True)
        vm.set_account(f.positions[0], original)
        execute('partial exit with long recredit', DEADLINE, 0, 5, 5)
        execute('witnessed full exit', DEADLINE+1, 1, 13, 43, DEADLINE-1)
        execute('last owner exit', DEADLINE+2, 0, 5, 97)
    check(principal == [0, 0] and amount(vm, f.vault) == 0, 'scenario did not clear')
    return records


def read(path):
    binary = path.read_bytes()
    print(f'{path.name}  {len(binary)} bytes  sha256={sha256(binary).hexdigest()}')
    return binary


def scope_checks(f, binary):
    """These Lean-only cases use synthetic account edits to exercise scope limits."""
    cases = [
        ('inconsistent insurance high', f.market, 765, 101),
        ('inconsistent insurance low', f.market, 765, 99),
        ('reserved insurance', f.market, 909, 1),
        ('open interest', f.market, 1911, 1),
        ('pending loss', f.market, 2265, 1),
        ('future generation', f.positions[0], 99, 1),
        ('supply below current shares', f.pool, 195, 0),
        ('shares above supply', f.positions[0], 104, 1),
    ]
    vm, payer = f.bank(binary)
    set_time(vm, START, 2300)
    send(vm, payer, f.instruction(0, 4, 100), 'deposit for scope checks',
         f.owners[0], require_cpi=ENGINE, verbose=False)
    for label, key, offset, value in cases:
        original = vm.get_account(key)
        data = bytearray(original.data)
        check(data[offset] != value, 'scope fixture unchanged')
        data[offset] = value
        vm.set_account(key, Account(original.lamports, bytes(data), original.owner,
                                    original.executable, original.rent_epoch))
        before = [vm.get_account(k) for k in f.keys]
        for tag in (4, 5):
            meta = send(vm, payer, f.instruction(0, tag, 10), label, f.owners[0],
                        refuse=True, verbose=False)
            check(not any('invoke [2]' in line for line in meta.logs()), label + ': unexpected CPI')
            check(before == [vm.get_account(k) for k in f.keys], label + ': unexpected write')
        vm.set_account(key, original)
    send(vm, payer, f.instruction(0, 5, 100), 'exit after restored fixture',
         f.owners[0], require_cpi=ENGINE, verbose=False)
    check(amount(vm, f.vault) == 0 and amount(vm, f.tokens[0]) == CAPITAL, 'clean exit')
    print(f'PASS  Lean-only scope checks: {2*len(cases)} refusals before CPI, restored state exits')


def run(directory, reference_only, fresh, setup, continuous):
    engine = read(directory/'percolator_prog.so')
    rust = read(directory/'subledger_program.so')
    lean = None if reference_only else read(ROOT/'build'/'InsurancePool.so')
    fixture = Fixture(engine, rust)
    scenarios = (['setup'] if setup else []) + ['single', 'two owners'] + (['fresh'] if fresh else [])
    if continuous:
        scenarios.append('continuous')
    for scenario in scenarios:
        expected = replay(fixture, rust, scenario)
        if lean is not None:
            actual = replay(fixture, lean, scenario)
            check(len(actual) == len(expected), 'record count mismatch')
            for x, y in zip(expected, actual):
                check(x == y, f'{scenario} differs at {x[0]}')
        status = 'Rust only' if reference_only else 'matching Lean and Rust'
        outcome = 'pool in custody' if scenario == 'setup' else 'owners whole, zero outstanding'
        if scenario == 'continuous':
            outcome += f', peak owner shares {LARGE * 1_000_000}'
        print(f'PASS  {scenario}: {len(expected)} {status} records, '
              f'refused {sum(row[2] for row in expected)}, {outcome}')
    if lean is not None:
        scope_checks(fixture, lean)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('directory', type=Path, help='Rust v16 and subledger ELF directory')
    cli.add_argument('--reference-only', action='store_true', help='test the Rust baseline alone')
    cli.add_argument('--fresh', action='store_true', help='also test creation of a new position')
    cli.add_argument('--setup', action='store_true', help='also replay pool creation and custody')
    cli.add_argument('--continuous', action='store_true', help='also run setup to final exit in one bank')
    args = cli.parse_args()
    run(args.directory, args.reference_only, args.fresh, args.setup, args.continuous)
