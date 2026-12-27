"""Decision-market replacement of the Percolator Incentives governance producer.

Each ballot starts with fresh test liquidity and the pinned v0.6.0 programs.
Only Incentives accounts and the original receipt cross to the veto bank.
The bank boundary is explicit. No live DAO, RPC, tokens or private wallet.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack_from

from solders.system_program import transfer, TransferParams

from bootstrap import provide
from bridge import (ASSETS, INC, RPROG, SYS, Instruction, Keypair, Pubkey, a, action_fixture,
                    addr, check, create_vote, execute, fresh_vm, getkey, load, public, read,
                    read_fixture, reject, send, setup_inc, weight_ix)
from settlement import settle


def receipt_key(f, number):
    return addr(getkey(f, 'program'), b'gvrp', f['dao'], pack('<Q', number))


def bind_output(f, key):
    t = bytearray(f['transactionData'])
    t[159:191] = bytes(key)
    f.update(output=bytes(key), transactionData=bytes(t))


def dispatch_fixture(vm, subject, binaries):
    # Unlike action_fixture, the typed producer derives and initializes its
    # own receipt after the DAO is selected and before Squads stores the vote.
    f = read_fixture()
    f['target'] = bytes(subject)
    vm.add_program(getkey(f, 'squadsOwner'), binaries('squads'))
    vm.add_program(getkey(f, 'program'), binaries('DecisionGov'))
    return f


def init_ix(f, payer, number):
    data = bytes([4]) + f['dao'] + pack('<Q', number)
    metas = [a(payer, 'sw'), a(receipt_key(f, number), 'w'), a(SYS)]
    return Instruction(getkey(f, 'program'), data, metas)


def initialize_receipt(vm, payer, f, number, sponsor=None):
    source = sponsor or payer
    ix = init_ix(f, source.pubkey(), number)
    key = ix.accounts[1].pubkey
    bind_output(f, key)
    before = vm.get_balance(key) or 0
    funds = vm.get_balance(source.pubkey())
    minimum = vm.minimum_balance_for_rent_exemption(144)
    signers = [source] if sponsor else []
    send(vm, payer, ix, f'Initialize receipt {number}', *signers, require_cpi=SYS)
    out = vm.get_account(key)
    check(out.owner == ix.program_id and out.data == bytes(144) and not out.executable,
          'initial receipt bytes or owner')
    check(out.lamports == max(before, minimum), 'receipt rent or prefunding changed')
    if sponsor:
        check(funds - vm.get_balance(source.pubkey()) == out.lamports - before,
              'charged sponsor more than the missing rent')
    return key


def initialization_tests(binaries):
    vm, payer = fresh_vm()
    f = dispatch_fixture(vm, Pubkey.default(), binaries)
    # The fee payer differs from the rent sponsor, so rollback includes every
    # instruction account and missing signer/writable flags are meaningful.
    sponsor = Keypair()
    owner = sponsor.pubkey()
    program = getkey(f, 'program')
    existing = {}

    def fund(key, amount):
        ix = transfer(TransferParams(from_pubkey=payer.pubkey(), to_pubkey=key, lamports=amount))
        send(vm, payer, ix, 'signed prefunding transfer', verbose=False)
        check(vm.get_balance(key) == amount, 'incorrect prefunding')

    def refuse(label, ix, signed=True):
        keys = [m.pubkey for m in ix.accounts]
        before = [vm.get_account(k) for k in keys]
        signers = [sponsor] if signed else []
        meta = send(vm, payer, ix, label, *signers, refuse=True, verbose=False)
        check(before == [vm.get_account(k) for k in keys], label + ': initialization wrote state')
        check(not any('invoke [2]' in line for line in meta.logs()), label + ': unexpected CPI')

    fund(owner, 20_000_000)
    blank = init_ix(f, owner, 1)
    for n in (0, 1 << 32, (1 << 64)-1):
        refuse('proposal number out of range', init_ix(f, owner, n))
    refuse('empty realm', init_ix({**f, 'dao': bytes(32)}, owner, 1))
    for data in (blank.data[:-1], blank.data+b'X', bytes([5])+blank.data[1:]):
        refuse('invalid initialization data', Instruction(program, data, blank.accounts))
    for index, meta in [(0, a(owner, 'w')), (0, a(owner, 's')),
                        (1, a(receipt_key(f, 1))), (1, a(receipt_key(f, 2), 'w')),
                        (1, a(receipt_key({**f, 'dao': bytes([9])*32}, 1), 'w')),
                        (2, a(getkey(f, 'squadsOwner')))]:
        accounts = blank.accounts
        accounts[index] = meta
        refuse('invalid initialization account', Instruction(program, blank.data, accounts),
               signed=accounts[0].is_signer)
    refuse('missing system program', Instruction(program, blank.data, blank.accounts[:2]))
    for number, advance in [(1, 0), (2, vm.minimum_balance_for_rent_exemption(0)),
                            (0xffffffff, vm.minimum_balance_for_rent_exemption(144)+17)]:
        key = receipt_key(f, number)
        check(vm.get_account(key) is None and key not in existing, 'receipt alias')
        if advance:
            fund(key, advance)
            ix = init_ix(f, owner, number)
            refuse('unsigned prefunding', Instruction(program, ix.data, [a(owner, 'w'), *ix.accounts[1:]]),
                   signed=False)
        initialize_receipt(vm, payer, f, number, sponsor)
        existing[key] = vm.get_account(key)
        refuse('reinitialization', init_ix(f, owner, number))
        check(all(vm.get_account(k) == state for k, state in existing.items()),
              'unrelated proposal changed')
    print('PASS  signed initialization, two prefunding amounts, proposal bounds and rollback')


def commit(f, raw):
    t = bytearray(f['transactionData'][:334])
    f['ixData'] = raw
    f['transactionData'] = bytes(t) + pack('<I', len(raw)) + raw + bytes(4)


def decide(vm, payer, f, number, passed, *, refuse_publication=False):
    executor = Keypair()
    ms = create_vote(vm, payer, f, executor)
    settle(vm, f, executor.pubkey(), payer, passed, run_launch=True, provide=provide,
           run_trades=True, number=number)
    execute(vm, payer, f, ms, executor, refuse=not passed or refuse_publication, require_cpi=passed)
    if passed and not refuse_publication:
        execute(vm, payer, f, ms, executor, refuse=True, require_cpi=False)


def second_ballot(f):
    # A different Squads transaction (43) and Futarchy proposal (8).
    g = dict(f)
    owner = getkey(f, 'squadsOwner')
    t = bytearray(f['transactionData'])
    base = [b'multisig', bytes(t[8:40]), b'transaction', pack('<Q', 43)]
    tx, tb = Pubkey.find_program_address(base, owner)
    sq, _ = Pubkey.find_program_address(base + [b'proposal'], owner)
    eph, eb = Pubkey.find_program_address([b'multisig', bytes(tx), b'ephemeral_signer', bytes(1)], owner)
    market = addr(getkey(f, 'metaOwner'), b'proposal', sq)
    g.update(transaction=bytes(tx), squads=bytes(sq), ephemeral=bytes(eph), futarchy=bytes(market))
    t[72:81] = pack('<QB', 43, tb)
    t[87] = eb
    t[127:159] = bytes(eph)
    t[223:319] = bytes(market) + bytes(sq) + bytes(tx)
    g['transactionData'] = bytes(t)
    commit(g, bytes([3]) + f['output'] + pack('<QQ', 7, 20000))
    return g


def apply(vm, payer, f, key, op, target, reward):
    prop = getkey(f, 'output')
    mark = addr(INC, b'inca', key, prop)
    p = payer.pubkey()
    if op == 0:
        ix = Instruction(INC, bytes([9]), [a(key,'w'), a(prop), a(p,'sw'), a(SYS), a(target,'w'), a(reward)])
    elif op == 1:
        ix = weight_ix(payer, key, f)[0]
    else:
        ix = Instruction(INC, bytes([4]), [a(key,'w'), a(prop), a(mark,'w'), a(p,'sw'), a(SYS)])
    return ix


def veto_ix(payer, f, key, op, target):
    metas = [a(key,'w'), a(getkey(f,'output'))]
    if op != 2:
        metas.append(a(target,'w'))
    if op == 0:
        metas.append(a(payer.pubkey(),'w'))
    return Instruction(INC, bytes([(11, 10, 8)[op]]), metas)


def programs(profile, dispatch):
    if profile is None:
        return load
    expected = {
        'DecisionGov': 'da30ca8c5ac71c42b56bdca45c2a80e6b3bbb7bd4596f24271e0bd7788361d21',
        'incentives_module': 'c1397ca5a12c20f0c9e4d20a1bcaa9cb594a4979a4ce41258a5597d3675e8490',
    }

    def get(name):
        if name not in expected:
            return load(name)
        file = 'governance_module' if name == 'DecisionGov' else name
        data = (profile / (file+'.so')).read_bytes()
        if dispatch:
            check(sha256(data).hexdigest()==expected[name], 'unexpected dispatch program '+file)
        else:
            check(data==load(name), 'unexpected pinned program '+file)
        return data
    return get


def exercise(op, passed, binaries=load, *, dispatch=False):
    vm, payer = fresh_vm()
    cfg = Keypair()
    key = cfg.pubkey()
    reward = public(95) if op == 0 else ASSETS[0]
    target = addr(INC, b'inct', key, reward)
    subject = (reward, target, Pubkey.default())[op]
    if dispatch:
        f = dispatch_fixture(vm, subject, binaries)
        initialize_receipt(vm, payer, f, 7)
    else:
        f = action_fixture(vm, payer, subject, gov_loader=binaries)
    value = 8000 if op == 2 else 500
    extra = bytes([1]) + bytes(RPROG) if op == 0 else b''
    commit(f, bytes([op]) + bytes(subject) + pack('<QQ', value, 20000) + extra)
    setup_inc(vm, payer, cfg, f, consumer_loader=binaries)
    prop = getkey(f, 'output')
    base_cfg = vm.get_account(key)
    base_target = vm.get_account(target)
    action = apply(vm, payer, f, key, op, target, reward)
    decide(vm, payer, f, 7, passed)
    if not passed:
        check(vm.get_account(prop).data == bytes(144), 'FAIL wrote a receipt')
        reject(vm, payer, action, 'Unpublished proposal refused by Incentives')
        return
    if dispatch:
        reject(vm, payer, init_ix(f, payer.pubkey(), 7), 'Cannot reset published receipt')
    send(vm, payer, action, f'Applied action {op} through Percolator op {action.data[0]}')
    reject(vm, payer, action, 'Repeated application refused')
    data = read(vm, key, b'INCG', 208)
    if op == 2:
        check(unpack_from('<QQ', data, 168) == (value, 22) and unpack_from('<Q', data, 192)[0] == 7,
              'rate schedule')
    else:
        t = read(vm, target, b'INCT', 168)
        check(t[8:72] == bytes(key) + bytes(reward), 'target binding')
        check(unpack_from('<4Q', t, 104) == (0 if op == 0 else 300, value, 22, 7), 'target schedule')
        if op == 0:
            check(t[4] == 1 and t[72:104] == bytes(RPROG), 'wrong reward kind or program')
        check(unpack_from('<3Q', data, 184) == ((3,0,7500) if op == 0 else (2,0,7200)), 'reserve')
    cancel = veto_ix(payer, f, key, op, target)
    reject(vm, payer, cancel, 'No veto without a second successful decision')

    for approve in (False, True):
        bank, _ = fresh_vm()
        for program, name in [(INC,'incentives_module'), (getkey(f,'program'),'DecisionGov'),
                              (getkey(f,'squadsOwner'),'squads')]:
            bank.add_program(program, binaries(name))
        for account in [payer.pubkey(), key, prop, target, addr(INC,b'inca',key,prop)]:
            original = vm.get_account(account)
            if original is not None:
                bank.set_account(account, original)
        g = second_ballot(f)
        decide(bank, payer, g, 8, approve)
        if not approve:
            check(bank.get_account(prop) == vm.get_account(prop), 'failed veto modified receipt')
            reject(bank, payer, cancel, 'FAIL preserves pending action')
            continue
        send(bank, payer, cancel, f'Percolator veto op {cancel.data[0]}')
        if dispatch:
            reject(bank, payer, init_ix(g, payer.pubkey(), 7), 'Cannot reset vetoed receipt')
        check(bank.get_account(key).data == base_cfg.data, 'veto did not restore config')
        if op == 0:
            check(not bank.get_balance(target), 'added target not retired')
        else:
            check(bank.get_account(target).data == base_target.data, 'veto did not restore target')
        reject(bank, payer, cancel, 'Repeated veto refused')
        reject(bank, payer, action, 'Vetoed proposal cannot apply again')
        print(f'PASS  action {op}, proposal 8 vetoed proposal 7, pending state restored')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--profile', type=Path)
    mode.add_argument('--dispatch', type=Path)
    args = parser.parse_args()
    binaries = programs(args.profile or args.dispatch, bool(args.dispatch))
    if args.dispatch:
        initialization_tests(binaries)
    for kind in (0, 1, 2):
        for outcome in (False, True):
            exercise(kind, outcome, binaries, dispatch=bool(args.dispatch))
    print('PASS  all three governance actions and all three veto paths in local banks')
