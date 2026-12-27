"""Compare both producers on common calls, then test dispatch receipt identity.

LiteSVM sigverify is off so the two signer flags normally supplied by Squads
can be varied independently. The signed market and consumer tests are in
governance.py. This checks outcomes and account bytes, not numeric errors.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from struct import pack

from solders.transaction_status import (InstructionErrorFieldless as Err,
                                        TransactionErrorInstructionError)

from governance import bind_output, commit, receipt_key, second_ballot
from replay_sbf import (Account, AccountMeta, BALANCE, FailedTransactionMetadata,
                        Instruction, LiteSVM, Message, NAMES, PAYER, PROPOSAL, Pubkey,
                        ROOT, SLOT, Transaction, check, read_fixture, replace_byte)

DEADLINE = 20_000
REWARD_PROGRAM = bytes([93])*32
ZERO = bytes(32)


def action(op, value=500, deadline=DEADLINE, kind=1, number=7):
    f = read_fixture()
    bind_output(f, receipt_key(f, number))
    f['futarchyData'] = f['futarchyData'][:8] + pack('<I', number) + f['futarchyData'][12:]
    subject = ZERO if op == 2 else f['target']
    payload = bytes([op]) + subject + pack('<QQ', value, deadline)
    if op == 0:
        payload += bytes([kind]) + REWARD_PROGRAM
    commit(f, payload)
    receipt = PROPOSAL.pack(b'GVRP', 1, op, kind if op == 0 else 0, 0, f['dao'], number, subject,
                            REWARD_PROGRAM if op == 0 else ZERO, value, SLOT, 0, 0)
    return f, receipt


def veto(f):
    # The signed suite normally lets Squads and Futarchy write these fields.
    g = second_ballot(f)
    sq = Pubkey.from_bytes(f['squadsOwner'])
    s = bytearray(g['squadsData'])
    t = g['transactionData']
    s[40:48] = t[72:80]
    _, s[57] = Pubkey.find_program_address(
        [b'multisig', t[8:40], b'transaction', t[72:80], b'proposal'], sq)
    p = bytearray(g['futarchyData'])
    p[8:12] = pack('<I', 8)
    p[186:218] = g['squads']
    _, p[149] = Pubkey.find_program_address([b'proposal', g['squads']],
                                           Pubkey.from_bytes(f['metaOwner']))
    g.update(squadsData=bytes(s), futarchyData=bytes(p))
    return g


def flip(f, field, index):
    raw = f[field]
    return {**f, field: replace_byte(raw, index, raw[index] ^ 1)}


def committed(f, index, value):
    g = f.copy()
    commit(g, replace_byte(f['ixData'], index, value))
    return g


def bank(path, program):
    data = path.read_bytes()
    print(f'{path.name}  {len(data)} bytes  sha256={sha256(data).hexdigest()}')
    vm = LiteSVM().with_sigverify(False).with_transaction_history(0)
    vm.add_program(program, data)
    vm.set_account(PAYER, Account(100_000_000, b'', Pubkey.default()))
    vm.warp_to_slot(SLOT)
    return vm


def run(candidate):
    program = Pubkey.from_bytes(read_fixture()['program'])
    banks = [bank(ROOT/'build'/'DecisionGov.so', program), bank(candidate, program)]
    total = accepted = direct = direct_accepted = 0

    def case(label, f, *, expect=None, output=bytes(144), wrong_owner=None,
             unsigned=None, readonly=False, shape=None, repeat=False,
             typed=False, retain=False, protect=()):
        nonlocal total, accepted, direct, direct_accepted
        keys = {name: Pubkey.from_bytes(f[name]) for name in NAMES}
        owners = [ZERO, ZERO, f['metaOwner'], f['squadsOwner'], f['squadsOwner'], f['program']]
        data = [b'', b'', f['futarchyData'], f['squadsData'], f['transactionData'], output]
        metas = [AccountMeta(keys[n], n in ('vault', 'ephemeral') and n != unsigned,
                             n == 'vault' or (n == 'output' and not readonly)) for n in NAMES]
        if shape == 'short':
            metas.pop()
        if shape == 'extra':
            metas.append(AccountMeta(Pubkey.default(), False, False))
        if shape == 'duplicate':
            metas[1] = metas[0]
        ix = Instruction(program, f['ixData'], metas)
        observations = []
        for vm in banks[1:] if typed else banks:
            protected = [vm.get_account(k) for k in protect]
            check(all(k not in keys.values() and state is not None
                      for k, state in zip(protect, protected)), label + ': uninitialized control')
            if not repeat:
                for n, owner, raw in zip(NAMES, owners, data, strict=True):
                    if retain and n == 'output':
                        check(vm.get_account(keys[n]).data == output, label + ': wrong prior state')
                        continue
                    key = Pubkey.default() if n == wrong_owner else Pubkey.from_bytes(owner)
                    vm.set_account(keys[n], Account(BALANCE, raw, key, False, 42))
            before = [vm.get_account(k) for k in keys.values()]
            msg = Message.new_with_blockhash([ix], PAYER, vm.latest_blockhash())
            result = vm.send_transaction(Transaction.new_unsigned(msg))
            failed = isinstance(result, FailedTransactionMetadata)
            meta = result.meta() if failed else result
            check(f'Program {program} invoke [1]' in meta.logs(), label + ': adapter not reached')
            check(failed == (expect is None), f'{label}: unexpected outcome {result}')
            if failed:
                error = result.err()
                check(isinstance(error, TransactionErrorInstructionError) and error.err not in (
                    Err.ComputationalBudgetExceeded, Err.ProgramFailedToComplete, Err.InvalidError,
                    Err.ReadonlyDataModified, Err.ExternalAccountDataModified, Err.CallDepth,
                ), f'{label}: runtime fault instead of rejection {error}')
            after = [vm.get_account(k) for k in keys.values()]
            desired = before.copy()
            if expect is not None:
                desired[-1] = Account(BALANCE, expect, program, False, before[-1].rent_epoch)
            check(after == desired, label + ': unexpected write or receipt')
            check(protected == [vm.get_account(k) for k in protect], label + ': changed other receipt')
            observations.append((failed, before, after))
        if typed:
            direct += 1
            direct_accepted += int(expect is not None)
            return
        check(observations[0] == observations[1], label + ': different bank observations')
        total += 1
        accepted += int(expect is not None)

    for op, name in enumerate(('target', 'weight', 'rate')):
        start = total
        f, receipt = action(op)
        case('publish', f, expect=receipt)
        case('publication replay', f, repeat=True)
        for value in (0, 10_000, 10_001):
            item, expected = action(op, value, SLOT+1)
            case('value boundary', item, expect=expected if value <= 10_000 else None)
        for deadline in (SLOT, SLOT-1):
            case('late decision', action(op, deadline=deadline)[0])
        for signer in ('vault', 'ephemeral'):
            case('missing '+signer, f, unsigned=signer)
        case('readonly output', f, readonly=True)
        for shape in ('short', 'extra', 'duplicate'):
            case(shape, f, shape=shape)
        for account in ('output', 'futarchy', 'squads', 'transaction'):
            case('wrong owner '+account, f, wrong_owner=account)
        for account, length in [('futarchyData', 353), ('futarchyData', 355),
                                ('squadsData', 101), ('transactionData', len(f['transactionData'])-1),
                                ('transactionData', len(f['transactionData'])+1)]:
            case('size '+account, {**f, account: (f[account]+b'X')[:length]})
        for size in (143, 145):
            case('receipt size', f, output=bytes(size))
        for account in NAMES:
            case('account key '+account, flip(f, account, 0))
        for field, indices in [
            ('futarchyData', (0, 52, 117, 149, 186)),
            ('squadsData', (0, 8, 40, 48, 57, 58, 62, 94, 98)),
            ('transactionData', (0, 8, 72, 80, 81, 82, 83, 87, 88, 89, 90, 91, 95,
                                 127, 159, 191, 223, 255, 287, 319, 323, 324, 328, 332, 333,
                                 334, 338, 339, 371, 379, -2)),
            ('ixData', (0, 1, 33, 41, 48)),
        ]:
            for index in indices:
                case(f'{field} byte {index}', flip(f, field, index))
        case('empty proposal number', {**f, 'futarchyData': replace_byte(f['futarchyData'], 8, 0)})
        case('missing instruction byte', {**f, 'ixData': f['ixData'][:-1]})
        case('trailing instruction byte', {**f, 'ixData': f['ixData']+b'X'})
        if op == 0:
            for kind in (0, 2, 3):
                item, expected = action(op, kind=kind)
                case('reward kind', item, expect=expected if kind <= 2 else None)
            for offset in (49, 50, 81):
                case('uncommitted reward data', flip(f, 'ixData', offset))
        if op == 2:
            for offset in (1, 9, 17, 25):
                case('nonempty rate target', committed(f, offset, 1))
            case('unknown action', committed(f, 0, 4))
        g = veto(f)
        revoked = replace_byte(receipt, 4, 2)
        case('later veto', g, output=receipt, expect=revoked)
        case('veto replay', g, repeat=True)
        case('unpublished veto', g)
        for offset, value in [(0, 0), (4, 0), (5, 3), (8, receipt[8] ^ 1), (40, 0), (40, 6)]:
            case('invalid veto receipt', g, output=replace_byte(receipt, offset, value))
        for offset, value in [(1, g['ixData'][1] ^ 1), (33, 6)]:
            case('different veto reference', committed(g, offset, value), output=receipt)
        late = g.copy()
        commit(late, g['ixData'][:41] + pack('<Q', SLOT))
        case('late veto', late, output=receipt)
        for number in (6, 7):
            case('veto not later', {**g, 'futarchyData': replace_byte(g['futarchyData'], 8, number)},
                 output=receipt)
        case('failed veto decision', flip(g, 'futarchyData', 52), output=receipt)
        case('unsigned veto', g, output=receipt, unsigned='ephemeral')
        print(f'PASS  {name} and veto: {total-start} matching records')
    print(f'PASS  {total} direct records, {accepted} accepted, {total-accepted} rejected with rollback')

    # These stateful cases keep the prior receipt intact. Rebind *all* keys,
    # including the instruction stored by Squads, to isolate PDA validation.
    for op in range(3):
        f, receipt = action(op)
        key = receipt_key(f, 7)
        case('canonical publication', f, typed=True, expect=receipt)
        alternate = f.copy()
        bind_output(alternate, Pubkey.from_bytes(bytes([0x8d])*32))
        case('fully rebound second publication', alternate, typed=True, protect=(key,))
        case('fully rebound veto on a copy', veto(alternate), typed=True,
             output=receipt, protect=(key,))
        wrong_number = f.copy()
        bind_output(wrong_number, receipt_key(f, 8))
        case('publish under a different proposal number', wrong_number, typed=True, protect=(key,))
        case('use veto decision number as receipt seed', veto(wrong_number), typed=True,
             output=receipt, protect=(key,))
        case('replace prior action', action((op+1) % 3)[0], typed=True, retain=True, output=receipt)
        revoked = replace_byte(receipt, 4, 2)
        case('revoke original receipt', veto(f), typed=True, retain=True,
             output=receipt, expect=revoked)
        case('repeat canonical veto', veto(f), typed=True, retain=True, output=revoked)
        case('republish after veto', f, typed=True, retain=True, output=revoked)
        case('replace action after veto', action((op+1) % 3)[0], typed=True,
             retain=True, output=revoked)

    protected = []
    for number in (1, 2, 0xffffffff):
        f, receipt = action(2, number=number)
        case('different decision in the same DAO', f, typed=True, protect=protected, expect=receipt)
        case('single-use decision', f, typed=True, retain=True, output=receipt, protect=protected)
        protected.append(receipt_key(f, number))
    print(f'PASS  {direct} dispatch-only records, {direct_accepted} accepted, '
          f'{direct-direct_accepted} rejected with rollback')

    # Mirror vetoReadBack on the compiled adapter. Only byte 4 may change.
    start = direct
    for op in range(3):
        f, receipt = action(op)
        ballot = veto(f)
        for pad in range(256):
            prior = replace_byte(receipt, 7, pad)
            case(f'veto op {op}, pad {pad}', ballot, output=prior,
                 expect=replace_byte(prior, 4, 2), typed=True)
    print(f'PASS  {direct-start} vetoes preserved all other bytes across all padding values')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('candidate', type=Path, help='path to governance_module.so')
    run(cli.parse_args().candidate)
