"""Check the dispatch consumer's program and DAO selection at initialization.

Generate two signed rate decisions in separate local markets. Bring the
receipts to a single bank running the original Incentives program.
"""
import argparse
from pathlib import Path
from struct import pack, unpack_from

from bridge import INC, Keypair, Pubkey, action_fixture, addr, check, fresh_vm, getkey, read, reject, send, set_time, setup_inc
from governance import apply, commit, decide, dispatch_fixture, initialize_receipt, programs, receipt_key


def bind_dao(f, creator):
    """Derive the accounts for the same transaction index under another DAO."""
    meta, sq = getkey(f, 'metaOwner'), getkey(f, 'squadsOwner')
    dao = addr(meta, b'dao', creator, pack('<Q', 1))
    ms = addr(sq, b'multisig', b'multisig', dao)
    t = bytearray(f['transactionData'])
    base = [b'multisig', bytes(ms), b'transaction', bytes(t[72:80])]
    tx, tb = Pubkey.find_program_address(base, sq)
    approval = addr(sq, *base, b'proposal')
    market = addr(meta, b'proposal', approval)
    vault, vb = Pubkey.find_program_address([b'multisig', bytes(ms), b'vault', bytes(1)], sq)
    eph, eb = Pubkey.find_program_address([b'multisig', bytes(tx), b'ephemeral_signer', bytes(1)], sq)
    t[8:40] = bytes(ms)
    t[80], t[82], t[87] = tb, vb, eb
    t[95:159] = bytes(vault) + bytes(eph)
    t[223:319] = bytes(market) + bytes(approval) + bytes(tx)
    f.update(daoCreator=creator, dao=bytes(dao), vault=bytes(vault), ephemeral=bytes(eph),
             transaction=bytes(tx), squads=bytes(approval), futarchy=bytes(market),
             transactionData=bytes(t))


def decision(binaries, rate, creator=None):
    source, payer = fresh_vm()
    f = dispatch_fixture(source, Pubkey.default(), binaries)
    if creator is not None:
        bind_dao(f, creator)
    initialize_receipt(source, payer, f, 7)
    commit(f, bytes([2]) + bytes(32) + pack('<QQ', rate, 20000))
    decide(source, payer, f, 7, True)
    prop = getkey(f, 'output')
    receipt = source.get_account(prop)
    check(prop == receipt_key(f, 7) and bytes(receipt.owner) == f['program']
          and receipt.data[8:40] == f['dao'] and receipt.data[40:48] == pack('<Q', 7),
          'unexpected governance decision binding')
    return f, receipt, rate


def reject_other_address(binaries, original):
    # Rebuild the same decision in a fresh bank. The legacy fixture creates
    # a real, program-owned 144-byte account and commits it in every location.
    # Squads must reach the adapter, then roll back the whole invocation.
    prior, receipt, _ = original
    vm, payer = fresh_vm()
    f = action_fixture(vm, payer, Pubkey.default(), gov_loader=binaries)
    key = receipt_key(f, 7)
    other = getkey(f, 'output')
    check(key == getkey(prior, 'output') and key != other, 'expected a second output address')
    vm.set_account(key, receipt)
    blank = vm.get_account(other)
    check(blank.data == bytes(144) and bytes(blank.owner) == f['program'], 'wrong control account')
    commit(f, prior['ixData'])
    decide(vm, payer, f, 7, True, refuse_publication=True)
    check(vm.get_account(key) == receipt and vm.get_account(other) == blank,
          'second output changed a decision')
    print('PASS  signed PASS reached the adapter and rolled back at the second receipt address')


def run(profile):
    binaries = programs(profile, True)
    first = decision(binaries, 8000)
    reject_other_address(binaries, first)
    second = decision(binaries, 6500, bytes([33]) * 32)
    check(first[0]['program'] == second[0]['program'] and first[0]['dao'] != second[0]['dao'],
          'expected two DAOs under the same adapter')
    check(first[0]['output'] != second[0]['output'], 'same proposal number aliased across DAOs')
    vm, payer = fresh_vm()
    configs = []
    for f, receipt, _ in (first, second):
        cfg = Keypair()
        setup_inc(vm, payer, cfg, f, consumer_loader=binaries)
        configs.append(cfg.pubkey())
        vm.set_account(getkey(f, 'output'), receipt)
    other = Keypair()
    setup_inc(vm, payer, other, {**first[0], 'program': bytes(Keypair().pubkey())},
              consumer_loader=binaries)
    set_time(vm, 12000, 3100)

    def attempt(key, ballot, label, refuse):
        f, receipt, rate = ballot
        prop = getkey(f, 'output')
        ix = apply(vm, payer, f, key, 2, None, None)
        marker = addr(INC, b'inca', key, prop)
        if refuse:
            reject(vm, payer, ix, 'refused ' + label)
            check(vm.get_account(marker) is None, 'unexpected application marker')
        else:
            send(vm, payer, ix, label)
            check(unpack_from('<QQ', read(vm, key, b'INCG', 208), 168) == (rate, 22),
                  'wrong pending rate')
            check(vm.get_account(marker) is not None, 'no application marker')
        check(vm.get_account(prop) == receipt, 'consumer changed the decision')
    attempt(other.pubkey(), first, 'other program', True)
    attempt(configs[0], second, 'DAO B decision on A', True)
    attempt(configs[1], first, 'DAO A decision on B', True)
    attempt(configs[0], first, 'DAO A on A', False)
    attempt(configs[1], second, 'DAO B on B', False)
    rates = [unpack_from('<QQ', read(vm, k, b'INCG', 208), 168) for k in configs]
    check(rates == [(8000, 22), (6500, 22)], 'pending rates were not independent')
    print('PASS  one adapter, two DAOs, independent rates and both cross-DAO decisions refused')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('profile', type=Path)
    run(cli.parse_args().profile)
