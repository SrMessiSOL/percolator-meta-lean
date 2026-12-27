"""Check the dispatch consumer's program and DAO selection at initialization.

Generate one real local rate decision. Give an identical receipt to three
independent banks, each initialized through the original Incentives program.
Only the configured program and realm differ in the governance inputs.
"""
import argparse
from pathlib import Path
from struct import pack, unpack_from

from bridge import INC, Keypair, Pubkey, action_fixture, addr, check, fresh_vm, getkey, read, reject, send, set_time, setup_inc
from governance import apply, commit, decide, programs


def run(profile):
    binaries = programs(profile, True)
    source, payer = fresh_vm()
    f = action_fixture(source, payer, Pubkey.default(), gov_loader=binaries)
    commit(f, bytes([2]) + bytes(32) + pack('<QQ', 8000, 20000))
    decide(source, payer, f, 7, True)
    prop = getkey(f, 'output')
    receipt = source.get_account(prop)
    check(bytes(receipt.owner) == f['program'] and receipt.data[8:40] == f['dao'],
          'unexpected governance decision binding')
    for label, overrides in [('other program', {'program': bytes(Keypair().pubkey())}),
                             ('other DAO', {'dao': bytes(Keypair().pubkey())}),
                             ('matching program and DAO', {})]:
        vm, payer = fresh_vm()
        cfg = Keypair()
        key = cfg.pubkey()
        setup_inc(vm, payer, cfg, {**f, **overrides}, consumer_loader=binaries)
        vm.set_account(prop, receipt)
        set_time(vm, 12000, 3100)
        ix = apply(vm, payer, f, key, 2, None, None)
        marker = addr(INC, b'inca', key, prop)
        if overrides:
            reject(vm, payer, ix, 'refused ' + label)
            check(vm.get_account(marker) is None, 'unexpected application marker')
        else:
            send(vm, payer, ix, label)
            check(unpack_from('<QQ', read(vm, key, b'INCG', 208), 168) == (8000, 22),
                  'wrong pending rate')
            check(vm.get_account(marker) is not None, 'no application marker')
        check(vm.get_account(prop) == receipt, 'consumer changed the decision')
    print('PASS  signed rate decision required both the configured program and the configured DAO')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('profile', type=Path)
    run(cli.parse_args().profile)
