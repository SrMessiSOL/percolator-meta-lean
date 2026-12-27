"""Replay the signed Lean fixtures with the original Rust sBPF programs."""
import argparse
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from unittest.mock import patch

import bridge
from bridge import Keypair, check, fresh_vm
import market_v16 as market
import subledger_sbf as sub
import twap_sbf as twap

PROGRAMS = {'Subledger': 'subledger_program', 'Twap': 'twap_program',
            'Market': 'market_controller_program'}


def watched(suite, label, ix):
    if suite is market:
        # Exclude the direct engine control and the SPL mint setup.
        return [ix.accounts[3].pubkey] if ix.program_id == market.CONTROLLER else []
    if suite is sub:
        return ([ix.accounts[0].pubkey] if label == 'principal assertion'
                else [a.pubkey for a in ix.accounts[1:3]])
    if label in ('Squads executes TWAP', 'execution refused', 'ordinary signer refused', 'replay blocked'):
        return [twap.CONFIG, twap.BOOK]
    return []


def compare(suite, inputs, run, count):
    # The keys are shared only within one comparison, never serialized.
    payer = Keypair()
    keys = [Keypair() for _ in range(8)]

    def replay(rust):
        records = []

        def load(vm, key, name):
            if rust:
                vm.add_program(key, inputs[PROGRAMS[name]])
            else:
                lean_loader(vm, key, name)

        def observe(vm, signer, ix, label, *signers, **options):
            targets = watched(suite, label, ix)
            before = [vm.get_account(k) for k in targets]
            # send verifies signatures, success or rejection, and required CPIs.
            meta = bridge.send(vm, signer, ix, label, *signers, **options)
            if targets:
                after = [vm.get_account(k) for k in targets]
                records.append((label, options.get('refuse', False), ix, targets, before, after))
            return meta

        lean_loader = suite.load_program
        with (patch.object(bridge, 'Keypair', return_value=payer),
              patch.object(suite, 'Keypair', side_effect=iter(keys)),
              patch.object(suite, 'send', observe), patch.object(suite, 'load_program', load),
              redirect_stdout(StringIO())):
            run()
        return records

    lean = replay(False)
    rust = replay(True)
    check(len(lean) == len(rust) == count, f'{suite.__name__} unexpected record count')
    for i, (left, right) in enumerate(zip(lean, rust)):
        check(left == right, f'{suite.__name__} comparison {i} differs at {left[0]}')
    print(f'PASS  {suite.__name__} {count} matching records, {sum(x[1] for x in lean)} refusals')


def run(directory):
    inputs = {}
    for name in [*PROGRAMS.values(), 'percolator_prog']:
        data = (directory / (name + '.so')).read_bytes()
        print(f'{name}.so  {len(data)} bytes  sha256={sha256(data).hexdigest()}')
        inputs[name] = data

    def pools():
        vm, payer = fresh_vm()
        sub.load_program(vm, sub.SUB, 'Subledger')
        authority, holder = sub.Keypair(), sub.Keypair()
        sub.assertions(vm, payer, authority.pubkey())
        sub.locks(vm, payer, authority, holder)

    def setters():
        twap.traded_floor(True)
        twap.traded_floor(False)
        check(twap.focused() == 53, 'TWAP proposal count')

    payloads = market.lean_payloads()
    compare(market, inputs, lambda: market.run(inputs['percolator_prog'], payloads), 3)
    compare(sub, inputs, pools, 265)
    compare(twap, inputs, setters, 75)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, help='directory with the four Rust ELFs')
    run(parser.parse_args().directory)
