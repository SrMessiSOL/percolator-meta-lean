"""Compare two governance producers against the exact same Incentives ELF.

This is a local compatibility test, with no network access. The two producers
need separate realm configurations. They use the same consumer parameters
and rate proposal. Their trades, time windows and activation epochs differ.
"""
import argparse
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from struct import pack, unpack_from

from bridge import (Account, INC, SYS, TOKEN, Instruction, Keypair, Pubkey, a,
                    addr, check, create, fresh_vm, send, set_time, setup_inc)
from governance import exercise, programs
from replay_sbf import ROOT

# socialitehermit/percolator-futarchy at 3ad2b5ed73fb6839b7a4323e68b5a395ae4c4542.
# programs.json pins the producer. The wire format is in litesvm-tests/src/lib.rs.
FUTARCHY_SHA256 = 'd7cc78788c318fca32cfe70ef3434edc3fc12f055f5cf94e8c6c2531f8981e75'
RATE = 8000
PERIOD = 50
HURDLE = 500
SEED = 10_000_000


def native(elf, binaries, amounts, trade, approved):
    vm, payer = fresh_vm()
    lp = payer.pubkey()
    gov = Pubkey.new_unique()
    vm.add_program(gov, elf)

    def call(data, metas, *extra, fee_payer=payer):
        send(vm, fee_payer, Instruction(gov, data, metas), f'Futarchy {data[0]}',
             *extra, verbose=False)

    # Local fixtures for two classic SPL mints without freeze authority.
    # Neither mint has to be the reward mint controlled by Incentives.
    def spl(data):
        key = Pubkey.new_unique()
        vm.set_account(key, Account(vm.minimum_balance_for_rent_exemption(len(data)), data, TOKEN))
        return key

    def balance(mint, owner, amount):
        return spl(pack('<32s32sQ36xB56x', bytes(mint), bytes(owner), amount, 1))

    def mint():
        return spl(pack('<I32sQBB36x', 1, bytes(lp), 100_000_000, 6, 1))

    realm_signer = Keypair()
    realm = realm_signer.pubkey()
    create(vm, payer, realm_signer, 160, gov)
    base, quote = mint(), mint()
    vault = addr(gov, b'futv', realm)
    bv, qv = balance(base, vault, 0), balance(quote, vault, 0)
    call(pack('<BQQ', 0, PERIOD, HURDLE),
         [a(realm, 'sw'), a(base), a(quote), a(bv), a(qv), a(vault)], realm_signer)
    config = Keypair()
    cfg = config.pubkey()
    setup_inc(vm, payer, config, dict(program=bytes(gov), dao=bytes(realm), ixData=bytes([2])),
              consumer_loader=binaries)

    proposal = Keypair()
    prop = proposal.pubkey()
    create(vm, payer, proposal, 144, gov)
    call(pack('<BBBQ64x', 1, 2, 0, RATE), [a(realm, 'w'), a(prop, 'sw'), a(base)], proposal)
    market = addr(gov, b'futm', realm, prop)
    call(bytes([2]), [a(realm), a(prop), a(market, 'w'), a(lp, 'sw'), a(SYS)])
    for op, amount, asset, dest in [(3, amounts[0], base, bv), (4, amounts[1], quote, qv)]:
        if amount:
            source = balance(asset, lp, amount)
            call(pack('<BQ', op, amount), [a(realm), a(market, 'w'), a(lp, 's'),
                 a(source, 'w'), a(asset), a(dest, 'w'), a(TOKEN)])
    if trade:
        trader = Keypair()
        owner = trader.pubkey()
        vm.set_account(owner, Account(50_000_000, b'', SYS))
        pos = addr(gov, b'futp', market, owner)
        source = balance(quote, owner, 5_000_000)
        call(bytes([5]), [a(market), a(pos, 'w'), a(owner, 'sw'), a(SYS)], fee_payer=trader)
        call(pack('<BQ', 7, 5_000_000), [a(realm), a(market, 'w'), a(pos, 'w'),
             a(owner, 's'), a(source, 'w'), a(quote), a(qv, 'w'), a(TOKEN)], fee_payer=trader)
        set_time(vm, 10_010, 2310)
        call(pack('<BBQ', 10, 1, trade), [a(market, 'w'), a(pos, 'w'), a(owner, 's')],
             fee_payer=trader)
    set_time(vm, 10_000 + PERIOD, 2350)
    call(bytes([12]), [a(realm), a(prop, 'w'), a(market, 'w')])
    receipt = vm.get_account(prop)
    check(receipt.owner == gov and len(receipt.data) == 144 and receipt.data[:4] == b'GVRP',
          'unexpected proposal format')
    check(vm.get_account(market).data[4] == (1 if approved else 2), 'market outcome')
    check(receipt.data[4] == int(approved) and receipt.data[5] == 2, 'SetRate result')
    check(unpack_from('<Q', receipt.data, 112)[0] == RATE, 'rate value')
    before = vm.get_account(cfg)
    marker = addr(INC, b'inca', cfg, prop)
    apply = Instruction(INC, bytes([4]), [a(cfg, 'w'), a(prop), a(marker, 'w'), a(lp, 'sw'), a(SYS)])
    send(vm, payer, apply, 'ApplyRate', refuse=not approved, verbose=False)
    after = vm.get_account(cfg)
    if approved:
        check(unpack_from('<QQ', after.data, 168) == (RATE, 2), 'native pending rate and epoch')
    else:
        check(after == before and vm.get_account(marker) is None, 'failed proposal changed state')


def compare(path):
    elf = path.read_bytes()
    check(sha256(elf).hexdigest() == FUTARCHY_SHA256, 'unexpected futarchy program')
    binaries = programs(ROOT / 'build' / 'dispatch-profile', True)
    print('Incentives SHA-256', sha256(binaries('incentives_module')).hexdigest())
    print('Futarchy SHA-256', FUTARCHY_SHA256)
    print('Adapter SHA-256', sha256(binaries('DecisionGov')).hexdigest())
    cases = [
        ('buy PASS', (SEED, SEED), 4_000_000, True),
        ('equal prices', (SEED, SEED), 0, False),
        ('one raw unit each, no trades', (1, 1), 0, False),
        ('base only', (SEED, 0), 0, False),
        ('quote only', (0, SEED), 0, False),
        ('unfunded', (0, 0), 0, False),
    ]
    for label, amounts, trade, approved in cases:
        with redirect_stdout(StringIO()):
            native(elf, binaries, amounts, trade, approved)
        print('PASS  Futarchy', label, '->', '8000 bps pending' if approved else 'no rate change')
    for passed in (True, False):
        with redirect_stdout(StringIO()):
            exercise(2, passed, binaries, dispatch=True)
        print('PASS  MetaDAO', 'PASS -> 8000 bps pending, then veto tested' if passed
              else 'FAIL -> no rate change')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', type=Path, help='Path to the pinned futarchy_gov.so')
    compare(parser.parse_args().elf)
