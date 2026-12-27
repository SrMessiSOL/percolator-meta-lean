"""Signed comparison of Lean InitMarket CPI with a direct Rust v16 call."""
import argparse
from hashlib import sha256
from pathlib import Path
from struct import pack
from subprocess import check_output

from bridge import (Instruction, Keypair, Pubkey, TOKEN, a, addr, check, create,
                    fresh_vm, send)
from market_sbf import CONTROLLER, GOV
from subledger_sbf import load_program

ENGINE = Pubkey.from_string('Perco1ator111111111111111111111111111111111')
# da64be6, market_account_len_for_capacity(1) including the 512-byte oracle.
SIZE = 16 + 448 + 726 + 512 + 1285


def u128(value):
    return value.to_bytes(16, 'little')


def init(price):
    # percolator-meta d1a147c twap-program/tests/chain.rs, one portfolio asset.
    body = (pack('<BH3Q', 0, 1, 0, 10, price) + u128(599) + u128(600)
            + pack('<5Q', 5000, 5000, 10000, 0, 0) + bytes(32)
            + pack('<7Q', 4900, 1, 0, 1, 1, 1, 1) + u128(10**16) + u128(0))
    check(len(body) == 219, 'wrong InitMarket instruction size')
    return body


def lean_payloads():
    source = Path(__file__).with_name('MarketV16.lean')
    rows = check_output(['lean', '-DwarningAsError=true', '--run', source], text=True).splitlines()
    check(len(rows) == 2, 'unexpected Lean fixture count')
    encoded = {price: bytes(map(int, row.split())) for price, row in zip((0, 1000), rows)}
    check(all(data == init(price) for price, data in encoded.items()), 'InitMarket encoding')
    print('PASS  Lean InitMarket encodes both 219-byte payloads')
    return encoded


def run(binary, encoded):
    print(f'percolator_prog.so  {len(binary)} bytes  sha256={sha256(binary).hexdigest()}')
    market, mint, direct = Keypair(), Keypair(), Keypair()
    key, collateral = market.pubkey(), mint.pubkey()
    controller = addr(CONTROLLER, b'market-controller', GOV, key, ENGINE)
    marker = addr(CONTROLLER, b'retired-market', ENGINE, key)

    def execute(via_lean):
        vm, payer = fresh_vm()
        vm.add_program(ENGINE, binary)
        if via_lean:
            load_program(vm, CONTROLLER, 'Market')
        create(vm, payer, mint, 82, TOKEN)
        # SPL Token InitializeMint2, six decimals, no freeze authority.
        mint_ix = Instruction(TOKEN, bytes([20, 6]) + bytes(GOV) + b'\0', [a(collateral, 'w')])
        send(vm, payer, mint_ix, 'initialize collateral mint')
        create(vm, payer, market, SIZE, ENGINE)
        authority = controller if via_lean else direct.pubkey()
        prefix = 'Lean CPI' if via_lean else 'direct'
        accounts = ([a(payer.pubkey(), 'sw'), a(GOV), a(controller), a(key, 'sw'),
                     a(collateral), a(ENGINE), a(marker)] if via_lean else
                    [a(authority, 's'), a(key, 'w'), a(collateral)])

        def invoke(label, price, reject):
            body = encoded[price] if via_lean else init(price)
            ix = Instruction(CONTROLLER if via_lean else ENGINE,
                             b'\x01' + body if via_lean else body, accounts)
            before = [vm.get_account(k) for k in (key, collateral, marker, authority)]
            send(vm, payer, ix, f'{prefix} {label}', market if via_lean else direct,
                 refuse=reject, require_cpi=ENGINE if via_lean else None)
            after = [vm.get_account(k) for k in (key, collateral, marker, authority)]
            check(before[1:] == after[1:], 'write outside the market')
            if reject:
                check(before[0] == after[0], 'rejection changed market state')
                return
            out = after[0]
            check(out.owner == ENGINE and out.lamports == before[0].lamports, 'market metadata')
            data = out.data
            check(len(data) == SIZE and data[:16] == pack('<QHB5x', 0x5045524356313600, 16, 1),
                  'invalid v16 market header')
            check(data[16:80] == bytes(authority) + bytes(collateral), 'authority or mint')
            check(data[464:496] == bytes(key), 'market group id')
            check(data.count(bytes(authority)) == 6, 'market and asset authorities')
            return data

        invoke('reject zero price', 0, True)
        result = invoke('initialize one-asset v16 market', 1000, False)
        invoke('reject second initialization', 1000, True)
        return result

    reference = execute(False)
    actual = execute(True)
    # The direct call needs an ordinary signer. The controller signs with its PDA.
    expected = reference.replace(bytes(direct.pubkey()), bytes(controller))
    check(expected == actual, 'v16 state differs beyond the six authority keys')
    print(f'PASS  {SIZE} market bytes match after substituting the six authority keys')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--program', type=Path, help='percolator_prog.so built from da64be6')
    mode.add_argument('--encoding-only', action='store_true', help='skip the external Rust engine')
    args = parser.parse_args()
    payloads = lean_payloads()
    if args.program:
        run(args.program.read_bytes(), payloads)
