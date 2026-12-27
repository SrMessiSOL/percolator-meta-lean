"""Compare signed v16 insurance transactions after synthetic losses or yield.

The market changes between instructions are *fixtures*, not trades. Both banks
begin with the same Rust-created market. Only the subledger program differs.
"""

import argparse
from pathlib import Path

from insurance_v16 import (
    Account, ENGINE, Fixture, Instruction, LARGE, ROOT, START, TOKEN, a, amount,
    check, read, send, set_time, setup_bank, u64, wide,
)


def uint(data, offset, size=8):
    return int.from_bytes(data[offset:offset+size], 'little')


def adjust(vm, key, width, changes):
    account = vm.get_account(key)
    data = bytearray(account.data)
    for offset, delta in changes.items():
        value = uint(data, offset, width) + delta
        data[offset:offset+width] = value.to_bytes(width, 'little')
    vm.set_account(key, Account(account.lamports, bytes(data), account.owner,
                                account.executable, account.rent_epoch))


def balances(f, vm):
    vault = amount(vm, f.vault)
    slab = vm.get_account(f.market).data
    domains = [wide(slab, i) - wide(slab, i+32) for i in (2201, 2217)]
    check(min(domains) >= 0 and sum(domains) == vault, 'domain budgets minus spending')
    check(all(wide(slab, i) == vault for i in (749, 765, 925)), 'v16 global counters')
    check(amount(vm, f.holding) == 0, 'nonempty transit account')
    check(sum(amount(vm, k) for k in f.tokens) + vault == uint(vm.get_account(f.mint).data, 36),
          'collateral supply mismatch')
    pool = vm.get_account(f.pool).data
    principal = sum(uint(vm.get_account(k).data, 72) for k in f.positions)
    check(uint(pool, 80) == principal, 'principal ledger mismatch')
    return vault


def replay(f, binary, case):
    vm, payer = f.bank(binary)
    records, payouts = [], [0, 0]
    policy = vm.get_account(f.pool).data[88]

    def change(long, short):
        # Synthetic net change from a settled market. Book losses as spent
        # budget and gains as new budget. Adjust vault and mint supply together.
        delta = long + short
        adjust(vm, f.market, 16, {
            749: delta, 765: delta, 925: delta,
            2201: max(0, long), 2217: max(0, short),
            2233: max(0, -long), 2249: max(0, -short),
        })
        adjust(vm, f.vault, 8, {64: delta})
        adjust(vm, f.mint, 8, {36: delta})
        balances(f, vm)

    def execute(label, who, tag, qty, paid=0, *, reject=False):
        slot = START + len(records)
        set_time(vm, slot, 2300 + slot - START)
        key = f.positions[who]
        pos = vm.get_account(key).data
        ix = f.instruction(who, tag, qty, uint(pos, 89) if tag == 13 else None)
        before = [vm.get_account(k) for k in f.keys]
        wallet = amount(vm, f.tokens[who])
        vault = balances(f, vm)
        meta = send(vm, payer, ix, label, f.owners[who], refuse=reject, verbose=False)
        after = [vm.get_account(k) for k in f.keys]
        records.append((label, slot, reject, ix, before, after))
        logs = meta.logs()
        if reject:
            check(before == after, label + ': rejection did not roll back')
            check(not any('invoke [2]' in line for line in logs), label + ': unexpected CPI')
            return
        delta = qty if tag == 4 else -paid
        if delta:
            check(f'Program {ENGINE} invoke [2]' in logs and
                  all(f'Program {TOKEN} invoke [{level}]' in logs for level in (2, 3)),
                  label + ': missing engine or SPL transfer')
        else:
            check(not any('invoke [2]' in line for line in logs), label + ': zero payout CPI')
            check(before[1] == after[1], label + ': market moved on zero payout')
        check(amount(vm, f.tokens[who]) == wallet - delta and balances(f, vm) == vault + delta,
              label + ': incorrect payout or debit')
        payouts[who] += paid
        updated = vm.get_account(key).data
        principal = uint(pos, 72) + (qty if tag == 4 else -qty)
        check(uint(updated, 72) == principal and bool(updated[88]) == (principal == 0),
              label + ': incorrect principal retirement')
        check(uint(updated, 80) == payouts[who], label + ': telemetry must track actual payout')

    if case == 'partial loss':
        execute('first capital', 0, 4, 100)
        change(-27, -13)
        execute('new capital after drawdown', 1, 4, 53)
        check(wide(vm.get_account(f.positions[1]).data, 104) == 87_754_098, 'entry price')
        adjust(vm, f.market, 16, {1911: 1})
        execute('positive payment with open interest', 0, 5, 25, reject=True)
        adjust(vm, f.market, 16, {1911: -1})
        execute('partial haircut', 0, 5, 25, 15)
        check(wide(vm.get_account(f.pool).data, 192) == 162_918_033, 'rate-safe burn')
        execute('new capital full exit', 1, 13, 53, 52)
        execute('old capital full exit', 0, 13, 75, 45)
        residual = 1
    elif case in ('wide shares', 'wide products', 'capacity rescale'):
        for wallet in f.tokens:
            roles = [a(f.mint, 'w'), a(wallet, 'w'), a(payer.pubkey(), 's')]
            send(vm, payer, Instruction(TOKEN, bytes([7]) + u64(2 * LARGE), roles),
                 'mint additional collateral', verbose=False)
        execute('large deposit', 0, 4, LARGE)
        if case == 'wide shares':
            change(-((1 << 41) + 4), -((1 << 42) + 8))
            tranche = (1 << 43) + 17
            execute('large partial loss', 0, 5, tranche, 7_146_825_580_560)
            check(wide(vm.get_account(f.pool).data, 192) == 26_388_279_066_730_769_231,
                  'wide rate-safe burn')
            execute('large final claim', 0, 13, LARGE-tranche, 21_440_476_741_726)
            residual = 1
        else:
            half = LARGE // 2
            change(-half, -half)  # One atom survives. Generation cannot reset.
            execute('large second deposit', 1, 4, LARGE)
            supply = wide(vm.get_account(f.pool).data, 192)
            check(supply == 618_970_019_647_070_591_774_629_445_000_000, 'large second mint')
            check(wide(vm.get_account(f.positions[1]).data, 104) * half >= 2**128,
                  'expected a product wider than u128')
            if case == 'wide products':
                execute('wide fractional retirement', 1, 5, half, half)
                execute('surviving claim', 0, 13, LARGE, 1)
                execute('wide remainder', 1, 13, LARGE-half, LARGE-half)
            else:
                change(-half, -(half + 1))  # One atom survives again.
                execute('capacity-limited top up', 0, 4, LARGE)
                pool = vm.get_account(f.pool).data
                check(uint(pool, 91, 5) == 25 << 20 and
                      wide(pool, 192) == 324_518_553_661_876_267_924_951_947_347_610_319_011,
                      'capacity rescale')
                check(uint(vm.get_account(f.positions[1]).data, 99, 5) == 0, 'premature rescale')
                execute('lazy scale-down of untouched position', 1, 13, LARGE, 1)
                check(uint(vm.get_account(f.positions[1]).data, 99, 5) == 25 << 20, 'scale epoch')
                execute('last rescaled claim', 0, 13, 2 * LARGE, LARGE)
                check(uint(vm.get_account(f.pool).data, 91, 5) == 0, 'empty pool epoch')
            residual = 0
    elif case == 'total loss':
        execute('capital at risk', 0, 4, 99)
        change(-49, -50)
        operator = int.from_bytes(bytes(f.pool), 'little')
        adjust(vm, f.market, 32, {1246: -operator})
        execute('zero exit without custody', 0, 13, 99, reject=True)
        adjust(vm, f.market, 32, {1246: operator})
        execute('zero payout without new funds', 0, 13, 99)
        execute('no second claim', 0, 5, 1, reject=True)
        residual = 0
    elif case == 'recapitalization':
        execute('old funds', 0, 4, 99)
        change(-49, -50)
        execute('new generation', 1, 4, 51)
        pool = vm.get_account(f.pool).data
        check(uint(pool, 91, 5) == 1 and wide(pool, 192) == 51_000_000, 'reset generation')
        adjust(vm, f.market, 16, {1911: 1})
        execute('old claim while exposed', 0, 5, 7)
        adjust(vm, f.market, 16, {1911: -1})
        pos = vm.get_account(f.positions[0]).data
        check(uint(pos, 99, 5) == 1 and wide(pos, 104) == 0, 'old position generation')
        execute('old generation remainder', 0, 13, 92)
        execute('new funds untouched', 1, 13, 51, 51)
        residual = 0
    elif case == 'same owner reset':
        execute('first deposit', 0, 4, 99)
        change(-49, -50)
        execute('same owner contributes again', 0, 4, 20)
        execute('mixed nominal partial exit', 0, 5, 40, 6)
        execute('mixed nominal remainder', 0, 13, 79, 13)
        residual = 1
    elif case == 'equal entry surplus':
        execute('first equal deposit', 0, 4, 50)
        execute('second equal deposit', 1, 4, 50)
        change(14, 17)
        execute('first equal exit', 0, 13, 50, 65 if policy else 50)
        execute('second equal exit', 1, 13, 50, 65 if policy else 50)
        residual = 1 if policy else 31
    elif case == 'different entry surplus':
        execute('early deposit', 0, 4, 100)
        change(43, 7)
        execute('rounded-to-zero new entry', 1, 4, 1, reject=True)
        execute('late deposit', 1, 4, 50)
        check(wide(vm.get_account(f.positions[1]).data, 104) == 33_443_708, 'late shares')
        change(0, 23)
        execute('partial yield', 0, 5, 25, 41)
        execute('late yield', 1, 13, 50, 55)
        execute('early yield remainder', 0, 13, 75, 124)
        residual = 3
    else:
        raise ValueError(case)
    pool = vm.get_account(f.pool).data
    check(uint(pool, 80) == 0 and balances(f, vm) == residual, 'final residual')
    check(wide(pool, 192) == (residual * 1_000_000 if policy else 0), 'residual pricing shares')
    return records, payouts, residual


def run(directory, reference_only=False):
    engine = read(directory/'percolator_prog.so')
    rust = read(directory/'subledger_program.so')
    lean = None if reference_only else read(ROOT/'build'/'InsurancePool.so')
    print('Synthetic changes to v16 domain budgets, spending, mint supply and vault balance')
    status = 'Rust only' if reference_only else 'matching Lean and Rust'
    for policy in (0, 1):
        fixture = Fixture(engine, rust, policy)
        if policy:
            setup = setup_bank(fixture, rust, True)[1]
            if lean is not None:
                check(setup == setup_bank(fixture, lean, True)[1], 'surplus policy setup')
            print(f'PASS  surplus policy setup: {len(setup)} {status} records')
        cases = ['partial loss', 'total loss', 'recapitalization', 'same owner reset',
                 'equal entry surplus', 'wide shares', 'wide products', 'capacity rescale']
        if policy:
            cases.append('different entry surplus')
        for case in cases:
            expected, payouts, residual = replay(fixture, rust, case)
            if lean is not None:
                actual, paid, left = replay(fixture, lean, case)
                check(len(expected) == len(actual) and payouts == paid and residual == left,
                      case + ': totals differ')
                for x, y in zip(expected, actual):
                    check(x == y, f'{case} differs at {x[0]}')
            print(f'PASS  policy {policy}, {case}: {len(expected)} {status} records, '
                  f'refused {sum(r[2] for r in expected)}, payouts {payouts}, reserve {residual}')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('directory', type=Path, help='Rust v16 and subledger ELF directory')
    cli.add_argument('--reference-only', action='store_true', help='test the Rust baseline alone')
    args = cli.parse_args()
    run(args.directory, args.reference_only)
