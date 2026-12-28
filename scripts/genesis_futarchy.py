"""Signed LiteSVM experiment for a new Genesis DAO. No RPC or real funds."""
import argparse
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from struct import pack, unpack_from
from subprocess import check_output

from solders.system_program import TransferParams, transfer
from solders.token.associated import get_associated_token_address as ata
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata

from bridge import (ASSETS, INC, SYS, TOKEN, Instruction, Keypair, Pubkey, a, addr, check,
                    create, read, send, set_time, setup_inc)
from compare_futarchy import FUTARCHY_SHA256, HURDLE, PERIOD, RATE
from distribution_spl import parse_trace
from escrow_trace import PRINCIPAL, U
from genesis_fee_quote import FEE_BPS, settle_fees
from genesis_lp_exit import redeem_lp
from insured_genesis import InsuredGenesis
from governance import programs
from insurance_bank import word
from replay_sbf import ROOT

RETAIN, TRADER = 1_000*U, 5_000*U


def amount(vm, key):
    return word(vm, key, 64)


def budget(genesis, plan, paid, due):
    """Read the elected LP, COIN commitment, quote floor and shortfall rule."""
    data = genesis.vm.get_account(plan).data
    check(genesis.config()[200:232] == bytes(plan), 'plan did not win')
    mode, provider, index, coins, floor, policy = unpack_from('<Q32s4Q', data, 104)
    lp = genesis.signers[3].pubkey()
    check(mode == 2 and provider == bytes(lp) and index == genesis.order.index(3)
          and policy == 0, 'expected treasury LP with wait on shortfall')
    recipient, allocated = unpack_from('<32sQ', data, 176 + 48 * index)
    check(recipient == provider and 0 < coins <= allocated and floor > 0, 'wrong LP allocation')
    claimed = genesis.balance(lp, genesis.coin)
    # One indivisible lot at the voted terms. Leave any remaining COIN with the LP.
    raw = (allocated, claimed, paid, due, RETAIN, coins, floor, 1, 1)
    output = check_output(['lean', '-DwarningAsError=true', '--run',
                           str(ROOT/'scripts/GenesisLiquidity.lean'), *map(str, raw)], text=True)
    if output.strip() == 'wait':
        return None
    amounts = tuple(map(int, output.split()))
    check(amounts == (coins, floor), 'unexpected signed amounts')
    return amounts


def launch(vm, payer, gov, realm, lp, collector, base, quote, fees, vaults, sizes):
    """Exercise rollback and success with the same preallocated blank receipt."""
    owner = lp.pubkey()
    lp_base = ata(owner, base)
    lp_quote = ata(owner, quote)
    proposal = Keypair()
    prop = proposal.pubkey()
    create(vm, payer, proposal, 144, gov)
    market = addr(gov, b'futm', realm, prop)
    bv, qv = vaults
    coins, cash = sizes
    actions = [
        Instruction(gov, pack('<BBBQ64x', 1, 2, 0, RATE),
                    [a(realm, 'w'), a(prop, 'sw'), a(base)]),
        Instruction(gov, bytes([2]), [a(realm), a(prop), a(market, 'w'), a(owner, 'sw'), a(SYS)]),
        Instruction(TOKEN, pack('<BQB', 12, cash, 6),
                    [a(fees, 'w'), a(quote), a(lp_quote, 'w'), a(collector.pubkey(), 's')]),
    ]
    keys = (realm, prop, market, owner, lp_base, lp_quote, fees, bv, qv)
    before = [vm.get_account(key) for key in keys]
    check(before[2] is None and all(amount(vm, k) == 0 for k in (lp_quote, bv, qv)), 'dirty launch')

    def deposit(op, qty, src, mint, dest):
        return Instruction(gov, pack('<BQ', op, qty), [a(realm), a(market, 'w'), a(owner, 's'),
                           a(src, 'w'), a(mint), a(dest, 'w'), a(TOKEN)])

    actions.append(deposit(3, coins, lp_base, base, bv))
    for extra in (1, 0):
        last = deposit(4, cash + extra, lp_quote, quote, qv)
        tx = Transaction.new_signed_with_payer([*actions, last], payer.pubkey(),
                                                [payer, proposal, lp, collector], vm.latest_blockhash())
        check(tx.verify_with_results() == [True]*4 and len(bytes(tx)) <= 1232, 'invalid launch tx')
        result = vm.send_transaction(tx)
        if extra:
            check(isinstance(result, FailedTransactionMetadata) and result.err().index == 4,
                  'expected failure in final seed leg')
            check(before == [vm.get_account(key) for key in keys], 'launch did not roll back')
            vm.expire_blockhash()
        else:
            check(not isinstance(result, FailedTransactionMetadata), f'launch failed {result}')
    check([amount(vm, k) for k in (bv, qv, lp_quote)] == [coins, cash, 0], 'seed mismatch')
    return prop, market, len(bytes(tx))


def decide(vm, payer, gov, realm, prop, market, cfg, trader, quote, qv, buy):
    start, now = vm.get_clock().slot, vm.get_clock().unix_timestamp
    owner = trader.pubkey()
    pos = addr(gov, b'futp', market, owner)
    if buy:
        def trade(data, metas):
            send(vm, trader, Instruction(gov, data, metas), 'conditional trade', verbose=False)

        trade(bytes([5]), [a(market), a(pos, 'w'), a(owner, 'sw'), a(SYS)])
        trade(pack('<BQ', 7, TRADER), [a(realm), a(market, 'w'), a(pos, 'w'), a(owner, 's'),
              a(ata(owner, quote), 'w'), a(quote), a(qv, 'w'), a(TOKEN)])
        set_time(vm, start + 10, now + 10)
        trade(pack('<BBQ', 10, 1, buy), [a(market, 'w'), a(pos, 'w'), a(owner, 's')])
    set_time(vm, start + PERIOD, now + PERIOD)
    send(vm, payer, Instruction(gov, bytes([12]), [a(realm), a(prop, 'w'), a(market, 'w')]),
         'finalize', verbose=False)
    receipt = vm.get_account(prop)
    check(receipt.owner == gov and len(receipt.data) == 144 and receipt.data[:6] ==
          b'GVRP' + bytes([int(bool(buy)), 2]) and unpack_from('<Q', receipt.data, 112)[0] == RATE,
          'wrong SetRate decision')
    check(vm.get_account(market).data[4] == (1 if buy else 2), 'market outcome')
    before = vm.get_account(cfg)
    marker = addr(INC, b'inca', cfg, prop)
    apply = Instruction(INC, bytes([4]), [a(cfg, 'w'), a(prop), a(marker, 'w'), a(payer.pubkey(), 'sw'), a(SYS)])
    send(vm, payer, apply, 'ApplyRate', refuse=not buy, verbose=False)
    after = vm.get_account(cfg)
    if buy:
        check(unpack_from('<QQ', after.data, 168) == (RATE, 2), 'pending rate and epoch')
        vm.expire_blockhash()
        send(vm, payer, apply, 'repeat ApplyRate', refuse=True, verbose=False)
        check(vm.get_account(cfg) == after, 'repeat changed rate')
    else:
        check(after == before and vm.get_account(marker) is None, 'failed proposal changed state')
    return pos


def check_epochs(vm, payer, cfg, approved):
    """A 300 bps target should receive 3% of the effective mint budget."""
    start = word(vm, cfg, 136)
    target = addr(INC, b'inct', cfg, ASSETS[0])
    for epoch, cap in [(1, 300), (2, 240 if approved else 300)]:
        set_time(vm, start + epoch*100, vm.get_clock().unix_timestamp + 100)
        pool = addr(INC, b'incp', target, pack('<Q', epoch))
        ix = Instruction(INC, pack('<BQ', 1, epoch),
                         [a(cfg, 'w'), a(target, 'w'), a(pool, 'w'), a(payer.pubkey(), 'sw'), a(SYS)])
        send(vm, payer, ix, 'OpenPool', verbose=False)
        data = read(vm, pool, b'INCP', 104)
        check(unpack_from('<QQ', data, 40) == (epoch, cap), 'wrong epoch cap')
        check(data[8:40] == bytes(cfg) and data[72:] == bytes(target), 'wrong pool binding')


def scenario(elf, binaries, due, buy):
    collector, trader = Keypair(), Keypair()
    supply, amounts, _ = parse_trace((ROOT/'results/genesis-trace.json').read_text(encoding='utf-8-sig'))
    with redirect_stdout(StringIO()):
        g = InsuredGenesis(supply, amounts, fee_bps=FEE_BPS, reward_recipient=collector.pubkey())
    vm, payer, base, quote = g.vm, g.payer, g.coin, g.quote
    lp = g.signers[3]  # Local stand-in for the nominated treasury, separate from the fee collector.
    owner, user = lp.pubkey(), trader.pubkey()
    for key in (owner, user):
        send(vm, payer, transfer(TransferParams(from_pubkey=payer.pubkey(), to_pubkey=key,
             lamports=30_000_000)), 'rent and fees', verbose=False)
    trader_quote = g.account(user, quote)
    g.mint_to(quote, g.quote_issuer, trader_quote, TRADER)

    def during():
        nonlocal fees, paid
        tickets = [g.position(v) for v in g.voters]
        fees, paid = settle_fees(vm, payer, quote, collector, g.bank, g.quote_issuer)
        check(tickets == [g.position(v) for v in g.voters], 'fee settlement changed votes or shares')

    fees, paid = None, None
    with redirect_stdout(StringIO()):
        votes = g.election(0, during=during, treasury_lp=True)
        plan = votes[0][2]
        for i, signer in g.signers.items():
            g.move(9, signer, g.order.index(i), 'claim elected COIN', plan=plan)
        g.verify_coin(set(g.signers), 0)
        g.move(9, lp, g.order.index(3), 'repeat LP claim', plan=plan, refuse=True)
    lp_base = g.coin_accounts[3]
    protected = (base, quote, g.pool, g.core_vault, g.market, g.coin_accounts[1], g.coin_accounts[2])
    initial = [vm.get_account(k) for k in protected]
    check(g.pool_state() == (sum(PRINCIPAL), sum(PRINCIPAL), 0), 'Genesis principal')
    check(amount(vm, fees) == paid == 12_000*U and amount(vm, lp_base) == amounts[3], 'seed sources')
    print('PASS  65/35 Genesis vote. 150,000 COIN claimed by treasury. 12,000 fees paid by its insured market.')
    sizes = budget(g, plan, paid, due)
    if sizes is None:
        check(due == 1_000*U + 1, 'unexpected wait')
        check(amount(vm, fees) == paid and amount(vm, lp_base) == amounts[3], 'funds moved on wait')
        print('PASS  9,999.999999 net quote below floor. No decision proposal, transfer or market.')
        with redirect_stdout(StringIO()):
            g.redeem(votes, 0)
        return
    check(sizes == (100_000*U, 10_000*U), 'unexpected budget')
    gov = Pubkey.new_unique()
    vm.add_program(gov, elf)
    realm_key, config = Keypair(), Keypair()
    realm = realm_key.pubkey()
    create(vm, payer, realm_key, 160, gov)
    vault = addr(gov, b'futv', realm)
    bv, qv = g.account(vault, base), g.account(vault, quote)
    lp_quote, trader_base = g.account(owner, quote), g.account(user, base)
    send(vm, payer, Instruction(gov, pack('<BQQ', 0, PERIOD, HURDLE),
         [a(realm, 'sw'), a(base), a(quote), a(bv), a(qv), a(vault)]),
         'InitRealm', realm_key, verbose=False)
    with redirect_stdout(StringIO()):
        setup_inc(vm, payer, config, dict(program=bytes(gov), dao=bytes(realm), ixData=bytes([2])),
                  consumer_loader=binaries)
    prop, market, size = launch(vm, payer, gov, realm, lp, collector, base, quote, fees, (bv, qv), sizes)
    check(amount(vm, lp_base) == amounts[3] - sizes[0] and amount(vm, fees) == due + RETAIN, 'reserves')
    pos = decide(vm, payer, gov, realm, prop, market, config.pubkey(), trader, quote, qv, buy)
    returned = redeem_lp(vm, gov, realm, market, lp, base, quote, bv, qv, lp_base, lp_quote)
    if buy:
        for op, dest, mint, src in [(14, trader_base, base, bv), (15, trader_quote, quote, qv)]:
            ix = Instruction(gov, bytes([op]), [a(realm), a(market, 'w'), a(pos, 'w'), a(user, 's'),
                             a(dest, 'w'), a(mint), a(src, 'w'), a(vault), a(TOKEN)])
            send(vm, trader, ix, 'redeem trader', require_cpi=TOKEN, verbose=False)
        check(amount(vm, trader_base) > 0 and amount(vm, trader_quote) == TRADER - buy, 'trader exit')
    else:
        check(returned == sizes, 'no-trade LP loss')
    check(returned[0] + amount(vm, trader_base) == sizes[0] and returned[1] == sizes[1] + buy,
          'treasury and trader redemptions')
    check(amount(vm, bv) == amount(vm, qv) == 0, 'residual vault balance')
    check(sum(amount(vm, k) for k in (*g.coin_accounts.values(), trader_base)) == supply, 'COIN mismatch')
    check(sum(amount(vm, k) for k in (fees, lp_quote, trader_quote)) == paid + TRADER, 'quote mismatch')
    check(amount(vm, fees) == due + RETAIN and initial == [vm.get_account(k) for k in protected],
          'reserve, insurance, voter or mint changed')
    check_epochs(vm, payer, config.pubkey(), bool(buy))
    with redirect_stdout(StringIO()):
        g.redeem(votes, 0)
    print(f'PASS  Atomic launch {size} bytes, failed last deposit rolled back. Seed 100,000 COIN + 10,000 quote.')
    print('PASS  ' + ('Buy PASS, rate 8000 bps at epoch 2, replay refused. Target caps 300 then 240.' if buy else
                      'Equal prices, FAIL, entire seed returned. Target caps 300 then 300.'))
    print(f'PASS  Treasury LP redemption in atoms {returned}. Empty vaults, both assets conserved, insurance unchanged.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('futarchy', type=Path)
    args = parser.parse_args()
    elf = args.futarchy.read_bytes()
    check(sha256(elf).hexdigest() == FUTARCHY_SHA256, 'unexpected futarchy program')
    binaries = programs(ROOT/'build/dispatch-profile', True)
    print('Incentives SHA-256', sha256(binaries('incentives_module')).hexdigest())
    print('Futarchy SHA-256', FUTARCHY_SHA256)
    for due, buy in [(1_000*U+1, 0), (1_000*U, 0), (1_000*U, 4_000*U)]:
        scenario(elf, binaries, due, buy)


if __name__ == '__main__':
    main()
