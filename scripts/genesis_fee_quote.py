"""Earn and settle fees on the market insured by the live Genesis election.

Local LiteSVM only. The mock quote issuer funds two independent traders.
Core pays only the accrued fees to the collector after both portfolios close.
"""
from struct import pack, unpack_from

from solders.token.associated import get_associated_token_address as ata

from bridge import TOKEN, Instruction, Keypair, a, check, create, read, send
from dao_liquidity import create_ata
from escrow_trace import PRINCIPAL
from insurance_bank import UNIT, refused, word

CONTRACTS = 60_000 * UNIT
COLLATERAL = 700_000 * UNIT
FEE_BPS = 10


def settle_fees(vm, payer, quote, collector, bank, quote_issuer):
    """Return the collector ATA and the increase in its settled quote balance, in atoms."""
    from core_market import MARK, SIZE

    owner = collector.pubkey()
    issuer = quote_issuer.pubkey()
    check(len({owner, issuer, payer.pubkey()}) == 3, 'expected separate collector, issuer and payer')
    mint = read(vm, quote, pack('<I', 1) + bytes(issuer), 82, TOKEN)
    check(mint[44:50] == bytes([6, 1, 0, 0, 0, 0]), 'expected six decimals and no freeze authority')
    ins, core, pool, dex, market, vault = bank
    insurance = read(vm, pool, b'INSP', 168, ins)
    terms = read(vm, market, b'MKTP', 456, core)
    check(insurance[24:152] == b''.join(map(bytes, (core, dex, market, quote)))
          and read(vm, dex, b'PDEX', 80, core)[8:72] == bytes(quote) + bytes(vault),
          'incorrect Genesis pool or vault binding')
    check(terms[16:144] == b''.join(map(bytes, (dex, payer.pubkey(), owner, pool)))
          and word(vm, market, 232) == FEE_BPS, 'unexpected Genesis market or fee terms')
    principal = sum(PRINCIPAL)
    check(word(vm, pool, 16) == word(vm, market, 368) == word(vm, vault, 64) == principal
          and word(vm, market, 392) == word(vm, market, 400) == 0,
          'expected fully funded Genesis insurance with no fees or buffer')
    dest = ata(owner, quote)
    check(vm.get_account(dest) is None, 'expected an unused fee destination')
    create_ata(vm, payer, owner, quote)
    supply = word(vm, quote, 36)

    def fund(signer):
        wallet = ata(signer.pubkey(), quote)
        create_ata(vm, payer, signer.pubkey(), quote)
        ix = Instruction(TOKEN, pack('<BQB', 14, COLLATERAL, 6),
                         [a(quote, 'w'), a(wallet, 'w'), a(issuer, 's')])
        send(vm, payer, ix, 'fund test trader', quote_issuer, verbose=False)
        return wallet

    traders = [Keypair(), Keypair()]
    wallets = [fund(trader) for trader in traders]
    portfolios = [Keypair(), Keypair()]
    check(word(vm, quote, 36) == supply + 2 * COLLATERAL, 'unexpected mock supply')
    frozen = {k: vm.get_account(k) for k in (quote, pool, vault, dex)}

    def payment(i, op, amount):
        metas = [a(dex), a(portfolios[i].pubkey(), 'w'), a(traders[i].pubkey(), 's'),
                 a(wallets[i], 'w'), a(quote), a(vault, 'w'), a(TOKEN)]
        send(vm, payer, Instruction(core, pack('<BQ', op, amount), metas), 'move collateral',
             traders[i], require_cpi=TOKEN, verbose=False)

    for i, portfolio in enumerate(portfolios):
        create(vm, payer, portfolio, SIZE, core)
        metas = [a(dex), a(portfolio.pubkey(), 'sw'), a(traders[i].pubkey(), 's')]
        send(vm, payer, Instruction(core, bytes([5]), metas), 'init portfolio',
             portfolio, traders[i], verbose=False)
        payment(i, 6, COLLATERAL)

    vm.warp_to_slot(vm.get_clock().slot + 2)
    oracle = Instruction(core, pack('<BQ', 4, MARK), [a(market, 'w'), a(payer.pubkey(), 's')])
    send(vm, payer, oracle, 'update test oracle', verbose=False)
    for buyer, seller, closing in [(0, 1, False), (1, 0, True)]:
        data = pack('<BBBQQ', 11, closing, closing, CONTRACTS, 0)
        metas = [a(dex), a(portfolios[buyer].pubkey(), 'w'), a(portfolios[seller].pubkey(), 'w'),
                 a(traders[buyer].pubkey(), 's'), a(traders[seller].pubkey(), 's'), a(market, 'w')]
        send(vm, payer, Instruction(core, data, metas), 'close' if closing else 'open',
             *traders, verbose=False)
        oi = 0 if closing else CONTRACTS
        check(unpack_from('<2Q', vm.get_account(market).data, 320) == (oi, oi), 'open interest')
        check(vm.get_account(quote) == frozen[quote], 'trade changed quote mint')

    # Core charges both sides for opening and neither side for closing at the same mark.
    fee = CONTRACTS * MARK * FEE_BPS // (UNIT * 10_000)
    accrued = word(vm, market, 400)
    check(accrued == 2 * fee and word(vm, market, 352) == 0, 'fee or open leg mismatch')
    for i in range(2):
        payment(i, 7, COLLATERAL - fee)
        check(word(vm, wallets[i], 64) == COLLATERAL - fee, 'trader payout')
    check(word(vm, vault, 64) == principal + accrued, 'vault before fee settlement')

    def claim(signer, amount, expected_error=None, label='claim Core trading fees'):
        metas = [a(dex), a(market, 'w'), a(signer.pubkey(), 's'), a(dest, 'w'),
                 a(quote), a(vault, 'w'), a(TOKEN)]
        ix = Instruction(core, pack('<BQ', 21, amount), metas)
        if expected_error is not None:
            refused(vm, payer, ix, label, expected_error, signer)
        else:
            send(vm, payer, ix, label, signer, require_cpi=TOKEN, verbose=False)

    before = word(vm, dest, 64)
    check(before == 0 and vm.get_account(quote) == frozen[quote], 'unexpected quote before claim')
    claim(traders[0], accrued, 102, 'non-recipient Core claim rejected')
    claim(collector, accrued + 1, 108, 'Core fee overclaim rejected')
    claim(collector, accrued)
    paid = word(vm, dest, 64) - before
    claim(collector, accrued, 108, 'second Core fee claim rejected')
    check(paid == accrued and word(vm, market, 400) == 0 and word(vm, vault, 64) == principal,
          'fee settlement touched principal or left fees behind')
    check(word(vm, market, 368) == principal and word(vm, market, 392) == 0
          and all(vm.get_account(k) == v for k, v in frozen.items()),
          'Genesis pool, vault, DEX, buffer or quote mint changed')
    print(f'PASS  Genesis market settled {paid} fee atoms, protected {principal} insurance atoms')
    return dest, paid
