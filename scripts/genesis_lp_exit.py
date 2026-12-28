"""Signed, offline LP exits for socialitehermit/percolator-futarchy at 3ad2b5e.

The market offsets come from Futarchy/Layout.lean. Ops 16 and 17 in
Futarchy/Impl/Redeem.lean pay the residual reserves of the winning pool.
"""
from struct import pack_into, unpack_from

from bridge import TOKEN, Instruction, a, addr, check, read, send


def _balance(vm, account, mint, owner):
    data = read(vm, account, bytes(mint) + bytes(owner), 165, TOKEN)
    check(data[108] == 1, 'LP token account must be initialized and unfrozen')
    return unpack_from('<Q', data, 64)[0]


def redeem_lp(vm, gov, realm, market, lp, base, quote, bv, qv, base_dest, quote_dest):
    """Redeem each funded side once and return raw (base, quote) amounts.

    The LP keypair signs and pays transaction fees. Both destinations must
    belong to the LP, including when returning funds to its original accounts.
    """
    owner = lp.pubkey()
    authority = addr(gov, b'futv', realm)
    config = read(vm, realm, b'FTRL', 160, gov)
    check(config[8:136] == b''.join(map(bytes, (base, quote, bv, qv))), 'realm mismatch')
    data = read(vm, market, b'FUTM', 200, gov)
    check(data[8:40] == bytes(realm) and data[72:104] == bytes(owner), 'wrong realm or LP')
    check(data[4] in (1, 2) and data[5] == 0, 'expected a finalized, unclaimed market')
    legs = [(base, bv, base_dest), (quote, qv, quote_dest)]
    # Check both destinations before either leg can transfer.
    balances = [(_balance(vm, vault, mint, authority), _balance(vm, dest, mint, owner))
                for mint, vault, dest in legs]
    amounts = unpack_from('<QQ', data, 136 if data[4] == 1 else 152)
    expected = bytearray(data)
    for i, (mint, vault, dest) in enumerate(legs):
        label = 'LP base' if i == 0 else 'LP quote'
        ix = Instruction(gov, bytes([16 + i]), [
            a(realm), a(market, 'w'), a(owner, 's'), a(dest, 'w'),
            a(mint), a(vault, 'w'), a(authority), a(TOKEN)])
        amount = amounts[i]
        available, prior = balances[i]
        total = unpack_from('<Q', data, 184 + 8 * i)[0]
        check(amount <= total <= available, label + ' reserves do not reconcile')
        if amount:
            send(vm, lp, ix, label, require_cpi=TOKEN, verbose=False)
            expected[5] |= 1 << i
            for offset in (136, 152):
                pack_into('<Q', expected, offset + 8 * i, 0)
            pack_into('<Q', expected, 184 + 8 * i, total - amount)
            check(read(vm, market, b'FUTM', 200, gov) == expected, label + ' market update')
            check(_balance(vm, dest, mint, owner) == prior + amount, label + ' destination')
            check(_balance(vm, vault, mint, authority) == available - amount, label + ' vault')
        # A fresh blockhash makes the program decide, even with a transaction cache.
        vm.expire_blockhash()
        keys = (market, base_dest, quote_dest, bv, qv)
        before = [vm.get_account(k) for k in keys]
        result = send(vm, lp, ix, label + ' already paid or empty', refuse=True, verbose=False)
        code = 815 if amount else 816  # FErr.alreadyClaimed or FErr.insufficient
        check(f'Program {gov} failed: custom program error: {code:#x}' in result.logs(),
              label + ' unexpected rejection reason')
        check(not any('invoke [2]' in line for line in result.logs()), label + ' repeated CPI')
        check(before == [vm.get_account(k) for k in keys], label + ' unexpected second transfer')
    return amounts
