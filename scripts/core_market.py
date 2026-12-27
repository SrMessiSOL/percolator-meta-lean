"""Signed trade on the same DEX and market as InsuredGenesis, in LiteSVM only.

Two disposable voters voluntarily redeposit part of their returned mock quote
as trading collateral. The local payer signs the sample oracle price. No token
is minted and no insurance shares are used as collateral. Account order follows
aeyakovenko/percolator-lean@8504f03c, svm-runner/src/{lib,world}.rs. Field
offsets come from Percolator/Records.lean.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack_from

import solders
from solders.token.associated import get_associated_token_address as ata

from bridge import TOKEN, Instruction, Keypair, a, check, create, read, send
from distribution_spl import parse_trace
from insurance_bank import BUILD, CORE_HASH, UNIT, refused, word
from insured_genesis import InsuredGenesis

HEADER, LEG, COUNT = 136, 96, 8
SIZE = HEADER + LEG * COUNT
MARK, COLLATERAL, QUANTITY = 100 * UNIT, 100 * UNIT, 5 * UNIT


def run(genesis):
    """Continue after InsuredGenesis.exercise(0) with the full pinned Core ELF."""
    check(solders.__version__ == "0.29.0", "requires solders==0.29.0")
    elf = (BUILD / "percolator.so").read_bytes()
    check(len(elf) == 244_976 and sha256(elf).hexdigest() == CORE_HASH, "wrong full Core ELF")
    print(f"Percolator Core {len(elf)} bytes SHA-256 {CORE_HASH}")
    vm, payer, quote = genesis.vm, genesis.payer, genesis.quote
    _, core, pool, dex, market, vault = genesis.bank
    traders = genesis.voters[:2]
    owners = [key.pubkey() for key in traders]
    check(len(set(owners + [payer.pubkey()])) == 3, "expected distinct local signers")
    wallets = [ata(v.pubkey(), quote) for v in genesis.voters]
    portfolios = [Keypair(), Keypair()]
    records = [k.pubkey() for k in portfolios]
    m = read(vm, market, b"MKTP\0", 456, core)
    check(m[16:80] == bytes(dex) + bytes(payer.pubkey()) and m[112:144] == bytes(pool),
          "expected the original market, pool and local payer as oracle authority")
    check(unpack_from("<2Q", m, 208) == (1000, 500) and word(vm, market, 232) == 0,
          "unexpected margin or trading fee")
    check(read(vm, dex, b"PDEX", 80, core)[8:72] == bytes(quote) + bytes(vault), "wrong vault")
    untouched = [genesis.coin, genesis.vault, *genesis.coin_accounts.values(), genesis.cfg,
                 pool, dex, quote, genesis.quote_vault]
    frozen = {key: vm.get_account(key) for key in untouched}
    before = [word(vm, wallet, 64) for wallet in wallets]
    check(all(amount >= COLLATERAL for amount in before[:2]), "insufficient returned mock quote")
    starting_vault = word(vm, vault, 64)
    supply = word(vm, quote, 36)
    check(word(vm, genesis.quote_vault, 64) == 0 and sum(before) + starting_vault == supply,
          "expected a settled Genesis election")
    pots = tuple(word(vm, market, off) for off in (360, 368, 392, 400))
    check(starting_vault == sum(pots), "expected an isolated DEX")
    genesis.verify_coin(set(genesis.signers), 0)

    def payment(i, op, amount, active=False):
        metas = [a(dex), a(records[i], "w"), a(owners[i], "s"), a(wallets[i], "w"),
                 a(quote), a(vault, "w"), a(TOKEN)]
        if active:
            metas.append(a(market))
        return Instruction(core, pack("<BQ", op, amount), metas)

    def trade(buyer, seller, closing):
        # A zero execution price selects the mark. Both owners sign. The
        # closing order sets both reduce-only flags to prevent a fresh leg.
        data = pack("<BBBQQ", 11, closing, closing, QUANTITY, 0)
        metas = [a(dex), a(records[buyer], "w"), a(records[seller], "w"),
                 a(owners[buyer], "s"), a(owners[seller], "s"), a(market, "w")]
        send(vm, payer, Instruction(core, data, metas),
             "Core close matched positions" if closing else "Core open matched positions",
             traders[buyer], traders[seller])

    def verify(active, deposited, price=MARK):
        pnl = QUANTITY * (price - MARK) // UNIT
        notional = QUANTITY * price // UNIT
        amount = QUANTITY if active else 0
        check(unpack_from("<5Q", vm.get_account(market).data, 320)
              == (amount, amount, amount, amount, 2 * int(active)), "unbalanced open interest")
        check(tuple(word(vm, market, off) for off in (360, 368, 392, 400)) == pots,
              "trade changed a market cash bucket")
        money = 0
        for i, portfolio in enumerate(records):
            data = read(vm, portfolio, b"PFLO", SIZE, core)
            check(data[8:72] == bytes(dex) + bytes(owners[i]), "wrong portfolio binding")
            free, locked, maintenance, initial = unpack_from("<4Q", data, 104)
            money += free + locked
            check(free + locked == deposited + (pnl if i == 0 else -pnl), "incorrect portfolio PnL")
            legs = [off for off in range(HEADER, SIZE, LEG) if data[off]]
            check(len(legs) == int(active), "unexpected number of active legs")
            if active:
                off = legs[0]
                check(data[off + 1] == i + 1 and data[off + 16:off + 48] == bytes(market)
                      and unpack_from("<Q", data, off + 48)[0] == QUANTITY, "wrong position")
                check((locked, maintenance, initial) == (notional // 20, notional // 20, notional // 10),
                      "incorrect maintenance or initial margin")
            else:
                check(locked == maintenance == initial == 0, "stale margin after closing")
        held = word(vm, vault, 64)
        check(held == sum(pots) + money and sum(word(vm, k, 64) for k in wallets) + held == supply,
              "vault or quote not conserved")
        check(all(vm.get_account(k) == expected for k, expected in frozen.items()),
              "COIN, pool, configuration, DEX or quote mint changed")

    def mark(price):
        vm.warp_to_slot(max(vm.get_clock().slot, word(vm, market, 288)) + 2)
        oracle = Instruction(core, pack("<BQ", 4, price), [a(market, "w"), a(payer.pubkey(), "s")])
        send(vm, payer, oracle, "Core update test oracle", verbose=False)
        check((word(vm, market, 280), word(vm, market, 288)) == (price, vm.get_clock().slot),
              "oracle update missing")

    def settle(target):
        # At 90–110 a half-unit step is below the market's 75 bps limit.
        # Follow upstream World.keeper: collect losses, then pay the winner.
        price = MARK
        while price != target:
            price += max(-UNIT // 2, min(UNIT // 2, target - price))
            mark(price)
            for _ in range(2):
                for record in records:
                    ix = Instruction(core, bytes([10]), [a(dex), a(record, "w"), a(market, "w")])
                    send(vm, payer, ix, "Core refresh position", verbose=False)
            verify(True, COLLATERAL, price)

    for i, owner in enumerate(traders):
        create(vm, payer, portfolios[i], SIZE, core)
        metas = [a(dex), a(records[i], "sw"), a(owners[i], "s")]
        send(vm, payer, Instruction(core, b"\x05", metas), "Core InitPortfolio", portfolios[i], owner)

    for target in (MARK, 110 * UNIT, 90 * UNIT):
        # Only reset the entry price while the previous trade is fully settled.
        mark(MARK)
        balances = [word(vm, k, 64) for k in wallets]
        for i, owner in enumerate(traders):
            send(vm, payer, payment(i, 6, COLLATERAL), "Core deposit 100 mock quote", owner, require_cpi=TOKEN)
        verify(False, COLLATERAL)
        trade(0, 1, False)
        verify(True, COLLATERAL)
        if target == MARK:
            print("PASS  five contracts per side, initial margin 50 and maintenance 25 each")
            refused(vm, payer, payment(0, 7, 50 * UNIT + 1, active=True),
                    "Core rejects one raw unit below initial margin", 107, traders[0])
            verify(True, COLLATERAL)
        settle(target)
        trade(1, 0, True)
        verify(False, COLLATERAL, target)
        pnl = QUANTITY * (target - MARK) // UNIT
        payouts = (COLLATERAL + pnl, COLLATERAL - pnl)
        for i, owner in enumerate(traders):
            send(vm, payer, payment(i, 7, payouts[i]), "Core withdraw settled quote", owner, require_cpi=TOKEN)
            balances[i] += payouts[i] - COLLATERAL
        verify(False, 0)
        check([word(vm, k, 64) for k in wallets] == balances, "wallet PnL mismatch")
        print(f"PASS  mark 100 to {target // UNIT}, long withdrew {payouts[0] // UNIT}, "
              f"short withdrew {payouts[1] // UNIT}, open interest zero")
    check([word(vm, k, 64) for k in wallets] == before and word(vm, vault, 64) == starting_vault,
          "wallet balances or DEX reserves changed")
    genesis.verify_coin(set(genesis.signers), 0)
    print("PASS  open interest zero, original voter balances restored, insurance and COIN unchanged")
    return records


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("trace", type=Path)
    supply, amounts, _ = parse_trace(cli.parse_args().trace.read_text(encoding="utf-8-sig"))
    ordinary = InsuredGenesis(supply, amounts)
    ordinary.exercise(0)
    run(ordinary)
