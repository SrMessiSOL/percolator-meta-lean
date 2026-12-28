"""Signed, offline Insurance and Core tests for aeyakovenko/percolator-lean@8504f03c.

Insurance and Core are upstream ELFs pinned in programs.json. The baseline
case also runs on the four-handler test binary from v0.6. The separate
core_market test uses the full Core only. See upstream svm-runner/src/{world,new_market,
insurance_tests}.rs for the account order and Percolator/Records.lean for
the offsets. The only simulated loss is explicitly marked in simulate_loss.
"""
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack_from

import solders
from solders.token.associated import get_associated_token_address as ata

from bridge import (Account, Instruction, Keypair, Pubkey, SYS, TOKEN, a, addr,
                    check, create, fresh_vm, read, send)
from create_dao import ATA, new_mint

BUILD = Path(__file__).resolve().parents[1] / "build"
INSURANCE_HASH = "5605e13164fcfe1731191c3d649cb5957a53b9a72487714fd1795e32c8991453"
CORE_HASH = "e3abc9852d6e4184e9deaf48ac1e851b7a0a1b28b842ab722f415bf541bd7558"
REDUCED_HASH = "063a20e81398cf6b9c1e7e29bbc50e446e0fb1b933f243d94f0e245b83cc268c"
RECEIPT_SIZE = 128
LOCKED = 1_000
UNIT = 10**6


def word(vm, key, offset):
    return unpack_from("<Q", vm.get_account(key).data, offset)[0]


def setup(vm, payer, quote, cooldown=0, delay=0, *, reduced=False, fee_bps=0, reward_recipient=None):
    """Install two programs in an existing LiteSVM and initialize an empty insurance pool."""
    for value in (cooldown, delay):
        check(type(value) is int and 0 <= value <= 1_512_000, "invalid wait in slots")
    ins, core = Pubkey.new_unique(), Pubkey.new_unique()
    engine = (core, "CoreInsurance", REDUCED_HASH) if reduced else (core, "percolator", CORE_HASH)
    for program, name, expected in [(ins, "insurance_module", INSURANCE_HASH), engine]:
        elf = (BUILD / (name + ".so")).read_bytes()
        check(sha256(elf).hexdigest() == expected, "wrong local ELF for " + name)
        vm.add_program(program, elf)
    dex_key, market_key = Keypair(), Keypair()
    dex, market = dex_key.pubkey(), market_key.pubkey()
    vault = addr(core, b"dvlt", dex)
    pool = addr(ins, b"insp", market, pack("<Q", cooldown), pack("<Q", delay))
    pk = payer.pubkey()
    create(vm, payer, dex_key, 80, core)
    keys = [a(dex, "sw"), a(pk, "sw"), a(quote), a(vault, "w"), a(TOKEN), a(SYS)]
    send(vm, payer, Instruction(core, bytes(2), keys), "Core InitDex", dex_key)
    d = read(vm, dex, b"PDEX", 80, core)
    check(d[8:72] == bytes(quote) + bytes(vault) and word(vm, dex, 72) == 1, "bad DEX")
    read(vm, vault, bytes(quote) + bytes(vault) + bytes(8), 165, TOKEN)

    create(vm, payer, market_key, 456, core)
    admin = payer.pubkey()
    terms = pack("<B10Q", 2, 1000, 500, 50, fee_bps, 75, 1_000_000 * UNIT, 50, 1, 0, 10_000)
    terms += bytes(admin if reward_recipient is None else reward_recipient) + bytes(pool) + bytes(32) + bytes(admin)
    keys = [a(dex, "w"), a(market, "sw"), a(quote), a(admin)]
    send(vm, payer, Instruction(core, terms, keys), "Core CreateMarket", market_key)
    m = read(vm, market, b"MKTP\0", 456, core)
    check(m[16:48] == bytes(dex) and m[112:144] == bytes(pool) and word(vm, market, 8) == 1
          and word(vm, market, 368) == 0 and word(vm, dex, 72) == 2, "bad market")

    keys = [a(pool, "w"), a(pk, "sw"), a(market), a(dex), a(quote), a(core), a(SYS)]
    send(vm, payer, Instruction(ins, pack("<BQQ", 0, cooldown, delay), keys), "Insurance InitPool")
    p = read(vm, pool, b"INSP", 168, ins)
    check(p[5] == 0 and p[8:] == pack("<QQ", cooldown, 0) + bytes(core) + bytes(dex)
          + bytes(market) + bytes(quote) + pack("<QQ", delay, 1), "bad insurance pool")
    return ins, core, pool, dex, market, vault


def deposit_ix(bank, receipt, owner, source, quote, amount, min_shares=0, *, new_receipt=True):
    ins, core, pool, dex, market, vault = bank
    keys = [a(pool, "w"), a(receipt, "sw" if new_receipt else "w"), a(owner, "s"),
            a(dex, "w"), a(market, "w"), a(source, "w"), a(quote), a(vault, "w"), a(TOKEN), a(core)]
    return Instruction(ins, pack("<BQQ", 1, amount, min_shares), keys)


def withdraw_ix(bank, receipt, owner, dest, quote, shares, min_out=1):
    ins, core, pool, dex, market, vault = bank
    keys = [a(pool, "w"), a(receipt, "w"), a(owner, "s"), a(dex), a(market, "w"),
            a(dest, "w"), a(quote), a(vault, "w"), a(TOKEN), a(core)]
    return Instruction(ins, pack("<BQQ", 2, shares, min_out), keys)


def request_ix(bank, receipt, owner, shares):
    ins, _, pool, _, market, _ = bank
    keys = [a(pool), a(receipt, "w"), a(owner, "s"), a(market)]
    return Instruction(ins, pack("<BQ", 4, shares), keys)


def simulate_loss(vm, bank, loss_amount):
    """Test-only shock. Reclassify cash into the buffer without touching the SPL vault.

    This fixture does not execute a trade, liquidation, or program transfer.
    All subsequent receipt pricing and withdrawals still go through the ELFs.
    """
    _, core, pool, dex, market, vault = bank
    before = vm.get_account(market)
    raw = bytearray(read(vm, market, b"MKTP", 456, core))
    check(raw[16:48] == bytes(dex) and raw[112:144] == bytes(pool), "unrelated market")
    cash, buffer = word(vm, market, 368), word(vm, market, 392)
    check(type(loss_amount) is int and 0 < loss_amount <= cash, "invalid loss in raw units")
    check(word(vm, vault, 64) == cash + buffer, "expected an isolated test market")
    raw[368:376], raw[392:400] = pack("<Q", cash - loss_amount), pack("<Q", buffer + loss_amount)
    vm.set_account(market, Account(before.lamports, bytes(raw), core, False, before.rent_epoch))
    print("FIXTURE  simulated insurance loss, raw units reclassified to buffer:", loss_amount)


def refused(vm, payer, ix, label, code, *signers):
    before = {m.pubkey: vm.get_account(m.pubkey) for m in ix.accounts if m.pubkey != payer.pubkey()}
    meta = send(vm, payer, ix, label, *signers, refuse=True)
    check(f"custom program error: {code:#x}" in "\n".join(meta.logs()), "wrong rejection: " + label)
    check(all(vm.get_account(key) == data for key, data in before.items()), "failed rollback")


def exercise(loss=0, delay=0, cooldown=0, *, reduced=False):
    vm, payer = fresh_vm()
    quote = new_mint(vm, payer)
    bank = setup(vm, payer, quote, cooldown=cooldown, delay=delay, reduced=reduced)
    ins, core, pool, dex, market, vault = bank
    owner, receipt = Keypair(), Keypair()
    who, ticket = owner.pubkey(), receipt.pubkey()
    tok, pk = ata(who, quote), payer.pubkey()
    keys = [a(pk, "sw"), a(tok, "w"), a(who), a(quote), a(SYS), a(TOKEN)]
    send(vm, payer, Instruction(ATA, b"\x01", keys), "create local ATA", verbose=False)
    amount = 100 * UNIT
    top_up = 10 * UNIT if delay else 0
    mint = Instruction(TOKEN, pack("<BQ", 7, amount + top_up), [a(quote, "w"), a(tok, "w"), a(pk, "s")])
    send(vm, payer, mint, "mint local mock quote", verbose=False)
    create(vm, payer, receipt, RECEIPT_SIZE, ins)

    def verify(shares, total, cash, returned, buffer=0):
        data = read(vm, ticket, b"INSR", RECEIPT_SIZE, ins)
        check(data[16:80] == bytes(pool) + bytes(who) and word(vm, ticket, 8) == shares
              and word(vm, ticket, 120) == shares and word(vm, pool, 16) == total, "share mismatch")
        check(word(vm, market, 368) == cash and word(vm, market, 392) == buffer
              and word(vm, vault, 64) == cash + buffer and word(vm, tok, 64) == returned
              and cash + buffer + returned == word(vm, quote, 36), "quote accounting mismatch")

    shares = amount - LOCKED
    refused(vm, payer, deposit_ix(bank, ticket, who, tok, quote, amount, shares + 1),
            "minimum shares one too high rejected", 510, receipt, owner)
    send(vm, payer, deposit_ix(bank, ticket, who, tok, quote, amount, shares),
         "first deposit via Core (1,000 raw shares locked)", receipt, owner, require_cpi=core)
    verify(shares, amount, amount, top_up)
    if cooldown:
        ready = word(vm, ticket, 80) + cooldown
        vm.warp_to_slot(ready - 1)
        refused(vm, payer, withdraw_ix(bank, ticket, who, tok, quote, shares),
                "cooldown one slot short rejected", 505, owner)
        vm.warp_to_slot(ready)
    if delay:
        send(vm, payer, request_ix(bank, ticket, who, shares), "request delayed exit", owner)
        unlock = vm.get_clock().slot + delay
        check([word(vm, ticket, off) for off in (88, 96, 112)] == [shares, unlock, shares],
              "wrong request or exit cap")
        # A direct signed donation to Core adds cash without issuing any shares.
        keys = [a(dex, "w"), a(market, "w"), a(who, "s"), a(tok, "w"), a(quote), a(vault, "w"), a(TOKEN)]
        send(vm, payer, Instruction(core, pack("<BQ", 8, top_up), keys),
             "Core insurance top-up after request", owner)
        verify(shares, amount, amount + top_up, 0)
        vm.warp_to_slot(unlock - 1)
        refused(vm, payer, withdraw_ix(bank, ticket, who, tok, quote, shares, shares),
                "one slot too early rejected", 513, owner)
        vm.warp_to_slot(unlock)
    if loss:
        simulate_loss(vm, bank, loss)
    cash = amount + top_up - loss
    part = shares * cash // amount
    payout = min(part, shares) if delay else part
    refused(vm, payer, withdraw_ix(bank, ticket, who, tok, quote, shares, payout + 1),
            "minimum payout one too high rejected", 515, owner)
    send(vm, payer, withdraw_ix(bank, ticket, who, tok, quote, shares, payout),
         "withdraw via Core", owner, require_cpi=core)
    verify(0, LOCKED, cash - payout, payout, loss)
    check(all(word(vm, ticket, off) == 0 for off in (88, 96, 112)), "request still pending")
    refund = vm.get_balance(ticket) + (vm.get_balance(who) or 0)
    close = Instruction(ins, bytes([3]), [a(ticket, "w"), a(who, "sw")])
    send(vm, payer, close, "return empty receipt rent to owner", owner)
    check(not vm.get_balance(ticket) and vm.get_balance(who) == refund, "wrong receipt rent refund")
    print(f"PASS  raw units: uncapped {part}, paid {payout}, cash left {cash - payout}, locked {LOCKED}")


if __name__ == "__main__":
    check(solders.__version__ == "0.29.0", "requires solders==0.29.0")
    print("Baseline with the four original handlers used by the v0.6 fixture.")
    exercise(reduced=True)
    print("Signed local tests with the pinned full Core and Insurance programs. Mock quote only.")
    exercise()
    exercise(loss=25 * UNIT, cooldown=5)
    exercise(delay=20)
