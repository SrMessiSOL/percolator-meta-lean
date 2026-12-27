"""Offline InitializeDao against the verified devnet snapshots in LiteSVM.

The v0.6.1 and v0.6.2 IDLs published in metaDAOproject/programs at
9736d016c3d1ee39560d8aee6a1148769f3e2e3a, sdk/src/futarchy/v0.6/types,
append two fields to the v0.6.0 instruction. This checks the shared layout,
without inferring a release version from a successful initialization.
"""
from struct import pack

from solders.token.associated import get_associated_token_address as ata

from bridge import (SYS, TOKEN, Account, Instruction, Keypair, Pubkey, a, addr, check,
                    getkey, read, read_fixture)
from create_dao import ATA, new_mint
from dao_liquidity import PERMISSIONLESS, signed
from devnet_replay import load
from settlement import DURATION, PRICE, disc, u128


def initialize(vm, payer, coin):
    """Use the fixed Genesis mint and a fresh quote in the same local bank."""
    mint = read(vm, coin, bytes(4), 82, TOKEN)
    check(mint[44:50] == bytes([6, 1, 0, 0, 0, 0]), "expected fixed six-decimal COIN")
    fixture = read_fixture()
    fut, sq = (getkey(fixture, name) for name in ("metaOwner", "squadsOwner"))
    for name, key in (("squads", sq), ("futarchy", fut)):
        vm.add_program(key, load(name))

    # Same global Squads fixture as create_dao.initialize. No member, signer,
    # DAO, or position is injected. The two deployed programs create the DAO.
    config = addr(sq, b"multisig", b"program_config")
    treasury = Pubkey.new_unique()
    fee = 1_000_000
    data = (disc("account:ProgramConfig") + bytes(Pubkey.new_unique()) + pack("<Q", fee)
            + bytes(treasury) + bytes(64))
    check(vm.get_account(config) is None, "existing Squads config")
    vm.set_account(config, Account(9_000_000, data, sq))
    vm.set_account(treasury, Account(5_000_000, b"", SYS))

    creator = Keypair()
    team = creator.pubkey()
    quote = new_mint(vm, payer)
    dao, bump = Pubkey.find_program_address([b"dao", bytes(team), pack("<Q", 1)], fut)
    ms = addr(sq, b"multisig", b"multisig", dao)
    vault = addr(sq, b"multisig", ms, b"vault", b"\0")
    limit = addr(sq, b"multisig", ms, b"spending_limit", dao)
    ba, qa = ata(dao, coin), ata(dao, quote)
    event = addr(fut, b"__event_authority")
    metas = [a(dao, "w"), a(team, "s"), a(payer.pubkey(), "sw"), a(SYS), a(coin), a(quote),
             a(ms, "w"), a(vault), a(sq), a(config), a(treasury, "w"), a(limit, "w"),
             a(ba, "w"), a(qa, "w"), a(TOKEN), a(ATA), a(event), a(fut)]
    # No initial spending limit. Team-sponsored and ordinary proposals have
    # identical thresholds. The only signers are this new creator and payer.
    twap = u128(PRICE // 10) + u128(PRICE // 500)
    min_quote, min_base, stake = 5_000_000_000, 50_000_000_000, 100_000_000
    threshold = 300
    args = twap + pack("<IQQQHIQBh", 0, min_quote, min_base, stake, threshold, DURATION,
                       1, 0, threshold) + bytes(team)
    ix = Instruction(fut, disc("global:initialize_dao") + args, metas)
    logs = signed(vm, payer, "devnet binaries create local DAO and multisig", [ix], creator)
    check(f"Program {sq} invoke [2]" in logs and vm.get_balance(treasury) == 5_000_000 + fee,
          "missing Squads invocation or local creation fee")

    # Serialized Dao in the initial Spot variant of PoolState.
    state = vm.get_account(dao)
    spot = state.data
    check(state.owner == fut and spot[:9] == disc("account:Dao") + b"\0"
          and spot[109:157] == bytes(48), "expected empty spot AMM")
    check(spot[157:285] == bytes(coin) + bytes(quote) + bytes(ba) + bytes(qa)
          and spot[285:326] == pack("<Q", 1) + bytes(team) + bytes([bump])
          and spot[326:454] == bytes(ms) + bytes(vault) + bytes(coin) + bytes(quote),
          "DAO identity, treasury or mint mismatch")
    settings = (pack("<IHI", 0, threshold, DURATION) + twap
                + pack("<IQQQQBh", 0, min_quote, min_base, stake, 1, 0, threshold) + bytes(team))
    check(spot[454:567] == settings, "unexpected governance settings or team")
    # v0.6.2 Dao fields after team_address. The optional proposals and
    # liquidator are absent, counters are fresh, typed proposals are enabled.
    check(spot[567:596] == bytes(28) + b"\x01", "unexpected typed governance settings")
    multi = vm.get_account(ms)
    roles = sorted([bytes(dao) + b"\x06", bytes(PERMISSIONLESS) + b"\x05"])
    check(multi.owner == sq and multi.data[:72] == disc("account:Multisig") + bytes(dao) * 2
          and multi.data[72:95] == b"\x01" + bytes(22)
          and multi.data[96:166] == pack("<I", 2) + b"".join(roles), "unexpected Squads roles")
    for asset, dest in ((coin, ba), (quote, qa)):
        read(vm, dest, bytes(asset) + bytes(dao) + bytes(8), 165, TOKEN)
    check(vm.get_account(coin).data == mint and vm.get_account(limit) is None,
          "mint changed or unexpected spending limit")
    print("PASS  fixed COIN, empty spot pool, typed proposals, original Squads members, mock config and fee")
    return vm, payer, fut, sq, dao, ms, coin, quote, ba, qa
