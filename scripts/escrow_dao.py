"""Run compiled Genesis and both signed MetaDAO markets in one local bank."""
import argparse
from hashlib import sha256
from pathlib import Path
from struct import unpack_from

from solders.pubkey import Pubkey

import solders

import dao_liquidity
import escrow_trace
from bridge import check, read
from replay_sbf import ROOT


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("trace", type=Path)
    cli.add_argument("--insured", action="store_true", help="use Percolator Insurance receipts")
    cli.add_argument("--devnet-snapshot", action="store_true", help="local replay of verified devnet ELFs")
    args = cli.parse_args()
    if args.devnet_snapshot:
        from devnet_replay import check_dependencies
        check_dependencies()
    check(solders.__version__ == "0.29.0", "expected solders==0.29.0")
    elf = (ROOT / "build" / "GenesisEscrow.so").read_bytes()
    check(elf[:4] == b"\x7fELF" and int.from_bytes(elf[48:52], "little") == 3,
          "expected sBPF v3")
    digest = sha256(elf).hexdigest()
    check(digest == (ROOT / "results" / "escrow.sha256").read_text().strip(),
          "unrecognized GenesisEscrow binary")
    print(f"GenesisEscrow.so {len(elf)} bytes SHA-256 {digest}")
    if args.insured:
        import insured_genesis
        import core_market
        bank = insured_genesis.run(args.trace)
        core_market.run(bank)
    else:
        bank = escrow_trace.full_bank(args.trace)
    vm, payer, coin, signers = bank.vm, bank.payer, bank.coin, bank.signers
    winner = Pubkey.from_bytes(bank.config()[200:232])
    data = read(vm, winner, b"PLN1", 176 + 48 * len(signers), bank.program)
    mode, key, index, base, quote, policy = unpack_from("<Q32s4Q", data, 104)
    entry = 176 + 48 * index
    check(data[8:40] == bytes(bank.cfg) and mode == 1 and policy == 0 and
          key == bytes(signers[3].pubkey()) == data[entry:entry + 32] and
          (base, quote) == (dao_liquidity.BASE, dao_liquidity.QUOTE) and
          escrow_trace.word(data, entry + 40) == 1,
          "selected offer does not authorize this voluntary fixture")
    print("PASS  LP identity, claimed allocation and intended pair match the sealed proposal")
    print("Continue from the full election in the original bank. The LP uses independent quote.")
    if args.insured:
        before_pool = bank.pool_state()
        check(before_pool == (insured_genesis.LOCKED, insured_genesis.LOCKED, 0),
              "unresolved deposits or unexpected insurance loss")
    before = vm.get_account(coin)
    context, _ = dao_liquidity.run(vm, payer, coin, signers, trades=True,
                                   devnet_snapshot=args.devnet_snapshot)
    check(context[0] is vm and context[6] == coin and context[7] != bank.quote and
          bank.balance(bank.auth, bank.quote) == 0 and vm.get_account(coin) == before,
          "original COIN mint must survive both markets unchanged")
    if args.insured:
        check(bank.pool_state() == before_pool, "LP or governance changed the insurance pool")
        print("PASS  insurance cash and locked shares unchanged through governance")
    if args.devnet_snapshot:
        print("PASS  one local bank and fixed COIN mint through the rejected proposal")
    else:
        print("PASS  one bank and fixed COIN mint from Genesis to final DAO redemption")


if __name__ == "__main__":
    main()
