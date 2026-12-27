"""Offline regression test for the compiled DecisionGov adapter.

Requires Python 3.13 and solders==0.29.0. Run from the project directory:
    python -B scripts/replay_sbf.py [build/DecisionGov.so]

LiteSVM signature verification is OFF for synthetic direct instructions:
two expected CPI signer flags belong to PDAs. No real signatures, network,
Squads invocation, market settlement or Percolator consumption are tested.
The only programs being exercised here are the locally supplied adapter and
the VM's own runtime. No private keys or RPC client are used.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path
import re
import struct

import solders
from solders.account import Account
from solders.instruction import AccountMeta, Instruction
from solders.litesvm import LiteSVM
from solders.message import Message
from solders.pubkey import Pubkey
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata
from solders.transaction_status import (
    InstructionErrorFieldless as Err,
    TransactionErrorInstructionError,
)

ROOT = Path(__file__).resolve().parents[1]
SLOT = 12_000
BALANCE = 9_000_000
NAMES = ("vault", "ephemeral", "futarchy", "squads", "transaction", "output")
PROPOSAL = struct.Struct("<4sBBBB32sQ32s32sQQQQ")
PAYER = Pubkey.from_bytes(bytes([0x44]) * 32)  # Only a synthetic VM account.


def check(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def read_fixture() -> dict[str, bytes]:
    source = (ROOT / "DecisionGov" / "Fixture.lean").read_text(encoding="utf-8")
    parts = re.findall(r"def\s+(\w+)\s*:\s*ByteArray\s*:=\s*⟨#\[([\d,\s]+)\]⟩", source)
    data = {name: bytes(map(int, raw.strip().rstrip(",").split(","))) for name, raw in parts}
    for key in (*NAMES, "program", "metaOwner", "squadsOwner", "dao", "target"):
        check(len(data[key]) == 32, f"wrong fixture pubkey size for {key}")
    check(len(data["futarchyData"]) == 354 and len(data["transactionData"]) == 391,
          "unexpected proposal or stored message length")
    check(data["ixData"] == b"\x01" + data["target"] + struct.pack("<QQ", 500, 20_000),
          "unexpected fixture instruction")
    return data


def replace_byte(buf: bytes, offset: int, value: int) -> bytes:
    return buf[:offset] + bytes([value]) + buf[offset + 1:]


def replay(elf: bytes, fixture: dict[str, bytes]) -> None:
    key = {name: Pubkey.from_bytes(raw) for name, raw in fixture.items() if len(raw) == 32}
    system = Pubkey.default()
    # Zero history keeps an identical second message from being discarded by
    # the VM's duplicate-transaction cache before the adapter gets to see it.
    vm = LiteSVM().with_sigverify(False).with_transaction_history(0)
    vm.add_program(key["program"], elf)
    vm.set_account(PAYER, Account(100_000_000, b"", system))

    def invoke(label: str, expected=None, *, slot=SLOT, failed=False, unauthorized=False,
               vault=True, ephemeral=True, changed_weight=False, repeat=False) -> None:
        vm.warp_to_slot(slot)
        if not repeat:
            market = fixture["futarchyData"]
            if failed:
                market = replace_byte(market, 52, 3)
            accounts = (
                (system, b""), (system, b""),
                (key["squadsOwner"] if unauthorized else key["metaOwner"], market),
                (key["squadsOwner"], fixture["squadsData"]),
                (key["squadsOwner"], fixture["transactionData"]),
                (key["program"], bytes(144)),
            )
            for name, (owner, data) in zip(NAMES, accounts, strict=True):
                vm.set_account(key[name], Account(BALANCE, data, owner, False, 42))

        flags = (vault, ephemeral, False, False, False, False)
        metas = [AccountMeta(key[name], flag, name in ("vault", "output"))
                 for name, flag in zip(NAMES, flags, strict=True)]
        data = fixture["ixData"]
        if changed_weight:
            data = replace_byte(data, 33, data[33] ^ 1)
        ix = Instruction(key["program"], data, metas)
        msg = Message.new_with_blockhash([ix], PAYER, vm.latest_blockhash())
        before = {name: vm.get_account(key[name]) for name in NAMES}

        # This is LiteSVM's in-memory state transition, not an RPC client.
        result = vm.send_transaction(Transaction.new_unsigned(msg))
        refused = isinstance(result, FailedTransactionMetadata)
        meta = result.meta() if refused else result
        logs = "\n".join(meta.logs())
        check(f"Program {key['program']} invoke [1]" in logs,
              f"{label} did not reach adapter: {result}")
        check(meta.compute_units_consumed() > 0, f"{label} consumed no CU")
        if expected is None:
            check(not refused, f"{label} rejected: {result}")
        else:
            check(refused and result.err() == TransactionErrorInstructionError(0, expected),
                  f"{label} expected {expected}, got {result}")

        for name in NAMES:
            after = vm.get_account(key[name])
            if name != "output" or refused:
                check(after == before[name], f"{label} changed {name}")
                continue
            check(after is not None and after.owner == key["program"]
                  and after.lamports == BALANCE and not after.executable,
                  f"{label} changed output metadata")
            fields = PROPOSAL.unpack(after.data)
            check(fields == (b"GVRP", 1, 1, 0, 0, fixture["dao"], 7, fixture["target"],
                             bytes(32), 500, slot, 0, 0), f"unexpected output: {fields!r}")
            print(f"  GovProposal {len(after.data)} bytes, id={fields[6]}, "
                  f"weight={fields[9]} bps, slot={fields[10]}")
        status = f"rejected ({expected})" if refused else "published"
        print(f"PASS  {label}: {status}, {meta.compute_units_consumed()} CU")

    invoke("approved")
    invoke("repeat against published account", Err.InvalidAccountData, repeat=True)
    invoke("FAIL outcome", Err.InvalidAccountData, failed=True)
    invoke("untrusted proposal owner", Err.InvalidAccountData, unauthorized=True)
    invoke("missing vault signer flag", Err.MissingRequiredSignature, vault=False)
    invoke("missing ephemeral signer flag", Err.MissingRequiredSignature, ephemeral=False)
    invoke("weight differs from recorded action", Err.InvalidAccountData, changed_weight=True)
    invoke("deadline reached", Err.InvalidAccountData, slot=20_000)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", nargs="?", type=Path, default=ROOT / "build" / "DecisionGov.so")
    args = parser.parse_args()
    check(solders.__version__ == "0.29.0", "use solders==0.29.0")
    print("Offline LiteSVM, sigverify OFF, synthetic signer flags, direct calls only. "
          "No Squads CPI, MetaDAO or Percolator execution.")
    fixture = read_fixture()
    elf = args.elf.read_bytes()
    check(elf.startswith(b"\x7fELF") and elf[48:52] == b"\x03\0\0\0", "expected an sBPF v3 ELF")
    print(f"{args.elf.name} {len(elf)} bytes, sha256={sha256(elf).hexdigest()}")
    replay(elf, fixture)


if __name__ == "__main__":
    main()
