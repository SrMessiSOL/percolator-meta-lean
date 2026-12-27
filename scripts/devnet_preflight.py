"""Read public devnet accounts at one finalized slot. No wallet or transactions.

Exit 0 for matching dependency pins, 1 for discrepancies, 2 for a failed check.
Optional --save-fixtures build/devnet keeps the raw loader-v3 payloads, including
allocation padding, separate from the pinned copies used by the local tests.
"""
import argparse
from base64 import b64decode
from hashlib import sha256
import json
from pathlib import Path
from struct import unpack_from
import sys
from urllib.request import Request, urlopen

from solders.pubkey import Pubkey

from distribution_spl import ATA, TOKEN
from fixtures import FILES
from replay_sbf import ROOT, read_fixture
from settlement import VAULT, disc


RPC = "https://api.devnet.solana.com"
GENESIS = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"
V3 = Pubkey.from_string("BPFLoaderUpgradeab1e11111111111111111111111")
V2 = Pubkey.from_string("BPFLoader2111111111111111111111111111111111")
DEST = ROOT / "build" / "devnet"
FINAL = {"commitment": "finalized"}


def rpc(method, params):
    if method not in {"getGenesisHash", "getMultipleAccounts", "getMinimumBalanceForRentExemption"}:
        raise ValueError("unsupported RPC method")
    payload = json.dumps(dict(jsonrpc="2.0", id=1, method=method, params=params)).encode()
    request = Request(RPC, payload, {"Content-Type": "application/json"})
    with urlopen(request, timeout=30) as response:
        result = json.loads(response.read(16 * 1024 * 1024))
    if result.get("id") != 1 or "result" not in result or "error" in result:
        raise RuntimeError(f"{method} failed")
    return result["result"]


def pda(program):
    return Pubkey.find_program_address([bytes(program)], V3)[0]


def account(snapshot, key, owner, executable):
    obj = snapshot[key]
    if obj is None:
        raise ValueError("account missing")
    if obj["owner"] != str(owner) or obj["executable"] is not executable:
        raise ValueError("unexpected owner or executable flag")
    raw, encoding = obj["data"]
    data = b64decode(raw, validate=True)
    if encoding != "base64" or obj["space"] != len(data):
        raise ValueError("incomplete account data")
    return data


def program_data(snapshot, key):
    # solana-loader-v3-interface::state::UpgradeableLoaderState. A Program
    # points to the canonical ProgramData PDA, whose metadata uses 45 bytes.
    linked = pda(key)
    if account(snapshot, key, V3, True) != b"\x02\0\0\0" + bytes(linked):
        raise ValueError("wrong ProgramData link")
    raw = account(snapshot, linked, V3, False)
    if (raw[:4] != b"\x03\0\0\0" or raw[45:49] != b"\x7fELF" or raw[12] not in (0, 1)):
        raise ValueError("invalid ProgramData header or ELF")
    return raw[45:], unpack_from("<Q", raw, 4)[0]


def matches(payload, size, digest):
    # Only zero-filled capacity beyond the complete pinned binary is allowed.
    return (len(payload) >= size and sha256(payload[:size]).hexdigest() == digest
            and not any(payload[size:]))


def save_files(payloads, evidence):
    if DEST.resolve() != DEST or DEST.exists():
        raise ValueError("build/devnet must be a new directory inside this project")
    if set(payloads) != set(FILES):
        raise ValueError("incomplete snapshot, no files saved")
    DEST.mkdir(parents=True, exist_ok=False)
    for filename, data in payloads.items():
        with (DEST / filename).open("xb") as out:
            out.write(data)
    with (DEST / "evidence.json").open("x", encoding="utf-8", newline="\n") as out:
        json.dump(evidence, out, indent=2, sort_keys=True)
        out.write("\n")
    print("Saved three raw payloads and evidence.json in build/devnet")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save-fixtures", type=Path, metavar="build/devnet")
    args = parser.parse_args()
    if args.save_fixtures is not None and args.save_fixtures.absolute() != DEST:
        parser.error("the only supported destination is build/devnet")
    if rpc("getGenesisHash", []) != GENESIS:
        raise ValueError("unexpected genesis hash, stopping before account reads")

    fixture = read_fixture()
    squads = Pubkey.from_bytes(fixture["squadsOwner"])
    programs = {"squads.so": squads, "futarchy.so": Pubkey.from_bytes(fixture["metaOwner"]),
                "conditional_vault.so": VAULT}
    config = Pubkey.find_program_address([b"multisig", b"program_config"], squads)[0]
    keys = [*programs.values(), TOKEN, ATA]
    keys += [pda(key) for key in keys] + [config]
    result = rpc("getMultipleAccounts", [list(map(str, keys)), {**FINAL, "encoding": "base64"}])
    slot = result["context"]["slot"]
    snapshot = dict(zip(keys, result["value"], strict=True))
    print(f"Solana devnet, finalized slot {slot}, genesis {GENESIS}")
    sizes = {row.split()[0]: int(row.split()[1]) for row in
             (ROOT / "results" / "fixtures.txt").read_text(encoding="utf-8").splitlines() if row}
    evidence = {"genesisHash": GENESIS, "slot": slot, "programs": {}, "sha256": {}}
    payloads = {}
    ok = True
    complete = True
    for name, key in programs.items():
        try:
            data, deployed = program_data(snapshot, key)
            if deployed > slot:
                raise ValueError("deployment after snapshot")
        except ValueError as err:
            print(f"FAIL {name} {key} {err}")
            complete = False
            continue
        same = matches(data, sizes[name], FILES[name][1])
        ok &= same
        payloads[name] = data
        evidence["sha256"][name] = sha256(data).hexdigest()
        evidence["programs"][name] = dict(programId=str(key), programData=str(pda(key)),
                                          deploymentSlot=deployed, bytes=len(data), matchesFixture=same)
        print(f"{'MATCH' if same else 'DIFF'} {name} {key} executable v3, {len(data)} bytes")

    for name, key in (("SPL Token", TOKEN), ("Associated Token", ATA)):
        try:
            if snapshot[key] and snapshot[key]["owner"] == str(V2):
                if not account(snapshot, key, V2, True).startswith(b"\x7fELF"):
                    raise ValueError("invalid legacy ELF")
            else:
                program_data(snapshot, key)
            print(f"OK {name} executable, loader checked only")
        except ValueError as err:
            print(f"FAIL {name} {err}")
            complete = False
    try:
        raw = account(snapshot, config, squads, False)
        if len(raw) < 80 or raw[:8] != disc("account:ProgramConfig"):
            raise ValueError("unexpected ProgramConfig data")
        print("OK Squads config PDA, owner and discriminator")
    except ValueError as err:
        print(f"FAIL Squads config {err}")
        complete = False

    if not complete:
        raise ValueError("incomplete deployment checks, refusing to save a snapshot")

    print("No deployment IDs assumed for local GenesisEscrow, DecisionGov or Percolator programs.")
    if args.save_fixtures is not None:
        save_files(payloads, evidence)
    rent = rpc("getMinimumBalanceForRentExemption", [384, FINAL])
    print(f"Rent exemption for one 384-byte insured config only: {rent} lamports")
    return 0 if ok else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, RuntimeError, OSError, KeyError, TypeError) as error:
        print(f"Preflight failed ({type(error).__name__})",
              str(error) if type(error) in (ValueError, RuntimeError) else "", file=sys.stderr)
        sys.exit(2)
