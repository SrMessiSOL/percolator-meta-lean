"""Replay a recorded set of Solana devnet programs in LiteSVM. No RPC or wallet."""
import json
from hashlib import sha256

import solders
from solders.pubkey import Pubkey

from bridge import check, squads_only
from create_dao import initialize
from devnet_preflight import DEST, GENESIS, ROOT, VAULT, pda, read_fixture


def load(name):
    """Require the committed deployment, program ID, length and hash before loading."""
    expected = json.loads((ROOT / "results/devnet-snapshot.json").read_text(encoding="utf-8"))
    observed = json.loads((DEST / "evidence.json").read_text(encoding="utf-8"))
    check(expected["genesisHash"] == observed["genesisHash"] == GENESIS, "wrong chain")
    check(observed["slot"] >= expected["slot"], "older snapshot")
    keys = read_fixture()
    ids = {"conditional_vault": VAULT, "squads": Pubkey.from_bytes(keys["squadsOwner"]),
           "futarchy": Pubkey.from_bytes(keys["metaOwner"])}
    program = ids[name]
    filename = name + ".so"
    record = expected["programs"][filename]
    check(record == observed["programs"][filename] and record["deploymentSlot"] <= observed["slot"]
          and record["programId"] == str(program) and record["programData"] == str(pda(program)),
          f"deployment changed for {name}, review this snapshot first")
    data = (DEST / filename).read_bytes()
    check(len(data) == record["bytes"] and sha256(data).hexdigest() ==
          expected["sha256"][filename] == observed["sha256"][filename],
          f"unrecognized program data for {name}")
    return data


def check_dependencies():
    check(solders.__version__ == "0.29.0", "requires solders==0.29.0")
    for name in ("squads", "futarchy", "conditional_vault"):
        elf = load(name)
        print(f"PASS  devnet {name} verified, {len(elf)} bytes")
    print("Local signed Squads calls with a synthetic approved proposal and local adapter")
    squads_only(squads_loader=load)
    try:
        initialize(program_loader=load)
    except AssertionError as error:
        message = str(error)
        check("Instruction: InitializeDao" in message and "InstructionDidNotDeserialize" in message
              and "Error Number: 102" in message, "unexpected initialize error: " + message)
        print("EXPECTED  devnet Futarchy rejects the v0.6.0 InitializeDao payload with Anchor 102")
    else:
        raise AssertionError("expected the recorded v0.6.0 layout mismatch")


if __name__ == "__main__":
    check_dependencies()
