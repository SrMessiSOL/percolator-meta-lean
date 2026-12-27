"""Offline unit checks for the read-only deployment and oracle comparisons."""
from base64 import b64encode
from hashlib import sha256
from struct import pack, pack_into
from types import SimpleNamespace
from unittest.mock import patch

import devnet_preflight as probe
from bridge import check
from trade_history import TradeHistory


def rejected(f, error):
    try:
        f()
    except (ValueError, AssertionError) as exc:
        check(error in str(exc), "unexpected refusal: " + str(exc))
        return
    raise AssertionError("expected refusal: " + error)


def encoded(data, active):
    return dict(owner=str(probe.V3), executable=active, space=len(data),
                data=[b64encode(data).decode(), "base64"])


def check_loader():
    payload = b"\x7fELF" + b"sample"
    digest = sha256(payload).hexdigest()
    size = len(payload)
    check(probe.matches(payload, size, digest) and probe.matches(payload + bytes(64), size, digest),
          "valid program or padding rejected")
    for data in (payload[:-1], b"0" + payload[1:], payload + b"\x01"):
        check(not probe.matches(data, size, digest), "truncation, different ELF or tail accepted")
    key = probe.VAULT
    linked = probe.pda(key)
    program = pack("<I", 2) + bytes(linked)
    raw = pack("<IQ", 3, 123) + bytes(33) + payload
    accounts = {key: encoded(program, True), linked: encoded(raw, False)}
    check(probe.program_data(accounts, key) == (payload, 123), "wrong payload")
    for changed, bad, error in (
        (key, None, "account missing"),
        (key, encoded(program, False), "unexpected owner"),
        (key, encoded(program[:4] + bytes(32), True), "wrong ProgramData link"),
        (linked, encoded(raw[:45], False), "invalid ProgramData"),
        (linked, encoded(raw, True), "unexpected owner"),
        (linked, dict(encoded(raw, False), owner=str(key)), "unexpected owner"),
    ):
        rejected(lambda: probe.program_data({**accounts, changed: bad}, key), error)
    with patch.object(probe.sys, "argv", ["devnet_preflight.py"]), \
            patch.object(probe, "rpc", return_value="unknown") as rpc:
        rejected(probe.main, "unexpected genesis")
        rpc.assert_called_once_with("getGenesisHash", [])
    print("PASS  offline deployment identity, ELF length, padding and chain checks")


def check_twap():
    # A price of 200 moves the previous observation of 100 up by one step of 20.
    # The clock advances 100s. Only 75s follow the start delay.
    before = bytearray(409)
    after = bytearray(409)
    vm = SimpleNamespace(get_account=lambda _: SimpleNamespace(data=after))
    history = SimpleNamespace(vm=vm, dao=None)
    for off in (141, 273):
        pack_into("<qq", before, off + 16, 50, 50)
        pack_into("<Q", before, off + 48, 100)
        pack_into("<Q", before, off + 64, 20)
        pack_into("<IQQ", before, off + 96, 25, 200, 10**12)
        pack_into("<q", after, off + 16, 150)
        pack_into("<Q", after, off + 48, 120)
    for previous, value in ((True, 7500), (False, 9000)):
        for off in (141, 273):
            pack_into("<Q", after, off, value)
        TradeHistory.verify_observations(history, before, 150, prior_weighted=previous)
        rejected(lambda: TradeHistory.verify_observations(history, before, 150,
                                                          prior_weighted=not previous),
                 "oracle differs")
    print("PASS  independent TWAP accounting distinguishes previous and new observation")


if __name__ == "__main__":
    check_loader()
    check_twap()
