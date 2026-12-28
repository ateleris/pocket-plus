"""Exercise the generated encoder through the public byte-oriented shim."""
import ctypes
import json
from pathlib import Path

import pocketplus
from pocketplus import _native


def test_reference_packets():
    cases = Path(__file__).parents[2] / "scala/src/test/res/test-vectors/differential/cases.json"
    for case in json.loads(cases.read_text(encoding="utf-8"))["cases"]:
        n = case["F"]
        mask = pocketplus.unpack_bits(bytes.fromhex(case["m0"]), n)
        compressor = pocketplus.Compressor(n, mask)
        stream = bytearray()
        for packet, flags in zip(case["packets"], case["flags"], strict=True):
            vector = pocketplus.unpack_bits(bytes.fromhex(packet), n)
            bits = compressor.compress(vector, case["R"], flags["pt"], flags["ft"], flags["rt"])
            stream.extend(pocketplus.pack_bits(bits))
        assert stream == bytes.fromhex(case["compressed"]), case["id"]


def test_short_buffer_then_exact_fit():
    # Retry the same change with just enough space. A premature state update
    # would remove the change from X_t and produce a different packet.
    compressor = pocketplus.Compressor(8)
    compressor.compress([False] * 8, 0, False, True, True)
    vector = (ctypes.c_uint8 * 1)(0x80)
    out = (ctypes.c_uint8 * 4)()

    def encode(capacity):
        return _native._lib.pp_compress(compressor._h, vector, 0, False, False, False, out, capacity)

    # X_t = 00000001 in scan order. D_0 was zero, so V_t = 1.
    # e_t = 0, d_t = 1 and u_t = 1.
    expected = "11000110" + "10" + "0001" + "0" + "1" + "1"
    for capacity in range(len(expected)):
        assert encode(capacity) == _native.ERR_CAPACITY
    assert encode(len(expected)) == len(expected)
    assert bytes(out[:3]) == pocketplus.pack_bits([b == "1" for b in expected])
