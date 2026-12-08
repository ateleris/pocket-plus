"""Conformance with the reference implementation, through the C API.

The vectors of scala/src/test/res/test-vectors come from https://github.com/tanagraspace/ccsds124 and
were generated with the ESA reference implementation: a conformant compressor produces their
compressed streams byte for byte, and decompressing these streams gives back the inputs.

A stream is the concatenation of the output vectors, each one zero-padded to a byte boundary.
"""
import json
import os

import pytest

from streams import compress_stream, decompress_stream

_VECTORS = os.path.join(
    os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))),
    "scala", "src", "test", "res", "test-vectors")


# ---- differential cases: explicit flags, vector lengths that are not a whole number of bytes ----

def _differential_cases():
    with open(os.path.join(_VECTORS, "differential", "cases.json"), encoding="utf-8") as fh:
        return json.load(fh)["cases"]


@pytest.mark.parametrize("case", _differential_cases(), ids=lambda c: c["id"])
def test_differential_case(case):
    f = case["F"]
    packets = [bytes.fromhex(p) for p in case["packets"]]
    flags = [(case["R"], bool(fl["pt"]), bool(fl["ft"]), bool(fl["rt"])) for fl in case["flags"]]
    golden = bytes.fromhex(case["compressed"])

    assert compress_stream(f, bytes.fromhex(case["m0"]), packets, flags).hex() == golden.hex()

    decoded, used = decompress_stream(f, golden, len(packets))
    assert decoded == packets
    assert used == len(golden)


# ---- reference vectors: the flag schedule of the reference compressor ----

def _schedule(count, pt, ft, rt, robustness):
    """The (R_t, p_t, f_t, r_t) of the reference compressor for count packets: each flag is set once
    every `period` packets, by a countdown that starts at the second packet; the first packet, then
    those up to t = R, send the mask and the uncompressed input without a new mask."""
    counters = {"pt": pt, "ft": ft, "rt": rt}
    periods = dict(counters)

    def tick(name):
        if counters[name] == 1:
            counters[name] = periods[name]
            return True
        counters[name] -= 1
        return False

    flags = []
    for t in range(count):
        if t == 0:
            send, new, unc = True, False, True
        else:
            send, new, unc = tick("ft"), tick("pt"), tick("rt")
            if t <= robustness:
                send, new, unc = True, False, True
        flags.append((robustness, new, send, unc))
    return flags


_REFERENCE = [("simple", "simple.bin"), ("hiro", "hiro.bin"), ("edge-cases", "edge-cases.bin"),
              ("housekeeping", "housekeeping.bin"), ("venus-express", "venus-express.ccsds")]


@pytest.mark.parametrize("name,file", _REFERENCE, ids=[n for n, _ in _REFERENCE])
def test_reference_vector(name, file):
    with open(os.path.join(_VECTORS, "expected-output", f"{name}-metadata.json"), encoding="utf-8") as fh:
        meta = json.load(fh)["compression"]
    with open(os.path.join(_VECTORS, "input", file), "rb") as fh:
        data = fh.read()
    with open(os.path.join(_VECTORS, "expected-output", file + ".pkt"), "rb") as fh:
        golden = fh.read()

    nb = meta["packet_length"]
    f = 8 * nb
    packets = [data[i:i + nb] for i in range(0, len(data), nb)]
    params = meta["parameters"]
    flags = _schedule(len(packets), params["pt"], params["ft"], params["rt"], params["robustness"])

    # Compared as a whole, not with ==: on a failure pytest would diff megabytes
    compressed = compress_stream(f, None, packets, flags)
    assert len(compressed) == len(golden)
    assert compressed == golden, "the compressed stream differs from the reference"

    decoded, used = decompress_stream(f, golden, len(packets))
    assert used == len(golden)
    assert b"".join(decoded) == data, "the decompressed stream differs from the input"
