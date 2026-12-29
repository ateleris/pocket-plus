"""Packet boundaries and error recovery through the generated decoder."""
import json
from pathlib import Path

import pytest

import pocketplus
from pocketplus import _native


def test_reference_streams():
    cases = Path(__file__).parents[2] / "scala/src/test/res/test-vectors/differential/cases.json"
    for case in json.loads(cases.read_text(encoding="utf-8"))["cases"]:
        n = case["F"]
        stream = bytes.fromhex(case["compressed"])
        decoder = pocketplus.Decompressor(n)
        for packet in case["packets"]:
            vector, used = decoder.decompress(stream, len(stream) * 8)
            assert vector == pocketplus.unpack_bits(bytes.fromhex(packet), n), case["id"]
            stream = stream[(used + 7) // 8:]
        assert not stream, case["id"]


def test_padding_checked_before_commit():
    # Make a packet which changes both the mask and the input. If the decoder
    # commits on rejection, the next unchanged vector would need an extra bit.
    encoder = pocketplus.Compressor(8)
    first = encoder.compress([False] * 8, 0, False, True, True)
    changed = [True] + [False] * 7
    second = encoder.compress(changed, 0, False, False, False)
    assert len(second) == 17
    padded = pocketplus.pack_bits(second)
    nonzero = padded[:-1] + bytes([padded[-1] | 1])
    decoder = pocketplus.Decompressor(8)
    assert decoder.decompress_packet(pocketplus.pack_bits(first)) == ([False] * 8, len(first))
    for malformed in (b"", padded[:-1], nonzero, padded + b"\x00"):
        with pytest.raises(ValueError, match=f"error {_native.ERR_MALFORMED}"):
            decoder.decompress_packet(malformed)
    unchanged_encoder = pocketplus.Compressor(8)
    unchanged_encoder.compress([False] * 8, 0, False, True, True)
    unchanged = unchanged_encoder.compress([False] * 8, 0, False, False, False)
    assert decoder.decompress(pocketplus.pack_bits(unchanged), len(unchanged)) == ([False] * 8, len(unchanged))

    # The prefix interface deliberately ignores the suffix. A fresh decoder
    # reading the padded packet must reconstruct the same bits.
    check = pocketplus.Decompressor(8)
    check.decompress_packet(pocketplus.pack_bits(first))
    assert check.decompress(nonzero, 24) == (changed, len(second))
    assert decoder.decompress_packet(padded) == (changed, len(second))


def test_truncated_prefix():
    vector = [True, False, True, False, True, False, True]
    packet = pocketplus.Compressor(7).compress(vector, 0, False, True, True)
    data = pocketplus.pack_bits(packet)
    decoder = pocketplus.Decompressor(7)
    for n in range(len(packet)):
        with pytest.raises(ValueError, match=f"error {_native.ERR_MALFORMED}"):
            decoder.decompress(data, n)
    assert decoder.decompress(data, len(packet)) == (vector, len(packet))
    with pytest.raises(ValueError, match="packet_bits"):
        decoder.decompress(data, 8 * len(data) + 1)


@pytest.mark.parametrize("n", [1, 7, 8, 33, 64, 720])
def test_long_suffix(n, monkeypatch):
    # A stream can go on past the longest output vector, which is all that the shim copies. The
    # first packet is a long one: an alternating initial mask, sent in full with the raw input.
    vector = [i % 3 == 0 for i in range(n)]
    initial_mask = [i % 2 == 0 for i in range(n)]
    packet = pocketplus.Compressor(n, initial_mask).compress(vector, 7, False, True, True)
    data = pocketplus.pack_bits(packet)
    capacity = pocketplus.output_capacity_bits(n)
    copy = _native._buf

    def bounded_copy(chunk):
        assert len(chunk) <= (capacity + 7) // 8
        return copy(chunk)

    monkeypatch.setattr(_native, "_buf", bounded_copy)
    for suffix in (b"\x00", b"\xff"):
        stream = data + suffix * (2 * capacity)
        decoder = pocketplus.Decompressor(n)
        with pytest.raises(ValueError, match="packet_bits"):
            decoder.decompress(stream, 8 * len(stream) + 1)
        assert decoder.decompress(stream, 8 * len(stream)) == (vector, len(packet))
