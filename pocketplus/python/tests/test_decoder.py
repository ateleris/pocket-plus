"""Packet boundaries and error recovery through the generated decoder."""
import json
import random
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
    unchanged_encoder = pocketplus.Compressor(8)
    unchanged_encoder.compress([False] * 8, 0, False, True, True)
    unchanged = unchanged_encoder.compress([False] * 8, 0, False, False, False)
    for malformed in (b"", padded[:-1], nonzero, padded + b"\x00"):
        # A rejected packet counts as missed. Both packets above have V_1 = 1, so they still decode
        # after one rejection, but not after two.
        for packet, vector in ((unchanged, [False] * 8), (second, changed)):
            for rejections in (1, 2):
                decoder = pocketplus.Decompressor(8)
                assert decoder.decompress_packet(pocketplus.pack_bits(first)) == ([False] * 8, len(first))
                for _ in range(rejections):
                    with pytest.raises(ValueError, match=f"error {_native.ERR_MALFORMED}"):
                        decoder.decompress_packet(malformed)
                if rejections == 1:
                    assert decoder.decompress(pocketplus.pack_bits(packet), len(packet)) == (vector, len(packet))
                else:
                    with pytest.raises(ValueError, match=f"error {_native.ERR_NOT_GUARANTEED}"):
                        decoder.decompress(pocketplus.pack_bits(packet), len(packet))

    # The prefix interface deliberately ignores the suffix. A fresh decoder
    # reading the padded packet must reconstruct the same bits.
    check = pocketplus.Decompressor(8)
    check.decompress_packet(pocketplus.pack_bits(first))
    assert check.decompress(nonzero, 24) == (changed, len(second))
    check = pocketplus.Decompressor(8)
    check.decompress_packet(pocketplus.pack_bits(first))
    assert check.decompress_packet(padded) == (changed, len(second))


def test_selection_widened_without_f_t():
    # c_t = 1 widens the selection of u_t to X_t OR M_t whatever d_t and f_t are. Our encoder never
    # writes d_t = f_t = r_t = 0, so change the end of a packet with c_t = d_t = 1 by hand.
    encoder = pocketplus.Compressor(4)
    decoder = pocketplus.Decompressor(4)
    for vector, new_mask, full in (("0011", False, True), ("0111", False, True), ("0111", True, False)):
        packet = encoder.compress([b == "1" for b in vector], 1, new_mask, full, full)
        decoder.decompress(pocketplus.pack_bits(packet), len(packet))
    packet = encoder.compress([False, True, True, False], 1, True, False, False)
    assert packet[-4:] == [True, True, False, True]  # c_t, d_t, then bits 3 and 1 of I_t
    # c_t = 1, d_t = f_t = r_t = 0, then 0 for both bits. With M_t alone only bit 3 would be read.
    packet = packet[:-4] + [True, False, False, False, False, False]
    assert decoder.decompress(pocketplus.pack_bits(packet), len(packet)) == ([False, False, True, False], len(packet))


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


REJECTED = "rejected"
REJECTIONS = (f"error {_native.ERR_MALFORMED}", f"error {_native.ERR_NOT_GUARANTEED}")


def _stream(n, steps, robustness, seed, *, refresh=0, extra=0.1):
    """Correlated vectors and their packets. The first `robustness` + 1 packets carry everything, as
    does every `refresh`-th one. Each other flag f_t or r_t is set with probability `extra`."""
    rng = random.Random(seed)
    encoder = pocketplus.Compressor(n, [rng.random() < 0.5 for _ in range(n)])
    vector = [rng.random() < 0.5 for _ in range(n)]
    active = [rng.random() < 0.3 for _ in range(n)]
    vectors, packets = [], []
    for t in range(steps):
        if rng.random() < 0.1:
            active = [rng.random() < 0.3 for _ in range(n)]
        vector = [b ^ (a and rng.random() < 0.5) for b, a in zip(vector, active)]
        full = t <= robustness or (refresh and t % refresh == 0)
        packet = encoder.compress(vector, robustness, rng.random() < 0.2,
                                  full or rng.random() < extra, full or rng.random() < extra)
        vectors.append(vector)
        packets.append(packet)
    return vectors, packets


def _decode_with_losses(n, packets, lost, *, padded):
    """The decoded vectors, with None for the lost packets and REJECTED for those that the decoder
    refuses. With a mask that is too old, a good packet can also look malformed."""
    decoder = pocketplus.Decompressor(n)
    result = []
    for packet, is_lost in zip(packets, lost):
        if is_lost:
            decoder.packet_lost()
            result.append(None)
            continue
        data = pocketplus.pack_bits(packet)
        try:
            vector, used = decoder.decompress_packet(data) if padded else decoder.decompress(data, len(packet))
            assert used == len(packet)
            result.append(vector)
        except ValueError as error:
            assert str(error).endswith(REJECTIONS)  # and the packet counts as missed
            result.append(REJECTED)
    return result


@pytest.mark.parametrize("padded", [False, True])
@pytest.mark.parametrize("robustness", range(8))
@pytest.mark.parametrize("n", [1, 8, 33, 100])
def test_losses_within_robustness(n, robustness, padded):
    # Up to R_t lost packets in a row: every packet that arrives gives the right vector.
    vectors, packets = _stream(n, 200, robustness, seed=n + robustness)
    lost, run = [], 0
    rng = random.Random(robustness)
    for t in range(len(packets)):
        run = run + 1 if run < robustness and rng.random() < 0.6 else 0
        lost.append(run > 0)
    expected = [None if is_lost else vector for vector, is_lost in zip(vectors, lost)]
    assert _decode_with_losses(n, packets, lost, padded=padded) == expected


@pytest.mark.parametrize("n", [1, 8, 33, 100])
@pytest.mark.parametrize("rate", [0.3, 0.7, 0.95])
def test_any_losses_never_give_a_wrong_vector(n, rate):
    rejected = recovered = 0
    for robustness in range(8):
        vectors, packets = _stream(n, 200, robustness, seed=robustness, refresh=40)
        rng = random.Random(robustness)
        lost = [rng.random() < rate for _ in packets]
        for vector, is_lost, result in zip(vectors, lost, _decode_with_losses(n, packets, lost, padded=False)):
            if is_lost:
                assert result is None
            elif result is REJECTED:
                rejected += 1
            else:
                assert result == vector
                recovered += 1
    assert rejected > 0 and recovered > 0


def test_one_loss_too_many():
    # After R_t = 1 loss, X_t still covers the lost change. After 2, the packet is rejected, until one
    # carries the full mask and the raw input.
    vectors = [[False] * 8] * 2 + [[True] + [False] * 7] + [[False] * 8] * 5
    encoder = pocketplus.Compressor(8)
    packets = [encoder.compress(v, 1, False, t < 2, t < 2) for t, v in enumerate(vectors)]
    assert _decode_with_losses(8, packets, [t == 2 for t in range(8)], padded=False) == vectors[:2] + [None] + vectors[3:]
    decoder = pocketplus.Decompressor(8)
    for packet in packets[:2]:
        decoder.decompress(pocketplus.pack_bits(packet), len(packet))
    decoder.packet_lost()
    decoder.packet_lost()
    # The bit changed in both lost packets, so V_4 = R_4 = 1.
    with pytest.raises(ValueError, match=f"error {_native.ERR_NOT_GUARANTEED}"):
        decoder.decompress(pocketplus.pack_bits(packets[4]), len(packets[4]))
    full = encoder.compress(vectors[0], 1, False, True, True)
    data = pocketplus.pack_bits(full)
    # The rejected packet counts as missed, and packets 5 to 7 are lost too. If the decoder is not told
    # about these, it relies on V_8 = 4 and finds that the two masks of the packet do not agree.
    with pytest.raises(ValueError, match=f"error {_native.ERR_NOT_GUARANTEED}"):
        decoder.decompress(data, len(full))
    for _ in range(3):
        decoder.packet_lost()
    assert decoder.decompress(data, len(full)) == (vectors[0], len(full))


def test_not_synchronised_at_the_start():
    # Without the first packets of the stream, nothing is accepted until one carries everything.
    vectors, packets = _stream(16, 30, 1, seed=3, refresh=20, extra=0)
    for first in range(1, 20):
        result = _decode_with_losses(16, packets[first:], [False] * (30 - first), padded=False)
        assert all(r is REJECTED or r == v for r, v in zip(result, vectors[first:]))
        assert result[20 - first:] == vectors[20:]
        if first > 1:  # packet 1 is still in the initialisation phase
            assert result[0] is REJECTED
