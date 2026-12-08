"""The compression and decompression steps through the C API: the error codes and what they leave of
the state (R-PERF-07), the bits that the decoder consumes, and vectors of the largest lengths."""
import ctypes

import pytest

import pocketplus
from pocketplus import _native
from streams import compress_stream, decompress_stream

_lib = _native._lib


def _lcg(seed):
    """A deterministic source of 32-bit numbers, no system randomness."""
    state = seed & 0xFFFFFFFF

    def nxt():
        nonlocal state
        state = (state * 1664525 + 1013904223) & 0xFFFFFFFF
        return state >> 8

    return nxt


def _vectors(n, count, seed):
    """count vectors of n bits where a few bits change from one to the next."""
    nxt = _lcg(seed)
    cur = [nxt() % 2 == 0 for _ in range(n)]
    vectors = [list(cur)]
    for _ in range(1, count):
        for _ in range(nxt() % 4):
            pos = nxt() % n
            cur[pos] = not cur[pos]
        vectors.append(list(cur))
    return vectors


def _raw_compress(comp, vector, capacity_bits, flags=(1, False, True, True)):
    """pp_compress into a buffer of capacity_bits bits. Returns (result, bits written)."""
    n = len(vector)
    robustness, new_mask, send_mask, uncompressed = flags
    out = (ctypes.c_uint8 * max((capacity_bits + 7) // 8, 1))()
    res = int(_lib.pp_compress(comp._h, _native._buf(pocketplus.pack_bits(vector), (n + 7) // 8),
                               robustness, new_mask, send_mask, uncompressed, out, capacity_bits))
    return res, (pocketplus.unpack_bits(out, res) if res > 0 else [])


def _raw_decompress(dec, bits):
    """pp_decompress of a list of bits. Returns (result, the output buffer as bits)."""
    out = (ctypes.c_uint8 * dec._nb)(*([0xA5] * dec._nb))
    res = int(_lib.pp_decompress(dec._h, _native._buf(pocketplus.pack_bits(bits), (len(bits) + 7) // 8),
                                 len(bits), out))
    return res, pocketplus.unpack_bits(out, dec.n)


# Flags of the steps after the first R + 1 ones: every combination of f_t and r_t, with and
# without a new mask.
_FLAGS = [(1, False, False, False), (1, True, False, False), (1, False, True, False),
          (1, False, False, True), (1, True, True, True), (2, True, True, False)]


def _flags(t):
    return (1, False, True, True) if t <= 2 else _FLAGS[t % len(_FLAGS)]


@pytest.mark.parametrize("n", [1, 8, 13, 40])
def test_capacity_error_leaves_the_state_unchanged(n):
    vectors = _vectors(n, 14, seed=n)
    reference = pocketplus.Compressor(n)
    comp = pocketplus.Compressor(n)
    cap = pocketplus.output_capacity_bits(n)
    for t, vec in enumerate(vectors):
        res, packet = _raw_compress(reference, vec, cap, _flags(t))
        assert res > 0
        # Every capacity below the length of the output vector is refused...
        for small in range(res):
            assert _raw_compress(comp, vec, small, _flags(t))[0] == _native.ERR_CAPACITY
        # ...and the step then gives the same bits as if these calls had not been made, when the
        # capacity is just enough.
        assert _raw_compress(comp, vec, res, _flags(t)) == (res, packet)


@pytest.mark.parametrize("n", [1, 8, 13, 40])
def test_truncated_packet_is_malformed_and_leaves_the_state_unchanged(n):
    vectors = _vectors(n, 14, seed=100 + n)
    comp = pocketplus.Compressor(n)
    dec = pocketplus.Decompressor(n)
    cap = pocketplus.output_capacity_bits(n)
    for t, vec in enumerate(vectors):
        res, packet = _raw_compress(comp, vec, cap, _flags(t))
        assert res > 0
        # No strict prefix of an output vector is one: the decoder refuses each of them, and
        # leaves the output buffer as it was.
        for cut in range(res):
            assert _raw_decompress(dec, packet[:cut]) == (_native.ERR_MALFORMED, pocketplus.unpack_bits(bytes([0xA5] * dec._nb), n))
        # The whole output vector still decodes afterwards, so the state was not changed.
        assert _raw_decompress(dec, packet) == (res, vec)


@pytest.mark.parametrize("n", [1, 8, 13, 40])
def test_decoder_consumes_the_output_vector_only(n):
    vectors = _vectors(n, 14, seed=200 + n)
    comp = pocketplus.Compressor(n)
    dec = pocketplus.Decompressor(n)
    cap = pocketplus.output_capacity_bits(n)
    nxt = _lcg(n)
    for t, vec in enumerate(vectors):
        res, packet = _raw_compress(comp, vec, cap, _flags(t))
        # What follows the output vector, padding or anything else, is left to the caller
        trailing = [nxt() % 2 == 0 for _ in range(nxt() % 40)]
        assert _raw_decompress(dec, packet + trailing) == (res, vec)


def test_vector_length_of_the_packet_must_be_that_of_the_decoder():
    # The first output vector carries COUNT(F): a decoder created for another F refuses it
    # (green book 3.3.6 e).
    comp = pocketplus.Compressor(16)
    res, packet = _raw_compress(comp, [True, False] * 8, pocketplus.output_capacity_bits(16))
    assert res > 0
    for n in (15, 17, 32):
        assert _raw_decompress(pocketplus.Decompressor(n), packet)[0] == _native.ERR_MALFORMED
    assert _raw_decompress(pocketplus.Decompressor(16), packet) == (res, [True, False] * 8)


def test_empty_packet_is_malformed():
    assert _raw_decompress(pocketplus.Decompressor(8), [])[0] == _native.ERR_MALFORMED


@pytest.mark.parametrize("f", [33, 34, 35, 4099, 32769, 32770, 65534, 65535])
def test_long_vectors_round_trip(f):
    """Lengths around the cases of COUNT (5.2.2): F = 33 is the last one written on 5 bits, and
    F - 2 >= 32768 takes the longest field. Bits change in bursts, so that the runs of zeros of the
    run-length encodings have every length."""
    nxt = _lcg(f)
    nb = (f + 7) // 8
    last = 0xFF << (8 * nb - f) & 0xFF  # the bits of the last byte that are in the vector

    def mutate(packet):
        data = bytearray(packet)
        for _ in range(nxt() % 6):
            start = nxt() % nb
            for i in range(start, min(nb, start + nxt() % 5)):
                data[i] ^= nxt() & 0xFF
        data[-1] &= last
        return bytes(data)

    m0 = mutate(bytes(nb))
    packets = [mutate(bytes(nb))]
    flags = []
    for t in range(24):
        robustness = nxt() % 8
        forced = t <= robustness
        flags.append((robustness, nxt() % 3 == 0, forced or nxt() % 4 == 0, forced or nxt() % 5 == 0))
        packets.append(packets[-1] if nxt() % 4 == 0 else mutate(packets[-1]))
    packets.pop()

    stream = compress_stream(f, m0, packets, flags)
    decoded, used = decompress_stream(f, stream, len(packets))
    assert decoded == packets
    assert used == len(stream)
