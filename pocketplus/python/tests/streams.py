"""Streams of output vectors through the pp_* functions, with the vectors as bytes.

A stream is the concatenation of the output vectors, each one zero-padded to a byte boundary. The
vectors do not go through the bit lists of the Python wrappers, which are too slow for large files
and long vectors.
"""
import ctypes

from pocketplus import _native

_lib = _native._lib


def compress_stream(f, m0, packets, flags):
    """The stream of the packets (bytes each), compressed from the initial mask m0 (bytes, or None
    for all zero) with the (R_t, p_t, f_t, r_t) of flags."""
    nb = (f + 7) // 8
    cap = _lib.pp_compress_output_capacity_bits(f)
    comp = _lib.pp_compressor_create(f, _native._buf(m0, nb) if m0 is not None else None)
    assert comp
    try:
        out = (ctypes.c_uint8 * ((cap + 7) // 8))()
        stream = bytearray()
        for packet, (robustness, new_mask, send_mask, uncompressed) in zip(packets, flags):
            bits = _lib.pp_compress(comp, _native._buf(packet, nb), robustness, new_mask,
                                    send_mask, uncompressed, out, cap)
            assert bits >= 0, f"pp_compress failed with error {bits}"
            stream += ctypes.string_at(out, (bits + 7) // 8)
        return bytes(stream)
    finally:
        _lib.pp_compressor_free(comp)


def decompress_stream(f, stream, count):
    """The first count vectors of a stream, as bytes each, and the number of bytes they take in it.
    Checks that the padding of each output vector is zero."""
    nb = (f + 7) // 8
    # No output vector is longer than the worst case; what follows it in the stream is not passed.
    max_bytes = (_lib.pp_compress_output_capacity_bits(f) + 7) // 8
    data = (ctypes.c_uint8 * max(len(stream), 1)).from_buffer_copy(stream or b"\0")
    dec = _lib.pp_decompressor_create(f)
    assert dec
    try:
        out = (ctypes.c_uint8 * nb)()
        vectors, offset = [], 0
        for _ in range(count):
            window = min(len(stream) - offset, max_bytes)
            at = ctypes.cast(ctypes.byref(data, offset), ctypes.POINTER(ctypes.c_uint8))
            used = _lib.pp_decompress(dec, at, 8 * window, out)
            assert used >= 0, f"pp_decompress failed with error {used} at byte {offset}"
            end = offset + (used + 7) // 8
            if used % 8:
                assert stream[end - 1] & (0xFF >> (used % 8)) == 0, "padding bits are not zero"
            vectors.append(ctypes.string_at(out, nb))
            offset = end
        return vectors, offset
    finally:
        _lib.pp_decompressor_free(dec)
