/* pp_shim — see pp_shim.h. malloc-backed lifecycle around the generated codec. */
#include <stdlib.h>
#include "pp_shim.h"
#include "../generated/pocketplus.h"

/* Values from PocketImperative.scala that GenC does not export; keep them in sync. */
#define MAX_F           65535      /* Layout.MaxF */
#define MAX_R           7          /* Layout.MaxR */
#define HISTORY_VECTORS 7          /* Layout.HistoryVectors */
#define MAX_PACKET_BITS 2147483616 /* largest BitArray: 32 * (INT32_MAX / 32) bits */

/* The generated code takes every bit vector as a BitArray: a buffer of 32-bit words and a size in
   bits, MSB first (bit i is bit 31 - i % 32 of word i / 32). The Scala side requires each one to be
   valid, a ghost condition GenC cannot turn into an assert, so alloc_bits and ensure_bits are what
   establish it: 0 <= bits <= 32 * length, and length <= INT32_MAX / 32 (which bits <= MAX_PACKET_BITS
   gives).

   The API takes vectors as bytes, MSB first, so the caller's buffers are not BitArrays: pack_bytes
   and unpack_bytes copy them into and out of word buffers kept in the handle. In a word, the first
   byte is the most significant one, so the bit order is the same on both sides. */

struct PPCompressor   { R2EncoderState st; BitArray in; BitArray out; };
struct PPDecompressor { R2DecoderState st; BitArray packet; BitArray out; };

static int32_t words_for(int32_t bits) {
    return (int32_t)(((int64_t)bits + 31) >> 5);
}

/* A zeroed bit array of `bits` bits in (bits + 31) / 32 >= 1 words; data.data is NULL if the
   allocation failed. */
static BitArray alloc_bits(int32_t bits) {
    BitArray a;
    a.data.length = words_for(bits) > 0 ? words_for(bits) : 1;
    a.data.data = (uint32_t (*)[])calloc((size_t)a.data.length, sizeof(uint32_t));
    a.isize = bits;
    return a;
}

/* Makes `a` hold `bits` bits, growing its buffer if needed. Returns false if the allocation failed,
   with `a` unchanged. */
static bool ensure_bits(BitArray* a, int32_t bits) {
    int32_t words = words_for(bits);
    if (words > a->data.length) {
        uint32_t* data = (uint32_t*)realloc(a->data.data, (size_t)words * sizeof(uint32_t));
        if (!data) return false;
        a->data.data = (uint32_t (*)[])data;
        a->data.length = words;
    }
    a->isize = bits;
    return true;
}

/* Packs the first (bits + 7) / 8 bytes of src into a, whose size is `bits`. */
static void pack_bytes(BitArray* a, const uint8_t* src, int32_t bits) {
    int32_t nbytes = (int32_t)(((int64_t)bits + 7) >> 3);
    int32_t words = words_for(bits);
    for (int32_t w = 0; w < words; w++) {
        uint32_t v = 0;
        for (int32_t k = 0; k < 4; k++) {
            int32_t b = 4 * w + k;
            v = (v << 8) | (b < nbytes ? (uint32_t)src[b] : 0u);
        }
        (*a->data.data)[w] = v;
    }
}

/* Writes the first `bits` bits of a into the (bits + 7) / 8 bytes of dst; the unused low bits of the
   last byte are zero. */
static void unpack_bytes(const BitArray* a, uint8_t* dst, int32_t bits) {
    int32_t nbytes = (int32_t)(((int64_t)bits + 7) >> 3);
    for (int32_t b = 0; b < nbytes; b++) {
        dst[b] = (uint8_t)((*a->data.data)[b >> 2] >> (24 - 8 * (b & 3)));
    }
    if (bits & 7) {
        dst[nbytes - 1] = (uint8_t)(dst[nbytes - 1] & (0xFFu << (8 - (bits & 7))));
    }
}

PP_API int32_t pp_bytes_per_vector(int32_t f) {
    if (f < 1 || f > MAX_F) return PP_ERR_ARGUMENT;
    return bytesPerVector(f);
}

PP_API int32_t pp_compress_output_capacity_bits(int32_t f) {
    if (f < 1 || f > MAX_F) return PP_ERR_ARGUMENT;
    return maxOutputBits(f);
}

/* ---- compressor ---- */

PP_API void pp_compressor_free(PPCompressor* c) {
    if (!c) return;
    R2EncoderState* s = &c->st;
    free(s->lastInput.data.data);
    free(s->mask.data.data);
    free(s->build.data.data);
    free(s->changeHistory.data.data);
    free(s->xt.data.data);
    free(s->yt.data.data);
    free(c->in.data.data);
    free(c->out.data.data);
    free(c);
}

PP_API PPCompressor* pp_compressor_create(int32_t f, const uint8_t* initial_mask) {
    if (f < 1 || f > MAX_F) return NULL;
    PPCompressor* c = (PPCompressor*)calloc(1, sizeof(*c));
    if (!c) return NULL;
    R2EncoderState* s = &c->st;
    s->f = f;
    s->lastInput         = alloc_bits(f);
    s->mask              = alloc_bits(f);
    s->build             = alloc_bits(f);
    /* HISTORY_VECTORS slots of Layout.bitsPerSlot(f) = 32 * wordsPerVector(f) bits, so each starts
       on a word. */
    s->changeHistory     = alloc_bits(HISTORY_VECTORS * 32 * wordsPerVector(f));
    s->xt                = alloc_bits(f);
    s->yt                = alloc_bits(f);
    /* I_t, then M_0 for encoderInit, which copies it into the state */
    c->in                = alloc_bits(f);
    /* o_t: no vector is longer than the worst case */
    c->out               = alloc_bits(maxOutputBits(f));
    if (!s->lastInput.data.data || !s->mask.data.data || !s->build.data.data ||
        !s->changeHistory.data.data || !s->xt.data.data || !s->yt.data.data ||
        !c->in.data.data || !c->out.data.data) {
        pp_compressor_free(c);
        return NULL;
    }
    if (initial_mask) pack_bytes(&c->in, initial_mask, f);
    encoderInit(s, &c->in);
    return c;
}

PP_API int32_t pp_compress(PPCompressor* c, const uint8_t* input, int32_t robustness,
                           bool new_mask_flag, bool send_mask_flag, bool uncompressed_flag,
                           uint8_t* out, int32_t out_capacity_bits) {
    if (!c || !input || !out) return PP_ERR_ARGUMENT;
    if (robustness < 0 || robustness > MAX_R) return PP_ERR_ARGUMENT;
    /* blue book 3.3.2 c) and d) */
    if (c->st.t <= robustness && !(send_mask_flag && uncompressed_flag)) return PP_ERR_ARGUMENT;
    if (out_capacity_bits < 0) return PP_ERR_ARGUMENT;
    /* No vector is longer than the worst case, the size of c->out. */
    int32_t max_bits = maxOutputBits(c->st.f);
    c->out.isize = out_capacity_bits < max_bits ? out_capacity_bits : max_bits;
    pack_bytes(&c->in, input, c->st.f);
    int32_t res = encodeStep(&c->st, &c->in, new_mask_flag, send_mask_flag, uncompressed_flag,
                             robustness, &c->out);
    if (res > 0) unpack_bytes(&c->out, out, res);
    return res;
}

/* ---- decompressor ---- */

PP_API void pp_decompressor_free(PPDecompressor* d) {
    if (!d) return;
    R2DecoderState* s = &d->st;
    free(s->lastInput.data.data);
    free(s->mask.data.data);
    free(s->xt.data.data);
    free(s->sentMask.data.data);
    free(d->packet.data.data);
    free(d->out.data.data);
    free(d);
}

PP_API PPDecompressor* pp_decompressor_create(int32_t f) {
    if (f < 1 || f > MAX_F) return NULL;
    PPDecompressor* d = (PPDecompressor*)calloc(1, sizeof(*d));
    if (!d) return NULL;
    R2DecoderState* s = &d->st;
    s->f = f;
    s->lastInput = alloc_bits(f);
    s->mask      = alloc_bits(f);
    s->xt        = alloc_bits(f);
    s->sentMask  = alloc_bits(f);
    /* Sized for the longest output vector; pp_decompress_packet grows it for a longer packet. */
    d->packet    = alloc_bits(maxOutputBits(f));
    d->out       = alloc_bits(f);
    if (!s->lastInput.data.data || !s->mask.data.data || !s->xt.data.data ||
        !s->sentMask.data.data || !d->packet.data.data || !d->out.data.data) {
        pp_decompressor_free(d);
        return NULL;
    }
    decoderInit(s);
    return d;
}

PP_API void pp_packet_lost(PPDecompressor* d) {
    if (d) packetLost(&d->st);
}

static int32_t decompress(PPDecompressor* d, const uint8_t* packet, int32_t packet_bits,
                          uint8_t* out, bool padded) {
    if (!d || !packet || !out) return PP_ERR_ARGUMENT;
    if (packet_bits < 0 || packet_bits > MAX_PACKET_BITS) return PP_ERR_ARGUMENT;
    if (padded && (packet_bits & 7) != 0) return PP_ERR_ARGUMENT;
    /* packet may be the whole rest of a stream. No output vector is longer than the worst case, so
       copy no more than that: copying the rest at each call would take quadratic time. */
    int32_t max_bits = maxOutputBits(d->st.f);
    if (!padded && packet_bits > max_bits) packet_bits = max_bits;
    if (!ensure_bits(&d->packet, packet_bits)) return PP_ERR_MEMORY;
    pack_bytes(&d->packet, packet, packet_bits);
    int32_t res = padded ? decodePacket(&d->st, &d->packet, &d->out)
                         : decodeStep(&d->st, &d->packet, &d->out);
    if (res >= 0) unpack_bytes(&d->out, out, d->st.f);
    return res;
}

PP_API int32_t pp_decompress(PPDecompressor* d, const uint8_t* packet, int32_t packet_bits,
                             uint8_t* out) {
    return decompress(d, packet, packet_bits, out, false);
}

PP_API int32_t pp_decompress_packet(PPDecompressor* d, const uint8_t* packet, int32_t packet_bits,
                                    uint8_t* out) {
    return decompress(d, packet, packet_bits, out, true);
}
