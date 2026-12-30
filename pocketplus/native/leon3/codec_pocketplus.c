/* The generated C, behind codec.h. */
#include "codec.h"
#include "pocketplus.h"

#define HISTORY_VECTORS 7 /* Layout.HistoryVectors in PocketImperative.scala */
#define OUT_BITS ((19 * PP_BENCH_F + 1) / 2 + 44) /* maxOutputBits(PP_BENCH_F), checked by codec_init */
#define OUT_WORDS ((OUT_BITS + 31) / 32)

/* One row for each bit array of the size of a vector */
static uint32_t enc_words[6][WORDS];
static uint32_t dec_words[5][WORDS];
static uint32_t history_words[HISTORY_VECTORS * WORDS];
static uint32_t packet_words[OUT_WORDS];

static R2EncoderState enc;
static R2DecoderState dec;
static BitArray input, packet, decoded;
static int32_t packet_bits;

/* A zeroed bit array of `bits` bits in the `words` words at `data`. */
static BitArray bits_in(uint32_t* data, int32_t words, int32_t bits) {
    BitArray a;
    for (int32_t w = 0; w < words; w++) data[w] = 0;
    a.data.data = data;
    a.data.length = words;
    a.isize = bits;
    return a;
}

static BitArray vector_in(uint32_t* data) { return bits_in(data, WORDS, PP_BENCH_F); }

bool codec_init(void) {
    if (maxOutputBits(PP_BENCH_F) != OUT_BITS || wordsPerVector(PP_BENCH_F) != WORDS) return false;
    enc.f = PP_BENCH_F;
    enc.lastInput = vector_in(enc_words[0]);
    enc.mask = vector_in(enc_words[1]);
    enc.build = vector_in(enc_words[2]);
    enc.xt = vector_in(enc_words[3]);
    enc.yt = vector_in(enc_words[4]);
    enc.changeHistory = bits_in(history_words, HISTORY_VECTORS * WORDS, HISTORY_VECTORS * WORDS * 32);
    input = vector_in(enc_words[5]);
    encoderInit(&enc, &input);

    dec.f = PP_BENCH_F;
    dec.lastInput = vector_in(dec_words[0]);
    dec.mask = vector_in(dec_words[1]);
    dec.xt = vector_in(dec_words[2]);
    dec.sentMask = vector_in(dec_words[3]);
    decoded = vector_in(dec_words[4]);
    decoderInit(&dec);
    packet = bits_in(packet_words, OUT_WORDS, OUT_BITS);
    return true;
}

void codec_set_input(const uint32_t* words) {
    for (int32_t w = 0; w < WORDS; w++) input.data.data[w] = words[w];
}

int32_t codec_encode(bool new_mask, bool full) {
    packet.isize = OUT_BITS;
    packet_bits = encodeStep(&enc, &input, new_mask, full, full, ROBUSTNESS, &packet);
    return packet_bits;
}

uint32_t codec_packet_word(int32_t w) { return packet_words[w]; }

bool codec_decode(void) {
    packet.isize = packet_bits;
    return decodeStep(&dec, &packet, &decoded) == packet_bits;
}

uint32_t codec_decoded_word(int32_t w) { return decoded.data.data[w]; }
