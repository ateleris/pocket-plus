/*
 * Driver of the Eva analysis (Frama-C) of the C that GenC generates, for vectors of PP_EVA_F bits.
 * See run-eva.sh.
 *
 * Eva analyzes a whole program from an entry point, here eva_main. This driver calls each exported
 * function of pocketplus.h from every state that satisfies its Scala precondition. An alarm can
 * indicate undefined behavior reachable by a caller respecting the contract or an imprecision of
 * the analysis. Eva checks the executable preconditions emitted as assertions in the generated C.
 * This driver establishes the ghost preconditions (BitArray.valid and the state invariants).
 *
 * The buffers have exactly the size that their BitArray declares, so that Eva reports an access
 * past the end of one. This is why the size of the vectors is a constant: with one driver for every
 * size, the buffers would have the largest one. Their content is arbitrary.
 *
 * Values that Eva cannot relate (it has one set of values per variable) are enumerated rather than
 * drawn from an interval: the robustness level, on which the bounds of t depend, and the size of
 * the output, on which the bounds of the position depend.
 */
#include "__fc_builtin.h"
#include "pocketplus.h"

#ifndef PP_EVA_F
#error "Define PP_EVA_F, the size of the vectors in bits (1 to 65535)."
#endif

/* Values of Layout in PocketImperative.scala that GenC does not export; keep them in sync. */
#define MAX_F            65535
#define MAX_R            7
#define HISTORY_VECTORS  7
#define T_SATURATION     16
#define LOSS_SATURATION  16

#if PP_EVA_F < 1 || PP_EVA_F > MAX_F
#error "PP_EVA_F is out of range."
#endif

#define WORDS(bits)   (((bits) + 31) / 32)
#define F_WORDS       WORDS(PP_EVA_F)                   /* Layout.wordsPerVector */
#define HISTORY_WORDS (HISTORY_VECTORS * F_WORDS)       /* HistoryVectors slots of Layout.bitsPerSlot */
#define OUT_BITS      ((19 * PP_EVA_F + 1) / 2 + 44)    /* Layout.maxOutputBits */
#define OUT_WORDS     WORDS(OUT_BITS)

/* A valid BitArray of `size` bits over the `length` words of `words`, with any content. */
static BitArray any_bits(uint32_t* words, int32_t length, int32_t size) {
    BitArray a;
    Frama_C_make_unknown((char*)words, (size_t)length * sizeof(uint32_t));
    a.data.data = (uint32_t (*)[])words;
    a.data.length = length;
    a.isize = size;
    return a;
}

static bool any_bool(void) {
    return Frama_C_interval(0, 1) != 0;
}

/* ---- Layout ---- */

static void check_layout(void) {
    int32_t f = Frama_C_interval(1, MAX_F);
    bytesPerVector(f);
    wordsPerVector(f);
    maxOutputBits(f);
}

/* ---- writeRunLengthReversed ---- */

static uint32_t rl_x[F_WORDS];
static uint32_t rl_out[OUT_WORDS];

/* From any position of an output of out_size bits, which is too small when out_size is. */
static void check_run_length(int32_t out_size) {
    BitArray x = any_bits(rl_x, F_WORDS, PP_EVA_F);
    BitArray out = any_bits(rl_out, OUT_WORDS, out_size);
    int32_t pos = Frama_C_interval(0, out_size);
    writeRunLengthReversed(&x, &out, pos);
}

/* ---- encoder ---- */

static uint32_t enc_last_input[F_WORDS];
static uint32_t enc_mask[F_WORDS];
static uint32_t enc_build[F_WORDS];
static uint32_t enc_change_history[HISTORY_WORDS];
static uint32_t enc_xt[F_WORDS];
static uint32_t enc_yt[F_WORDS];
static uint32_t enc_input[F_WORDS];
static uint32_t enc_out[OUT_WORDS];

/* Any state that satisfies R2EncoderState.invariant. */
static R2EncoderState any_encoder_state(void) {
    R2EncoderState st;
    st.f = PP_EVA_F;
    st.t = Frama_C_interval(0, T_SATURATION);
    st.lastInput = any_bits(enc_last_input, F_WORDS, PP_EVA_F);
    st.mask = any_bits(enc_mask, F_WORDS, PP_EVA_F);
    st.build = any_bits(enc_build, F_WORDS, PP_EVA_F);
    st.changeHistory = any_bits(enc_change_history, HISTORY_WORDS, 32 * HISTORY_WORDS);
    st.historyHead = Frama_C_interval(0, HISTORY_VECTORS - 1);
    st.changeHistoryZero = (uint16_t)Frama_C_interval(0, 65535);
    st.newMaskHistory = (uint16_t)Frama_C_interval(0, 65535);
    st.xt = any_bits(enc_xt, F_WORDS, PP_EVA_F);
    st.yt = any_bits(enc_yt, F_WORDS, PP_EVA_F);
    return st;
}

static void check_encoder_init(void) {
    R2EncoderState st = any_encoder_state();
    BitArray initial_mask = any_bits(enc_input, F_WORDS, PP_EVA_F);
    encoderInit(&st, &initial_mask);
}

/* The state update is independent of the send-mask and uncompressed flags. */
static void check_encoder_update(void) {
    R2EncoderState st = any_encoder_state();
    BitArray input = any_bits(enc_input, F_WORDS, PP_EVA_F);
    advanceEncoder(&st, &input, any_bool());
}

/* One step from any state, with the robustness level r. Either f_t and r_t are set, or t > r
   (blue book 3.3.2 c) and d)). */
static void check_encode_step(int32_t r, int32_t out_size) {
    R2EncoderState st = any_encoder_state();
    BitArray input = any_bits(enc_input, F_WORDS, PP_EVA_F);
    BitArray out = any_bits(enc_out, OUT_WORDS, out_size);
    bool new_mask = any_bool();
    if (any_bool()) {
        encodeStep(&st, &input, new_mask, true, true, r, &out);
    } else {
        st.t = Frama_C_interval(r + 1, T_SATURATION);
        encodeStep(&st, &input, new_mask, any_bool(), any_bool(), r, &out);
    }
}

/* ---- decoder ---- */

static uint32_t dec_last_input[F_WORDS];
static uint32_t dec_mask[F_WORDS];
static uint32_t dec_xt[F_WORDS];
static uint32_t dec_sent_mask[F_WORDS];
static uint32_t dec_packet[OUT_WORDS];
static uint32_t dec_out[F_WORDS];

/* Any state that satisfies R2DecoderState.invariant. */
static R2DecoderState any_decoder_state(void) {
    R2DecoderState st;
    st.f = PP_EVA_F;
    st.t = Frama_C_interval(0, T_SATURATION);
    st.lastInput = any_bits(dec_last_input, F_WORDS, PP_EVA_F);
    st.mask = any_bits(dec_mask, F_WORDS, PP_EVA_F);
    st.missed = Frama_C_interval(0, LOSS_SATURATION);
    st.xt = any_bits(dec_xt, F_WORDS, PP_EVA_F);
    st.sentMask = any_bits(dec_sent_mask, F_WORDS, PP_EVA_F);
    st.header.vt = Frama_C_interval(0, 15); /* scratch: every step writes it before reading it */
    st.header.ft = any_bool();
    st.header.rt = any_bool();
    st.header.maskAgrees = any_bool();
    st.header.changesAgree = any_bool();
    return st;
}

static void check_decoder_init(void) {
    R2DecoderState st = any_decoder_state();
    decoderInit(&st);
}

static void check_packet_lost(void) {
    R2DecoderState st = any_decoder_state();
    packetLost(&st);
}

/* One step from any state, on any packet of packet_size bits: the decoder has no precondition on
   the content of the packet. */
static void check_decode_step(int32_t packet_size) {
    R2DecoderState st = any_decoder_state();
    BitArray packet = any_bits(dec_packet, OUT_WORDS, packet_size);
    BitArray out = any_bits(dec_out, F_WORDS, PP_EVA_F);
    if ((packet_size & 7) == 0 && any_bool()) {
        decodePacket(&st, &packet, &out);
    } else {
        decodeStep(&st, &packet, &out);
    }
}

/* ---- entry point ---- */

/* Sizes of an output or of a packet: empty, too small for anything, and the worst case of a vector. */
static const int32_t sizes[] = { 0, 1, 2, 8, 9, OUT_BITS - 1, OUT_BITS };
#define SIZES ((int32_t)(sizeof(sizes) / sizeof(sizes[0])))

void eva_main(void) {
    check_layout();
    check_encoder_init();
    check_decoder_init();
    check_packet_lost();
    check_encoder_update();
    /*@ loop unroll 7; */ /* SIZES */
    for (int32_t i = 0; i < SIZES; i++) {
        check_run_length(sizes[i]);
        check_decode_step(sizes[i]);
        /*@ loop unroll 8; */ /* MAX_R + 1 */
        for (int32_t r = 0; r <= MAX_R; r++) {
            check_encode_step(r, sizes[i]);
        }
    }
}
