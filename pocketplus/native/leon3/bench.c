/* Times a codec on a LEON3, one packet at a time: the generated C (codec_pocketplus.c) or the reference C
 * (codec_reference.c), on the same input vectors.
 *
 * The same program also runs on the host (platform_host.c), where it times nothing: run.py checks that
 * all of them give the same packets. It also stops when the decoder does not give back the input vector.
 *
 * Each case is a stream of its own, with R_t = 7, the level with the most past changes to combine. The
 * first R_t + 1 packets carry the mask and the input vector, as the standard asks. They are not
 * reported. Then come UPDATES packets with neither, and one with both ("full"). A line gives the
 * longest time over the packets of its kind. These are measurements, not a bound of the worst case. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "codec.h"
#include "platform.h"

#define UPDATES 3
/* The step of the first new mask (p_t = 1). The second UPDATES packet starts another one: with two of them in the
   window of V_t, that packet and the next also carry the bits of the input vector that X_t selects (c_t = 1). */
#define NEW_MASK 4

static uint32_t input[WORDS];

static void put_text(const char* s) {
    while (*s) put_char(*s++);
}

static void put_number(uint32_t n) {
    char digits[10];
    int k = 0;
    do {
        digits[k++] = (char)('0' + n % 10U);
        n /= 10U;
    } while (n != 0);
    while (k > 0) put_char(digits[--k]);
}

static void put_field(const char* name, uint32_t n) {
    put_char(' ');
    put_text(name);
    put_char('=');
    put_number(n);
}

static uint32_t seed;

static uint32_t next_random(void) { /* xorshift32 */
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

/* Flips each bit of the input vector with a probability of percent / 100. */
static void change_input(uint32_t percent) {
    for (int32_t i = 0; i < PP_BENCH_F; i++) {
        if ((next_random() >> 16) % 100U < percent) input[i >> 5] ^= 0x80000000U >> (i & 31);
    }
}

typedef struct {
    uint32_t encode;
    uint32_t decode;
    uint32_t bits;
} Longest;

static uint32_t digest; /* FNV-1a of the packets of a stream, by words */

static void add_to_digest(uint32_t word) { digest = (digest ^ word) * 16777619U; }

static uint32_t max(uint32_t a, uint32_t b) { return a > b ? a : b; }

/* One packet: encode, decode, compare. Returns false if one of them is wrong. */
static bool step(bool new_mask, bool full, Longest* longest) {
    codec_set_input(input);
    uint32_t start = cycles();
    int32_t bits = codec_encode(new_mask, full);
    uint32_t encoded = cycles() - start;
    if (bits <= 0) return false;
    start = cycles();
    bool ok = codec_decode();
    uint32_t decoded = cycles() - start;
    if (!ok) return false;
    for (int32_t w = 0; w < WORDS; w++) {
        uint32_t valid = w == WORDS - 1 && PP_BENCH_F % 32 != 0 ? ~(0xFFFFFFFFU >> PP_BENCH_F % 32) : 0xFFFFFFFFU;
        if (((input[w] ^ codec_decoded_word(w)) & valid) != 0) return false;
    }
    add_to_digest((uint32_t)bits);
    for (int32_t w = 0; w < bits / 32; w++) add_to_digest(codec_packet_word(w));
    if (bits % 32 != 0) add_to_digest(codec_packet_word(bits / 32) >> (32 - bits % 32));
    if (longest) {
        longest->encode = max(longest->encode, encoded);
        longest->decode = max(longest->decode, decoded);
        longest->bits = max(longest->bits, (uint32_t)bits);
    }
    return true;
}

static void report(uint32_t percent, const char* kind, const Longest* longest) {
    put_text("CASE");
    put_field("f", PP_BENCH_F);
    put_field("changed", percent);
    put_text(" packet=");
    put_text(kind);
    put_field("bits", longest->bits);
    put_field("encode", longest->encode);
    put_field("decode", longest->decode);
    put_field("digest", digest);
    put_char('\n');
}

/* A stream where `percent` % of the bits change at each step. */
static bool run(uint32_t percent) {
    Longest update = {0, 0, 0};
    Longest full = {0, 0, 0};
    seed = 2463534242U;
    digest = 2166136261U;
    for (int32_t w = 0; w < WORDS; w++) input[w] = 0;
    if (!codec_init()) return false;
    for (int32_t t = 0; t <= ROBUSTNESS; t++) {
        change_input(percent);
        if (!step(t == NEW_MASK, true, NULL)) return false;
    }
    for (int32_t k = 0; k < UPDATES; k++) {
        change_input(percent);
        if (!step(k == 1, false, &update)) return false;
    }
    report(percent, "update", &update);
    change_input(percent);
    if (!step(false, true, &full)) return false;
    report(percent, "full", &full);
    return true;
}

int main(void) {
    static const uint32_t percents[] = {1, 50};
    if (!start_cycles()) {
        put_text("ERROR cycle counter\n");
        return 1;
    }
    for (size_t i = 0; i < sizeof percents / sizeof percents[0]; i++) {
        if (!run(percents[i])) {
            put_text("ERROR round trip\n");
            return 1;
        }
    }
    put_text("DONE\n");
    return 0;
}
