/* --------------------------- GenC requirements ----- */

#include <limits.h>
#if (__STDC_VERSION__ < 199901L) || (CHAR_BIT != 8)
#error "Your compiler does not meet the minimum requirements of GenC. Please see"
#error "https://epfl-lara.github.io/stainless/genc.html#requirements for more details."
#endif

/* ---------------------------- include header ------- */

#include "pocketplus.h"

/* ----------------------------------- includes ----- */

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>







/* ---------------------- function declarations ----- */

static void BitArray_update(BitArray* thiss, int32_t i, bool v);
static int32_t ChangeHistory_push(BitArray* history, int32_t head, BitArray* change);
static void EncoderVectors_update(bool started, BitArray* last, BitArray* build, BitArray* mask, BitArray* input, bool pt, BitArray* change);
static STAINLESS_FUNC_PURE uint16_t FlagHistory_push(uint16_t bits, bool b);
static STAINLESS_FUNC_PURE bool allZeroFrom(BitArray* bits, int32_t i);
static STAINLESS_FUNC_PURE bool apply(BitArray* thiss, int32_t i);
static STAINLESS_FUNC_PURE uint32_t apply_uint32(array_uint32* thiss, int32_t i);
static STAINLESS_FUNC_PURE bool at(uint16_t bits, int32_t i);
static STAINLESS_FUNC_PURE int32_t bitsPerSlot(int32_t f);
static void clear(BitArray* thiss);
static void clearFrom(BitArray* thiss, int32_t k);
static STAINLESS_FUNC_PURE int32_t compVt(uint16_t bits, int32_t n, int32_t r);
static void copyBits(BitArray* src, BitArray* dst);
static void copyBitsFrom(BitArray* dst, int32_t pos, BitArray* src, int32_t i);
static STAINLESS_FUNC_PURE int32_t countWidth(int32_t a);
static STAINLESS_FUNC_PURE int32_t historySize(int32_t t, int32_t bound);
static STAINLESS_FUNC_PURE int32_t isize_uint32(array_uint32* thiss);
static STAINLESS_FUNC_PURE int32_t log2Floor(int32_t n);
static STAINLESS_FUNC_PURE int32_t nextTime(int32_t t);
static STAINLESS_FUNC_PURE int32_t size(BitArray* thiss);
static STAINLESS_FUNC_PURE int32_t skipZeros(uint16_t bits, int32_t n, int32_t i);
static void updateFrom(int32_t i, BitArray* last, BitArray* build, BitArray* mask, BitArray* input, bool pt, BitArray* change, bool commit);
static void update_uint32(array_uint32* thiss, int32_t i, uint32_t v);
static void writeBit(BitArray* out, int32_t pos, bool b);
static void writeBits(BitArray* out, int32_t pos, int32_t value, int32_t n);
static void writeBitsFrom(BitArray* out, int32_t pos, int32_t rem, int32_t k, int32_t half);
static int32_t writeCount(BitArray* out, int32_t pos, int32_t a);
static int32_t writeRunLengthFrom(BitArray* x, int32_t n, int32_t run, BitArray* out, int32_t pos);


/* --------------------------- global variables ----- */

static const int32_t WordShift = 5;
static const uint32_t Msb = 1U << 31U;
static const int32_t BitMask = 31;
static const int32_t TSaturation = 16;
static const int32_t HistoryVectors = 7;
static const int32_t MaxF = 65535;
static const int32_t MaxR = 7;
static const int32_t ErrMalformed = -2;
static const int32_t ErrCapacity = -1;


/* ----------------------- function definitions ----- */

static void BitArray_update(BitArray* thiss, int32_t i, bool v) {
    int32_t wordIndex = (int32_t)(((uint32_t)i) >> WordShift);
    uint32_t mask = Msb >> ((uint32_t)(i & BitMask));
    uint32_t word = apply_uint32(&thiss->data, wordIndex);
    uint32_t newWord;
    if (v) {
        newWord = word | mask;
    } else {
        newWord = word & ~mask;
    }
    update_uint32(&thiss->data, wordIndex, newWord);
}

static int32_t ChangeHistory_push(BitArray* history, int32_t head, BitArray* change) {
    int32_t target;
    if (head + 1 == HistoryVectors) {
        target = 0;
    } else {
        target = head + 1;
    }
    int32_t stride = bitsPerSlot(size(change));
    int32_t start = target * stride;
    copyBitsFrom(history, start, change, 0);
    return target;
}

static void EncoderVectors_update(bool started, BitArray* last, BitArray* build, BitArray* mask, BitArray* input, bool pt, BitArray* change) {
    if (started) {
        updateFrom(0, last, build, mask, input, pt, change, true);
    } else {
        clear(build);
        clear(change);
    }
}

static STAINLESS_FUNC_PURE uint16_t FlagHistory_push(uint16_t bits, bool b) {
    uint16_t norm_4 = (uint16_t)((bits & 16383) << 1);
    uint16_t norm_3;
    if (b) {
        norm_3 = 1;
    } else {
        norm_3 = 0;
    }
    uint16_t norm_5 = norm_3;
    return norm_4 | norm_5;
}

void advanceDecoder(DecoderState* st, BitArray* input) {
    assert((size(input) == st->f));
    copyBits(input, &st->lastInput);
    copyBits(&st->sentMask, &st->mask);
    st->t = nextTime(st->t);
}

void advanceEncoder(EncoderState* st, BitArray* input, bool pt) {
    assert((size(input) == st->f));
    EncoderVectors_update(st->t > 0, &st->lastInput, &st->build, &st->mask, input, pt, &st->xt);
    bool zero = allZeroFrom(&st->xt, 0);
    st->historyHead = ChangeHistory_push(&st->changeHistory, st->historyHead, &st->xt);
    st->changeHistoryZero = FlagHistory_push(st->changeHistoryZero, zero);
    st->newMaskHistory = FlagHistory_push(st->newMaskHistory, pt);
    copyBits(input, &st->lastInput);
    st->t = nextTime(st->t);
}

static STAINLESS_FUNC_PURE bool allZeroFrom(BitArray* bits, int32_t i) {
    BitArray* bits_0 = bits;
    int32_t i_0 = i;
    while (true) {
        if (i_0 >= size(bits_0)) {
            return true;
        } else if (apply(bits_0, i_0)) {
            return false;
        } else {
            BitArray* bits_0_0 = bits_0;
            int32_t i_0_0 = i_0 + 1;
            bits_0 = bits_0_0;
            i_0 = i_0_0;
            continue;
        }
    }
}

static STAINLESS_FUNC_PURE bool apply(BitArray* thiss, int32_t i) {
    uint32_t word = apply_uint32(&thiss->data, (int32_t)(((uint32_t)i) >> WordShift));
    return (word & Msb >> ((uint32_t)(i & BitMask))) != 0U;
}

static STAINLESS_FUNC_PURE uint32_t apply_uint32(array_uint32* thiss, int32_t i) {
    return thiss->data[i];
}

static STAINLESS_FUNC_PURE bool at(uint16_t bits, int32_t i) {
    return (bits & ((uint16_t)(1 << ((uint16_t)((uint32_t)i))))) != 0;
}

static STAINLESS_FUNC_PURE int32_t bitsPerSlot(int32_t f) {
    return (int32_t)(((uint32_t)wordsPerVector(f)) << WordShift);
}

STAINLESS_FUNC_PURE int32_t bytesPerVector(int32_t f) {
    assert((1 <= f && f <= MaxF));
    return (int32_t)(((uint32_t)(f + 7)) >> 3);
}

static void clear(BitArray* thiss) {
    clearFrom(thiss, 0);
}

static void clearFrom(BitArray* thiss, int32_t k) {
    BitArray* thiss_0 = thiss;
    int32_t k_0 = k;
    while (k_0 < isize_uint32(&thiss_0->data)) {
        update_uint32(&thiss_0->data, k_0, 0U);
        BitArray* thiss_0_0 = thiss_0;
        int32_t k_0_0 = k_0 + 1;
        thiss_0 = thiss_0_0;
        k_0 = k_0_0;
    }
}

static STAINLESS_FUNC_PURE int32_t compVt(uint16_t bits, int32_t n, int32_t r) {
    return skipZeros(bits, n, r);
}

STAINLESS_FUNC_PURE int32_t computeVt(EncoderState* st, int32_t robustnessT) {
    assert((0 <= robustnessT && robustnessT <= MaxR));
    return compVt(st->changeHistoryZero, historySize(st->t, 15), robustnessT);
}

static void copyBits(BitArray* src, BitArray* dst) {
    copyBitsFrom(dst, 0, src, 0);
}

static void copyBitsFrom(BitArray* dst, int32_t pos, BitArray* src, int32_t i) {
    BitArray* dst_0 = dst;
    int32_t pos_0 = pos;
    BitArray* src_0 = src;
    int32_t i_1 = i;
    while (true) {
        if (i_1 < size(src_0) && pos_0 < size(dst_0)) {
            bool bit = apply(src_0, i_1);
            BitArray_update(dst_0, pos_0, bit);
            BitArray* dst_0_0 = dst_0;
            int32_t pos_0_0 = pos_0 + 1;
            BitArray* src_0_0 = src_0;
            int32_t i_1_0 = i_1 + 1;
            dst_0 = dst_0_0;
            pos_0 = pos_0_0;
            src_0 = src_0_0;
            i_1 = i_1_0;
            continue;
        }
        return;
    }
}

static STAINLESS_FUNC_PURE int32_t countWidth(int32_t a) {
    return 2 * (log2Floor(a - 2) + 1) - 6;
}

STAINLESS_FUNC_PURE int32_t decodeStep(DecoderState* st, BitArray* packet, BitArray* out) {
    assert((size(out) == st->f));
    return ErrMalformed;
}

void decoderInit(DecoderState* st) {
    st->t = 0;
    clear(&st->lastInput);
    clear(&st->mask);
    st->unknownMasks = 0;
    st->unknownInputs = 0;
}

STAINLESS_FUNC_PURE int32_t encodeStep(EncoderState* st, BitArray* input, bool newMaskFlag, bool sendMaskFlag, bool uncompressedFlag, int32_t robustnessT, BitArray* out) {
    assert((size(input) == st->f));
    assert((0 <= robustnessT && robustnessT <= MaxR));
    assert((st->t > robustnessT || sendMaskFlag && uncompressedFlag));
    assert((size(out) <= maxOutputBits(MaxF)));
    return 0;
}

void encoderInit(EncoderState* st, BitArray* initialMask) {
    assert((size(initialMask) == st->f));
    st->t = 0;
    clear(&st->lastInput);
    copyBits(initialMask, &st->mask);
    clear(&st->build);
    clear(&st->changeHistory);
    st->historyHead = 0;
    st->changeHistoryZero = 0;
    st->newMaskHistory = 0;
}

static STAINLESS_FUNC_PURE int32_t historySize(int32_t t, int32_t bound) {
    if (t < bound) {
        return t;
    } else {
        return bound;
    }
}

static STAINLESS_FUNC_PURE int32_t isize_uint32(array_uint32* thiss) {
    return thiss->length;
}

static STAINLESS_FUNC_PURE int32_t log2Floor(int32_t n) {
    if (n <= 63) {
        return 5;
    } else if (n <= 127) {
        return 6;
    } else if (n <= 255) {
        return 7;
    } else if (n <= 511) {
        return 8;
    } else if (n <= 1023) {
        return 9;
    } else if (n <= 2047) {
        return 10;
    } else if (n <= 4095) {
        return 11;
    } else if (n <= 8191) {
        return 12;
    } else if (n <= 16383) {
        return 13;
    } else if (n <= 32767) {
        return 14;
    } else {
        return 15;
    }
}

STAINLESS_FUNC_PURE int32_t maxOutputBits(int32_t f) {
    assert((1 <= f && f <= MaxF));
    return ((int32_t)(((uint32_t)(19 * f + 1)) >> 1)) + 44;
}

static STAINLESS_FUNC_PURE int32_t nextTime(int32_t t) {
    if (t < TSaturation) {
        return t + 1;
    } else {
        return t;
    }
}

static STAINLESS_FUNC_PURE int32_t size(BitArray* thiss) {
    return thiss->isize;
}

static STAINLESS_FUNC_PURE int32_t skipZeros(uint16_t bits, int32_t n, int32_t i) {
    uint16_t bits_1 = bits;
    int32_t n_0 = n;
    int32_t i_2 = i;
    while (i_2 < n_0 && at(bits_1, i_2)) {
        uint16_t bits_1_0 = bits_1;
        int32_t n_0_0 = n_0;
        int32_t i_2_0 = i_2 + 1;
        bits_1 = bits_1_0;
        n_0 = n_0_0;
        i_2 = i_2_0;
    }
    return i_2;
}

static void updateFrom(int32_t i, BitArray* last, BitArray* build, BitArray* mask, BitArray* input, bool pt, BitArray* change, bool commit) {
    int32_t i_3 = i;
    BitArray* last_0 = last;
    BitArray* build_0 = build;
    BitArray* mask_0 = mask;
    BitArray* input_0 = input;
    bool pt_0 = pt;
    BitArray* change_0 = change;
    bool commit_0 = commit;
    while (true) {
        if (i_3 < size(input_0)) {
            bool diff = apply(input_0, i_3) != apply(last_0, i_3);
            bool b = (commit_0 && !pt_0) && (diff || apply(build_0, i_3));
            bool m;
            bool norm_1 = diff;
            if (norm_1) {
                m = true;
            } else {
                bool norm_0;
                if (pt_0) {
                    norm_0 = apply(build_0, i_3);
                } else {
                    norm_0 = apply(mask_0, i_3);
                }
                bool norm_2 = norm_0;
                m = norm_2;
            }
            BitArray_update(change_0, i_3, m != apply(mask_0, i_3));
            if (commit_0) {
                BitArray_update(build_0, i_3, b);
            }
            BitArray_update(mask_0, i_3, m);
            int32_t i_3_0 = i_3 + 1;
            BitArray* last_0_0 = last_0;
            BitArray* build_0_0 = build_0;
            BitArray* mask_0_0 = mask_0;
            BitArray* input_0_0 = input_0;
            bool pt_0_0 = pt_0;
            BitArray* change_0_0 = change_0;
            bool commit_0_0 = commit_0;
            i_3 = i_3_0;
            last_0 = last_0_0;
            build_0 = build_0_0;
            mask_0 = mask_0_0;
            input_0 = input_0_0;
            pt_0 = pt_0_0;
            change_0 = change_0_0;
            commit_0 = commit_0_0;
            continue;
        }
        return;
    }
}

static void update_uint32(array_uint32* thiss, int32_t i, uint32_t v) {
    thiss->data[i] = v;
}

STAINLESS_FUNC_PURE int32_t wordsPerVector(int32_t f) {
    assert((1 <= f && f <= MaxF));
    return (int32_t)(((uint32_t)(f + BitMask)) >> WordShift);
}

static void writeBit(BitArray* out, int32_t pos, bool b) {
    BitArray_update(out, pos, b);
}

static void writeBits(BitArray* out, int32_t pos, int32_t value, int32_t n) {
    writeBitsFrom(out, pos, value, n, (int32_t)(((uint32_t)1) << n - 1));
}

static void writeBitsFrom(BitArray* out, int32_t pos, int32_t rem, int32_t k, int32_t half) {
    BitArray* out_0 = out;
    int32_t pos_1 = pos;
    int32_t rem_0 = rem;
    int32_t k_1 = k;
    int32_t half_0 = half;
    while (true) {
        bool bit = rem_0 >= half_0;
        if (k_1 > 1) {
            int32_t rest;
            if (bit) {
                rest = rem_0 - half_0;
            } else {
                rest = rem_0;
            }
            writeBit(out_0, pos_1, bit);
            BitArray* out_0_0 = out_0;
            int32_t pos_1_0 = pos_1 + 1;
            int32_t rem_0_0 = rest;
            int32_t k_1_0 = k_1 - 1;
            int32_t half_0_0 = (int32_t)(((uint32_t)half_0) >> 1);
            out_0 = out_0_0;
            pos_1 = pos_1_0;
            rem_0 = rem_0_0;
            k_1 = k_1_0;
            half_0 = half_0_0;
            continue;
        } else {
            writeBit(out_0, pos_1, bit);
        }
        return;
    }
}

static int32_t writeCount(BitArray* out, int32_t pos, int32_t a) {
    int32_t room = size(out) - pos;
    if (a == 1) {
        if (room < 1) {
            return ErrCapacity;
        } else {
            writeBit(out, pos, false);
            return pos + 1;
        }
    } else if (a <= 33) {
        if (room < 8) {
            return ErrCapacity;
        } else {
            writeBits(out, pos, 6, 3);
            writeBits(out, pos + 3, a - 2, 5);
            return pos + 8;
        }
    } else {
        int32_t e = countWidth(a);
        if (room < 3 + e) {
            return ErrCapacity;
        } else {
            writeBits(out, pos, 7, 3);
            writeBits(out, pos + 3, a - 2, e);
            return (pos + 3) + e;
        }
    }
}

static int32_t writeRunLengthFrom(BitArray* x, int32_t n, int32_t run, BitArray* out, int32_t pos) {
    BitArray* x_0 = x;
    int32_t n_1 = n;
    int32_t run_0 = run;
    BitArray* out_1 = out;
    int32_t pos_2 = pos;
    while (true) {
        if (n_1 == 0) {
            if (size(out_1) - pos_2 < 2) {
                return ErrCapacity;
            } else {
                writeBit(out_1, pos_2, true);
                writeBit(out_1, pos_2 + 1, false);
                return pos_2 + 2;
            }
        } else if (apply(x_0, n_1 - 1)) {
            int32_t next = writeCount(out_1, pos_2, run_0 + 1);
            if (next < 0) {
                return next;
            } else {
                BitArray* x_0_0 = x_0;
                int32_t n_1_0 = n_1 - 1;
                int32_t run_0_0 = 0;
                BitArray* out_1_0 = out_1;
                int32_t pos_2_0 = next;
                x_0 = x_0_0;
                n_1 = n_1_0;
                run_0 = run_0_0;
                out_1 = out_1_0;
                pos_2 = pos_2_0;
                continue;
            }
        } else {
            BitArray* x_0_1 = x_0;
            int32_t n_1_1 = n_1 - 1;
            int32_t run_0_1 = run_0 + 1;
            BitArray* out_1_1 = out_1;
            int32_t pos_2_1 = pos_2;
            x_0 = x_0_1;
            n_1 = n_1_1;
            run_0 = run_0_1;
            out_1 = out_1_1;
            pos_2 = pos_2_1;
            continue;
        }
    }
}

int32_t writeRunLengthReversed(BitArray* x, BitArray* out, int32_t pos) {
    assert(((size(x) <= MaxF && 0 <= pos) && pos <= size(out)));
    return writeRunLengthFrom(x, size(x), 0, out, pos);
}
