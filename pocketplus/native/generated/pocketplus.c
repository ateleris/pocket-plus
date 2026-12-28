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
static void differenceFrom(BitArray* mask, int32_t i);
static STAINLESS_FUNC_PURE int32_t historySize(int32_t t, int32_t bound);
static void includeRecent(BitArray* history, int32_t head, int32_t n, int32_t r, BitArray* xt);
static void includeSlot(BitArray* history, int32_t pos, BitArray* xt, int32_t i);
static STAINLESS_FUNC_PURE int32_t isize_uint32(array_uint32* thiss);
static STAINLESS_FUNC_PURE int32_t log2Floor(int32_t n);
static void maskDifference(BitArray* mask);
static STAINLESS_FUNC_PURE int32_t nextTime(int32_t t);
static void preview(bool started, BitArray* last, BitArray* build, BitArray* mask, BitArray* input, bool pt, BitArray* nextMask, BitArray* change);
static STAINLESS_FUNC_PURE int32_t previous(int32_t head);
static STAINLESS_FUNC_PURE bool repeated(uint16_t bits, int32_t n, int32_t i, int32_t limit, bool seen);
static STAINLESS_FUNC_PURE bool repeatedMask(uint16_t bits, int32_t n, bool pt, int32_t vt);
static void restoreFrom(BitArray* mask, int32_t i);
static void restoreMask(BitArray* mask);
static STAINLESS_FUNC_PURE int32_t size(BitArray* thiss);
static STAINLESS_FUNC_PURE int32_t skipZeros(uint16_t bits, int32_t n, int32_t i);
static void updateFrom(int32_t i, BitArray* last, BitArray* build, BitArray* mask, BitArray* input, bool pt, BitArray* change, bool commit);
static void update_uint32(array_uint32* thiss, int32_t i, uint32_t v);
static void writeBit(BitArray* out, int32_t pos, bool b);
static void writeBits(BitArray* out, int32_t pos, int32_t value, int32_t n);
static void writeBitsFrom(BitArray* out, int32_t pos, int32_t rem, int32_t k, int32_t half);
static int32_t writeCount(BitArray* out, int32_t pos, int32_t a);
static int32_t writeCountedInput(BitArray* input, BitArray* out, int32_t pos);
static int32_t writeDifferences(BitArray* mask, BitArray* out, int32_t pos);
static int32_t writeFlag(BitArray* out, int32_t pos, bool present, bool bit);
static int32_t writeHeader(BitArray* mask, BitArray* x, int32_t vt, bool sendE, bool sendY, bool repeated_1, bool dt, BitArray* out);
static int32_t writeInput(BitArray* input, BitArray* mask, BitArray* x, bool includeX, BitArray* out, int32_t pos);
static int32_t writeInputFrom(BitArray* input, BitArray* mask, BitArray* x, bool includeX, int32_t n, BitArray* out, int32_t pos);
static int32_t writeMask(BitArray* mask, bool dt, bool ft, BitArray* out, int32_t pos);
static int32_t writePacket(BitArray* input, BitArray* mask, BitArray* x, int32_t vt, bool repeated_1, bool ft, bool rt, BitArray* out);
static int32_t writePayload(BitArray* input, BitArray* mask, BitArray* x, bool dt, bool rt, bool includeX, BitArray* out, int32_t pos);
static int32_t writeRaw(BitArray* input, BitArray* out, int32_t pos);
static int32_t writeRunLengthFrom(BitArray* x, int32_t n, int32_t run, BitArray* out, int32_t pos);
static int32_t writeSelected(BitArray* out, int32_t pos, bool selected, bool bit);
static int32_t writeXV(BitArray* x, int32_t vt, BitArray* out);
static int32_t writeY(BitArray* mask, BitArray* x, BitArray* out, int32_t pos);
static int32_t writeYFrom(BitArray* mask, BitArray* x, int32_t i, BitArray* out, int32_t pos);
static void xorNext(BitArray* mask, int32_t i);
static STAINLESS_FUNC_PURE bool zeroY(BitArray* mask, BitArray* x);
static STAINLESS_FUNC_PURE bool zeroYFrom(BitArray* mask, BitArray* x, int32_t i);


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

static void differenceFrom(BitArray* mask, int32_t i) {
    BitArray* mask_0 = mask;
    int32_t i_2 = i;
    while (true) {
        if (i_2 + 1 < size(mask_0)) {
            xorNext(mask_0, i_2);
            BitArray* mask_0_0 = mask_0;
            int32_t i_2_0 = i_2 + 1;
            mask_0 = mask_0_0;
            i_2 = i_2_0;
            continue;
        }
        return;
    }
}

int32_t encodeStep(EncoderState* st, BitArray* input, bool newMaskFlag, bool sendMaskFlag, bool uncompressedFlag, int32_t robustnessT, BitArray* out) {
    assert((size(input) == st->f));
    assert((0 <= robustnessT && robustnessT <= MaxR));
    assert((st->t > robustnessT || sendMaskFlag && uncompressedFlag));
    assert((size(out) <= maxOutputBits(MaxF)));
    int32_t vt = computeVt(st, robustnessT);
    bool repeated_1 = repeatedMask(st->newMaskHistory, historySize(st->t, 15), newMaskFlag, vt);
    preview(st->t > 0, &st->lastInput, &st->build, &st->mask, input, newMaskFlag, &st->yt, &st->xt);
    includeRecent(&st->changeHistory, st->historyHead, historySize(st->t, HistoryVectors), robustnessT, &st->xt);
    int32_t end = writePacket(input, &st->yt, &st->xt, vt, repeated_1, sendMaskFlag, uncompressedFlag, out);
    if (end >= 0) {
        advanceEncoder(st, input, newMaskFlag);
    }
    return end;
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

static void includeRecent(BitArray* history, int32_t head, int32_t n, int32_t r, BitArray* xt) {
    BitArray* history_0 = history;
    int32_t head_0 = head;
    int32_t n_0 = n;
    int32_t r_0 = r;
    BitArray* xt_0 = xt;
    while (true) {
        int32_t f = size(xt_0);
        if (n_0 > 0 && r_0 > 0) {
            int32_t stride = bitsPerSlot(f);
            int32_t start = head_0 * stride;
            includeSlot(history_0, start, xt_0, 0);
            BitArray* history_0_0 = history_0;
            int32_t head_0_0 = previous(head_0);
            int32_t n_0_0 = n_0 - 1;
            int32_t r_0_0 = r_0 - 1;
            BitArray* xt_0_0 = xt_0;
            history_0 = history_0_0;
            head_0 = head_0_0;
            n_0 = n_0_0;
            r_0 = r_0_0;
            xt_0 = xt_0_0;
            continue;
        }
        return;
    }
}

static void includeSlot(BitArray* history, int32_t pos, BitArray* xt, int32_t i) {
    BitArray* history_1 = history;
    int32_t pos_1 = pos;
    BitArray* xt_1 = xt;
    int32_t i_3 = i;
    while (true) {
        if (i_3 < size(xt_1) && pos_1 < size(history_1)) {
            BitArray_update(xt_1, i_3, apply(history_1, pos_1) || apply(xt_1, i_3));
            BitArray* history_1_0 = history_1;
            int32_t pos_1_0 = pos_1 + 1;
            BitArray* xt_1_0 = xt_1;
            int32_t i_3_0 = i_3 + 1;
            history_1 = history_1_0;
            pos_1 = pos_1_0;
            xt_1 = xt_1_0;
            i_3 = i_3_0;
            continue;
        }
        return;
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

static void maskDifference(BitArray* mask) {
    differenceFrom(mask, 0);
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

static void preview(bool started, BitArray* last, BitArray* build, BitArray* mask, BitArray* input, bool pt, BitArray* nextMask, BitArray* change) {
    copyBits(mask, nextMask);
    if (started) {
        updateFrom(0, last, build, nextMask, input, pt, change, false);
    } else {
        clear(change);
    }
}

static STAINLESS_FUNC_PURE int32_t previous(int32_t head) {
    if (head == 0) {
        return HistoryVectors - 1;
    } else {
        return head - 1;
    }
}

static STAINLESS_FUNC_PURE bool repeated(uint16_t bits, int32_t n, int32_t i, int32_t limit, bool seen) {
    uint16_t bits_1 = bits;
    int32_t n_1 = n;
    int32_t i_4 = i;
    int32_t limit_0 = limit;
    bool seen_0 = seen;
    while (true) {
        if (i_4 >= n_1 || i_4 == limit_0) {
            return false;
        } else {
            bool flag = at(bits_1, i_4);
            if (seen_0 && flag) {
                return true;
            } else {
                uint16_t bits_1_0 = bits_1;
                int32_t n_1_0 = n_1;
                int32_t i_4_0 = i_4 + 1;
                int32_t limit_0_0 = limit_0;
                bool seen_0_0 = seen_0 || flag;
                bits_1 = bits_1_0;
                n_1 = n_1_0;
                i_4 = i_4_0;
                limit_0 = limit_0_0;
                seen_0 = seen_0_0;
                continue;
            }
        }
    }
}

static STAINLESS_FUNC_PURE bool repeatedMask(uint16_t bits, int32_t n, bool pt, int32_t vt) {
    return repeated(bits, n, 0, vt, pt);
}

static void restoreFrom(BitArray* mask, int32_t i) {
    BitArray* mask_1 = mask;
    int32_t i_5 = i;
    while (true) {
        if (i_5 > 0) {
            xorNext(mask_1, i_5 - 1);
            BitArray* mask_1_0 = mask_1;
            int32_t i_5_0 = i_5 - 1;
            mask_1 = mask_1_0;
            i_5 = i_5_0;
            continue;
        }
        return;
    }
}

static void restoreMask(BitArray* mask) {
    restoreFrom(mask, size(mask) - 1);
}

static STAINLESS_FUNC_PURE int32_t size(BitArray* thiss) {
    return thiss->isize;
}

static STAINLESS_FUNC_PURE int32_t skipZeros(uint16_t bits, int32_t n, int32_t i) {
    uint16_t bits_2 = bits;
    int32_t n_2 = n;
    int32_t i_6 = i;
    while (i_6 < n_2 && at(bits_2, i_6)) {
        uint16_t bits_2_0 = bits_2;
        int32_t n_2_0 = n_2;
        int32_t i_6_0 = i_6 + 1;
        bits_2 = bits_2_0;
        n_2 = n_2_0;
        i_6 = i_6_0;
    }
    return i_6;
}

static void updateFrom(int32_t i, BitArray* last, BitArray* build, BitArray* mask, BitArray* input, bool pt, BitArray* change, bool commit) {
    int32_t i_7 = i;
    BitArray* last_0 = last;
    BitArray* build_0 = build;
    BitArray* mask_2 = mask;
    BitArray* input_0 = input;
    bool pt_0 = pt;
    BitArray* change_0 = change;
    bool commit_0 = commit;
    while (true) {
        if (i_7 < size(input_0)) {
            bool diff = apply(input_0, i_7) != apply(last_0, i_7);
            bool b = (commit_0 && !pt_0) && (diff || apply(build_0, i_7));
            bool m;
            bool norm_1 = diff;
            if (norm_1) {
                m = true;
            } else {
                bool norm_0;
                if (pt_0) {
                    norm_0 = apply(build_0, i_7);
                } else {
                    norm_0 = apply(mask_2, i_7);
                }
                bool norm_2 = norm_0;
                m = norm_2;
            }
            BitArray_update(change_0, i_7, m != apply(mask_2, i_7));
            if (commit_0) {
                BitArray_update(build_0, i_7, b);
            }
            BitArray_update(mask_2, i_7, m);
            int32_t i_7_0 = i_7 + 1;
            BitArray* last_0_0 = last_0;
            BitArray* build_0_0 = build_0;
            BitArray* mask_2_0 = mask_2;
            BitArray* input_0_0 = input_0;
            bool pt_0_0 = pt_0;
            BitArray* change_0_0 = change_0;
            bool commit_0_0 = commit_0;
            i_7 = i_7_0;
            last_0 = last_0_0;
            build_0 = build_0_0;
            mask_2 = mask_2_0;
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
    int32_t pos_2 = pos;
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
            writeBit(out_0, pos_2, bit);
            BitArray* out_0_0 = out_0;
            int32_t pos_2_0 = pos_2 + 1;
            int32_t rem_0_0 = rest;
            int32_t k_1_0 = k_1 - 1;
            int32_t half_0_0 = (int32_t)(((uint32_t)half_0) >> 1);
            out_0 = out_0_0;
            pos_2 = pos_2_0;
            rem_0 = rem_0_0;
            k_1 = k_1_0;
            half_0 = half_0_0;
            continue;
        } else {
            writeBit(out_0, pos_2, bit);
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

static int32_t writeCountedInput(BitArray* input, BitArray* out, int32_t pos) {
    int32_t next = writeCount(out, pos, size(input));
    if (next < 0) {
        return next;
    } else {
        return writeRaw(input, out, next);
    }
}

static int32_t writeDifferences(BitArray* mask, BitArray* out, int32_t pos) {
    maskDifference(mask);
    int32_t end = writeRunLengthReversed(mask, out, pos);
    restoreMask(mask);
    return end;
}

static int32_t writeFlag(BitArray* out, int32_t pos, bool present, bool bit) {
    if (!present) {
        return pos;
    } else if (pos == size(out)) {
        return ErrCapacity;
    } else {
        writeBit(out, pos, bit);
        return pos + 1;
    }
}

static int32_t writeHeader(BitArray* mask, BitArray* x, int32_t vt, bool sendE, bool sendY, bool repeated_1, bool dt, BitArray* out) {
    int32_t v = writeXV(x, vt, out);
    int32_t e;
    if (v < 0) {
        e = v;
    } else {
        e = writeFlag(out, v, sendE, sendY);
    }
    int32_t k;
    if (e < 0 || !sendY) {
        k = e;
    } else {
        k = writeY(mask, x, out, e);
    }
    int32_t c;
    if (k < 0) {
        c = k;
    } else {
        c = writeFlag(out, k, sendY, repeated_1);
    }
    int32_t end;
    if (c < 0) {
        end = c;
    } else {
        end = writeFlag(out, c, true, dt);
    }
    return end;
}

static int32_t writeInput(BitArray* input, BitArray* mask, BitArray* x, bool includeX, BitArray* out, int32_t pos) {
    return writeInputFrom(input, mask, x, includeX, size(input), out, pos);
}

static int32_t writeInputFrom(BitArray* input, BitArray* mask, BitArray* x, bool includeX, int32_t n, BitArray* out, int32_t pos) {
    BitArray* input_1 = input;
    BitArray* mask_3 = mask;
    BitArray* x_0 = x;
    bool includeX_0 = includeX;
    int32_t n_3 = n;
    BitArray* out_1 = out;
    int32_t pos_3 = pos;
    while (true) {
        if (n_3 == 0) {
            return pos_3;
        } else {
            int32_t i = n_3 - 1;
            int32_t next = writeSelected(out_1, pos_3, apply(mask_3, i) || includeX_0 && apply(x_0, i), apply(input_1, i));
            if (next < 0) {
                return next;
            } else {
                BitArray* input_1_0 = input_1;
                BitArray* mask_3_0 = mask_3;
                BitArray* x_0_0 = x_0;
                bool includeX_0_0 = includeX_0;
                int32_t n_3_0 = i;
                BitArray* out_1_0 = out_1;
                int32_t pos_3_0 = next;
                input_1 = input_1_0;
                mask_3 = mask_3_0;
                x_0 = x_0_0;
                includeX_0 = includeX_0_0;
                n_3 = n_3_0;
                out_1 = out_1_0;
                pos_3 = pos_3_0;
                continue;
            }
        }
    }
}

static int32_t writeMask(BitArray* mask, bool dt, bool ft, BitArray* out, int32_t pos) {
    int32_t next = writeFlag(out, pos, !dt, ft);
    if ((next < 0 || dt) || !ft) {
        return next;
    } else {
        return writeDifferences(mask, out, next);
    }
}

static int32_t writePacket(BitArray* input, BitArray* mask, BitArray* x, int32_t vt, bool repeated_1, bool ft, bool rt, BitArray* out) {
    bool sendE = vt != 0 && !allZeroFrom(x, 0);
    bool sendY = sendE && !zeroY(mask, x);
    bool dt = !ft && !rt;
    int32_t h = writeHeader(mask, x, vt, sendE, sendY, repeated_1, dt, out);
    int32_t q;
    if (h < 0) {
        q = h;
    } else {
        q = writeMask(mask, dt, ft, out, h);
    }
    int32_t end;
    if (q < 0) {
        end = q;
    } else {
        end = writePayload(input, mask, x, dt, rt, sendY && repeated_1, out, q);
    }
    return end;
}

static int32_t writePayload(BitArray* input, BitArray* mask, BitArray* x, bool dt, bool rt, bool includeX, BitArray* out, int32_t pos) {
    int32_t next = writeFlag(out, pos, !dt, rt);
    if (next < 0) {
        return next;
    } else if (rt) {
        return writeCountedInput(input, out, next);
    } else {
        return writeInput(input, mask, x, includeX, out, next);
    }
}

static int32_t writeRaw(BitArray* input, BitArray* out, int32_t pos) {
    if (pos > size(out) - size(input)) {
        return ErrCapacity;
    } else {
        copyBitsFrom(out, pos, input, 0);
        return pos + size(input);
    }
}

static int32_t writeRunLengthFrom(BitArray* x, int32_t n, int32_t run, BitArray* out, int32_t pos) {
    BitArray* x_1 = x;
    int32_t n_4 = n;
    int32_t run_0 = run;
    BitArray* out_2 = out;
    int32_t pos_4 = pos;
    while (true) {
        if (n_4 == 0) {
            if (size(out_2) - pos_4 < 2) {
                return ErrCapacity;
            } else {
                writeBit(out_2, pos_4, true);
                writeBit(out_2, pos_4 + 1, false);
                return pos_4 + 2;
            }
        } else if (apply(x_1, n_4 - 1)) {
            int32_t next = writeCount(out_2, pos_4, run_0 + 1);
            if (next < 0) {
                return next;
            } else {
                BitArray* x_1_0 = x_1;
                int32_t n_4_0 = n_4 - 1;
                int32_t run_0_0 = 0;
                BitArray* out_2_0 = out_2;
                int32_t pos_4_0 = next;
                x_1 = x_1_0;
                n_4 = n_4_0;
                run_0 = run_0_0;
                out_2 = out_2_0;
                pos_4 = pos_4_0;
                continue;
            }
        } else {
            BitArray* x_1_1 = x_1;
            int32_t n_4_1 = n_4 - 1;
            int32_t run_0_1 = run_0 + 1;
            BitArray* out_2_1 = out_2;
            int32_t pos_4_1 = pos_4;
            x_1 = x_1_1;
            n_4 = n_4_1;
            run_0 = run_0_1;
            out_2 = out_2_1;
            pos_4 = pos_4_1;
            continue;
        }
    }
}

int32_t writeRunLengthReversed(BitArray* x, BitArray* out, int32_t pos) {
    assert(((size(x) <= MaxF && 0 <= pos) && pos <= size(out)));
    return writeRunLengthFrom(x, size(x), 0, out, pos);
}

static int32_t writeSelected(BitArray* out, int32_t pos, bool selected, bool bit) {
    if (!selected) {
        return pos;
    } else if (pos == size(out)) {
        return ErrCapacity;
    } else {
        writeBit(out, pos, bit);
        return pos + 1;
    }
}

static int32_t writeXV(BitArray* x, int32_t vt, BitArray* out) {
    int32_t pos = writeRunLengthReversed(x, out, 0);
    int32_t end;
    if (pos < 0) {
        end = pos;
    } else if (size(out) - pos < 4) {
        end = ErrCapacity;
    } else {
        writeBits(out, pos, vt, 4);
        end = pos + 4;
    }
    return end;
}

static int32_t writeY(BitArray* mask, BitArray* x, BitArray* out, int32_t pos) {
    return writeYFrom(mask, x, 0, out, pos);
}

static int32_t writeYFrom(BitArray* mask, BitArray* x, int32_t i, BitArray* out, int32_t pos) {
    BitArray* mask_4 = mask;
    BitArray* x_2 = x;
    int32_t i_8 = i;
    BitArray* out_3 = out;
    int32_t pos_5 = pos;
    while (true) {
        if (i_8 == size(x_2)) {
            return pos_5;
        } else {
            int32_t next = writeSelected(out_3, pos_5, apply(x_2, i_8), !apply(mask_4, i_8));
            if (next < 0) {
                return next;
            } else {
                BitArray* mask_4_0 = mask_4;
                BitArray* x_2_0 = x_2;
                int32_t i_8_0 = i_8 + 1;
                BitArray* out_3_0 = out_3;
                int32_t pos_5_0 = next;
                mask_4 = mask_4_0;
                x_2 = x_2_0;
                i_8 = i_8_0;
                out_3 = out_3_0;
                pos_5 = pos_5_0;
                continue;
            }
        }
    }
}

static void xorNext(BitArray* mask, int32_t i) {
    BitArray_update(mask, i, apply(mask, i) != apply(mask, i + 1));
}

static STAINLESS_FUNC_PURE bool zeroY(BitArray* mask, BitArray* x) {
    return zeroYFrom(mask, x, 0);
}

static STAINLESS_FUNC_PURE bool zeroYFrom(BitArray* mask, BitArray* x, int32_t i) {
    BitArray* mask_5 = mask;
    BitArray* x_3 = x;
    int32_t i_9 = i;
    while (true) {
        if (i_9 == size(x_3)) {
            return true;
        } else if (apply(x_3, i_9) && !apply(mask_5, i_9)) {
            return false;
        } else {
            BitArray* mask_5_0 = mask_5;
            BitArray* x_3_0 = x_3;
            int32_t i_9_0 = i_9 + 1;
            mask_5 = mask_5_0;
            x_3 = x_3_0;
            i_9 = i_9_0;
            continue;
        }
    }
}
