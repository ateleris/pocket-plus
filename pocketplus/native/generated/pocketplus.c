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

static int32_t appendBit(BitArray* out, int32_t cursor, bool b);
static int32_t appendBits(BitArray* out, int32_t cursor, int32_t value, int32_t n);
static int32_t appendCount(BitArray* out, int32_t cursor, int32_t a);
static int32_t appendSelectedForwardFrom(BitArray* a, BitArray* sel, bool invert, int32_t i, BitArray* out, int32_t cursor);
static int32_t appendSelectedReversedFrom(BitArray* a, BitArray* sel, BitArray* also, bool wide, int32_t n, BitArray* out, int32_t cursor);
static int32_t appendShiftXorRunLengthReversed(BitArray* m, BitArray* out, int32_t cursor);
static int32_t appendVector(BitArray* a, BitArray* out, int32_t cursor);
static int32_t appendVectorFrom(BitArray* a, int32_t i, BitArray* out, int32_t cursor);
static STAINLESS_FUNC_PURE bool apply(BitArray* thiss, int32_t i);
static STAINLESS_FUNC_PURE int32_t bitsPerSlot(int32_t f);
static bool changeVectorFrom(EncoderState* st, int32_t i, bool nonZero);
static STAINLESS_FUNC_PURE bool changedToPredictableFrom(EncoderState* st, int32_t i);
static void clear(BitArray* thiss);
static void clearFrom(BitArray* thiss, int32_t k);
static void commit(EncoderState* st, BitArray* input, bool newMaskFlag, bool changed, int32_t flagHistory);
static void commitVectorsFrom(EncoderState* st, BitArray* input, bool keepBuild, int32_t slotStart, int32_t i);
static void copyBits(BitArray* src, BitArray* dst);
static void copyBitsFrom(BitArray* src, BitArray* dst, int32_t i);
static STAINLESS_FUNC_PURE int32_t countWidth(int32_t a);
static STAINLESS_FUNC_PURE int32_t effectiveRobustness(EncoderState* st, int32_t robustnessT);
static STAINLESS_FUNC_PURE int32_t historySlot(int32_t head, int32_t age);
static STAINLESS_FUNC_PURE int32_t log2Floor(int32_t n);
static void maskUpdateFrom(EncoderState* st, BitArray* input, bool newMaskFlag, int32_t i);
static void orBitsAtFrom(BitArray* src, int32_t offset, BitArray* dst, int32_t i);
static bool orHistoryFrom(EncoderState* st, int32_t age, int32_t n, bool nonZero);
static STAINLESS_FUNC_PURE int32_t size(BitArray* thiss);
static STAINLESS_FUNC_PURE bool slotIsZero(uint8_t flags, int32_t slot);
static void update(BitArray* thiss, int32_t i, bool v);
static void writeBit(BitArray* out, int32_t pos, bool b);
static void writeBits(BitArray* out, int32_t pos, int32_t value, int32_t n);
static void writeBitsFrom(BitArray* out, int32_t pos, int32_t rem, int32_t k, int32_t half);
static int32_t writeChangeField(EncoderState* st, int32_t vt, bool hasE, bool hasK, bool ct, bool dt, BitArray* out);
static int32_t writeCount(BitArray* out, int32_t pos, int32_t a);
static int32_t writeInputField(EncoderState* st, BitArray* input, bool dt, bool uncompressedFlag, bool ct, BitArray* out, int32_t cursor);
static int32_t writeMaskField(EncoderState* st, bool dt, bool sendMaskFlag, BitArray* out, int32_t cursor);
static int32_t writeRunLengthFrom(BitArray* x, int32_t n, int32_t run, BitArray* out, int32_t pos);
static int32_t writeRunLengthReversed(BitArray* x, BitArray* out, int32_t pos);
static int32_t writeShiftXorRunLengthFrom(BitArray* m, int32_t n, bool next, int32_t run, BitArray* out, int32_t pos);
static STAINLESS_FUNC_PURE int32_t zeroRunEndFrom(uint8_t flags, int32_t head, int32_t age, int32_t stored);


/* --------------------------- global variables ----- */

static const int32_t MaxF = 65535;
static const int32_t ErrMalformed = -2;
static const int32_t MaxR = 7;
static const int32_t WordShift = 5;
static const uint32_t Msb = 1U << 31U;
static const int32_t BitMask = 31;
static const int32_t HistoryVectors = 7;
static const int32_t ErrCapacity = -1;
static const int32_t ZeroRunSaturation = 8;
static const int32_t TSaturation = 16;
static const uint8_t AllSlotsZero = 127;


/* ----------------------- function definitions ----- */

static int32_t appendBit(BitArray* out, int32_t cursor, bool b) {
    if (cursor < 0) {
        return cursor;
    } else if (cursor >= size(out)) {
        return ErrCapacity;
    } else {
        writeBit(out, cursor, b);
        return cursor + 1;
    }
}

static int32_t appendBits(BitArray* out, int32_t cursor, int32_t value, int32_t n) {
    if (cursor < 0) {
        return cursor;
    } else if (size(out) - cursor < n) {
        return ErrCapacity;
    } else {
        writeBits(out, cursor, value, n);
        return cursor + n;
    }
}

static int32_t appendCount(BitArray* out, int32_t cursor, int32_t a) {
    if (cursor < 0) {
        return cursor;
    } else {
        return writeCount(out, cursor, a);
    }
}

static int32_t appendSelectedForwardFrom(BitArray* a, BitArray* sel, bool invert, int32_t i, BitArray* out, int32_t cursor) {
    int32_t i_0 = i;
    bool invert_0 = invert;
    BitArray* a_0 = a;
    BitArray* sel_0 = sel;
    BitArray* out_0 = out;
    int32_t cursor_0 = cursor;
    label_0: ;
        if (cursor_0 < 0 || i_0 >= size(a_0)) {
            return cursor_0;
        } else if (apply(sel_0, i_0)) {
            BitArray* a_0_0 = a_0;
            BitArray* sel_0_0 = sel_0;
            bool invert_0_0 = invert_0;
            int32_t i_0_0 = i_0 + 1;
            BitArray* out_0_0 = out_0;
            int32_t cursor_0_0 = appendBit(out_0, cursor_0, apply(a_0, i_0) != invert_0);
            a_0 = a_0_0;
            sel_0 = sel_0_0;
            invert_0 = invert_0_0;
            i_0 = i_0_0;
            out_0 = out_0_0;
            cursor_0 = cursor_0_0;
            goto label_0;
        } else {
            BitArray* a_0_1 = a_0;
            BitArray* sel_0_1 = sel_0;
            bool invert_0_1 = invert_0;
            int32_t i_0_1 = i_0 + 1;
            BitArray* out_0_1 = out_0;
            int32_t cursor_0_1 = cursor_0;
            a_0 = a_0_1;
            sel_0 = sel_0_1;
            invert_0 = invert_0_1;
            i_0 = i_0_1;
            out_0 = out_0_1;
            cursor_0 = cursor_0_1;
            goto label_0;
        };
}

static int32_t appendSelectedReversedFrom(BitArray* a, BitArray* sel, BitArray* also, bool wide, int32_t n, BitArray* out, int32_t cursor) {
    int32_t n_0 = n;
    BitArray* also_0 = also;
    BitArray* a_1 = a;
    BitArray* sel_1 = sel;
    bool wide_0 = wide;
    BitArray* out_1 = out;
    int32_t cursor_1 = cursor;
    label_1: ;
        if (cursor_1 < 0 || n_0 == 0) {
            return cursor_1;
        } else if (apply(sel_1, n_0 - 1) || wide_0 && apply(also_0, n_0 - 1)) {
            BitArray* a_1_0 = a_1;
            BitArray* sel_1_0 = sel_1;
            BitArray* also_0_0 = also_0;
            bool wide_0_0 = wide_0;
            int32_t n_0_0 = n_0 - 1;
            BitArray* out_1_0 = out_1;
            int32_t cursor_1_0 = appendBit(out_1, cursor_1, apply(a_1, n_0 - 1));
            a_1 = a_1_0;
            sel_1 = sel_1_0;
            also_0 = also_0_0;
            wide_0 = wide_0_0;
            n_0 = n_0_0;
            out_1 = out_1_0;
            cursor_1 = cursor_1_0;
            goto label_1;
        } else {
            BitArray* a_1_1 = a_1;
            BitArray* sel_1_1 = sel_1;
            BitArray* also_0_1 = also_0;
            bool wide_0_1 = wide_0;
            int32_t n_0_1 = n_0 - 1;
            BitArray* out_1_1 = out_1;
            int32_t cursor_1_1 = cursor_1;
            a_1 = a_1_1;
            sel_1 = sel_1_1;
            also_0 = also_0_1;
            wide_0 = wide_0_1;
            n_0 = n_0_1;
            out_1 = out_1_1;
            cursor_1 = cursor_1_1;
            goto label_1;
        };
}

static int32_t appendShiftXorRunLengthReversed(BitArray* m, BitArray* out, int32_t cursor) {
    if (cursor < 0) {
        return cursor;
    } else {
        return writeShiftXorRunLengthFrom(m, size(m), false, 0, out, cursor);
    }
}

static int32_t appendVector(BitArray* a, BitArray* out, int32_t cursor) {
    if (cursor < 0) {
        return cursor;
    } else if (size(out) - cursor < size(a)) {
        return ErrCapacity;
    } else {
        return appendVectorFrom(a, 0, out, cursor);
    }
}

static int32_t appendVectorFrom(BitArray* a, int32_t i, BitArray* out, int32_t cursor) {
    BitArray* a_2 = a;
    int32_t i_1 = i;
    BitArray* out_2 = out;
    int32_t cursor_2 = cursor;
    label_2: ;
        if (i_1 < size(a_2)) {
            writeBit(out_2, cursor_2, apply(a_2, i_1));
            BitArray* a_2_0 = a_2;
            int32_t i_1_0 = i_1 + 1;
            BitArray* out_2_0 = out_2;
            int32_t cursor_2_0 = cursor_2 + 1;
            a_2 = a_2_0;
            i_1 = i_1_0;
            out_2 = out_2_0;
            cursor_2 = cursor_2_0;
            goto label_2;
        } else {
            return cursor_2;
        };
}

static STAINLESS_FUNC_PURE bool apply(BitArray* thiss, int32_t i) {
    uint32_t word = thiss->data.data[(int32_t)(((uint32_t)i) >> WordShift)];
    return (word & Msb >> ((uint32_t)(i & BitMask))) != 0U;
}

static STAINLESS_FUNC_PURE int32_t bitsPerSlot(int32_t f) {
    return (int32_t)(((uint32_t)wordsPerVector(f)) << WordShift);
}

STAINLESS_FUNC_PURE int32_t bytesPerVector(int32_t f) {
    assert((1 <= f && f <= MaxF));
    return (int32_t)(((uint32_t)(f + 7)) >> 3);
}

static bool changeVectorFrom(EncoderState* st, int32_t i, bool nonZero) {
    EncoderState* st_0 = st;
    int32_t i_2 = i;
    bool nonZero_0 = nonZero;
    label_3: ;
        if (i_2 < st_0->f) {
            bool changed = apply(&st_0->nextMask, i_2) != apply(&st_0->mask, i_2);
            update(&st_0->xt, i_2, changed);
            EncoderState* st_0_0 = st_0;
            int32_t i_2_0 = i_2 + 1;
            bool nonZero_0_0 = nonZero_0 || changed;
            st_0 = st_0_0;
            i_2 = i_2_0;
            nonZero_0 = nonZero_0_0;
            goto label_3;
        } else {
            return nonZero_0;
        };
}

static STAINLESS_FUNC_PURE bool changedToPredictableFrom(EncoderState* st, int32_t i) {
    EncoderState* st_1 = st;
    int32_t i_3 = i;
    label_4: ;
        if (i_3 >= st_1->f) {
            return false;
        } else if (apply(&st_1->xt, i_3) && !apply(&st_1->nextMask, i_3)) {
            return true;
        } else {
            EncoderState* st_1_0 = st_1;
            int32_t i_3_0 = i_3 + 1;
            st_1 = st_1_0;
            i_3 = i_3_0;
            goto label_4;
        };
}

static void clear(BitArray* thiss) {
    clearFrom(thiss, 0);
}

static void clearFrom(BitArray* thiss, int32_t k) {
    BitArray* thiss_0 = thiss;
    int32_t k_0 = k;
    label_5: ;
        if (k_0 < thiss_0->data.length) {
            thiss_0->data.data[k_0] = 0U;
            BitArray* thiss_0_0 = thiss_0;
            int32_t k_0_0 = k_0 + 1;
            thiss_0 = thiss_0_0;
            k_0 = k_0_0;
            goto label_5;
        };
}

static void commit(EncoderState* st, BitArray* input, bool newMaskFlag, bool changed, int32_t flagHistory) {
    int32_t head;
    if (st->historyHead == HistoryVectors - 1) {
        head = 0;
    } else {
        head = st->historyHead + 1;
    }
    int32_t flags = (int32_t)((uint32_t)st->changeHistoryZero);
    int32_t flag = (int32_t)(((uint32_t)1) << head);
    bool oldestIsZero = st->t >= HistoryVectors && (flags & flag) != 0;
    commitVectorsFrom(st, input, st->t > 0 && !newMaskFlag, head * bitsPerSlot(st->f), 0);
    int32_t norm_0;
    if (!oldestIsZero) {
        norm_0 = 0;
    } else if (st->zeroRunBeyond < ZeroRunSaturation) {
        norm_0 = st->zeroRunBeyond + 1;
    } else {
        norm_0 = ZeroRunSaturation;
    }
    st->zeroRunBeyond = norm_0;
    int32_t norm_1;
    if (changed) {
        norm_1 = flags & ~flag;
    } else {
        norm_1 = flags | flag;
    }
    st->changeHistoryZero = (uint8_t)((uint32_t)norm_1);
    st->historyHead = head;
    st->newMaskHistory = (uint16_t)((uint32_t)flagHistory);
    int32_t norm_2;
    if (st->t < TSaturation) {
        norm_2 = st->t + 1;
    } else {
        norm_2 = TSaturation;
    }
    st->t = norm_2;
}

static void commitVectorsFrom(EncoderState* st, BitArray* input, bool keepBuild, int32_t slotStart, int32_t i) {
    int32_t i_4 = i;
    EncoderState* st_2 = st;
    BitArray* input_0 = input;
    bool keepBuild_0 = keepBuild;
    int32_t slotStart_0 = slotStart;
    label_6: ;
        if (i_4 < st_2->f) {
            update(&st_2->changeHistory, slotStart_0 + i_4, apply(&st_2->nextMask, i_4) != apply(&st_2->mask, i_4));
            update(&st_2->build, i_4, keepBuild_0 && (apply(input_0, i_4) != apply(&st_2->lastInput, i_4) || apply(&st_2->build, i_4)));
            update(&st_2->mask, i_4, apply(&st_2->nextMask, i_4));
            update(&st_2->lastInput, i_4, apply(input_0, i_4));
            EncoderState* st_2_0 = st_2;
            BitArray* input_0_0 = input_0;
            bool keepBuild_0_0 = keepBuild_0;
            int32_t slotStart_0_0 = slotStart_0;
            int32_t i_4_0 = i_4 + 1;
            st_2 = st_2_0;
            input_0 = input_0_0;
            keepBuild_0 = keepBuild_0_0;
            slotStart_0 = slotStart_0_0;
            i_4 = i_4_0;
            goto label_6;
        };
}

static void copyBits(BitArray* src, BitArray* dst) {
    copyBitsFrom(src, dst, 0);
}

static void copyBitsFrom(BitArray* src, BitArray* dst, int32_t i) {
    BitArray* src_0 = src;
    BitArray* dst_0 = dst;
    int32_t i_5 = i;
    label_7: ;
        if (i_5 < size(dst_0)) {
            update(dst_0, i_5, apply(src_0, i_5));
            BitArray* src_0_0 = src_0;
            BitArray* dst_0_0 = dst_0;
            int32_t i_5_0 = i_5 + 1;
            src_0 = src_0_0;
            dst_0 = dst_0_0;
            i_5 = i_5_0;
            goto label_7;
        };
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

static STAINLESS_FUNC_PURE int32_t effectiveRobustness(EncoderState* st, int32_t robustnessT) {
    if (st->t <= robustnessT) {
        return robustnessT;
    } else {
        int32_t stored;
        if (st->t < HistoryVectors) {
            stored = st->t;
        } else {
            stored = HistoryVectors;
        }
        int32_t end = zeroRunEndFrom(st->changeHistoryZero, st->historyHead, robustnessT, stored);
        if (end == HistoryVectors) {
            return end + st->zeroRunBeyond;
        } else {
            return end;
        }
    }
}

int32_t encodeStep(EncoderState* st, BitArray* input, bool newMaskFlag, bool sendMaskFlag, bool uncompressedFlag, int32_t robustnessT, BitArray* out) {
    assert((size(input) == st->f));
    assert((0 <= robustnessT && robustnessT <= MaxR));
    assert((st->t > robustnessT || sendMaskFlag && uncompressedFlag));
    assert((size(out) <= maxOutputBits(MaxF)));
    if (st->t == 0) {
        copyBits(&st->mask, &st->nextMask);
    } else {
        maskUpdateFrom(st, input, newMaskFlag, 0);
    }
    bool changed = changeVectorFrom(st, 0, false);
    EncoderState* norm_4 = st;
    int32_t norm_3;
    if (st->t < robustnessT) {
        norm_3 = st->t;
    } else {
        norm_3 = robustnessT;
    }
    int32_t norm_5 = norm_3;
    bool norm_6 = changed;
    bool xNonZero = orHistoryFrom(norm_4, 0, norm_5, norm_6);
    int32_t vt = effectiveRobustness(st, robustnessT);
    bool hasE = vt != 0 && xNonZero;
    bool hasK = hasE && changedToPredictableFrom(st, 0);
    int32_t norm_8 = (int32_t)(((uint32_t)((int32_t)((uint32_t)st->newMaskHistory))) << 1);
    int32_t norm_7;
    if (newMaskFlag) {
        norm_7 = 1;
    } else {
        norm_7 = 0;
    }
    int32_t norm_9 = norm_7;
    int32_t norm_10 = norm_8 | norm_9;
    int32_t flagHistory = norm_10 & 65535;
    int32_t window = flagHistory & ((int32_t)(((uint32_t)1) << vt + 1)) - 1;
    bool ct = hasK && (window & window - 1) != 0;
    bool dt = !sendMaskFlag && !uncompressedFlag;
    int32_t afterH = writeChangeField(st, vt, hasE, hasK, ct, dt, out);
    int32_t afterQ = writeMaskField(st, dt, sendMaskFlag, out, afterH);
    int32_t res = writeInputField(st, input, dt, uncompressedFlag, ct, out, afterQ);
    if (res >= 0) {
        commit(st, input, newMaskFlag, changed, flagHistory);
    }
    return res;
}

void encoderInit(EncoderState* st, BitArray* initialMask) {
    assert((size(initialMask) == st->f));
    st->t = 0;
    clear(&st->lastInput);
    copyBits(initialMask, &st->mask);
    clear(&st->build);
    clear(&st->changeHistory);
    st->changeHistoryZero = AllSlotsZero;
    st->historyHead = 0;
    st->zeroRunBeyond = 0;
    st->newMaskHistory = 0;
}

static STAINLESS_FUNC_PURE int32_t historySlot(int32_t head, int32_t age) {
    if (age <= head) {
        return head - age;
    } else {
        return (head + HistoryVectors) - age;
    }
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

static void maskUpdateFrom(EncoderState* st, BitArray* input, bool newMaskFlag, int32_t i) {
    EncoderState* st_3 = st;
    BitArray* input_1 = input;
    bool newMaskFlag_0 = newMaskFlag;
    int32_t i_6 = i;
    label_8: ;
        if (i_6 < st_3->f) {
            bool kept;
            if (newMaskFlag_0) {
                kept = apply(&st_3->build, i_6);
            } else {
                kept = apply(&st_3->mask, i_6);
            }
            update(&st_3->nextMask, i_6, apply(input_1, i_6) != apply(&st_3->lastInput, i_6) || kept);
            EncoderState* st_3_0 = st_3;
            BitArray* input_1_0 = input_1;
            bool newMaskFlag_0_0 = newMaskFlag_0;
            int32_t i_6_0 = i_6 + 1;
            st_3 = st_3_0;
            input_1 = input_1_0;
            newMaskFlag_0 = newMaskFlag_0_0;
            i_6 = i_6_0;
            goto label_8;
        };
}

STAINLESS_FUNC_PURE int32_t maxOutputBits(int32_t f) {
    assert((1 <= f && f <= MaxF));
    return ((int32_t)(((uint32_t)(19 * f + 1)) >> 1)) + 44;
}

static void orBitsAtFrom(BitArray* src, int32_t offset, BitArray* dst, int32_t i) {
    BitArray* src_1 = src;
    int32_t offset_0 = offset;
    BitArray* dst_1 = dst;
    int32_t i_7 = i;
    label_9: ;
        if (i_7 < size(dst_1)) {
            if (apply(src_1, offset_0 + i_7)) {
                update(dst_1, i_7, true);
            }
            BitArray* src_1_0 = src_1;
            int32_t offset_0_0 = offset_0;
            BitArray* dst_1_0 = dst_1;
            int32_t i_7_0 = i_7 + 1;
            src_1 = src_1_0;
            offset_0 = offset_0_0;
            dst_1 = dst_1_0;
            i_7 = i_7_0;
            goto label_9;
        };
}

static bool orHistoryFrom(EncoderState* st, int32_t age, int32_t n, bool nonZero) {
    EncoderState* st_4 = st;
    int32_t age_0 = age;
    int32_t n_1 = n;
    bool nonZero_1 = nonZero;
    label_10: ;
        if (age_0 < n_1) {
            int32_t slot = historySlot(st_4->historyHead, age_0);
            if (slotIsZero(st_4->changeHistoryZero, slot)) {
                EncoderState* st_4_0 = st_4;
                int32_t age_0_0 = age_0 + 1;
                int32_t n_1_0 = n_1;
                bool nonZero_1_0 = nonZero_1;
                st_4 = st_4_0;
                age_0 = age_0_0;
                n_1 = n_1_0;
                nonZero_1 = nonZero_1_0;
                goto label_10;
            } else {
                orBitsAtFrom(&st_4->changeHistory, slot * bitsPerSlot(st_4->f), &st_4->xt, 0);
                EncoderState* st_4_1 = st_4;
                int32_t age_0_1 = age_0 + 1;
                int32_t n_1_1 = n_1;
                bool nonZero_1_1 = true;
                st_4 = st_4_1;
                age_0 = age_0_1;
                n_1 = n_1_1;
                nonZero_1 = nonZero_1_1;
                goto label_10;
            }
        } else {
            return nonZero_1;
        };
}

static STAINLESS_FUNC_PURE int32_t size(BitArray* thiss) {
    return thiss->isize;
}

static STAINLESS_FUNC_PURE bool slotIsZero(uint8_t flags, int32_t slot) {
    return (((int32_t)(((uint32_t)((int32_t)((uint32_t)flags))) >> slot)) & 1) != 0;
}

static void update(BitArray* thiss, int32_t i, bool v) {
    int32_t wordIndex = (int32_t)(((uint32_t)i) >> WordShift);
    uint32_t mask = Msb >> ((uint32_t)(i & BitMask));
    uint32_t word = thiss->data.data[wordIndex];
    uint32_t newWord;
    if (v) {
        newWord = word | mask;
    } else {
        newWord = word & ~mask;
    }
    thiss->data.data[wordIndex] = newWord;
}

STAINLESS_FUNC_PURE int32_t wordsPerVector(int32_t f) {
    assert((1 <= f && f <= MaxF));
    return (int32_t)(((uint32_t)(f + BitMask)) >> WordShift);
}

static void writeBit(BitArray* out, int32_t pos, bool b) {
    update(out, pos, b);
}

static void writeBits(BitArray* out, int32_t pos, int32_t value, int32_t n) {
    writeBitsFrom(out, pos, value, n, (int32_t)(((uint32_t)1) << n - 1));
}

static void writeBitsFrom(BitArray* out, int32_t pos, int32_t rem, int32_t k, int32_t half) {
    int32_t pos_0 = pos;
    int32_t k_1 = k;
    int32_t rem_0 = rem;
    BitArray* out_3 = out;
    int32_t half_0 = half;
    label_11: ;
        bool bit = rem_0 >= half_0;
        if (k_1 > 1) {
            int32_t rest;
            if (bit) {
                rest = rem_0 - half_0;
            } else {
                rest = rem_0;
            }
            writeBit(out_3, pos_0, bit);
            BitArray* out_3_0 = out_3;
            int32_t pos_0_0 = pos_0 + 1;
            int32_t rem_0_0 = rest;
            int32_t k_1_0 = k_1 - 1;
            int32_t half_0_0 = (int32_t)(((uint32_t)half_0) >> 1);
            out_3 = out_3_0;
            pos_0 = pos_0_0;
            rem_0 = rem_0_0;
            k_1 = k_1_0;
            half_0 = half_0_0;
            goto label_11;
        } else {
            writeBit(out_3, pos_0, bit);
        };
}

static int32_t writeChangeField(EncoderState* st, int32_t vt, bool hasE, bool hasK, bool ct, bool dt, BitArray* out) {
    int32_t afterX = writeRunLengthReversed(&st->xt, out, 0);
    int32_t afterV = appendBits(out, afterX, vt, 4);
    int32_t afterE;
    if (hasE) {
        afterE = appendBit(out, afterV, hasK);
    } else {
        afterE = afterV;
    }
    int32_t afterK;
    if (hasK) {
        afterK = appendSelectedForwardFrom(&st->nextMask, &st->xt, true, 0, out, afterE);
    } else {
        afterK = afterE;
    }
    int32_t afterC;
    if (hasK) {
        afterC = appendBit(out, afterK, ct);
    } else {
        afterC = afterK;
    }
    return appendBit(out, afterC, dt);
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

static int32_t writeInputField(EncoderState* st, BitArray* input, bool dt, bool uncompressedFlag, bool ct, BitArray* out, int32_t cursor) {
    int32_t afterR;
    if (dt) {
        afterR = cursor;
    } else {
        afterR = appendBit(out, cursor, uncompressedFlag);
    }
    if (uncompressedFlag) {
        return appendVector(input, out, appendCount(out, afterR, st->f));
    } else {
        return appendSelectedReversedFrom(input, &st->nextMask, &st->xt, ct, st->f, out, afterR);
    }
}

static int32_t writeMaskField(EncoderState* st, bool dt, bool sendMaskFlag, BitArray* out, int32_t cursor) {
    if (dt) {
        return cursor;
    } else {
        int32_t afterF = appendBit(out, cursor, sendMaskFlag);
        if (sendMaskFlag) {
            return appendShiftXorRunLengthReversed(&st->nextMask, out, afterF);
        } else {
            return afterF;
        }
    }
}

static int32_t writeRunLengthFrom(BitArray* x, int32_t n, int32_t run, BitArray* out, int32_t pos) {
    BitArray* x_0 = x;
    int32_t pos_1 = pos;
    BitArray* out_4 = out;
    int32_t n_2 = n;
    int32_t run_0 = run;
    label_12: ;
        if (n_2 == 0) {
            if (size(out_4) - pos_1 < 2) {
                return ErrCapacity;
            } else {
                writeBit(out_4, pos_1, true);
                writeBit(out_4, pos_1 + 1, false);
                return pos_1 + 2;
            }
        } else if (apply(x_0, n_2 - 1)) {
            int32_t next = writeCount(out_4, pos_1, run_0 + 1);
            if (next < 0) {
                return next;
            } else {
                BitArray* x_0_0 = x_0;
                int32_t n_2_0 = n_2 - 1;
                int32_t run_0_0 = 0;
                BitArray* out_4_0 = out_4;
                int32_t pos_1_0 = next;
                x_0 = x_0_0;
                n_2 = n_2_0;
                run_0 = run_0_0;
                out_4 = out_4_0;
                pos_1 = pos_1_0;
                goto label_12;
            }
        } else {
            BitArray* x_0_1 = x_0;
            int32_t n_2_1 = n_2 - 1;
            int32_t run_0_1 = run_0 + 1;
            BitArray* out_4_1 = out_4;
            int32_t pos_1_1 = pos_1;
            x_0 = x_0_1;
            n_2 = n_2_1;
            run_0 = run_0_1;
            out_4 = out_4_1;
            pos_1 = pos_1_1;
            goto label_12;
        };
}

static int32_t writeRunLengthReversed(BitArray* x, BitArray* out, int32_t pos) {
    return writeRunLengthFrom(x, size(x), 0, out, pos);
}

static int32_t writeShiftXorRunLengthFrom(BitArray* m, int32_t n, bool next, int32_t run, BitArray* out, int32_t pos) {
    bool next_0 = next;
    BitArray* m_0 = m;
    int32_t pos_2 = pos;
    BitArray* out_5 = out;
    int32_t n_3 = n;
    int32_t run_1 = run;
    label_13: ;
        if (n_3 == 0) {
            if (size(out_5) - pos_2 < 2) {
                return ErrCapacity;
            } else {
                writeBit(out_5, pos_2, true);
                writeBit(out_5, pos_2 + 1, false);
                return pos_2 + 2;
            }
        } else {
            bool bit = apply(m_0, n_3 - 1);
            if (bit != next_0) {
                int32_t after = writeCount(out_5, pos_2, run_1 + 1);
                if (after < 0) {
                    return after;
                } else {
                    BitArray* m_0_0 = m_0;
                    int32_t n_3_0 = n_3 - 1;
                    bool next_0_0 = bit;
                    int32_t run_1_0 = 0;
                    BitArray* out_5_0 = out_5;
                    int32_t pos_2_0 = after;
                    m_0 = m_0_0;
                    n_3 = n_3_0;
                    next_0 = next_0_0;
                    run_1 = run_1_0;
                    out_5 = out_5_0;
                    pos_2 = pos_2_0;
                    goto label_13;
                }
            } else {
                BitArray* m_0_1 = m_0;
                int32_t n_3_1 = n_3 - 1;
                bool next_0_1 = bit;
                int32_t run_1_1 = run_1 + 1;
                BitArray* out_5_1 = out_5;
                int32_t pos_2_1 = pos_2;
                m_0 = m_0_1;
                n_3 = n_3_1;
                next_0 = next_0_1;
                run_1 = run_1_1;
                out_5 = out_5_1;
                pos_2 = pos_2_1;
                goto label_13;
            }
        };
}

static STAINLESS_FUNC_PURE int32_t zeroRunEndFrom(uint8_t flags, int32_t head, int32_t age, int32_t stored) {
    uint8_t flags_0 = flags;
    int32_t head_0 = head;
    int32_t age_1 = age;
    int32_t stored_0 = stored;
    label_14: ;
        if (age_1 < stored_0 && slotIsZero(flags_0, historySlot(head_0, age_1))) {
            uint8_t flags_0_0 = flags_0;
            int32_t head_0_0 = head_0;
            int32_t age_1_0 = age_1 + 1;
            int32_t stored_0_0 = stored_0;
            flags_0 = flags_0_0;
            head_0 = head_0_0;
            age_1 = age_1_0;
            stored_0 = stored_0_0;
            goto label_14;
        } else {
            return age_1;
        };
}
