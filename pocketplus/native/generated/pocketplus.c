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





/* ---------------------- data type definitions ----- */

typedef struct {
  bool _1;
  int32_t _2;
} Tuple_bool_int32;



/* ---------------------- function declarations ----- */

static void BitArray_update(BitArray* thiss, int32_t i, bool v);
static int32_t ChangeHistory_push(BitArray* history, int32_t head, BitArray* change);
static STAINLESS_FUNC_PURE int32_t CountReader_readFrom(BitArray* packet, int32_t pos, int32_t n, int32_t acc);
static void DecoderVectors_readFrom(BitArray* src, int32_t pos, BitArray* base, int32_t i, bool toggle, BitArray* out);
static void EncoderVectors_update(bool started, BitArray* last, BitArray* build, BitArray* mask, BitArray* input, bool pt, BitArray* change);
static STAINLESS_FUNC_PURE uint16_t FlagHistory_push(uint16_t bits, bool b);
static int32_t Insertion_readFrom(BitArray* packet, int32_t pos, BitArray* base, BitArray* mask, BitArray* x, bool includeX, bool forMask, bool read, BitArray* out, int32_t i);
static int32_t RunLengthReader_readFrom(BitArray* packet, int32_t pos, BitArray* out, int32_t n);
static void advanceDecoder(R2DecoderState* st, BitArray* input, int32_t missed);
static STAINLESS_FUNC_PURE bool allOnesFrom(BitArray* x, int32_t i);
static STAINLESS_FUNC_PURE bool allZeroFrom(BitArray* bits, int32_t i);
static STAINLESS_FUNC_PURE bool apply(BitArray* thiss, int32_t i);
static STAINLESS_FUNC_PURE uint32_t apply_uint32(array_uint32* thiss, int32_t i);
static STAINLESS_FUNC_PURE bool at(uint16_t bits, int32_t i);
static STAINLESS_FUNC_PURE int32_t bitsPerSlot(int32_t f);
static void clear(BitArray* thiss);
static void clearFrom(BitArray* thiss, int32_t k);
static STAINLESS_FUNC_PURE int32_t compVt(uint16_t bits, int32_t n, int32_t r);
static void compareMasks(PacketHeader* header, BitArray* fromHeader, BitArray* sent, BitArray* x);
static STAINLESS_FUNC_PURE int32_t computeVt(R2EncoderState* st, int32_t robustnessT);
static void copyBits(BitArray* src, BitArray* dst);
static void copyBitsFrom(BitArray* dst, int32_t pos, BitArray* src, int32_t i);
static STAINLESS_FUNC_PURE int32_t countSize(BitArray* packet, int32_t pos);
static STAINLESS_FUNC_PURE int32_t countWidth(int32_t a);
static STAINLESS_FUNC_PURE int32_t declaredSize(BitArray* packet, int32_t pos);
static int32_t decode(R2DecoderState* st, BitArray* packet, BitArray* out, bool padded);
static STAINLESS_FUNC_PURE bool differFrom(BitArray* a, BitArray* b, BitArray* x, int32_t i);
static STAINLESS_FUNC_PURE bool equalFrom(BitArray* a, BitArray* b, int32_t i);
static STAINLESS_FUNC_PURE int32_t historySize(int32_t t, int32_t bound);
static void includeRecent(BitArray* history, int32_t head, int32_t n, int32_t r, BitArray* xt);
static void includeSlot(BitArray* history, int32_t pos, BitArray* xt, int32_t i);
static STAINLESS_FUNC_PURE int32_t isize_uint32(array_uint32* thiss);
static STAINLESS_FUNC_PURE int32_t leadingZeros(BitArray* packet, int32_t pos, int32_t seen);
static STAINLESS_FUNC_PURE int32_t log2Floor(int32_t n);
static STAINLESS_FUNC_PURE int32_t missOne(int32_t missed);
static STAINLESS_FUNC_PURE int32_t missedAfter(PacketHeader* header, BitArray* x, int32_t missed);
static STAINLESS_FUNC_PURE int32_t nextTime(int32_t t);
static void preview(bool started, BitArray* last, BitArray* build, BitArray* mask, BitArray* input, bool pt, BitArray* nextMask, BitArray* change);
static STAINLESS_FUNC_PURE int32_t previous(int32_t head);
static int32_t readAfterV(BitArray* packet, int32_t pos, BitArray* base, BitArray* previous_1, BitArray* x, bool hasE, BitArray* mask, BitArray* out, PacketHeader* header);
static STAINLESS_FUNC_PURE int32_t readBits(BitArray* packet, int32_t pos, int32_t n);
static int32_t readBody(BitArray* packet, int32_t pos, BitArray* base, BitArray* mask, BitArray* x, bool hasC, BitArray* out, PacketHeader* header);
static STAINLESS_FUNC_PURE int32_t readCountKnownSize(BitArray* packet, int32_t pos, int32_t n);
static int32_t readFields(BitArray* packet, BitArray* base, BitArray* previous_1, BitArray* x, BitArray* mask, BitArray* out, PacketHeader* header);
static STAINLESS_FUNC_PURE bool readFlag(BitArray* packet, int32_t pos, bool present);
static int32_t readInput(BitArray* packet, int32_t pos, BitArray* base, BitArray* mask, BitArray* x, bool includeX, BitArray* out);
static int32_t readMask(BitArray* packet, int32_t pos, BitArray* base, BitArray* x, bool sendY, BitArray* out, BitArray* unused);
static int32_t readPayload(BitArray* packet, int32_t pos, BitArray* base, BitArray* mask, BitArray* x, bool dt, bool includeX, BitArray* out);
static int32_t readRaw(BitArray* packet, int32_t pos, BitArray* base, BitArray* out);
static int32_t readRunLengthReversed(BitArray* packet, int32_t pos, BitArray* out);
static int32_t readSentMask(BitArray* packet, int32_t pos, BitArray* mask);
static void readVector(BitArray* src, int32_t pos, BitArray* base, bool toggle, BitArray* out);
static STAINLESS_FUNC_PURE bool repeated(uint16_t bits, int32_t n, int32_t i, int32_t limit, bool seen);
static STAINLESS_FUNC_PURE bool repeatedMask(uint16_t bits, int32_t n, bool pt, int32_t vt);
static void restoreFrom(BitArray* mask, int32_t i);
static void restoreMask(BitArray* mask);
static STAINLESS_FUNC_PURE bool scannedBit(BitArray* x, bool diff, int32_t i);
static STAINLESS_FUNC_PURE int32_t size(BitArray* thiss);
static STAINLESS_FUNC_PURE int32_t skipZeros(uint16_t bits, int32_t n, int32_t i);
static void updateFrom(int32_t i, BitArray* last, BitArray* build, BitArray* mask, BitArray* input, bool pt, BitArray* change, bool commit);
static void update_uint32(array_uint32* thiss, int32_t i, uint32_t v);
static STAINLESS_FUNC_PURE bool validPadding(BitArray* packet, int32_t n);
static void writeBit(BitArray* out, int32_t pos, bool b);
static void writeBits(BitArray* out, int32_t pos, int32_t value, int32_t n);
static void writeBitsFrom(BitArray* out, int32_t pos, int32_t rem, int32_t k, int32_t half);
static int32_t writeCount(BitArray* out, int32_t pos, int32_t a);
static int32_t writeDifferencesReversed(BitArray* x, BitArray* out, int32_t pos);
static int32_t writeFlag(BitArray* out, int32_t pos, bool present, bool bit);
static int32_t writeHeader(BitArray* mask, BitArray* x, int32_t vt, bool sendE, bool sendY, bool repeated_1, bool dt, BitArray* out);
static int32_t writeInput(BitArray* input, BitArray* mask, BitArray* x, bool includeX, BitArray* out, int32_t pos);
static int32_t writeInputFrom(BitArray* input, BitArray* mask, BitArray* x, bool includeX, int32_t n, BitArray* out, int32_t pos);
static int32_t writeMask(BitArray* mask, bool dt, bool ft, BitArray* out, int32_t pos);
static int32_t writePacket(BitArray* input, BitArray* mask, BitArray* x, int32_t vt, bool repeated_1, bool ft, bool rt, BitArray* out);
static int32_t writePayload(BitArray* input, BitArray* mask, BitArray* x, bool dt, bool rt, bool includeX, BitArray* out, int32_t pos);
static int32_t writeRaw(BitArray* input, BitArray* out, int32_t pos);
static int32_t writeRunLengthFrom(BitArray* x, bool diff, int32_t n, int32_t run, BitArray* out, int32_t pos);
static int32_t writeSelected(BitArray* out, int32_t pos, bool selected, bool bit);
static int32_t writeXV(BitArray* x, int32_t vt, BitArray* out);
static int32_t writeY(BitArray* mask, BitArray* x, BitArray* out, int32_t pos);
static int32_t writeYFrom(BitArray* mask, BitArray* x, int32_t i, BitArray* out, int32_t pos);
static STAINLESS_FUNC_PURE bool zeroY(BitArray* mask, BitArray* x);
static STAINLESS_FUNC_PURE bool zeroYFrom(BitArray* mask, BitArray* x, int32_t i);


/* --------------------------- global variables ----- */

static const int32_t WordShift = 5;
static const uint32_t Msb = 1U << 31U;
static const int32_t BitMask = 31;
static const int32_t HistoryVectors = 7;
static const int32_t MaxF = 65535;
static const int32_t TSaturation = 16;
static const int32_t ErrMalformed = -2;
static const int32_t LossSaturation = 16;
static const int32_t ErrNotGuaranteed = -5;
static const int32_t MaxR = 7;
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

static STAINLESS_FUNC_PURE int32_t CountReader_readFrom(BitArray* packet, int32_t pos, int32_t n, int32_t acc) {
    BitArray* packet_0 = packet;
    int32_t pos_0 = pos;
    int32_t n_0 = n;
    int32_t acc_0 = acc;
    while (true) {
        int32_t weight = (int32_t)(((uint32_t)1) << n_0 - 1);
        bool bit = pos_0 < size(packet_0) && apply(packet_0, pos_0);
        int32_t next;
        if (bit) {
            next = acc_0 | weight;
        } else {
            next = acc_0;
        }
        if (n_0 <= 1 || pos_0 >= size(packet_0) - 1) {
            return next;
        } else {
            BitArray* packet_0_0 = packet_0;
            int32_t pos_0_0 = pos_0 + 1;
            int32_t n_0_0 = n_0 - 1;
            int32_t acc_0_0 = next;
            packet_0 = packet_0_0;
            pos_0 = pos_0_0;
            n_0 = n_0_0;
            acc_0 = acc_0_0;
            continue;
        }
    }
}

static void DecoderVectors_readFrom(BitArray* src, int32_t pos, BitArray* base, int32_t i, bool toggle, BitArray* out) {
    BitArray* src_0 = src;
    int32_t pos_1 = pos;
    BitArray* base_0 = base;
    int32_t i_0 = i;
    bool toggle_0 = toggle;
    BitArray* out_0 = out;
    while (true) {
        if (i_0 < size(out_0) && pos_1 < size(src_0)) {
            bool b = apply(src_0, pos_1) != (toggle_0 && apply(base_0, i_0));
            BitArray_update(out_0, i_0, b);
            BitArray* src_0_0 = src_0;
            int32_t pos_1_0 = pos_1 + 1;
            BitArray* base_0_0 = base_0;
            int32_t i_0_0 = i_0 + 1;
            bool toggle_0_0 = toggle_0;
            BitArray* out_0_0 = out_0;
            src_0 = src_0_0;
            pos_1 = pos_1_0;
            base_0 = base_0_0;
            i_0 = i_0_0;
            toggle_0 = toggle_0_0;
            out_0 = out_0_0;
            continue;
        }
        return;
    }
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

static int32_t Insertion_readFrom(BitArray* packet, int32_t pos, BitArray* base, BitArray* mask, BitArray* x, bool includeX, bool forMask, bool read, BitArray* out, int32_t i) {
    BitArray* packet_1 = packet;
    int32_t pos_2 = pos;
    BitArray* base_1 = base;
    BitArray* mask_0 = mask;
    BitArray* x_0 = x;
    bool includeX_0 = includeX;
    bool forMask_0 = forMask;
    bool read_0 = read;
    BitArray* out_1 = out;
    int32_t i_1 = i;
    while (true) {
        if (i_1 >= size(base_1)) {
            return pos_2;
        } else {
            int32_t j;
            if (forMask_0) {
                j = i_1;
            } else {
                j = (size(base_1) - 1) - i_1;
            }
            bool selected;
            if (forMask_0) {
                selected = apply(x_0, j);
            } else {
                selected = apply(mask_0, j) || includeX_0 && apply(x_0, j);
            }
            Tuple_bool_int32 _1_;
            if (selected && read_0) {
                if (pos_2 >= size(packet_1)) {
                    _1_ = (Tuple_bool_int32) { ._1 = false, ._2 = ErrMalformed };
                } else {
                    _1_ = (Tuple_bool_int32) { ._1 = (apply(packet_1, pos_2) != forMask_0), ._2 = (pos_2 + 1) };
                }
            } else {
                bool norm_6;
                if (selected) {
                    norm_6 = forMask_0;
                } else {
                    norm_6 = apply(base_1, j);
                }
                bool norm_7 = norm_6;
                int32_t norm_8 = pos_2;
                _1_ = (Tuple_bool_int32) { ._1 = norm_7, ._2 = norm_8 };
            }
            bool value = _1_._1;
            int32_t next = _1_._2;
            if (next < 0) {
                return ErrMalformed;
            } else {
                BitArray_update(out_1, j, value);
                BitArray* packet_1_0 = packet_1;
                int32_t pos_2_0 = next;
                BitArray* base_1_0 = base_1;
                BitArray* mask_0_0 = mask_0;
                BitArray* x_0_0 = x_0;
                bool includeX_0_0 = includeX_0;
                bool forMask_0_0 = forMask_0;
                bool read_0_0 = read_0;
                BitArray* out_1_0 = out_1;
                int32_t i_1_0 = i_1 + 1;
                packet_1 = packet_1_0;
                pos_2 = pos_2_0;
                base_1 = base_1_0;
                mask_0 = mask_0_0;
                x_0 = x_0_0;
                includeX_0 = includeX_0_0;
                forMask_0 = forMask_0_0;
                read_0 = read_0_0;
                out_1 = out_1_0;
                i_1 = i_1_0;
                continue;
            }
        }
    }
}

static int32_t RunLengthReader_readFrom(BitArray* packet, int32_t pos, BitArray* out, int32_t n) {
    BitArray* packet_2 = packet;
    int32_t pos_3 = pos;
    BitArray* out_2 = out;
    int32_t n_1 = n;
    while (true) {
        if (pos_3 > size(packet_2) - 2) {
            return ErrMalformed;
        } else if (apply(packet_2, pos_3) && !apply(packet_2, pos_3 + 1)) {
            return pos_3 + 2;
        } else {
            int32_t width = countSize(packet_2, pos_3);
            if (width < 0) {
                return ErrMalformed;
            } else {
                int32_t count = readCountKnownSize(packet_2, pos_3, width);
                int32_t remaining = n_1 - count;
                if (remaining < 0) {
                    return ErrMalformed;
                } else {
                    int32_t next = pos_3 + width;
                    BitArray_update(out_2, remaining, true);
                    BitArray* packet_2_0 = packet_2;
                    int32_t pos_3_0 = next;
                    BitArray* out_2_0 = out_2;
                    int32_t n_1_0 = remaining;
                    packet_2 = packet_2_0;
                    pos_3 = pos_3_0;
                    out_2 = out_2_0;
                    n_1 = n_1_0;
                    continue;
                }
            }
        }
    }
}

static void advanceDecoder(R2DecoderState* st, BitArray* input, int32_t missed) {
    copyBits(input, &st->lastInput);
    copyBits(&st->sentMask, &st->mask);
    st->missed = missed;
    st->t = nextTime(st->t);
}

void advanceEncoder(R2EncoderState* st, BitArray* input, bool pt) {
    assert((size(input) == st->f));
    EncoderVectors_update(st->t > 0, &st->lastInput, &st->build, &st->mask, input, pt, &st->xt);
    bool zero = allZeroFrom(&st->xt, 0);
    st->historyHead = ChangeHistory_push(&st->changeHistory, st->historyHead, &st->xt);
    st->changeHistoryZero = FlagHistory_push(st->changeHistoryZero, zero);
    st->newMaskHistory = FlagHistory_push(st->newMaskHistory, pt);
    copyBits(input, &st->lastInput);
    st->t = nextTime(st->t);
}

static STAINLESS_FUNC_PURE bool allOnesFrom(BitArray* x, int32_t i) {
    BitArray* x_1 = x;
    int32_t i_2 = i;
    while (true) {
        if (i_2 >= size(x_1)) {
            return true;
        } else if (!apply(x_1, i_2)) {
            return false;
        } else {
            BitArray* x_1_0 = x_1;
            int32_t i_2_0 = i_2 + 1;
            x_1 = x_1_0;
            i_2 = i_2_0;
            continue;
        }
    }
}

static STAINLESS_FUNC_PURE bool allZeroFrom(BitArray* bits, int32_t i) {
    BitArray* bits_0 = bits;
    int32_t i_3 = i;
    while (true) {
        if (i_3 >= size(bits_0)) {
            return true;
        } else if (apply(bits_0, i_3)) {
            return false;
        } else {
            BitArray* bits_0_0 = bits_0;
            int32_t i_3_0 = i_3 + 1;
            bits_0 = bits_0_0;
            i_3 = i_3_0;
            continue;
        }
    }
}

static STAINLESS_FUNC_PURE bool apply(BitArray* thiss, int32_t i) {
    uint32_t word = apply_uint32(&thiss->data, (int32_t)(((uint32_t)i) >> WordShift));
    return (word & Msb >> ((uint32_t)(i & BitMask))) != 0U;
}

static STAINLESS_FUNC_PURE uint32_t apply_uint32(array_uint32* thiss, int32_t i) {
    return (*thiss->data)[i];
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

static void compareMasks(PacketHeader* header, BitArray* fromHeader, BitArray* sent, BitArray* x) {
    header->maskAgrees = equalFrom(fromHeader, sent, 0);
    header->changesAgree = header->maskAgrees || !differFrom(fromHeader, sent, x, 0);
}

static STAINLESS_FUNC_PURE int32_t computeVt(R2EncoderState* st, int32_t robustnessT) {
    return compVt(st->changeHistoryZero, historySize(st->t, 15), robustnessT);
}

static void copyBits(BitArray* src, BitArray* dst) {
    copyBitsFrom(dst, 0, src, 0);
}

static void copyBitsFrom(BitArray* dst, int32_t pos, BitArray* src, int32_t i) {
    BitArray* dst_0 = dst;
    int32_t pos_4 = pos;
    BitArray* src_1 = src;
    int32_t i_4 = i;
    while (true) {
        if (i_4 < size(src_1) && pos_4 < size(dst_0)) {
            bool bit = apply(src_1, i_4);
            BitArray_update(dst_0, pos_4, bit);
            BitArray* dst_0_0 = dst_0;
            int32_t pos_4_0 = pos_4 + 1;
            BitArray* src_1_0 = src_1;
            int32_t i_4_0 = i_4 + 1;
            dst_0 = dst_0_0;
            pos_4 = pos_4_0;
            src_1 = src_1_0;
            i_4 = i_4_0;
            continue;
        }
        return;
    }
}

static STAINLESS_FUNC_PURE int32_t countSize(BitArray* packet, int32_t pos) {
    if (pos >= size(packet)) {
        return ErrMalformed;
    } else {
        int32_t n = declaredSize(packet, pos);
        if (n < 1 || n > size(packet) - pos) {
            return ErrMalformed;
        } else {
            return n;
        }
    }
}

static STAINLESS_FUNC_PURE int32_t countWidth(int32_t a) {
    return 2 * (log2Floor(a - 2) + 1) - 6;
}

static STAINLESS_FUNC_PURE int32_t declaredSize(BitArray* packet, int32_t pos) {
    if (!apply(packet, pos)) {
        return 1;
    } else if (pos > size(packet) - 3) {
        return -1;
    } else if (!apply(packet, pos + 1)) {
        return -1;
    } else if (!apply(packet, pos + 2)) {
        return 8;
    } else {
        int32_t zeros = leadingZeros(packet, pos + 3, 0);
        if (zeros > 10) {
            return -1;
        } else {
            return (9 + zeros) + zeros;
        }
    }
}

static int32_t decode(R2DecoderState* st, BitArray* packet, BitArray* out, bool padded) {
    int32_t n = readFields(packet, &st->lastInput, &st->mask, &st->xt, &st->sentMask, out, &st->header);
    if (n < 0 || padded && !validPadding(packet, n)) {
        packetLost(st);
        return ErrMalformed;
    } else {
        int32_t missed = missedAfter(&st->header, &st->xt, st->missed);
        if (missed < 0) {
            packetLost(st);
            return missed;
        } else {
            advanceDecoder(st, out, missed);
            return n;
        }
    }
}

int32_t decodePacket(R2DecoderState* st, BitArray* packet, BitArray* out) {
    assert((size(out) == st->f));
    return decode(st, packet, out, true);
}

int32_t decodeStep(R2DecoderState* st, BitArray* packet, BitArray* out) {
    assert((size(out) == st->f));
    return decode(st, packet, out, false);
}

void decoderInit(R2DecoderState* st) {
    st->t = 0;
    clear(&st->lastInput);
    clear(&st->mask);
    st->missed = LossSaturation;
}

static STAINLESS_FUNC_PURE bool differFrom(BitArray* a, BitArray* b, BitArray* x, int32_t i) {
    BitArray* a_0 = a;
    BitArray* b_0 = b;
    BitArray* x_2 = x;
    int32_t i_5 = i;
    while (true) {
        if (i_5 >= size(a_0)) {
            return false;
        } else if (apply(x_2, i_5) && apply(a_0, i_5) != apply(b_0, i_5)) {
            return true;
        } else {
            BitArray* a_0_0 = a_0;
            BitArray* b_0_0 = b_0;
            BitArray* x_2_0 = x_2;
            int32_t i_5_0 = i_5 + 1;
            a_0 = a_0_0;
            b_0 = b_0_0;
            x_2 = x_2_0;
            i_5 = i_5_0;
            continue;
        }
    }
}

int32_t encodeStep(R2EncoderState* st, BitArray* input, bool newMaskFlag, bool sendMaskFlag, bool uncompressedFlag, int32_t robustnessT, BitArray* out) {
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

void encoderInit(R2EncoderState* st, BitArray* initialMask) {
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

static STAINLESS_FUNC_PURE bool equalFrom(BitArray* a, BitArray* b, int32_t i) {
    BitArray* a_1 = a;
    BitArray* b_1 = b;
    int32_t i_6 = i;
    while (true) {
        if (i_6 >= size(a_1)) {
            return true;
        } else if (apply(a_1, i_6) != apply(b_1, i_6)) {
            return false;
        } else {
            BitArray* a_1_0 = a_1;
            BitArray* b_1_0 = b_1;
            int32_t i_6_0 = i_6 + 1;
            a_1 = a_1_0;
            b_1 = b_1_0;
            i_6 = i_6_0;
            continue;
        }
    }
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
    int32_t n_2 = n;
    int32_t r_0 = r;
    BitArray* xt_0 = xt;
    while (true) {
        int32_t f = size(xt_0);
        if (n_2 > 0 && r_0 > 0) {
            int32_t stride = bitsPerSlot(f);
            int32_t start = head_0 * stride;
            includeSlot(history_0, start, xt_0, 0);
            BitArray* history_0_0 = history_0;
            int32_t head_0_0 = previous(head_0);
            int32_t n_2_0 = n_2 - 1;
            int32_t r_0_0 = r_0 - 1;
            BitArray* xt_0_0 = xt_0;
            history_0 = history_0_0;
            head_0 = head_0_0;
            n_2 = n_2_0;
            r_0 = r_0_0;
            xt_0 = xt_0_0;
            continue;
        }
        return;
    }
}

static void includeSlot(BitArray* history, int32_t pos, BitArray* xt, int32_t i) {
    BitArray* history_1 = history;
    int32_t pos_5 = pos;
    BitArray* xt_1 = xt;
    int32_t i_7 = i;
    while (true) {
        if (i_7 < size(xt_1) && pos_5 < size(history_1)) {
            BitArray_update(xt_1, i_7, apply(history_1, pos_5) || apply(xt_1, i_7));
            BitArray* history_1_0 = history_1;
            int32_t pos_5_0 = pos_5 + 1;
            BitArray* xt_1_0 = xt_1;
            int32_t i_7_0 = i_7 + 1;
            history_1 = history_1_0;
            pos_5 = pos_5_0;
            xt_1 = xt_1_0;
            i_7 = i_7_0;
            continue;
        }
        return;
    }
}

static STAINLESS_FUNC_PURE int32_t isize_uint32(array_uint32* thiss) {
    return thiss->length;
}

static STAINLESS_FUNC_PURE int32_t leadingZeros(BitArray* packet, int32_t pos, int32_t seen) {
    BitArray* packet_3 = packet;
    int32_t pos_6 = pos;
    int32_t seen_0 = seen;
    while (true) {
        if (seen_0 >= 11) {
            return 11;
        } else if (pos_6 >= size(packet_3)) {
            return seen_0;
        } else if (apply(packet_3, pos_6)) {
            return seen_0;
        } else {
            BitArray* packet_3_0 = packet_3;
            int32_t pos_6_0 = pos_6 + 1;
            int32_t seen_0_0 = seen_0 + 1;
            packet_3 = packet_3_0;
            pos_6 = pos_6_0;
            seen_0 = seen_0_0;
            continue;
        }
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

STAINLESS_FUNC_PURE int32_t maxOutputBits(int32_t f) {
    assert((1 <= f && f <= MaxF));
    return ((int32_t)(((uint32_t)(19 * f + 1)) >> 1)) + 44;
}

static STAINLESS_FUNC_PURE int32_t missOne(int32_t missed) {
    if (missed < LossSaturation) {
        return missed + 1;
    } else {
        return missed;
    }
}

static STAINLESS_FUNC_PURE int32_t missedAfter(PacketHeader* header, BitArray* x, int32_t missed) {
    if (missed <= header->vt) {
        if (header->maskAgrees) {
            return 0;
        } else {
            return ErrNotGuaranteed;
        }
    } else if (!header->rt || header->vt > 0 && !header->changesAgree) {
        return ErrNotGuaranteed;
    } else if (header->ft || header->vt > 0 && allOnesFrom(x, 0)) {
        return 0;
    } else {
        return missOne(missed);
    }
}

static STAINLESS_FUNC_PURE int32_t nextTime(int32_t t) {
    if (t < TSaturation) {
        return t + 1;
    } else {
        return t;
    }
}

void packetLost(R2DecoderState* st) {
    st->t = nextTime(st->t);
    st->missed = missOne(st->missed);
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

static int32_t readAfterV(BitArray* packet, int32_t pos, BitArray* base, BitArray* previous_1, BitArray* x, bool hasE, BitArray* mask, BitArray* out, PacketHeader* header) {
    if (hasE && pos == size(packet)) {
        return ErrMalformed;
    } else {
        bool sendY = readFlag(packet, pos, hasE);
        int32_t start;
        if (hasE) {
            start = pos + 1;
        } else {
            start = pos;
        }
        int32_t end;
        if (hasE) {
            end = readMask(packet, start, previous_1, x, sendY, mask, base);
        } else {
            readVector(previous_1, 0, x, true, mask);
            end = start;
        }
        if (end < 0) {
            return ErrMalformed;
        } else {
            return readBody(packet, end, base, mask, x, start != end, out, header);
        }
    }
}

static STAINLESS_FUNC_PURE int32_t readBits(BitArray* packet, int32_t pos, int32_t n) {
    return CountReader_readFrom(packet, pos, n, 0);
}

static int32_t readBody(BitArray* packet, int32_t pos, BitArray* base, BitArray* mask, BitArray* x, bool hasC, BitArray* out, PacketHeader* header) {
    int32_t norm_10 = size(packet) - pos;
    int32_t norm_9;
    if (hasC) {
        norm_9 = 2;
    } else {
        norm_9 = 1;
    }
    int32_t norm_11 = norm_9;
    if (norm_10 < norm_11) {
        return ErrMalformed;
    } else {
        bool ct = readFlag(packet, pos, hasC);
        int32_t p;
        if (hasC) {
            p = pos + 1;
        } else {
            p = pos;
        }
        bool dt = readFlag(packet, p, true);
        int32_t q = p + 1;
        if (!dt && q == size(packet)) {
            return ErrMalformed;
        } else {
            bool ft = readFlag(packet, q, !dt);
            int32_t start;
            if (!dt) {
                start = q + 1;
            } else {
                start = q;
            }
            int32_t u;
            if (ft) {
                u = readSentMask(packet, start, out);
            } else {
                u = start;
            }
            if (u < 0) {
                return ErrMalformed;
            } else {
                header->ft = ft;
                if (ft) {
                    compareMasks(header, mask, out, x);
                    copyBits(out, mask);
                } else {
                    header->maskAgrees = true;
                    header->changesAgree = true;
                }
                int32_t end = readPayload(packet, u, base, mask, x, dt, ct, out);
                if (end >= 0) {
                    header->rt = readFlag(packet, u, !dt);
                }
                return end;
            }
        }
    }
}

static STAINLESS_FUNC_PURE int32_t readCountKnownSize(BitArray* packet, int32_t pos, int32_t n) {
    if (n == 1) {
        return 1;
    } else {
        int32_t value = readBits(packet, pos + 3, n - 3);
        return (value & 67108863) + 2;
    }
}

static int32_t readFields(BitArray* packet, BitArray* base, BitArray* previous_1, BitArray* x, BitArray* mask, BitArray* out, PacketHeader* header) {
    int32_t pos = readRunLengthReversed(packet, 0, x);
    if (pos < 0) {
        return ErrMalformed;
    } else if (size(packet) - pos < 4) {
        return ErrMalformed;
    } else {
        int32_t vt = readBits(packet, pos, 4);
        bool hasE = vt != 0 && !allZeroFrom(x, 0);
        header->vt = vt;
        return readAfterV(packet, pos + 4, base, previous_1, x, hasE, mask, out, header);
    }
}

static STAINLESS_FUNC_PURE bool readFlag(BitArray* packet, int32_t pos, bool present) {
    if (present && pos < size(packet)) {
        return apply(packet, pos);
    } else {
        return false;
    }
}

static int32_t readInput(BitArray* packet, int32_t pos, BitArray* base, BitArray* mask, BitArray* x, bool includeX, BitArray* out) {
    return Insertion_readFrom(packet, pos, base, mask, x, includeX, false, true, out, 0);
}

static int32_t readMask(BitArray* packet, int32_t pos, BitArray* base, BitArray* x, bool sendY, BitArray* out, BitArray* unused) {
    return Insertion_readFrom(packet, pos, base, unused, x, false, true, sendY, out, 0);
}

static int32_t readPayload(BitArray* packet, int32_t pos, BitArray* base, BitArray* mask, BitArray* x, bool dt, bool includeX, BitArray* out) {
    if (!dt && pos == size(packet)) {
        return ErrMalformed;
    } else {
        bool rt = readFlag(packet, pos, !dt);
        int32_t start;
        if (!dt) {
            start = pos + 1;
        } else {
            start = pos;
        }
        if (rt) {
            return readRaw(packet, start, base, out);
        } else {
            return readInput(packet, start, base, mask, x, includeX, out);
        }
    }
}

static int32_t readRaw(BitArray* packet, int32_t pos, BitArray* base, BitArray* out) {
    int32_t n = countSize(packet, pos);
    if (n < 0) {
        return ErrMalformed;
    } else {
        int32_t count = readCountKnownSize(packet, pos, n);
        int32_t start = pos + n;
        if (count != size(base) || size(packet) - start < size(base)) {
            return ErrMalformed;
        } else {
            readVector(packet, start, base, false, out);
            return start + size(base);
        }
    }
}

static int32_t readRunLengthReversed(BitArray* packet, int32_t pos, BitArray* out) {
    clear(out);
    return RunLengthReader_readFrom(packet, pos, out, size(out));
}

static int32_t readSentMask(BitArray* packet, int32_t pos, BitArray* mask) {
    int32_t end = readRunLengthReversed(packet, pos, mask);
    if (end >= 0) {
        restoreMask(mask);
    }
    return end;
}

static void readVector(BitArray* src, int32_t pos, BitArray* base, bool toggle, BitArray* out) {
    DecoderVectors_readFrom(src, pos, base, 0, toggle, out);
}

static STAINLESS_FUNC_PURE bool repeated(uint16_t bits, int32_t n, int32_t i, int32_t limit, bool seen) {
    uint16_t bits_1 = bits;
    int32_t n_3 = n;
    int32_t i_8 = i;
    int32_t limit_0 = limit;
    bool seen_1 = seen;
    while (true) {
        if (i_8 >= n_3 || i_8 == limit_0) {
            return false;
        } else {
            bool flag = at(bits_1, i_8);
            if (seen_1 && flag) {
                return true;
            } else {
                uint16_t bits_1_0 = bits_1;
                int32_t n_3_0 = n_3;
                int32_t i_8_0 = i_8 + 1;
                int32_t limit_0_0 = limit_0;
                bool seen_1_0 = seen_1 || flag;
                bits_1 = bits_1_0;
                n_3 = n_3_0;
                i_8 = i_8_0;
                limit_0 = limit_0_0;
                seen_1 = seen_1_0;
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
    int32_t i_9 = i;
    while (i_9 > 0) {
        BitArray_update(mask_1, i_9 - 1, apply(mask_1, i_9 - 1) != apply(mask_1, i_9));
        BitArray* mask_1_0 = mask_1;
        int32_t i_9_0 = i_9 - 1;
        mask_1 = mask_1_0;
        i_9 = i_9_0;
    }
}

static void restoreMask(BitArray* mask) {
    restoreFrom(mask, size(mask) - 1);
}

static STAINLESS_FUNC_PURE bool scannedBit(BitArray* x, bool diff, int32_t i) {
    return apply(x, i) != ((diff && i + 1 < size(x)) && apply(x, i + 1));
}

static STAINLESS_FUNC_PURE int32_t size(BitArray* thiss) {
    return thiss->isize;
}

static STAINLESS_FUNC_PURE int32_t skipZeros(uint16_t bits, int32_t n, int32_t i) {
    uint16_t bits_2 = bits;
    int32_t n_4 = n;
    int32_t i_10 = i;
    while (i_10 < n_4 && at(bits_2, i_10)) {
        uint16_t bits_2_0 = bits_2;
        int32_t n_4_0 = n_4;
        int32_t i_10_0 = i_10 + 1;
        bits_2 = bits_2_0;
        n_4 = n_4_0;
        i_10 = i_10_0;
    }
    return i_10;
}

static void updateFrom(int32_t i, BitArray* last, BitArray* build, BitArray* mask, BitArray* input, bool pt, BitArray* change, bool commit) {
    int32_t i_11 = i;
    BitArray* last_0 = last;
    BitArray* build_0 = build;
    BitArray* mask_2 = mask;
    BitArray* input_0 = input;
    bool pt_0 = pt;
    BitArray* change_0 = change;
    bool commit_0 = commit;
    while (true) {
        if (i_11 < size(input_0)) {
            bool diff = apply(input_0, i_11) != apply(last_0, i_11);
            bool b = (commit_0 && !pt_0) && (diff || apply(build_0, i_11));
            bool m;
            bool norm_1 = diff;
            if (norm_1) {
                m = true;
            } else {
                bool norm_0;
                if (pt_0) {
                    norm_0 = apply(build_0, i_11);
                } else {
                    norm_0 = apply(mask_2, i_11);
                }
                bool norm_2 = norm_0;
                m = norm_2;
            }
            BitArray_update(change_0, i_11, m != apply(mask_2, i_11));
            if (commit_0) {
                BitArray_update(build_0, i_11, b);
            }
            BitArray_update(mask_2, i_11, m);
            int32_t i_11_0 = i_11 + 1;
            BitArray* last_0_0 = last_0;
            BitArray* build_0_0 = build_0;
            BitArray* mask_2_0 = mask_2;
            BitArray* input_0_0 = input_0;
            bool pt_0_0 = pt_0;
            BitArray* change_0_0 = change_0;
            bool commit_0_0 = commit_0;
            i_11 = i_11_0;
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
    (*thiss->data)[i] = v;
}

static STAINLESS_FUNC_PURE bool validPadding(BitArray* packet, int32_t n) {
    return size(packet) - n <= 7 && allZeroFrom(packet, n);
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
    BitArray* out_3 = out;
    int32_t pos_7 = pos;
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
            writeBit(out_3, pos_7, bit);
            BitArray* out_3_0 = out_3;
            int32_t pos_7_0 = pos_7 + 1;
            int32_t rem_0_0 = rest;
            int32_t k_1_0 = k_1 - 1;
            int32_t half_0_0 = (int32_t)(((uint32_t)half_0) >> 1);
            out_3 = out_3_0;
            pos_7 = pos_7_0;
            rem_0 = rem_0_0;
            k_1 = k_1_0;
            half_0 = half_0_0;
            continue;
        } else {
            writeBit(out_3, pos_7, bit);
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

static int32_t writeDifferencesReversed(BitArray* x, BitArray* out, int32_t pos) {
    return writeRunLengthFrom(x, true, size(x), 0, out, pos);
}

static int32_t writeFlag(BitArray* out, int32_t pos, bool present, bool bit) {
    if (pos < 0 || !present) {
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
    int32_t e = writeFlag(out, v, sendE, sendY);
    int32_t k;
    if (e < 0 || !sendY) {
        k = e;
    } else {
        k = writeY(mask, x, out, e);
    }
    int32_t c = writeFlag(out, k, sendY, repeated_1);
    return writeFlag(out, c, true, dt);
}

static int32_t writeInput(BitArray* input, BitArray* mask, BitArray* x, bool includeX, BitArray* out, int32_t pos) {
    return writeInputFrom(input, mask, x, includeX, size(input), out, pos);
}

static int32_t writeInputFrom(BitArray* input, BitArray* mask, BitArray* x, bool includeX, int32_t n, BitArray* out, int32_t pos) {
    BitArray* input_1 = input;
    BitArray* mask_3 = mask;
    BitArray* x_3 = x;
    bool includeX_1 = includeX;
    int32_t n_5 = n;
    BitArray* out_4 = out;
    int32_t pos_8 = pos;
    while (true) {
        if (n_5 == 0) {
            return pos_8;
        } else {
            int32_t i = n_5 - 1;
            int32_t next = writeSelected(out_4, pos_8, apply(mask_3, i) || includeX_1 && apply(x_3, i), apply(input_1, i));
            if (next < 0) {
                return next;
            } else {
                BitArray* input_1_0 = input_1;
                BitArray* mask_3_0 = mask_3;
                BitArray* x_3_0 = x_3;
                bool includeX_1_0 = includeX_1;
                int32_t n_5_0 = i;
                BitArray* out_4_0 = out_4;
                int32_t pos_8_0 = next;
                input_1 = input_1_0;
                mask_3 = mask_3_0;
                x_3 = x_3_0;
                includeX_1 = includeX_1_0;
                n_5 = n_5_0;
                out_4 = out_4_0;
                pos_8 = pos_8_0;
                continue;
            }
        }
    }
}

static int32_t writeMask(BitArray* mask, bool dt, bool ft, BitArray* out, int32_t pos) {
    int32_t next = writeFlag(out, pos, !dt, ft);
    if (dt || !ft) {
        return next;
    } else {
        int32_t end;
        if (next < 0) {
            end = next;
        } else {
            end = writeDifferencesReversed(mask, out, next);
        }
        return end;
    }
}

static int32_t writePacket(BitArray* input, BitArray* mask, BitArray* x, int32_t vt, bool repeated_1, bool ft, bool rt, BitArray* out) {
    bool sendE = vt != 0 && !allZeroFrom(x, 0);
    bool sendY = sendE && !zeroY(mask, x);
    bool dt = !ft && !rt;
    int32_t h = writeHeader(mask, x, vt, sendE, sendY, repeated_1, dt, out);
    int32_t q = writeMask(mask, dt, ft, out, h);
    return writePayload(input, mask, x, dt, rt, sendY && repeated_1, out, q);
}

static int32_t writePayload(BitArray* input, BitArray* mask, BitArray* x, bool dt, bool rt, bool includeX, BitArray* out, int32_t pos) {
    int32_t next = writeFlag(out, pos, !dt, rt);
    if (rt) {
        int32_t afterCount;
        if (next < 0) {
            afterCount = next;
        } else {
            afterCount = writeCount(out, next, size(input));
        }
        int32_t end;
        if (afterCount < 0) {
            end = afterCount;
        } else {
            end = writeRaw(input, out, afterCount);
        }
        return end;
    } else {
        int32_t end_1;
        if (next < 0) {
            end_1 = next;
        } else {
            end_1 = writeInput(input, mask, x, includeX, out, next);
        }
        return end_1;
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

static int32_t writeRunLengthFrom(BitArray* x, bool diff, int32_t n, int32_t run, BitArray* out, int32_t pos) {
    BitArray* x_4 = x;
    bool diff_0 = diff;
    int32_t n_6 = n;
    int32_t run_0 = run;
    BitArray* out_5 = out;
    int32_t pos_9 = pos;
    while (true) {
        if (n_6 == 0) {
            if (size(out_5) - pos_9 < 2) {
                return ErrCapacity;
            } else {
                writeBit(out_5, pos_9, true);
                writeBit(out_5, pos_9 + 1, false);
                return pos_9 + 2;
            }
        } else if (scannedBit(x_4, diff_0, n_6 - 1)) {
            int32_t next = writeCount(out_5, pos_9, run_0 + 1);
            if (next < 0) {
                return next;
            } else {
                BitArray* x_4_0 = x_4;
                bool diff_0_0 = diff_0;
                int32_t n_6_0 = n_6 - 1;
                int32_t run_0_0 = 0;
                BitArray* out_5_0 = out_5;
                int32_t pos_9_0 = next;
                x_4 = x_4_0;
                diff_0 = diff_0_0;
                n_6 = n_6_0;
                run_0 = run_0_0;
                out_5 = out_5_0;
                pos_9 = pos_9_0;
                continue;
            }
        } else {
            BitArray* x_4_1 = x_4;
            bool diff_0_1 = diff_0;
            int32_t n_6_1 = n_6 - 1;
            int32_t run_0_1 = run_0 + 1;
            BitArray* out_5_1 = out_5;
            int32_t pos_9_1 = pos_9;
            x_4 = x_4_1;
            diff_0 = diff_0_1;
            n_6 = n_6_1;
            run_0 = run_0_1;
            out_5 = out_5_1;
            pos_9 = pos_9_1;
            continue;
        }
    }
}

int32_t writeRunLengthReversed(BitArray* x, BitArray* out, int32_t pos) {
    assert(((size(x) <= MaxF && 0 <= pos) && pos <= size(out)));
    return writeRunLengthFrom(x, false, size(x), 0, out, pos);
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
    BitArray* x_5 = x;
    int32_t i_12 = i;
    BitArray* out_6 = out;
    int32_t pos_10 = pos;
    while (true) {
        if (i_12 >= size(x_5)) {
            return pos_10;
        } else {
            int32_t next = writeSelected(out_6, pos_10, apply(x_5, i_12), !apply(mask_4, i_12));
            if (next < 0) {
                return next;
            } else {
                BitArray* mask_4_0 = mask_4;
                BitArray* x_5_0 = x_5;
                int32_t i_12_0 = i_12 + 1;
                BitArray* out_6_0 = out_6;
                int32_t pos_10_0 = next;
                mask_4 = mask_4_0;
                x_5 = x_5_0;
                i_12 = i_12_0;
                out_6 = out_6_0;
                pos_10 = pos_10_0;
                continue;
            }
        }
    }
}

static STAINLESS_FUNC_PURE bool zeroY(BitArray* mask, BitArray* x) {
    return zeroYFrom(mask, x, 0);
}

static STAINLESS_FUNC_PURE bool zeroYFrom(BitArray* mask, BitArray* x, int32_t i) {
    BitArray* mask_5 = mask;
    BitArray* x_6 = x;
    int32_t i_13 = i;
    while (true) {
        if (i_13 >= size(x_6)) {
            return true;
        } else if (apply(x_6, i_13) && !apply(mask_5, i_13)) {
            return false;
        } else {
            BitArray* mask_5_0 = mask_5;
            BitArray* x_6_0 = x_6;
            int32_t i_13_0 = i_13 + 1;
            mask_5 = mask_5_0;
            x_6 = x_6_0;
            i_13 = i_13_0;
            continue;
        }
    }
}
