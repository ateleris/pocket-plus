/* The LEON3 side of platform.h: the registers of the GRLIB timer (GPTIMER) and serial port (APBUART),
   and the few functions that a C library would give. */
#include "platform.h"

#include <assert.h>
#include <string.h>

#define UART_DATA    (*(volatile uint32_t*)0x80000100U)
#define TIMER_SCALER (*(volatile uint32_t*)0x80000304U)
#define TIMER_COUNT  (*(volatile uint32_t*)0x80000310U)
#define TIMER_RELOAD (*(volatile uint32_t*)0x80000314U)
#define TIMER_CTRL   (*(volatile uint32_t*)0x80000318U)

_Noreturn void halt(void);
void trap_error(unsigned trap);

uint32_t cycles(void) { return 0xFFFFFFFFU - TIMER_COUNT; }

bool start_cycles(void) {
    TIMER_SCALER = 0; /* one tick per cycle: the loader can have set one tick per microsecond */
    TIMER_RELOAD = 0xFFFFFFFFU;
    TIMER_CTRL = 5; /* load and enable: counts down */

    /* A loop of 3 instructions of one cycle each. The rest is the calls of cycles. */
    const uint32_t turns = 10000;
    uint32_t left = turns;
    uint32_t start = cycles();
    __asm__ volatile("1: subcc %0, 1, %0\n   bne 1b\n   nop" : "+r"(left) : : "cc");
    uint32_t measured = cycles() - start;
    return measured >= 3 * turns && measured <= 3 * turns + 200;
}

void put_char(char c) { UART_DATA = (uint32_t)(unsigned char)c; }

static void put_text(const char* s) {
    while (*s) put_char(*s++);
}

static void put_number(unsigned n) {
    char digits[10];
    int k = 0;
    do {
        digits[k++] = (char)('0' + n % 10U);
        n /= 10U;
    } while (n != 0);
    while (k > 0) put_char(digits[--k]);
}

void assert_error(const char* condition, int line) {
    put_text("ERROR assertion failed at line ");
    put_number((unsigned)line);
    put_text(": ");
    put_text(condition);
    put_char('\n');
    halt();
}

void trap_error(unsigned trap) {
    put_text("ERROR unexpected trap ");
    put_number(trap & 0xFFU);
    put_char('\n');
    halt();
}

void* memset(void* dst, int value, size_t n) {
    unsigned char* d = dst;
    uint32_t word = (unsigned char)value * 0x01010101U;
    for (; n > 0 && ((uintptr_t)d & 3U) != 0; n--) *d++ = (unsigned char)value;
    uint32_t* w = (uint32_t*)(void*)d;
    for (; n >= 16; n -= 16, w += 4) w[0] = w[1] = w[2] = w[3] = word;
    for (; n >= 4; n -= 4) *w++ = word;
    d = (unsigned char*)w;
    for (; n > 0; n--) *d++ = (unsigned char)value;
    return dst;
}

void* memcpy(void* dst, const void* src, size_t n) {
    unsigned char* d = dst;
    const unsigned char* s = src;
    if ((((uintptr_t)d | (uintptr_t)s) & 3U) == 0) {
        uint32_t* to = dst;
        const uint32_t* from = src;
        for (; n >= 16; n -= 16, to += 4, from += 4) {
            uint32_t a = from[0], b = from[1], c = from[2], e = from[3];
            to[0] = a;
            to[1] = b;
            to[2] = c;
            to[3] = e;
        }
        for (; n >= 4; n -= 4) *to++ = *from++;
        d = (unsigned char*)to;
        s = (const unsigned char*)from;
    }
    for (; n > 0; n--) *d++ = *s++;
    return dst;
}

int memcmp(const void* a, const void* b, size_t n) {
    const unsigned char* p = a;
    const unsigned char* q = b;
    if ((((uintptr_t)p | (uintptr_t)q) & 3U) == 0) {
        for (; n >= 4; n -= 4, p += 4, q += 4) {
            if (*(const uint32_t*)(const void*)p != *(const uint32_t*)(const void*)q) break;
        }
    }
    for (; n > 0; n--, p++, q++) {
        if (*p != *q) return *p < *q ? -1 : 1;
    }
    return 0;
}

/* The LEON3 has no instruction for the builtins of GCC that count bits, so it calls these functions of
   its library, which is not there for this target. These are the algorithms of the library. */
int __clzsi2(uint32_t x);
int __popcountsi2(uint32_t x);

int __clzsi2(uint32_t x) {
    /* Bits needed for a byte */
    static const unsigned char width[256] = {
        [1] = 1,          [2 ... 3] = 2,    [4 ... 7] = 3,     [8 ... 15] = 4,
        [16 ... 31] = 5,  [32 ... 63] = 6,  [64 ... 127] = 7,  [128 ... 255] = 8,
    };
    int shift = x <= 0xFFFFU ? (x <= 0xFFU ? 0 : 8) : (x <= 0xFFFFFFU ? 16 : 24);
    return 32 - (width[x >> shift] + shift);
}

int __popcountsi2(uint32_t x) {
    x = x - ((x >> 1) & 0x55555555U);
    x = (x & 0x33333333U) + ((x >> 2) & 0x33333333U);
    x = (x + (x >> 4)) & 0x0F0F0F0FU;
    return (int)((x * 0x01010101U) >> 24);
}
