/* What bench.c needs from the machine it runs on. */
#ifndef PP_LEON3_PLATFORM_H
#define PP_LEON3_PLATFORM_H
#include <stdbool.h>
#include <stdint.h>

/* Starts the cycle counter. Returns false if it does not count cycles. */
bool start_cycles(void);
/* Cycles since the start, modulo 2^32. Always 0 on the host, where nothing is timed. */
uint32_t cycles(void);
void put_char(char c);
#endif
