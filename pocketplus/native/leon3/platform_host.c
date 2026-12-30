/* The host side of platform.h: prints, and times nothing. */
#include <stdio.h>

#include "platform.h"

bool start_cycles(void) { return true; }

uint32_t cycles(void) { return 0; }

void put_char(char c) { putchar(c); }
