/* What the codecs and the compiler call, for a bare-metal build (platform.c). */
#ifndef PP_LEON3_STRING_H
#define PP_LEON3_STRING_H
#include <stddef.h>
void* memcpy(void* dst, const void* src, size_t n);
void* memset(void* dst, int value, size_t n);
int memcmp(const void* a, const void* b, size_t n);
#endif
