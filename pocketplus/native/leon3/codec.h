/* What bench.c needs from a codec: one stream of vectors of PP_BENCH_F bits, with M_0 = 0. Bits are in 32-bit
   words, the first one in the most significant bit.

   Only codec_encode and codec_decode are timed. The other functions convert between bench.c and the buffers of
   the codec. */
#ifndef PP_LEON3_CODEC_H
#define PP_LEON3_CODEC_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef PP_BENCH_F
#define PP_BENCH_F 720
#endif

#define WORDS ((PP_BENCH_F + 31) / 32)
#define ROBUSTNESS 7

bool codec_init(void);
void codec_set_input(const uint32_t* words);
/* Encodes the input vector, with p_t = new_mask and f_t = r_t = full. Returns the length of the packet in bits. */
int32_t codec_encode(bool new_mask, bool full);
uint32_t codec_packet_word(int32_t w);
/* Decodes the packet of the last codec_encode. */
bool codec_decode(void);
uint32_t codec_decoded_word(int32_t w);
#endif
