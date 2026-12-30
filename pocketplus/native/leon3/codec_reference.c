/* The reference C of https://github.com/tanagraspace/ccsds124, behind codec.h. Its buffers are sized for
   CCSDS124_MAX_PACKET_LENGTH bits, which run.py sets to PP_BENCH_F. */
#include "ccsds124.h"
#include "codec.h"

static ccsds124_compressor_t enc;
static ccsds124_decompressor_t dec;
static bitvector_t input, decoded;
static bitbuffer_t buffer;
static uint8_t packet[CCSDS124_MAX_OUTPUT_BYTES + 4]; /* 4: codec_packet_word reads whole words */

bool codec_init(void) {
    bitbuffer_init(&buffer); /* once: ccsds124_compress_packet clears it */
    return bitvector_init(&input, PP_BENCH_F) == CCSDS124_OK && bitvector_init(&decoded, PP_BENCH_F) == CCSDS124_OK &&
           ccsds124_compressor_init(&enc, PP_BENCH_F, &input, ROBUSTNESS, 0, 0, 0) == CCSDS124_OK &&
           ccsds124_decompressor_init(&dec, PP_BENCH_F, NULL, ROBUSTNESS) == CCSDS124_OK;
}

void codec_set_input(const uint32_t* words) {
    for (int32_t w = 0; w < WORDS; w++) input.data[w] = words[w];
}

int32_t codec_encode(bool new_mask, bool full) {
    const ccsds124_params_t params = {ROBUSTNESS, new_mask, full, full};
    if (ccsds124_compress_packet(&enc, &input, &buffer, &params) != CCSDS124_OK) return -1;
    (void)bitbuffer_to_bytes(&buffer, packet, sizeof packet);
    return (int32_t)buffer.num_bits;
}

uint32_t codec_packet_word(int32_t w) {
    const uint8_t* b = &packet[4 * w];
    return (uint32_t)b[0] << 24 | (uint32_t)b[1] << 16 | (uint32_t)b[2] << 8 | b[3];
}

/* The function that also rejects invalid packets, as decodeStep does. */
bool codec_decode(void) {
    return ccsds124_decompress_packet_checked(&dec, packet, buffer.num_bits, &decoded, NULL) == CCSDS124_OK;
}

uint32_t codec_decoded_word(int32_t w) { return decoded.data[w]; }
