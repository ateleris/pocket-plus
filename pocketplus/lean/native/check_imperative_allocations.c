#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern lean_object *initialize_pocketplus_PocketPlus_Imperative(uint8_t builtin);
extern lean_object *lean_io_get_num_heartbeats(void);

extern lean_object *pocket_lean_encoder_new(size_t width);
extern lean_object *pocket_lean_decoder_new(size_t width);
extern lean_object *pocket_lean_encoder_reset(lean_object *arena);
extern lean_object *pocket_lean_decoder_reset(lean_object *arena);
extern lean_object *pocket_lean_encode(
    lean_object *arena, uint8_t pt, uint8_t ft, uint8_t rt, size_t robustness, size_t capacity);
extern lean_object *pocket_lean_decode(lean_object *arena, size_t packet_bits, uint8_t exact);

/* Heartbeats catch Lean's small-object fast path, which bypasses mi_malloc and malloc.
 * Large objects do not increment that counter. Wrap both the Lean entry point and the
 * heap allocators so temporary objects count even when the arena address is preserved. */
static size_t object_allocations;
static size_t heap_allocations;

lean_object *__real_lean_alloc_object(size_t size);
lean_object *__wrap_lean_alloc_object(size_t size) {
    ++object_allocations;
    return __real_lean_alloc_object(size);
}

#ifdef LEAN_MIMALLOC
void *__real_mi_malloc(size_t size);
void *__wrap_mi_malloc(size_t size) {
    ++heap_allocations;
    return __real_mi_malloc(size);
}
#endif

void *__real_malloc(size_t size);
void *__wrap_malloc(size_t size) {
    ++heap_allocations;
    return __real_malloc(size);
}

void *__real_calloc(size_t count, size_t size);
void *__wrap_calloc(size_t count, size_t size) {
    ++heap_allocations;
    return __real_calloc(count, size);
}

void *__real_realloc(void *pointer, size_t size);
void *__wrap_realloc(void *pointer, size_t size) {
    ++heap_allocations;
    return __real_realloc(pointer, size);
}

void *__real_aligned_alloc(size_t alignment, size_t size);
void *__wrap_aligned_alloc(size_t alignment, size_t size) {
    ++heap_allocations;
    return __real_aligned_alloc(alignment, size);
}

struct counts {
    size_t heartbeats;
    size_t objects;
    size_t heap;
};

static int same_counts(struct counts a, struct counts b) {
    return a.heartbeats == b.heartbeats && a.objects == b.objects && a.heap == b.heap;
}

static struct counts sample(void) {
    lean_object *heartbeat = lean_io_get_num_heartbeats();
    if (!lean_is_scalar(heartbeat)) {
        fputs("Heartbeat count exceeded the scalar range of the probe.\n", stderr);
        exit(EXIT_FAILURE);
    }
    return (struct counts){lean_unbox(heartbeat), object_allocations, heap_allocations};
}

static void check_instrumentation(void) {
    const struct counts initial = sample();
    if (!same_counts(initial, sample())) {
        fputs("Sampling the allocation counters allocated memory.\n", stderr);
        exit(EXIT_FAILURE);
    }
    lean_object *small = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(small, 0, lean_box(42));
    const struct counts after_small = sample();
    lean_dec(small);

    lean_object *large = lean_alloc_sarray(1, 4096, 4096);
    const struct counts after_large = sample();
    lean_dec(large);

    if (after_small.heartbeats <= initial.heartbeats ||
        after_large.objects <= after_small.objects ||
        after_large.heap <= after_small.heap) {
        fputs("Allocation probe failed to detect the small and large positive controls.\n", stderr);
        exit(EXIT_FAILURE);
    }
}

static void require(int condition, const char *message, size_t width, size_t step) {
    if (!condition) {
        fprintf(stderr, "%s (F=%zu, step=%zu)\n", message, width, step);
        exit(EXIT_FAILURE);
    }
}

struct measurement {
    struct counts before;
    uintptr_t object;
    uintptr_t storage;
    size_t size;
};

static struct measurement begin(lean_object *arena) {
    if (!lean_is_exclusive(arena)) {
        fputs("The native probe must pass sole ownership of the arena.\n", stderr);
        exit(EXIT_FAILURE);
    }
    return (struct measurement){
        sample(), (uintptr_t)arena, (uintptr_t)lean_sarray_cptr(arena), lean_sarray_size(arena)
    };
}

static void end(
    struct measurement probe, lean_object *arena, const char *operation, size_t width, size_t step) {
    const struct counts after = sample();
    if (!same_counts(probe.before, after)) {
        fprintf(stderr,
            "%s allocated at F=%zu, step=%zu (small=%zu, object=%zu, heap=%zu).\n",
            operation, width, step, after.heartbeats - probe.before.heartbeats,
            after.objects - probe.before.objects, after.heap - probe.before.heap);
        exit(EXIT_FAILURE);
    }
    require((uintptr_t)arena == probe.object && lean_is_exclusive(arena) &&
            (uintptr_t)lean_sarray_cptr(arena) == probe.storage &&
            lean_sarray_size(arena) == probe.size,
        "arena identity, ownership, or size changed", width, step);
}

enum {
    header_bytes = 32,
    encoder_initial_mask = 4,
    encoder_input = 6,
    encoder_packet = 15,
    decoder_output = 0,
    decoder_packet = 5,
    time_offset = 4,
    result_offset = 8
};

static uint8_t *slot(lean_object *arena, size_t width, size_t index) {
    return lean_sarray_cptr(arena) + header_bytes + 4 * ((width + 31) / 32) * index;
}

static uint32_t get_u32(lean_object *arena, size_t offset) {
    const uint8_t *p = lean_sarray_cptr(arena) + offset;
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

static void set_bit(uint8_t *bytes, size_t bit) {
    bytes[bit / 8] |= (uint8_t)(1u << (7 - bit % 8));
}

static void stage_input(lean_object *arena, size_t width, size_t step) {
    uint8_t *input = slot(arena, width, encoder_input);
    memset(input, 0, (width + 7) / 8);
    for (size_t i = 0; i < width; ++i) {
        if (((i + i / 13) % 7 == 0) != ((i + step) % 17 == 0)) {
            set_bit(input, i);
        }
    }
}

static int equal_vectors(const uint8_t *a, const uint8_t *b, size_t width) {
    size_t whole = width / 8;
    if (memcmp(a, b, whole) != 0) {
        return 0;
    }
    size_t remainder = width % 8;
    return remainder == 0 || ((a[whole] ^ b[whole]) >> (8 - remainder)) == 0;
}

static void check_width(size_t width) {
    lean_object *enc = pocket_lean_encoder_new(width);
    lean_object *dec = pocket_lean_decoder_new(width);

    uint8_t *initial_mask = slot(enc, width, encoder_initial_mask);
    for (size_t i = 0; i < width; i += 5) {
        set_bit(initial_mask, i);
    }
    struct measurement reset = begin(enc);
    enc = pocket_lean_encoder_reset(enc);
    end(reset, enc, "encoder reset", width, 0);

    reset = begin(dec);
    dec = pocket_lean_decoder_reset(dec);
    end(reset, dec, "decoder reset", width, 0);

    const size_t capacity = ((19 * width + 1) / 2) + 44;
    for (size_t step = 0; step < 24; ++step) {
        const size_t robustness = step < 12 ? 2 : (step * 3) % 8;
        const size_t next_time = step < 16 ? step + 1 : 16;
        const uint8_t pt = step % 3 == 0;
        const uint8_t ft = step <= robustness || step % 4 == 0 || step % 4 == 2;
        const uint8_t rt = step <= robustness || step % 4 == 0 || step % 4 == 3;

        stage_input(enc, width, step);
        if (step == 0) {
            const struct measurement retry = begin(enc);
            enc = pocket_lean_encode(enc, pt, ft, rt, robustness, 0);
            end(retry, enc, "encoder capacity failure", width, step);
            require(get_u32(enc, result_offset) == UINT32_MAX && get_u32(enc, time_offset) == 0,
                "insufficient capacity should reject the packet without stepping", width, step);
        }

        const struct measurement encode = begin(enc);
        enc = pocket_lean_encode(enc, pt, ft, rt, robustness, capacity - (step % 2));
        end(encode, enc, "encoder step", width, step);
        size_t packet_bits = get_u32(enc, result_offset);
        require(packet_bits != 0 && packet_bits <= capacity &&
                get_u32(enc, time_offset) == next_time,
            "invalid encoder status", width, step);

        memcpy(slot(dec, width, decoder_packet), slot(enc, width, encoder_packet),
            (packet_bits + 7) / 8);
        if (step == 0) {
            const struct measurement reject = begin(dec);
            dec = pocket_lean_decode(dec, packet_bits - 1, 1);
            end(reject, dec, "decoder truncation failure", width, step);
            require(get_u32(dec, result_offset) == UINT32_MAX - 1 &&
                    get_u32(dec, time_offset) == 0,
                "truncation should reject the packet without stepping", width, step);
        }

        const struct measurement decode = begin(dec);
        const uint8_t exact = step % 2 == 0 || packet_bits == capacity;
        dec = pocket_lean_decode(dec, packet_bits + (exact ? 0 : 1), exact);
        end(decode, dec, "decoder step", width, step);
        require(get_u32(dec, result_offset) == packet_bits &&
                get_u32(dec, time_offset) == next_time,
            "invalid decoder status", width, step);
        require(equal_vectors(slot(enc, width, encoder_input), slot(dec, width, decoder_output), width),
            "decoded vector differed from the input", width, step);
    }
    lean_dec(enc);
    lean_dec(dec);
    printf("PASS  allocation-free native steps at F=%zu\n", width);
}

int main(void) {
    lean_object *initialized = initialize_pocketplus_PocketPlus_Imperative(1);
    if (lean_io_result_is_error(initialized)) {
        lean_io_result_show_error(initialized);
        lean_dec(initialized);
        return EXIT_FAILURE;
    }
    lean_dec(initialized);

    check_instrumentation();
    check_width(1);
    check_width(9);
    check_width(720);
    check_width(65535);
    return EXIT_SUCCESS;
}
