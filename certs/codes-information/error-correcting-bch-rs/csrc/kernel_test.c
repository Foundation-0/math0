#include "kernels.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void require(int ok, const char *what)
{
    if (!ok) {
        fprintf(stderr, "kernel test failed: %s\n", what);
        exit(EXIT_FAILURE);
    }
}

/* Carryless polynomial product and long division, independent of the
 * recurrences and tables used by the kernels. */
static uint8_t product(uint8_t a, uint8_t b)
{
    unsigned v = 0;
    for (int i = 0; i < 8; ++i)
        if ((b >> i) & 1)
            v ^= (unsigned)a << i;
    for (int i = 14; i >= 8; --i)
        if ((v >> i) & 1)
            v ^= 0x11bu << (i - 8);
    return (uint8_t)v;
}

static void invalid_inputs(void)
{
    require(!rs_create(0, 0) && !rs_create(7, 0) && !rs_create(7, 7) &&
            !rs_create(5, 6) && !rs_create(256, 254), "dimensions");
    rs_free(NULL);
    rs_plan *p = rs_create(2, 1);
    require(p && rs_available(RS_SCALAR) && rs_available(RS_AUTO), "scalar plan");
    uint8_t src[2] = {2, 3}, dst = 99;
    require(rs_encode(NULL, RS_AUTO, 1, src, &dst) == -1 &&
            rs_encode(p, RS_AUTO, 1, NULL, &dst) == -1 &&
            rs_syndrome(p, RS_AUTO, 1, src, NULL) == -1 &&
            rs_encode(p, RS_AUTO, 1, src, src) == -1 &&
            rs_encode(p, RS_AUTO, 0, src, &dst) == -1 &&
            rs_syndrome(p, RS_AUTO, SIZE_MAX, src, &dst) == -1, "arguments");
    require(!rs_available(-1) && !rs_available(RS_AUTO + 1), "invalid ISA");
    for (int isa = -1; isa <= RS_AUTO + 1; ++isa)
        if (!rs_available(isa))
            require(rs_encode(p, isa, 1, src, &dst) == -1 &&
                    rs_syndrome(p, isa, 1, src, &dst) == -1, "unavailable ISA");
    require(dst == 99, "rejected requests must leave output untouched");
    rs_free(p);
}

static void compare(const uint8_t *a, const uint8_t *b, size_t len,
                    int isa, unsigned n, unsigned k, size_t width, const char *op)
{
    if (memcmp(a, b, len) != 0) {
        fprintf(stderr, "%s mismatch: isa=%d n=%u k=%u width=%zu\n",
                op, isa, n, k, width);
        exit(EXIT_FAILURE);
    }
}

/* Place the buffers at odd addresses and end at the allocation boundary.
 * This exercises unaligned loads and makes tail overreads visible under ASan. */
static uint8_t *buffer(size_t len)
{
    uint8_t *p = malloc(len + 1);
    require(p != NULL, "allocation");
    *p = 0xa5;
    return p + 1;
}

static void release(uint8_t *p)
{
    require(p[-1] == 0xa5, "buffer guard");
    free(p - 1);
}

static unsigned check_layout(unsigned n, unsigned k, size_t width)
{
    rs_plan *plan = rs_create(n, k);
    require(plan != NULL, "plan creation");
    size_t parity_bytes = (n - k) * width;
    uint8_t *word = buffer(n * width);
    uint8_t *input = buffer(k * width);
    uint8_t *expected = buffer(parity_bytes);
    uint8_t *actual = buffer(parity_bytes);
    unsigned paths = 0;

    /* Horner evaluation gives both data and parity without interpolation. */
    uint8_t x = 1;
    for (unsigned i = 0; i < n; ++i) {
        for (size_t j = 0; j < width; ++j) {
            uint8_t value = 0;
            for (unsigned m = k; m > 0; --m) {
                uint8_t a = (uint8_t)(j * (2 * m + 1) + m * m + 19);
                value = product(x, value) ^ a;
            }
            word[i * width + j] = value;
        }
        x = product(x, 3);
    }
    memcpy(input, word, k * width);
    memset(expected, 0, parity_bytes);
    for (int isa = RS_SCALAR; isa <= RS_AUTO; ++isa) {
        if (!rs_available(isa))
            continue;
        ++paths;
        memset(actual, 0xcc, parity_bytes);
        require(rs_encode(plan, isa, width, input, actual) == 0, "encode");
        compare(actual, word + k * width, parity_bytes, isa, n, k, width, "parity");
        compare(input, word, k * width, isa, n, k, width, "input");
        memset(actual, 0xcc, parity_bytes);
        require(rs_syndrome(plan, isa, width, word, actual) == 0, "syndrome");
        compare(actual, expected, parity_bytes, isa, n, k, width, "clean syndrome");
    }

    /* For all 255 nodes the product polynomial is x^255 + 1, whose
     * derivative at x_i is x_i^-1. Thus H[j,i] = x_i^(j+1). Spikes in
     * shards 0 and 1 exercise every nonzero multiplier on every byte. */
    if (n == 255 && k == 1 && width == 256) {
        for (unsigned position = 0; position <= 1; ++position) {
            memset(word, 0, n * width);
            for (size_t j = 0; j < width; ++j)
                word[position * width + j] = (uint8_t)j;
            uint8_t factor = 1;
            for (unsigned row = 0; row < n - k; ++row) {
                factor = product(factor, position ? 3 : 1);
                for (size_t j = 0; j < width; ++j)
                    expected[row * width + j] = product(factor, (uint8_t)j);
            }
            for (int isa = RS_SCALAR; isa <= RS_AUTO; ++isa) {
                if (!rs_available(isa))
                    continue;
                require(rs_syndrome(plan, isa, width, word, actual) == 0, "spike");
                compare(actual, expected, parity_bytes, isa, n, k, width, "products");
            }
        }
    }
    release(actual);
    release(expected);
    release(input);
    release(word);
    rs_free(plan);
    return paths;
}

int main(void)
{
    static const unsigned dims[][2] = {{2, 1}, {7, 4}, {13, 8}, {31, 17}, {33, 32}};
    static const size_t widths[] = {1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 257, 4097};
    invalid_inputs();
    unsigned layouts = 0;
    unsigned runs = 0;
    for (size_t i = 0; i < sizeof(dims) / sizeof(dims[0]); ++i)
        for (size_t j = 0; j < sizeof(widths) / sizeof(widths[0]); ++j) {
            runs += check_layout(dims[i][0], dims[i][1], widths[j]);
            ++layouts;
        }
    runs += check_layout(255, 254, 37);
    runs += check_layout(255, 1, 256);
    layouts += 2;
    printf("C kernels: %u layouts, %u layout/dispatch pairs, "
           "255 x 256 field products per dispatch, AVX2=%d AVX512F=%d\n",
           layouts, runs, rs_available(RS_AVX2), rs_available(RS_AVX512F));
    return 0;
}
