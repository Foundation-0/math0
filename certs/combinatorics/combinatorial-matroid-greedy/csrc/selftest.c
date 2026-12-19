#include "matroid.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned checks;

static void check(int ok, int line)
{
    if (!ok) {
        fprintf(stderr, "native check failed at line %d\n", line);
        exit(EXIT_FAILURE);
    }
    ++checks;
}
#define CHECK(condition) check((condition), __LINE__)

/* Nonzero fixed seed. The same input stream exercises every dispatch path. */
static uint32_t next_word(void)
{
    static uint32_t state = UINT32_C(0x12345678);
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}

enum { BATCH = 37 };

static void known_cases(int isa)
{
    const int32_t weights[] = {INT32_MIN, 1, 1, 0, INT32_MAX, -1};
    const uint32_t triangle[] = {1, 2, 3, 0, 1, UINT32_C(1) << 31};
    const uint32_t left[] = {0, 1, 0, 2, 1, 3};
    const uint32_t right[] = {1, 2, 2, 2, 0, 4};
    uint32_t x[6 * BATCH], u[6 * BATCH], v[6 * BATCH];
    uint32_t ranks[BATCH], bases[BATCH];
    for (size_t i = 0; i < 6 * BATCH; ++i) {
        x[i] = triangle[i / BATCH];
        u[i] = left[i / BATCH];
        v[i] = right[i / BATCH];
    }
    /* Both instances have a parallel pair, a triangle, a loop and a coloop.
       Ties on the triangle favor element 1. The coloop has negative weight. */
    CHECK(mg_linear(isa, BATCH, 6, x, weights, ranks, bases) == MG_OK);
    for (size_t i = 0; i < BATCH; ++i)
        CHECK(ranks[i] == 3 && bases[i] == 50);
    CHECK(mg_graphic(isa, BATCH, 6, 5, u, v, weights, ranks, bases) == MG_OK);
    for (size_t i = 0; i < BATCH; ++i)
        CHECK(ranks[i] == 3 && bases[i] == 50);

    CHECK(mg_linear(isa, 0, 6, NULL, NULL, NULL, NULL) == MG_OK);
    CHECK(mg_graphic(isa, 0, 6, 1, NULL, NULL, NULL, NULL, NULL) == MG_OK);
    CHECK(mg_linear(isa, BATCH, 0, NULL, NULL, ranks, bases) == MG_OK);
    for (size_t i = 0; i < BATCH; ++i)
        CHECK(ranks[i] == 0 && bases[i] == 0);
    CHECK(mg_graphic(isa, BATCH, 0, 1, NULL, NULL, NULL, ranks, bases) == MG_OK);
    for (size_t i = 0; i < BATCH; ++i)
        CHECK(ranks[i] == 0 && bases[i] == 0);

    v[6 * BATCH - 1] = 5;
    CHECK(mg_graphic(isa, BATCH, 6, 5, u, v, weights, ranks, bases) == MG_INVALID);
    for (size_t i = 0; i < BATCH; ++i)
        CHECK(ranks[i] == 0 && bases[i] == 0);
    CHECK(mg_linear(isa, 1, 33, x, weights, ranks, bases) == MG_INVALID);
    CHECK(mg_linear(isa, SIZE_MAX, 1, x, weights, ranks, bases) == MG_INVALID);
    CHECK(mg_linear(isa, 1, 1, x, NULL, ranks, bases) == MG_INVALID);
    CHECK(mg_graphic(isa, 1, 1, 33, u, v, weights, ranks, bases) == MG_INVALID);
    CHECK(mg_graphic(isa, 1, 1, 5, u, NULL, weights, ranks, bases) == MG_INVALID);
}

static void compare_batches(size_t batch, uint32_t n, uint32_t vertices)
{
    uint32_t x[32 * BATCH], u[32 * BATCH], v[32 * BATCH];
    uint32_t lr[BATCH], lb[BATCH], gr[BATCH], gb[BATCH];
    int32_t weights[32];
    for (uint32_t e = 0; e < n; ++e) {
        weights[e] = (int32_t)(next_word() % 13) - 6;
        for (size_t i = 0; i < batch; ++i) {
            size_t pos = e * batch + i;
            x[pos] = next_word() >> (i % 32);
            u[pos] = next_word() % vertices;
            v[pos] = next_word() % vertices;
        }
    }
    CHECK(mg_linear(MG_SCALAR, batch, n, x, weights, lr, lb) == MG_OK);
    CHECK(mg_graphic(MG_SCALAR, batch, n, vertices, u, v, weights, gr, gb) == MG_OK);
    size_t bytes = batch * sizeof(uint32_t);
    for (int isa = MG_AUTO; isa <= MG_AVX512F; ++isa) {
        if (isa == MG_SCALAR || !mg_supported(isa))
            continue;
        uint32_t ranks[BATCH], bases[BATCH];
        CHECK(mg_linear(isa, batch, n, x, weights, ranks, bases) == MG_OK);
        CHECK(memcmp(lr, ranks, bytes) == 0 && memcmp(lb, bases, bytes) == 0);
        CHECK(mg_graphic(isa, batch, n, vertices, u, v, weights, ranks, bases) == MG_OK);
        CHECK(memcmp(gr, ranks, bytes) == 0 && memcmp(gb, bases, bytes) == 0);
    }
}

int main(void)
{
    CHECK(mg_supported(MG_SCALAR) && mg_supported(MG_AUTO));
    CHECK(!mg_supported(3) && !mg_supported(-2));
    CHECK(mg_best() >= MG_SCALAR && mg_supported(mg_best()));
    CHECK(mg_linear(3, 0, 0, NULL, NULL, NULL, NULL) == MG_INVALID);
    for (int isa = MG_AUTO; isa <= MG_AVX512F; ++isa) {
        if (mg_supported(isa))
            known_cases(isa);
        else
            CHECK(mg_linear(isa, 0, 0, NULL, NULL, NULL, NULL) == MG_UNAVAILABLE);
    }
    for (size_t batch = 1; batch <= BATCH; ++batch)
        for (uint32_t n = 1; n <= 32; ++n)
            compare_batches(batch, n, n);
    printf("native self-checks=%u\n", checks);
    return EXIT_SUCCESS;
}
