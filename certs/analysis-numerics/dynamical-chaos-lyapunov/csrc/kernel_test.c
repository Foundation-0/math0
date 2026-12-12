#include "kernels.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(condition) do { \
    if (!(condition)) { \
        fprintf(stderr, "check failed at line %d: %s\n", __LINE__, #condition); \
        exit(EXIT_FAILURE); \
    } \
} while (0)

static void invalid_calls(void)
{
    uint32_t a[] = {1, 2, 3, 4}, b[] = {3, 2, 1, 0};
    uint8_t out[] = {9, 9, 9, 9};
    CHECK(chaos_cat(-1, 5, 4, 1, a, b) == CHAOS_INVALID);
    CHECK(chaos_shift(4, CHAOS_TENT, 5, 4, 1, a, out) == CHAOS_INVALID);
    CHECK(chaos_cat(CHAOS_AUTO, 5, SIZE_MAX, 1, a, b) == CHAOS_INVALID);
    CHECK(chaos_cat(CHAOS_AUTO, 5, 3, 1, a + 1, a) == CHAOS_INVALID);
    CHECK(chaos_cat(CHAOS_AUTO, 5, 3, 1, a, a + 1) == CHAOS_INVALID);
    CHECK(chaos_shift(CHAOS_AUTO, CHAOS_TENT, 5, 4, SIZE_MAX, a, out) == CHAOS_INVALID);
    CHECK(chaos_shift(CHAOS_AUTO, CHAOS_TENT, 5, 4, 1, a,
                      (uint8_t *)(a + 1)) == CHAOS_INVALID);
    CHECK(chaos_shift(CHAOS_AUTO, CHAOS_TENT, 5, 4, 1, NULL, out) == CHAOS_INVALID);
    CHECK(chaos_cat(CHAOS_AUTO, 4, 4, 1, a, b) == CHAOS_INVALID);
    CHECK(chaos_shift(CHAOS_AUTO, CHAOS_DOUBLING, 4, 4, 1, a, out) == CHAOS_INVALID);
    for (size_t i = 0; i < 4; ++i)
        CHECK(a[i] == i + 1 && b[i] == 3 - i && out[i] == 9);
}

/* Offset each start by one element. The last valid lane ends at the
   allocation boundary, so memory instrumentation sees any tail overrun. */
static void exercise(int path, uint32_t q, size_t n, size_t steps)
{
    uint32_t *xb = malloc((n + 1) * sizeof(*xb));
    uint32_t *yb = malloc((n + 1) * sizeof(*yb));
    uint8_t *sb = malloc(n * steps + 1);
    CHECK(xb && yb && sb);
    xb[0] = yb[0] = 42;
    uint32_t *x = xb + 1, *y = yb + 1;
    uint8_t *s = sb + 1;
    for (size_t i = 0; i < n; ++i) {
        x[i] = (uint32_t)((i * UINT64_C(2654435761)) % q);
        y[i] = q - 1 - x[i] / 2;
    }
    CHECK(chaos_cat(path, q, n, steps, x, y) == CHAOS_OK);
    for (size_t i = 0; i < n; ++i) {
        uint64_t u = (i * UINT64_C(2654435761)) % q, v = q - 1 - u / 2;
        for (size_t t = 0; t < steps; ++t) {
            uint64_t xx = (2 * u + v) % q;
            v = (u + v) % q;
            u = xx;
        }
        CHECK(x[i] == u && y[i] == v);
    }
    for (int map = CHAOS_DOUBLING; map <= CHAOS_TENT; ++map) {
        memset(sb, 255, n * steps + 1);
        for (size_t i = 0; i < n; ++i) {
            x[i] = (i % 2) ? q / 2 : q - 1;
            if (i % 3 == 0)
                x[i] = map == CHAOS_TENT ? q : 0;
            if (i % 5 == 0)
                x[i] = (uint32_t)((i * UINT64_C(2246822519)) % q);
            y[i] = x[i];
        }
        CHECK(chaos_shift(path, map, q, n, steps, x, s) == CHAOS_OK);
        for (size_t i = 0; i < n; ++i) {
            uint64_t p = y[i];
            for (size_t t = 0; t < steps; ++t) {
                p *= 2;
                CHECK(s[t * n + i] == (p >= q));
                if (map == CHAOS_DOUBLING)
                    p %= q;
                else if (p > q)
                    p = 2 * (uint64_t)q - p;
            }
            CHECK(x[i] == p);
        }
        CHECK(sb[0] == 255);
    }
    CHECK(xb[0] == 42 && yb[0] == 42);
    free(sb);
    free(yb);
    free(xb);
}

int main(void)
{
    const uint32_t moduli[] = {
        1, 2, 7, 64, 65537, 2147483647, 2147483648u, 2147483649u,
        UINT32_MAX - 4, UINT32_MAX - 1, UINT32_MAX
    };
    invalid_calls();
    int paths = 0;
    size_t batches = 0;
    for (int path = CHAOS_AUTO; path <= CHAOS_AVX512F; ++path) {
        int selected = chaos_select(path);
        if (selected == CHAOS_UNSUPPORTED) {
            CHECK(path == CHAOS_AVX2 || path == CHAOS_AVX512F);
            CHECK(chaos_cat(path, 1, 1, 0, NULL, NULL) == CHAOS_UNSUPPORTED);
            continue;
        }
        CHECK(path == CHAOS_AUTO ? selected > 0 : selected == path);
        ++paths;
        for (size_t j = 0; j < sizeof(moduli) / sizeof(*moduli); ++j) {
            for (size_t n = 1; n <= 33; ++n) {
                exercise(path, moduli[j], n, n == 33 ? 2048 : 31);
                ++batches;
            }
        }
    }
    printf("kernel checks passed, %d dispatch modes, %zu batches per map\n", paths, batches);
    return EXIT_SUCCESS;
}
