#include "stiff.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define REQUIRE(test) do {                                                   \
    if (!(test)) {                                                           \
        fprintf(stderr, "check failed at line %d: %s\n", __LINE__, #test);   \
        exit(EXIT_FAILURE);                                                  \
    }                                                                        \
} while (0)

static void examples(int isa)
{
    /* Each row contains x, input, history, expected first step. */
    const int64_t cases[][4] = {
        {100, -102, 0, -1}, {1000, 501, 0, -499},
        {100, 5203, 0, -97}, {100, 50, -3, 1}
    };
    for (int m = STIFF_BE; m <= STIFF_BDF2; ++m) {
        int64_t u[9], v[9], x[9];
        for (size_t i = 0; i < 9; ++i) {
            x[i] = cases[m][0];
            u[i] = cases[m][1];
            v[i] = cases[m][2];
        }
        REQUIRE(stiff_step(isa, m, 9, 1, x, u, v) == STIFF_OK);
        for (size_t i = 0; i < 9; ++i) {
            REQUIRE(u[i] == cases[m][3]);
            REQUIRE(v[i] == cases[m][m == STIFF_BDF2 ? 1 : 2]);
        }
    }
    const int64_t y[] = {0, 1, -2, 3};
    int64_t out[4];
    REQUIRE(stiff_margin(isa, STIFF_E_RK4, 4, y, out) == STIFF_OK);
    REQUIRE(out[0] == 0 && out[1] == 7 && out[2] == 256 && out[3] == -729);
    REQUIRE(stiff_nonnegative(3, out) == 1 && stiff_nonnegative(4, out) == 0);
    REQUIRE(stiff_step(isa, STIFF_CN, 0, 1, NULL, NULL, NULL) == STIFF_OK);
    REQUIRE(stiff_step(isa, STIFF_CN, SIZE_MAX, 1, y, out, NULL) == STIFF_INVALID);
    REQUIRE(stiff_margin(isa, STIFF_E_CN, 2, out, out + 1) == STIFF_INVALID);
    REQUIRE(stiff_margin(isa, STIFF_E_CN, 4, out, out) == STIFF_INVALID);
    REQUIRE(stiff_step(isa, STIFF_BDF2, 4, 1, y, out, NULL) == STIFF_INVALID);
    REQUIRE(stiff_step(isa, STIFF_CN, 4, 1, y, out, NULL) == STIFF_RANGE);
    REQUIRE(out[0] == 0 && out[1] == 7 && out[2] == 256 && out[3] == -729);
}

enum { COUNT = STIFF_X_MAX + 1 };
static int64_t rates[COUNT], initial[COUNT], history[COUNT];
static int64_t cur[COUNT], prev[COUNT], expected[COUNT], older[COUNT];

static void compare(int isa)
{
    const uint32_t steps[] = {0, 1, 2, 5, 64};
    for (int m = STIFF_BE; m <= STIFF_BDF2; ++m) {
        for (size_t k = 0; k < sizeof steps / sizeof *steps; ++k) {
            size_t n = COUNT - k;
            memcpy(cur, initial, sizeof cur);
            memcpy(prev, history, sizeof prev);
            memcpy(expected, initial, sizeof expected);
            memcpy(older, history, sizeof older);
            REQUIRE(stiff_step(STIFF_SCALAR, m, n, steps[k], rates,
                               expected, older) == STIFF_OK);
            REQUIRE(stiff_step(isa, m, n, steps[k], rates, cur, prev) == STIFF_OK);
            REQUIRE(memcmp(cur, expected, sizeof cur) == 0);
            REQUIRE(memcmp(prev, older, sizeof prev) == 0);
        }
    }
    int64_t y[255];
    for (int j = 0; j < 255; ++j)
        y[j] = j - 127;
    for (int m = STIFF_E_BE; m <= STIFF_E_RK4; ++m) {
        REQUIRE(stiff_margin(STIFF_SCALAR, m, 255, y, expected) == STIFF_OK);
        REQUIRE(stiff_margin(isa, m, 255, y, cur) == STIFF_OK);
        REQUIRE(memcmp(cur, expected, sizeof y) == 0);
    }
}

int main(void)
{
    for (int64_t i = 0; i < COUNT; ++i) {
        rates[i] = i;
        initial[i] = i & 1 ? i - STIFF_LIMIT : STIFF_LIMIT - i;
        history[i] = -initial[i];
    }
    int paths = 0;
    for (int isa = STIFF_AUTO; isa <= STIFF_AVX512F; ++isa) {
        if (stiff_supported(isa)) {
            examples(isa);
            compare(isa);
            ++paths;
        } else {
            REQUIRE(stiff_step(isa, STIFF_BE, 0, 0, NULL, NULL, NULL) == STIFF_UNSUPPORTED);
        }
    }
    printf("Native checks passed for %d dispatch settings including auto\n", paths);
    return 0;
}
