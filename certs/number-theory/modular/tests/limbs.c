/* Arithmetic limits that legitimate series coefficients never reach. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static const char *expected;
static int seen;

static bool field(const char *label, int index, const char *decimal)
{
    (void)label;
    (void)index;
    ++seen;
    return !expected || strcmp(decimal, expected) == 0;
}

#include "../csrc/series.h"

#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "failed at line %d: %s\n", __LINE__, #test); \
    return 1; \
} } while (0)

int main(void)
{
    CHECK(verify_series() && seen == 751);
    const series_int max = (((series_int)1 << 126) - 1) * 2 + 1;
    expected = "-170141183460469231731687303715884105728";
    CHECK(series_field("X", 0, -max - 1));
    expected = "170141183460469231731687303715884105727";
    CHECK(series_field("X", 0, max));
    natural big = from_cube(max), one = from_cube(1), zero = from_cube(0);
    CHECK(j_field(0, &big));
    expected = "0";
    CHECK(j_field(0, &zero) && series_field("X", 0, 0));

    natural product = one;
    CHECK(add_multiple(&product, &big, (series_int)1 << 63));
    expected = "1569275433846670190958947355801916604016365489079153852417";
    CHECK(j_field(0, &product));

    /* Borrow from the highest limb, then propagate a carry back to it. */
    natural high = zero, lower, full;
    high.limb[DEC_LIMBS - 1] = 1;
    CHECK(difference(&lower, &high, &one));
    expected = "999999999999999999999999999999999999999999999999999999999999999";
    CHECK(j_field(0, &lower));
    full = lower;
    CHECK(add_multiple(&lower, &one, 1));
    CHECK(memcmp(lower.limb, high.limb, sizeof high.limb) == 0);
    CHECK(add_multiple(&full, &high, DEC_BASE - 1));
    expected = "999999999999999999999999999999999999999999999999999999999999999999999999";
    CHECK(j_field(0, &full));
    CHECK(!add_multiple(&full, &one, 1));
    CHECK(!difference(&lower, &zero, &one));

    puts("arithmetic boundaries verified");
    return 0;
}
