/* Hardware cross-check only. The certificate proof uses integer arithmetic.
   Both operands of each multiplication are exactly representable dyadics. */
#include <float.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static void replay(unsigned width, uint64_t stop, uint64_t expected)
{
    const float c32 = 13573053.0f / 8388608.0f;
    const double c64 = 7286977268806824.0 / 4503599627370496.0;
    uint64_t a = 0;
    for (uint64_t n = 1; n <= stop; ++n) {
        /* Since 1 < phi < 2, the step is one or two. Even the larger
           endpoint satisfies (2a-n+2)^2 < 2^57 throughout this scan. */
        ++a;
        uint64_t t = 2 * a - n;
        uint64_t square = 5 * n * n;
        if ((t + 2) * (t + 2) < square) {
            ++a;
            t += 2;
        }
        if (!(t * t < square && square < (t + 2) * (t + 2))) {
            fputs("invalid quadratic bracket\n", stderr);
            exit(EXIT_FAILURE);
        }
        uint64_t observed;
        if (width == 32) {
            float product = (float)n * c32;
            observed = (uint64_t)product;
        } else {
            double product = (double)n * c64;
            observed = (uint64_t)product;
        }
        if (observed != a) {
            printf("binary%u first drift n=%" PRIu64 " exact=%" PRIu64
                   " observed=%" PRIu64 "\n", width, n, a, observed);
            if (n == stop && a == expected && observed == a + 1)
                return;
            exit(EXIT_FAILURE);
        }
    }
    fputs("expected drift absent\n", stderr);
    exit(EXIT_FAILURE);
}

int main(void)
{
    if (FLT_RADIX != 2 || FLT_MANT_DIG != 24 || DBL_MANT_DIG != 53 || FLT_ROUNDS != 1) {
        fputs("binary32 and binary64 round-to-nearest required\n", stderr);
        return EXIT_FAILURE;
    }
    replay(32, 2584, 4180);
    replay(64, 102334155, 165580140);
    return EXIT_SUCCESS;
}
