/* Exact prefixes of the Möbius and Liouville functions. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define LAST UINT32_C(906150257)
#define WITNESS UINT64_C(7725038629)
#define TABLE UINT32_C(1000000)
#define BLOCK UINT32_C(65536)

static int32_t product[BLOCK];
static uint8_t square[BLOCK];
static int32_t small[TABLE + 1];
static int64_t large[WITNESS / TABLE + 1];

/* Each prime power p^a dividing n contributes one factor -p.
   Absolute products divide n throughout, so they fit in int32_t.
   At most one prime factor exceeds floor(sqrt(LAST)). */
static int prefix(void)
{
    static uint32_t primes[30102]; /* floor(sqrt(LAST)) */
    uint32_t count = 0;
    for (uint32_t p = 2; p * p <= LAST; ++p) {
        uint32_t j = 0;
        while (j < count && primes[j] * primes[j] <= p && p % primes[j] != 0) {
            ++j;
        }
        if (j == count || primes[j] * primes[j] > p) {
            primes[count++] = p;
        }
    }
    int32_t m = 0;
    int32_t l = 0;
    uint32_t decade = 1;
    for (uint32_t lo = 1; lo <= LAST; lo += BLOCK) {
        const uint32_t size = LAST - lo + 1 < BLOCK ? LAST - lo + 1 : BLOCK;
        for (uint32_t i = 0; i < size; ++i) {
            product[i] = 1;
            square[i] = 0;
        }
        for (uint32_t j = 0; j < count; ++j) {
            const uint32_t p = primes[j];
            const int32_t factor = -(int32_t)p;
            for (uint64_t power = p; power < lo + size; power *= p) {
                const uint32_t step = (uint32_t)power;
                const uint32_t first = (lo + step - 1) / step * step - lo;
                for (uint32_t i = first; i < size; i += step) {
                    product[i] *= factor;
                }
                if (step == p * p) {
                    for (uint32_t i = first; i < size; i += step) {
                        square[i] = 1;
                    }
                }
            }
        }
        for (uint32_t i = 0; i < size; ++i) {
            const uint32_t n = lo + i;
            const int sign = product[i] < 0 ? -1 : 1;
            const int lambda = abs(product[i]) == (int32_t)n ? sign : -sign;
            l += lambda;
            m += square[i] ? 0 : lambda;
            if (n <= TABLE) {
                small[n] = m;
            }
            if ((n > 1 && (int64_t)m * m >= n) ||
                (n > 1 && n < LAST && l > 0) || (n == LAST && l != 1)) {
                fprintf(stderr, "unexpected sum at %" PRIu32 "\n", n);
                return EXIT_FAILURE;
            }
            if (n == decade || l == 0 || n == LAST) {
                printf("%" PRIu32 " %" PRId32 " %" PRId32 "\n", n, m, l);
            }
            if (n == decade) {
                decade *= 10;
            }
        }
    }
    return EXIT_SUCCESS;
}

/* Extend M to WITNESS on its distinct large quotients. In the inner
   loop, q = floor(WITNESS/(k*i)) and remains constant through end. */
static int64_t mertens(void)
{
    for (uint64_t k = WITNESS / (TABLE + 1); k > 0; --k) {
        const uint64_t x = WITNESS / k;
        int64_t total = 1;
        for (uint64_t i = 2; i <= x;) {
            const uint64_t q = x / i;
            const uint64_t end = x / q;
            const int64_t value = q <= TABLE ? small[q] : large[k * i];
            total -= value * (int64_t)(end - i + 1);
            i = end + 1;
        }
        large[k] = total;
    }
    return large[1];
}

int main(void)
{
    if (prefix() != EXIT_SUCCESS) {
        return EXIT_FAILURE;
    }
    printf("%" PRIu64 " %" PRId64 "\n", WITNESS, mertens());
    return fflush(stdout) == 0 && !ferror(stdout) ? EXIT_SUCCESS : EXIT_FAILURE;
}
