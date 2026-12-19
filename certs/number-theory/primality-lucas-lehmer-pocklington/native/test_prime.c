/* Independent sieve and regression cases for the full 12-base decision. */
#include "prime.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

#define COUNT(a) (sizeof(a) / sizeof((a)[0]))
enum { LIMIT = 100000, MIXED = 513 };
static uint64_t n[LIMIT], expected[LIMIT], out[LIMIT + 2];
static const char *const names[] = {"scalar", "AVX2", "AVX-512F"};

static void check(enum backend b, size_t count)
{
    for (size_t i = 0; i < count + 2; ++i)
        out[i] = UINT64_MAX;
    prime64(b, count, n, out + 1);
    if (out[0] != UINT64_MAX || out[count + 1] != UINT64_MAX) {
        fprintf(stderr, "prime64 %s wrote outside its batch\n", names[b]);
        exit(EXIT_FAILURE);
    }
    for (size_t i = 0; i < count; ++i) {
        if (out[i + 1] != expected[i]) {
            fprintf(stderr, "prime64 %s n=%" PRIu64 " got %" PRIu64
                    " expected %" PRIu64 "\n", names[b], n[i], out[i + 1], expected[i]);
            exit(EXIT_FAILURE);
        }
    }
}

static void sieve(enum backend b)
{
    for (size_t i = 0; i < LIMIT; ++i) {
        n[i] = i;
        expected[i] = i >= 2;
    }
    for (size_t p = 2; p * p < LIMIT; ++p)
        if (expected[p])
            for (size_t j = p * p; j < LIMIT; j += p)
                expected[j] = 0;
    check(b, LIMIT);
}

/* Products make compositeness explicit. The last column gives the number
 * of consecutive passing prime bases starting at 2. */
static const struct {
    uint64_t value;
    size_t passes;
} obstructions[] = {
    {23 * 89, 1},
    {829 * 1657, 2},
    {2251 * 11251, 3},
    {UINT64_C(151) * 751 * 28351, 4},
    {UINT64_C(6763) * 10627 * 29947, 5},
    {UINT64_C(1303) * 16927 * 157543, 6},
    {UINT64_C(10670053) * 32010157, 8},
    {UINT64_C(149491) * 747451 * 34233211, 11} /* 3825123056546413051 */
};

static void strong_prefixes(enum backend b)
{
    static const uint64_t bases[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    uint64_t a[COUNT(bases) * COUNT(obstructions)];
    size_t k = 0;
    for (size_t i = 0; i < COUNT(obstructions); ++i) {
        for (size_t j = 0; j <= obstructions[i].passes; ++j) {
            n[k] = obstructions[i].value;
            a[k] = bases[j];
            expected[k++] = j < obstructions[i].passes;
        }
    }
    mr64(b, k, n, a, out);
    for (size_t i = 0; i < k; ++i) {
        if (out[i] != expected[i]) {
            fprintf(stderr, "mr64 %s n=%" PRIu64 " unexpected result at base %" PRIu64 "\n",
                    names[b], n[i], a[i]);
            exit(EXIT_FAILURE);
        }
    }
}

static void boundaries(enum backend b)
{
    static const uint64_t primes[] = {
        2, 37, 41, UINT64_C(4294967291), UINT64_C(2305843009213693951),
        UINT64_C(9223457253586108417), UINT64_MAX - 58
    };
    static const uint64_t composites[] = {
        39, UINT32_MAX, UINT64_C(4294967297), UINT64_C(1) << 63,
        (UINT64_C(1) << 63) + 1, UINT64_C(4294967291) * 4294967291U,
        UINT64_MAX - 1, UINT64_MAX
    };

    /* Exercise compaction across two full blocks and a final single lane. */
    for (size_t i = 0; i < MIXED; ++i) {
        size_t j = i / 3;
        expected[i] = i % 3 == 0;
        switch (i % 3) {
        case 0: n[i] = primes[j % COUNT(primes)]; break;
        case 1: n[i] = composites[j % COUNT(composites)]; break;
        case 2: n[i] = obstructions[j % COUNT(obstructions)].value; break;
        }
    }
    check(b, 0);
    check(b, MIXED);

    /* Keep every lane live through all twelve rounds. */
    for (size_t i = 0; i < MIXED; ++i) {
        n[i] = UINT64_MAX - 58;
        expected[i] = 1;
    }
    check(b, MIXED);
}

int main(void)
{
    for (enum backend b = SCALAR; b <= AVX512F; ++b) {
        if (!available(b))
            continue;
        sieve(b);
        strong_prefixes(b);
        boundaries(b);
        printf("prime64 %s sieve=%d strong_prefixes=%zu boundary_lanes=%d PASS\n",
               names[b], LIMIT, COUNT(obstructions), 2 * MIXED);
    }
    return EXIT_SUCCESS;
}
