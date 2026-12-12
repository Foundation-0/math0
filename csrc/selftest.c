#include "kernels.h"

#include <stdio.h>
#include <stdlib.h>

#define CHECK(expr) do { \
    if (!(expr)) { \
        fprintf(stderr, "check failed on line %d: %s\n", __LINE__, #expr); \
        exit(EXIT_FAILURE); \
    } \
} while (0)

/* A small independent table from divisor sums. Its primality bits also
   serve as a dense test of the batch routine, including small primes
   that divide one of the fixed bases. */
enum { LIMIT = 65553 };
static int32_t mu_ref[LIMIT + 1];
static int32_t phi_ref[LIMIT + 1];
static uint64_t inputs[LIMIT + 1];
static uint8_t labels[LIMIT + 1];

static void reference(void)
{
    mu_ref[1] = 1;
    for (int i = 1; i <= LIMIT; ++i) {
        inputs[i] = (uint64_t)i;
        phi_ref[i] += i;
        for (int k = i + i; k <= LIMIT; k += i) {
            phi_ref[k] -= phi_ref[i];
            mu_ref[k] -= mu_ref[i];
        }
    }
}

static void tables(int isa, uint32_t n)
{
    uint8_t *bits = malloc(n / 8 + 1);
    int8_t *mu = malloc(n + 1);
    uint32_t *phi = malloc((n + 1) * sizeof(*phi));
    CHECK(bits && mu && phi);
    uint64_t pi, sum;
    int64_t m;
    CHECK(nt_sieve(isa, n, bits, mu, phi, &pi, &m, &sum) == NT_OK);
    CHECK((bits[n / 8] >> (n % 8 + 1)) == 0);
    uint64_t pcount = 0, phisum = 0;
    int64_t musum = 0;
    for (uint32_t i = 0; i <= n; ++i) {
        unsigned bit = ((unsigned)bits[i / 8] >> (i % 8)) & 1u;
        CHECK(bit == (i > 1 && phi[i] == i - 1));
        if (i <= LIMIT) {
            CHECK(mu[i] == mu_ref[i]);
            CHECK(phi[i] == (uint32_t)phi_ref[i]);
        }
        pcount += bit;
        musum += mu[i];
        phisum += phi[i];
    }
    CHECK(pi == pcount && m == musum && sum == phisum);
    if (n == 1000000)
        CHECK(pi == 78498 && m == 212 && sum == UINT64_C(303963552392));
    free(bits);
    free(mu);
    free(phi);
}

static void batches(int isa, int bases)
{
    static const uint64_t composites[] = {
        561, 1105, 1729, 2465, 2821, 6601, 8911, 2047, 1373653, 25326001,
        UINT64_C(3215031751), UINT64_C(341550071728321), UINT64_C(3825123056546413051),
        UINT64_C(4294967297), UINT64_C(18446744030759878681), UINT64_MAX
    };
    static const uint64_t primes[] = {
        65537, 407521, 299210837, UINT64_C(4294967291), UINT64_C(4294967311),
        UINT64_C(2305843009213693951), UINT64_C(18446744069414584321),
        UINT64_C(18446744073709551557)
    };
    CHECK(nt_mr(isa, bases, NULL, 0, NULL) == NT_OK);
    CHECK(nt_mr(isa, bases, inputs, LIMIT + 1, labels) == NT_OK);
    for (int i = 0; i <= LIMIT; ++i)
        CHECK(labels[i] == (i > 1 && phi_ref[i] == i - 1));
    size_t count = sizeof(composites) / sizeof(*composites);
    CHECK(nt_mr(isa, bases, composites, count, labels) == NT_OK);
    for (size_t i = 0; i < count; ++i)
        CHECK(labels[i] == 0);
    count = sizeof(primes) / sizeof(*primes);
    CHECK(nt_mr(isa, bases, primes, count, labels) == NT_OK);
    for (size_t i = 0; i < count; ++i)
        CHECK(labels[i] == 1);
}

int main(void)
{
    CHECK(nt_supported(NT_AUTO) && nt_supported(NT_SCALAR) && !nt_supported(3));
    CHECK(nt_sieve(0, 0, NULL, NULL, NULL, NULL, NULL, NULL) == NT_INVALID);
    CHECK(nt_mr(0, 7, NULL, 1, NULL) == NT_INVALID);
    CHECK(nt_mr(0, 3, inputs, 1, labels) == NT_INVALID);
    CHECK(nt_mr(3, 7, inputs, 1, labels) == NT_UNSUPPORTED);
    reference();
    for (int isa = NT_AUTO; isa <= NT_AVX512F; ++isa) {
        if (!nt_supported(isa))
            continue;
        for (uint32_t n = 0; n <= 33; ++n)
            tables(isa, n);
        tables(isa, 32767);
        tables(isa, 32768);
        tables(isa, 32769);
        tables(isa, LIMIT);
        tables(isa, 1000000);
        batches(isa, 7);
        batches(isa, 12);
    }
    puts("native self-test passed");
    return EXIT_SUCCESS;
}
