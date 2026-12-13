/* Independent integer check from the logarithmic derivative of P(x). */
#include "kernels.h"

#include <stdio.h>
#include <stdlib.h>

enum { COUNT = 1001, WORDS = 4 };
typedef struct { uint32_t word[WORDS]; } Integer;

static void fail(const char *reason, size_t degree)
{
    fprintf(stderr, "%s at degree %zu\n", reason, degree);
    exit(EXIT_FAILURE);
}

static void check_status(const char *kernel, int status)
{
    if (status != AC_OK) {
        fprintf(stderr, "%s returned %d\n", kernel, status);
        exit(EXIT_FAILURE);
    }
}

/* Return carry beyond 128 bits. Each product plus one word and the
 * incoming carry is at most (2^32 - 1)^2 + 2(2^32 - 1) = 2^64 - 1. */
static uint64_t add_multiple(Integer *sum, Integer x, uint32_t factor)
{
    uint64_t carry = 0;
    for (size_t i = 0; i < WORDS; ++i) {
        carry += (uint64_t)x.word[i] * factor + sum->word[i];
        sum->word[i] = (uint32_t)carry;
        carry >>= 32;
    }
    return carry;
}

/* Long division by a positive word. The remainder fits one word. */
static uint32_t divide(Integer *x, uint32_t divisor)
{
    uint64_t remainder = 0;
    for (size_t i = WORDS; i-- > 0;) {
        uint64_t step = (remainder << 32) | x->word[i];
        x->word[i] = (uint32_t)(step / divisor);
        remainder = step % divisor;
    }
    return (uint32_t)remainder;
}

static void check_table(const uint32_t *table, const Integer *expected)
{
    uint64_t limbs[COUNT * AC_LIMBS];
    check_status("ac_reconstruct", ac_reconstruct(COUNT, table, limbs));
    for (size_t n = 0; n < COUNT; ++n) {
        for (unsigned j = 0; j < AC_PRIMES; ++j) {
            Integer x = expected[n];
            if (divide(&x, ac_prime(j)) != table[n * AC_PRIMES + j])
                fail("Residue mismatch", n);
        }
        for (size_t j = 0; j < AC_LIMBS; ++j) {
            uint64_t value = 0;
            if (2 * j < WORDS)
                value = expected[n].word[2 * j] |
                        ((uint64_t)expected[n].word[2 * j + 1] << 32);
            if (value != limbs[n * AC_LIMBS + j])
                fail("CRT mismatch", n);
        }
    }
}

int main(void)
{
    static uint32_t sigma[COUNT], divisor_series[COUNT * AC_PRIMES];
    static Integer p[COUNT], weighted[COUNT];
    static uint32_t table[COUNT * AC_PRIMES], product[COUNT * AC_PRIMES];

    /* sigma(n) <= n(n+1)/2 <= 500500. The constant term is zero. */
    for (uint32_t d = 1; d < COUNT; ++d)
        for (size_t n = d; n < COUNT; n += d)
            sigma[n] += d;

    /* n p(n) = sum_{k=1}^n sigma(k) p(n-k). */
    p[0].word[0] = 1;
    for (uint32_t n = 1; n < COUNT; ++n) {
        for (uint32_t k = 1; k <= n; ++k)
            if (add_multiple(&weighted[n], p[n - k], sigma[k]))
                fail("Integer overflow", n);
        p[n] = weighted[n];
        if (divide(&p[n], n))
            fail("Nonintegral partition count", n);
    }

    const unsigned classes[][2] = { {5, 4}, {7, 5}, {11, 6} };
    for (size_t i = 0; i < sizeof classes / sizeof classes[0]; ++i) {
        unsigned modulus = classes[i][0], shift = classes[i][1], checks = 0;
        for (size_t n = shift; n < COUNT; n += modulus) {
            Integer quotient = p[n];
            if (divide(&quotient, modulus))
                fail("Nonzero Ramanujan remainder", n);
            ++checks;
        }
        printf("p(%un+%u) divisible by %u in %u cases\n", modulus, shift, modulus, checks);
    }

    for (unsigned j = 0; j < AC_PRIMES; ++j) {
        uint32_t prime = ac_prime(j);
        if (prime < 2) {
            fprintf(stderr, "Invalid prime in lane %u\n", j);
            return EXIT_FAILURE;
        }
        for (size_t n = 0; n < COUNT; ++n)
            divisor_series[n * AC_PRIMES + j] = sigma[n] % prime;
    }
    const char *names[] = { "scalar", "AVX2", "AVX-512F" };
    for (int isa = AC_SCALAR; isa <= AC_AVX512F; ++isa) {
        if (isa != AC_SCALAR && !ac_supported(isa))
            continue;
        check_status("ac_partitions", ac_partitions(isa, COUNT, table));
        check_table(table, p);
        check_status("ac_convolve", ac_convolve(isa, COUNT, table, divisor_series, product));
        check_table(product, weighted);
        printf("%s matched %d partition and %d product coefficients\n", names[isa], COUNT, COUNT);
    }
    return EXIT_SUCCESS;
}
