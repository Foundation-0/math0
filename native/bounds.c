/* Prove minimality of four strong pseudoprimes by covering the possible
   least prime divisors. All products of residues fit in uint64_t. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

static const uint32_t bases[] = {2, 3, 5, 7};
static const uint32_t limits[] = {2047, 1373653, 25326001, 3215031751U};

static uint64_t power(uint64_t a, uint32_t e, uint32_t n)
{
    uint64_t x = 1;
    while (e) {
        if (e & 1)
            x = (x * a) % n;
        a = (a * a) % n;
        e >>= 1;
    }
    return x;
}

static int strong(uint32_t n, uint32_t a)
{
    uint32_t d = n - 1;
    while (!(d & 1))
        d >>= 1;
    uint64_t x = power(a, d, n);
    if (x == 1)
        return 1;
    while (d < n - 1) {
        if (x == n - 1)
            return 1;
        x = (x * x) % n;
        d <<= 1;
    }
    return 0;
}

static int common_exponent(uint32_t p, uint32_t e, size_t width)
{
    for (size_t i = 0; i < width; ++i)
        if (power(bases[i], e, p) != 1)
            return 0;
    return 1;
}

/* Return the lcm of the multiplicative orders, made even for odd k.
   Starting from p-1, remove each prime factor as often as possible. */
static uint32_t stride(uint32_t p, size_t width)
{
    uint32_t e = p - 1, rest = e;
    for (uint32_t r = 2; r <= rest / r; ++r) {
        while (rest % r == 0) {
            if (e % r == 0 && common_exponent(p, e / r, width))
                e /= r;
            rest /= r;
        }
    }
    if (rest > 1 && common_exponent(p, e / rest, width))
        e /= rest;
    return (e & 1) ? 2 * e : e;
}

static int is_prime(uint32_t p)
{
    for (uint32_t r = 3; r <= p / r; r += 2)
        if (p % r == 0)
            return 0;
    return 1;
}

static int check_bound(size_t width)
{
    const uint32_t bound = limits[width - 1];
    uint64_t tested = 0;
    int found = 0;
    for (uint32_t p = 3; p <= bound / p; p += 2) {
        if (p <= bases[width - 1] || !is_prime(p))
            continue;
        /* For n = p*k a simultaneous strong pass implies Fermat for
           each base modulo p. Since p == 1 modulo each order,
           k == 1 modulo each order too. k >= p if p is least. */
        uint32_t step = stride(p, width);
        for (uint64_t k = p; k <= bound / p; k += step) {
            if ((width >= 2 && k % 3 == 0) || (width >= 3 && k % 5 == 0) ||
                (width >= 4 && k % 7 == 0))
                continue;
            uint32_t n = (uint32_t)(p * k);
            ++tested;
            size_t j = 0;
            while (j < width && strong(n, bases[j]))
                ++j;
            if (j == width) {
                if (n < bound) {
                    fprintf(stderr, "smaller counterexample %" PRIu32 "\n", n);
                    return 0;
                }
                found = 1;
            }
        }
    }
    printf("MR bases=%zu candidates=%" PRIu64 " least=%" PRIu32 " verified=%d\n",
           width, tested, bound, found);
    return found;
}

int main(void)
{
    for (size_t w = 1; w <= sizeof bases / sizeof *bases; ++w)
        if (!check_bound(w))
            return EXIT_FAILURE;
    return EXIT_SUCCESS;
}
