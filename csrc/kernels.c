#include "kernels.h"

#include <stdlib.h>
#include <string.h>

#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>
#define NT_SIMD 1
#else
#define NT_SIMD 0
#endif

int nt_supported(int isa)
{
    switch (isa) {
    case NT_AUTO:
    case NT_SCALAR:
        return 1;
#if NT_SIMD
    case NT_AVX2:
        return __builtin_cpu_supports("avx2") != 0;
    case NT_AVX512F:
        return __builtin_cpu_supports("avx512f") != 0;
#endif
    default:
        return 0;
    }
}

static int select_isa(int isa)
{
    if (isa != NT_AUTO)
        return nt_supported(isa) ? isa : NT_UNSUPPORTED;
    if (nt_supported(NT_AVX512F))
        return NT_AVX512F;
    return nt_supported(NT_AVX2) ? NT_AVX2 : NT_SCALAR;
}

/* For odd p, Newton iteration doubles the number of correct low bits
   of the inverse at each step, starting with one correct bit. */
static uint64_t inverse_odd(uint64_t p)
{
    uint64_t x = 1;
    for (int i = 0; i < 6; ++i)
        x *= 2 - p * x;
    return x;
}

enum { SEGMENT = 32768 };

struct segment {
    uint32_t rem[SEGMENT];
    int32_t sign[SEGMENT];
};

struct totals {
    uint64_t pi;
    int64_t mertens;
    uint64_t phi;
};

/* Every multiple crossed in the sieve has had at least one factor
   removed. An unchanged residual thus marks a prime. For crossed
   entries, the residual is either 1 or one final prime factor. */
static void finish_scalar(const struct segment *s, uint32_t low, size_t i,
                          size_t len, uint8_t *bits, int8_t *mu,
                          uint32_t *phi, struct totals *t)
{
    for (; i < len; ++i) {
        uint32_t r = s->rem[i];
        if (r == low + i) {
            bits[i / 8] |= (uint8_t)(1u << (i % 8));
            ++t->pi;
        }
        if (r > 1)
            phi[i] *= r - 1;
        mu[i] = (int8_t)(r > 1 ? -s->sign[i] : s->sign[i]);
        t->mertens += mu[i];
        t->phi += phi[i];
    }
}

#if NT_SIMD
/* Compile two widths without raising the ISA of the baseline code. */
#define WIDTH 32
#include "vector.inc"
#undef WIDTH
#define WIDTH 64
#include "vector.inc"
#undef WIDTH
#endif

struct factor {
    uint32_t prime;
    uint32_t inverse;
};

/* Only odd primes through floor(sqrt(n)) are needed. A 16-bit
   candidate range suffices for every uint32_t endpoint. */
static size_t odd_primes(uint32_t n, struct factor *list)
{
    uint8_t crossed[65536 / 8] = {0};
    size_t count = 0;
    for (uint32_t p = 3; (uint64_t)p * p <= n; p += 2) {
        if ((crossed[p / 8] >> (p % 8)) & 1)
            continue;
        list[count++] = (struct factor){p, (uint32_t)inverse_odd(p)};
        for (uint32_t k = p * p; k <= UINT16_MAX; k += 2 * p)
            crossed[k / 8] |= (uint8_t)(1u << (k % 8));
    }
    return count;
}

static void cross_segment(struct segment *s, uint32_t *phi, uint32_t low,
                          size_t len, const struct factor *primes, size_t count)
{
    const uint64_t end = (uint64_t)low + len;
    for (size_t i = 0; i < len; ++i) {
        s->rem[i] = low + (uint32_t)i;
        s->sign[i] = 1;
        phi[i] = 1;
    }
    if (low == 0) {
        /* Mark 0 and 1 as nonprimes while keeping the final r > 1
           test false for both. */
        s->rem[0] = 1;
        s->sign[0] = 0;
        phi[0] = 0;
        if (len > 1)
            s->rem[1] = 0;
    }
    for (size_t i = low == 0 ? 4 : 0; i < len; i += 2) {
        unsigned e = (unsigned)__builtin_ctz(s->rem[i]);
        s->rem[i] >>= e;
        s->sign[i] = e == 1 ? -1 : 0;
        phi[i] = UINT32_C(1) << (e - 1);
    }

    for (size_t j = 0; j < count; ++j) {
        uint32_t p = primes[j].prime, inv = primes[j].inverse;
        uint64_t square = (uint64_t)p * p;
        if (square >= end)
            break;
        uint64_t first = low <= square ? square : ((uint64_t)low + p - 1) / p * p;
        for (size_t i = first - low; i < len; i += p) {
            /* p divides rem exactly. Multiplication by p^-1 mod 2^32
               gives its actual quotient since that quotient fits. */
            s->rem[i] *= inv;
            s->sign[i] = -s->sign[i];
            phi[i] *= p - 1;
        }
        for (uint64_t power = square; power < end; power *= p) {
            first = (low + power - 1) / power * power;
            if (first == 0)
                first = power;
            for (uint64_t i = first - low; i < len; i += power) {
                s->rem[i] *= inv;
                s->sign[i] = 0;
                phi[i] *= p;
            }
        }
    }
}

int nt_sieve(int isa, uint32_t n, uint8_t *bits, int8_t *mu, uint32_t *phi,
             uint64_t *pi, int64_t *mertens, uint64_t *totient_sum)
{
    if (!bits || !mu || !phi || !pi || !mertens || !totient_sum ||
        (uint64_t)n + 1 > SIZE_MAX / sizeof(*phi))
        return NT_INVALID;
    isa = select_isa(isa);
    if (isa < 0)
        return isa;

    struct segment *s = malloc(sizeof(*s));
    struct factor *primes = malloc(32768 * sizeof(*primes));
    if (!s || !primes) {
        free(s);
        free(primes);
        return NT_NO_MEMORY;
    }
    size_t count = odd_primes(n, primes);
    struct totals t = {0, 0, 0};
    memset(bits, 0, n / 8 + 1);
    for (uint64_t low = 0; low <= n; low += SEGMENT) {
        size_t len = (size_t)(n + 1ULL - low);
        if (len > SEGMENT)
            len = SEGMENT;
        cross_segment(s, phi + low, (uint32_t)low, len, primes, count);
        size_t i = 0;
#if NT_SIMD
        if (isa == NT_AVX512F)
            i = finish_avx512(s, (uint32_t)low, len, bits + low / 8, mu + low, phi + low, &t);
        else if (isa == NT_AVX2)
            i = finish_avx2(s, (uint32_t)low, len, bits + low / 8, mu + low, phi + low, &t);
#endif
        finish_scalar(s, (uint32_t)low, i, len, bits + low / 8, mu + low, phi + low, &t);
    }
    free(s);
    free(primes);
    *pi = t.pi;
    *mertens = t.mertens;
    *totient_sum = t.phi;
    return NT_OK;
}

static uint64_t mulmod(uint64_t x, uint64_t y, uint64_t n)
{
    return (uint64_t)((__uint128_t)x * y % n);
}

static int strong(uint64_t n, uint64_t a, uint64_t d, unsigned s)
{
    a %= n;
    if (!a)
        return 1;
    uint64_t x = 1;
    while (d) {
        if (d & 1)
            x = mulmod(x, a, n);
        d >>= 1;
        if (d)
            a = mulmod(a, a, n);
    }
    if (x == 1 || x == n - 1)
        return 1;
    for (unsigned j = 1; j < s; ++j) {
        x = mulmod(x, x, n);
        if (x == n - 1)
            return 1;
    }
    return 0;
}

static const uint64_t seven[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
static const uint64_t twelve[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};

static int is_prime(uint64_t value, const uint64_t *bases, int count, int isa)
{
    if (value < 2)
        return 0;
    for (size_t i = 0; i < sizeof(twelve) / sizeof(*twelve); ++i)
        if (value % twelve[i] == 0)
            return value == twelve[i];

    uint64_t d = value - 1;
    unsigned s = (unsigned)__builtin_ctzll(d);
    d >>= s;
    /* A single witness usually suffices for composites. */
    if (!strong(value, 2, d, s))
        return 0;
#if NT_SIMD
    if (isa == NT_AVX512F)
        return strong_avx512(value, bases + 1, count - 1, d, s);
    if (isa == NT_AVX2)
        return strong_avx2(value, bases + 1, count - 1, d, s);
#else
    (void)isa;
#endif
    for (int i = 1; i < count; ++i)
        if (!strong(value, bases[i], d, s))
            return 0;
    return 1;
}

int nt_mr(int isa, int bases, const uint64_t *values, size_t count, uint8_t *out)
{
    if ((bases != 7 && bases != 12) || (count && (!values || !out)) ||
        count > SIZE_MAX / sizeof(*values))
        return NT_INVALID;
    isa = select_isa(isa);
    if (isa < 0)
        return isa;
    const uint64_t *set = bases == 7 ? seven : twelve;
    for (size_t i = 0; i < count; ++i)
        out[i] = (uint8_t)is_prime(values[i], set, bases, isa);
    return NT_OK;
}
