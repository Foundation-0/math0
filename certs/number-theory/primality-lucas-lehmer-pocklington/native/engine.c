#include "engine.h"

#include <immintrin.h>

/* Compile this translation unit without global vector flags. The builtins
 * include the check for operating system support for vector register state. */
int available(enum backend b)
{
    switch (b) {
    case SCALAR:  return 1;
    case AVX2:    return !!__builtin_cpu_supports("avx2");
    case AVX512F: return !!__builtin_cpu_supports("avx512f");
    }
    return 0;
}

enum backend fastest(void)
{
    return available(AVX512F) ? AVX512F : available(AVX2) ? AVX2 : SCALAR;
}

static inline uint64_t inverse(uint64_t n)
{
    /* n*n = 1 modulo 8. Newton's iteration doubles precision each step. */
    uint64_t x = n;
    for (int i = 0; i < 5; ++i)
        x *= 2 - n * x;
    return x;
}

/* R = 2^bits. Conversion also reduces unrestricted bases modulo n. */
static inline uint64_t encode(uint64_t a, uint64_t n, unsigned bits)
{
    if (bits == 32)
        return (a << 32) % n;
    return (uint64_t)(((__uint128_t)a << 64) % n);
}

/* Subtractive Montgomery reduction. For t = x*y and m = t*n^-1 mod R,
 * t and m*n have the same low word. Thus (t-m*n)/R is a difference
 * of high words in (-n,n). A single conditional add canonicalizes it,
 * with no extra carry bit even for n = R-1. */
static inline uint64_t mont(uint64_t x, uint64_t y, uint64_t n,
                            uint64_t inv, unsigned bits)
{
    uint64_t hi, sub;
    if (bits == 32) {
        uint64_t t = x * y;
        uint32_t m = (uint32_t)(t * inv);
        hi = t >> 32;
        sub = (m * n) >> 32;
    } else {
        __uint128_t t = (__uint128_t)x * y;
        uint64_t m = (uint64_t)t * inv;
        hi = (uint64_t)(t >> 64);
        sub = (uint64_t)(((__uint128_t)m * n) >> 64);
    }
    return hi - sub + (hi < sub ? n : 0);
}

static inline uint64_t scalar_power(uint64_t n, uint64_t a, uint64_t e,
                                    unsigned bits, int strong)
{
    const uint64_t inv = inverse(n);
    const uint64_t one = encode(1, n, bits);
    const uint64_t x = encode(a, n, bits);
    unsigned s = 0;
    if (strong) {
        s = (unsigned)__builtin_ctzll(n - 1);
        e = (n - 1) >> s;
    }

    uint64_t v = one;
    /* Left-to-right binary exponentiation. */
    if (e != 0) {
        unsigned i = 63u - (unsigned)__builtin_clzll(e);
        v = x;
        while (i != 0) {
            v = mont(v, v, n, inv, bits);
            if ((e >> --i) & 1)
                v = mont(v, x, n, inv, bits);
        }
    }
    if (!strong)
        return mont(v, 1, n, inv, bits);
    if (v == one)
        return 1;
    for (unsigned i = 0; i < s; ++i) {
        if (v == n - one)
            return 1;
        if (i + 1 < s)
            v = mont(v, v, n, inv, bits);
    }
    return 0;
}

/* Instantiate the same packed arithmetic for four and eight lanes. */
#define LANES 4
#include "packed.h"
#undef LANES
#define LANES 8
#include "packed.h"
#undef LANES

/* A null exponent selects the strong test. Only complete groups enter
 * the target-specific functions. The scalar code handles every tail. */
#define POWER_BATCH(BITS, T)                                                      \
static void batch##BITS(enum backend b, size_t count, const T *n, const T *base,  \
                        const T *exp, T *out)                                     \
{                                                                                 \
    size_t i = 0;                                                                 \
    if (b == AVX512F && available(b))                                             \
        i = wide_power##BITS(count, n, base, exp, out);                           \
    else if (b == AVX2 && available(b))                                           \
        i = narrow_power##BITS(count, n, base, exp, out);                         \
    for (; i < count; ++i)                                                        \
        out[i] = (T)scalar_power(n[i], base[i], exp ? exp[i] : 0,                 \
                                 BITS, exp == NULL);                              \
}                                                                                 \
void pow##BITS(enum backend b, size_t count, const T *n, const T *base,           \
               const T *exp, T *out)                                              \
{                                                                                 \
    batch##BITS(b, count, n, base, exp, out);                                     \
}                                                                                 \
void mr##BITS(enum backend b, size_t count, const T *n, const T *base, T *out)    \
{                                                                                 \
    batch##BITS(b, count, n, base, NULL, out);                                    \
}

POWER_BATCH(32, uint32_t)
POWER_BATCH(64, uint64_t)
#undef POWER_BATCH

static uint64_t gcd(uint64_t a, uint64_t b)
{
    while (b != 0) {
        uint64_t next = a % b;
        a = b;
        b = next;
    }
    return a;
}

void pock64(enum backend b, size_t count, const uint64_t *n, const uint64_t *f,
            const uint64_t *r, uint64_t *out)
{
    size_t i = 0;
    if (b == AVX512F && available(b))
        i = wide_pock(count, n, f, r, out);
    else if (b == AVX2 && available(b))
        i = narrow_pock(count, n, f, r, out);
    for (; i < count; ++i)
        out[i] = n[i] >= 3 && (__uint128_t)f[i] * r[i] == n[i] - 1
                 && (__uint128_t)f[i] * f[i] > n[i] && gcd(f[i], r[i]) == 1;
}

void korselt64(enum backend b, size_t count, const uint64_t *n, const uint64_t *q,
               uint64_t *out)
{
    size_t i = 0;
    if (b == AVX512F && available(b))
        i = wide_korselt(count, n, q, out);
    else if (b == AVX2 && available(b))
        i = narrow_korselt(count, n, q, out);
    for (; i < count; ++i)
        out[i] = n[i] >= 3 && q[i] >= 2 && q[i] < n[i] && n[i] % q[i] == 0
                 && (n[i] - 1) % (q[i] - 1) == 0;
}
