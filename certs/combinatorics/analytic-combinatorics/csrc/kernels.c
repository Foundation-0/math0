#include "kernels.h"

#if defined(__x86_64__) && defined(__GNUC__) && !defined(AC_SCALAR_ONLY)
#include <immintrin.h>
#define AC_SIMD 1
#define AVX2 __attribute__((target("avx2")))
#define AVX512 __attribute__((target("avx512f")))
#else
#define AC_SIMD 0
#endif

/* All primes have the form B - d for B = 2^30 and 1 <= d <= 153. */
static const uint32_t primes[AC_PRIMES] = {
    1073741789, 1073741783, 1073741741, 1073741723,
    1073741719, 1073741717, 1073741689, 1073741671
};

uint32_t ac_prime(unsigned lane)
{
    return lane < AC_PRIMES ? primes[lane] : 0;
}

int ac_supported(int isa)
{
    switch (isa) {
    case AC_SCALAR:
        return 1;
#if AC_SIMD
    case AC_AVX2:
        return !!__builtin_cpu_supports("avx2");
    case AC_AVX512F:
        return !!__builtin_cpu_supports("avx512f");
#endif
    default:
        return 0;
    }
}

/* Every input and output uses the same byte count, even for CRT. */
static int overlaps(size_t count, const void *x, const void *y)
{
    uintptr_t a = (uintptr_t)x, b = (uintptr_t)y;
    return (a < b ? b - a : a - b) < count * AC_PRIMES * sizeof(uint32_t);
}

static int canonical(size_t count, const uint32_t *x)
{
    for (size_t i = 0; i < count * AC_PRIMES; ++i) {
        if (x[i] >= primes[i % AC_PRIMES])
            return 0;
    }
    return 1;
}

/* At k = 256 the smaller offset already exceeds AC_MAX_COUNT. The
 * recurrence subtracts at most 512 terms, so adding 512p keeps every
 * partial sum nonnegative. No intermediate sum reaches 1024p. */
enum { BIAS = 512 };

static void partition_scalar(size_t count, const uint32_t *offset, uint32_t *out)
{
    size_t used = 0;
    for (size_t j = 0; j < AC_PRIMES; ++j)
        out[j] = 1;
    for (size_t n = 1; n < count; ++n) {
        while (offset[used] <= n)
            ++used;
        for (size_t j = 0; j < AC_PRIMES; ++j) {
            uint64_t sum = (uint64_t)BIAS * primes[j];
            size_t i = 0;
            /* The signs repeat in pairs. A pair of residues fits 32 bits. */
            for (; i + 3 < used; i += 4) {
                sum += out[(n - offset[i]) * AC_PRIMES + j] +
                       out[(n - offset[i + 1]) * AC_PRIMES + j];
                sum -= out[(n - offset[i + 2]) * AC_PRIMES + j] +
                       out[(n - offset[i + 3]) * AC_PRIMES + j];
            }
            for (; i < used; ++i) {
                uint32_t term = out[(n - offset[i]) * AC_PRIMES + j];
                if (i & 2)
                    sum -= term;
                else
                    sum += term;
            }
            out[n * AC_PRIMES + j] = (uint32_t)(sum % primes[j]);
        }
    }
}

static void product_scalar(size_t count, const uint32_t *a,
                           const uint32_t *b, uint32_t *out)
{
    for (size_t n = 0; n < count; ++n) {
        for (size_t j = 0; j < AC_PRIMES; ++j) {
            /* Fewer than 2^76 in total. With only 64-bit arithmetic,
             * reduce after each block of eight products. */
#if defined(__SIZEOF_INT128__)
            __uint128_t sum = 0;
#else
            uint64_t sum = 0;
#endif
            for (size_t i = 0; i <= n; ++i) {
                sum += (uint64_t)a[i * AC_PRIMES + j] * b[(n - i) * AC_PRIMES + j];
#if !defined(__SIZEOF_INT128__)
                if ((i & 7) == 7)
                    sum %= primes[j];
#endif
            }
            out[n * AC_PRIMES + j] = (uint32_t)(sum % primes[j]);
        }
    }
}

#if AC_SIMD

#define AC_WIDTH 256
#include "simd.inc"
#undef AC_WIDTH
#define AC_WIDTH 512
#include "simd.inc"
#undef AC_WIDTH

#endif

int ac_partitions(int isa, size_t count, uint32_t *out)
{
    if (!out || !count || count > AC_MAX_COUNT)
        return AC_INVALID;
    if (!ac_supported(isa))
        return AC_UNSUPPORTED;

    uint32_t offset[BIAS + 1];
    size_t used = 0;
    for (uint32_t k = 1; k * (3 * k - 1) / 2 < count; ++k) {
        offset[used++] = k * (3 * k - 1) / 2;
        offset[used++] = k * (3 * k + 1) / 2;
    }
    offset[used] = AC_MAX_COUNT;

    switch (isa) {
#if AC_SIMD
    case AC_AVX2:
        partition_256(count, offset, out);
        break;
    case AC_AVX512F:
        partition_512(count, offset, out);
        break;
#endif
    default:
        partition_scalar(count, offset, out);
    }
    return AC_OK;
}

int ac_convolve(int isa, size_t count, const uint32_t *a,
                const uint32_t *b, uint32_t *out)
{
    if (!a || !b || !out || !count || count > AC_MAX_COUNT)
        return AC_INVALID;
    if (!ac_supported(isa))
        return AC_UNSUPPORTED;
    if (overlaps(count, a, out) || overlaps(count, b, out) ||
        !canonical(count, a) || !canonical(count, b))
        return AC_INVALID;

    switch (isa) {
#if AC_SIMD
    case AC_AVX2:
        product_256(count, a, b, out);
        break;
    case AC_AVX512F:
        product_512(count, a, b, out);
        break;
#endif
    default:
        product_scalar(count, a, b, out);
    }
    return AC_OK;
}

static uint32_t inverse(uint64_t base, uint32_t prime)
{
    uint64_t value = 1;
    for (uint32_t exponent = prime - 2; exponent; exponent >>= 1) {
        if (exponent & 1)
            value = value * base % prime;
        base = base * base % prime;
    }
    return (uint32_t)value;
}

int ac_reconstruct(size_t count, const uint32_t *residues, uint64_t *out)
{
    if (!residues || !out || !count || count > AC_MAX_COUNT ||
        overlaps(count, residues, out) || !canonical(count, residues))
        return AC_INVALID;

    uint32_t inv[AC_PRIMES][AC_PRIMES];
    for (size_t i = 0; i < AC_PRIMES; ++i) {
        for (size_t j = 0; j < i; ++j)
            inv[i][j] = inverse(primes[j], primes[i]);
    }

    for (size_t n = 0; n < count; ++n) {
        /* Garner's algorithm. Each step removes a previously determined
         * digit and divides by its radix in the current residue field.
         * Two moduli of padding suffice since every prime exceeds B/2. */
        uint32_t digit[AC_PRIMES];
        for (size_t i = 0; i < AC_PRIMES; ++i) {
            uint64_t v = residues[n * AC_PRIMES + i];
            for (size_t j = 0; j < i; ++j)
                v = (v + 2u * primes[i] - digit[j]) * inv[i][j] % primes[i];
            digit[i] = (uint32_t)v;
        }
        /* Evaluate the mixed-radix expansion by Horner's rule, using
         * base 2^32 internally so a multiply with carry fits 64 bits. */
        uint32_t word[2 * AC_LIMBS] = {0};
        for (size_t i = AC_PRIMES; i-- > 0;) {
            uint64_t carry = digit[i];
            for (size_t j = 0; j < 2 * AC_LIMBS; ++j) {
                carry += (uint64_t)word[j] * primes[i];
                word[j] = (uint32_t)carry;
                carry >>= 32;
            }
        }
        for (size_t j = 0; j < AC_LIMBS; ++j)
            out[n * AC_LIMBS + j] = word[2 * j] | ((uint64_t)word[2 * j + 1] << 32);
    }
    return AC_OK;
}
