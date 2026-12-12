#include "rings.h"
#include <string.h>

#ifndef __SIZEOF_INT128__
#error "This kernel requires a signed 128-bit integer type"
#endif

#if !defined(RINGS_SCALAR_ONLY) && (defined(__x86_64__) || defined(__i386__)) \
    && (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>
#define RINGS_SIMD
#endif

typedef __int128 wide;
enum { LIMIT = 10000, MAX_A = 57 };
_Static_assert(3 * MAX_A * MAX_A <= LIMIT && LIMIT < 3 * (MAX_A + 1) * (MAX_A + 1),
               "invalid leading coefficient bound");

int rings_supported(int isa) {
#ifdef RINGS_SIMD
    if (isa == RINGS_AVX2) return !!__builtin_cpu_supports("avx2");
    if (isa == RINGS_AVX512F) return !!__builtin_cpu_supports("avx512f");
#endif
    return isa == RINGS_SCALAR;
}

int rings_disc(int64_t a, int64_t b, int64_t c, int64_t *out) {
    if (!out) return RINGS_INVALID;
    /* Form floor(delta/4) first. Even 4ac can overflow signed 128 bits. */
    wide bb = (wide)b * b;
    wide q = bb / 4 - (wide)a * c;
    if (q < INT64_MIN / 4 || q > INT64_MAX / 4) return RINGS_RANGE;
    *out = (int64_t)q * 4 + (int64_t)(bb % 4);
    return RINGS_OK;
}

static int fits(wide value) {
    return INT64_MIN <= value && value <= INT64_MAX;
}

/* Input already has the optional first shear [[1,k],[0,1]] applied. */
static int descend(wide a, wide b, wide c, wide k, int64_t *out) {
    wide r = 1, s = k, t = 0, u = 1;
    for (;;) {
        if (b <= -a || b > a) {
            wide num = a - b, den = 2 * a;
            wide h = num / den - (num % den < 0);
            /* |b| decreases or stays fixed, hence c cannot increase. */
            c += h * (a * h + b);
            b += den * h;
            s += h * r;
            u += h * t;
            if (!fits(s) || !fits(u)) return RINGS_RANGE;
        }
        if (a < c || (a == c && b >= 0)) break;

        /* Proper swap (x,y) -> (-y,x). Strict descent unless a=c. */
        wide saved = a;
        a = c;
        c = saved;
        b = -b;
        saved = r;
        r = s;
        s = -saved;
        saved = t;
        t = u;
        u = -saved;
        if (!fits(s) || !fits(u)) return RINGS_RANGE;
    }
    int64_t result[] = {a, b, c, r, s, t, u};
    memcpy(out, result, sizeof result);
    return RINGS_OK;
}

int rings_reduce(int64_t a, int64_t b, int64_t c, int64_t out[7]) {
    int64_t d;
    if (!out || a <= 0) return RINGS_INVALID;
    int status = rings_disc(a, b, c, &d);
    if (status) return status;
    if (d >= 0) return RINGS_INVALID;
    return descend(a, b, c, 0, out);
}

int rings_pell(int64_t d, int64_t x, int64_t y, int64_t *residual) {
    if (!residual || d <= 0 || x < 0 || y < 0) return RINGS_INVALID;
    wide xx = (wide)x * x, yy = (wide)y * y;
    if (yy > (xx - INT64_MIN) / d) return RINGS_RANGE;
    wide diff = xx - d * yy;
    if (!fits(diff)) return RINGS_RANGE;
    *residual = (int64_t)diff;
    return RINGS_OK;
}

static int valid(int32_t delta) {
    return delta >= -LIMIT && delta <= -3 && (-delta % 4 == 0 || -delta % 4 == 3);
}

static int gcd(int x, int y) {
    while (y) {
        int r = x % y;
        x = y;
        y = r;
    }
    return x;
}

int rings_forms(int32_t delta, int64_t *triples, size_t capacity, size_t *count) {
    if (!valid(delta) || !count || (!triples && capacity)) return RINGS_INVALID;
    size_t n = 0;
    for (int a = 1; 3 * a * a <= -delta; ++a) {
        for (int b = 1 - a; b <= a; ++b) {
            int x = b * b - delta;
            if (x % (4 * a)) continue;
            int c = x / (4 * a);
            if (c < a || (c == a && b < 0)) continue;
            if (gcd(gcd(a, b < 0 ? -b : b), c) != 1) continue;
            if (n < capacity) {
                triples[3*n] = a;
                triples[3*n+1] = b;
                triples[3*n+2] = c;
            }
            ++n;
        }
    }
    *count = n;
    return triples && n > capacity ? RINGS_CAPACITY : RINGS_OK;
}

/* Count both signs of b except at a boundary of the reduced region. */
static uint32_t count_all(int magnitude) {
    uint32_t count = 0;
    for (int a = 1; 3 * a * a <= magnitude; ++a) {
        for (int b = magnitude & 1; b <= a; b += 2) {
            int x = magnitude + b * b;
            if (x < 4 * a * a || x % (4 * a)) continue;
            count += 1 + (b && b < a && x > 4 * a * a);
        }
    }
    return count;
}

#ifdef RINGS_SIMD
/* Specialize the same exact lane operations for each register width.
   The rest of this translation unit needs only the baseline target. */
#define TARGET __attribute__((target("avx2")))
#define NAME(f) f##_avx2
#define LANES 8
#define MUL(x,y) _mm256_mul_epi32((__m256i)(x), (__m256i)(y))
#define GATHER(tab,idx) _mm256_i32gather_epi32((tab), (__m256i)(idx), 4)
#include "vector.inc"

#define TARGET __attribute__((target("avx512f")))
#define NAME(f) f##_avx512f
#define LANES 16
#define MUL(x,y) _mm512_mul_epi32((__m512i)(x), (__m512i)(y))
#define GATHER(tab,idx) _mm512_i32gather_epi32((__m512i)(idx), (tab), 4)
#include "vector.inc"
#endif

static int batch(int isa, const int32_t *in, int64_t *out, size_t n, int reduce) {
    if (!rings_supported(isa)) return RINGS_UNSUPPORTED;
    if (n && (!in || !out || n > SIZE_MAX / (7 * sizeof *out))) return RINGS_INVALID;
    size_t first = 0;
#ifdef RINGS_SIMD
    int status = RINGS_OK;
    if (isa == RINGS_AVX2) status = batch_avx2(in, out, n, reduce, &first);
    if (isa == RINGS_AVX512F) status = batch_avx512f(in, out, n, reduce, &first);
    if (status) return status;
#endif
    for (size_t i = first; i < n; ++i) {
        const int32_t *f = in + 3*i;
        int rc = reduce ? rings_reduce(f[0], f[1], f[2], out + 7*i)
                        : rings_disc(f[0], f[1], f[2], out + i);
        if (rc) return rc;
    }
    return RINGS_OK;
}

int rings_discs(int isa, const int32_t *triples, int64_t *discs, size_t n) {
    return batch(isa, triples, discs, n, 0);
}

int rings_reductions(int isa, const int32_t *triples, int64_t *results, size_t n) {
    return batch(isa, triples, results, n, 1);
}

int rings_classes(int isa, const int32_t *deltas, uint32_t *counts, size_t n) {
    if (!rings_supported(isa)) return RINGS_UNSUPPORTED;
    if (n && (!deltas || !counts || n > SIZE_MAX / sizeof *counts)) return RINGS_INVALID;
    for (size_t i = 0; i < n; ++i)
        if (!valid(deltas[i])) return RINGS_INVALID;

    size_t first = 0;
#ifdef RINGS_SIMD
    if (isa == RINGS_AVX2) first = classes_avx2(deltas, counts, n);
    if (isa == RINGS_AVX512F) first = classes_avx512f(deltas, counts, n);
#endif
    for (size_t i = first; i < n; ++i) counts[i] = count_all(-deltas[i]);

    /* For large batches sieve possible contents once. A multiple g²*d
       is relevant only for |d| congruent to 0 or 3 modulo 4. */
    uint8_t largest[LIMIT + 1];
    if (n >= 256) {
        memset(largest, 0, sizeof largest);
        for (int g = 2; g <= MAX_A; ++g) {
            int sq = g * g;
            for (int k = 3 * sq; k <= LIMIT; k += 4 * sq) largest[k] = g;
            for (int k = 4 * sq; k <= LIMIT; k += 4 * sq) largest[k] = g;
        }
    }
    /* Forms of exact content g correspond bijectively to primitive
       forms of discriminant delta/g², with the same boundary rules. */
    for (size_t i = 0; i < n; ++i) {
        int bound = n >= 256 ? largest[-deltas[i]] : MAX_A;
        for (int g = 2; g <= bound; ++g) {
            if (deltas[i] % (g * g)) continue;
            int sub = deltas[i] / (g * g);
            if (!valid(sub)) continue;
            size_t remove;
            int status = rings_forms(sub, NULL, 0, &remove);
            if (status) return status;
            counts[i] -= (uint32_t)remove;
        }
    }
    return RINGS_OK;
}

int rings_norms(int isa, const uint32_t *targets, uint32_t *represented, size_t n) {
    if (!rings_supported(isa)) return RINGS_UNSUPPORTED;
    if (n && (!targets || !represented || n > SIZE_MAX / sizeof *targets)) return RINGS_INVALID;
    for (size_t i = 0; i < n; ++i)
        if (targets[i] > LIMIT) return RINGS_INVALID;

    int squares[LIMIT + 1] = {0};
    for (int x = 0; x * x <= LIMIT; ++x) squares[x * x] = 1;
    size_t first = 0;
#ifdef RINGS_SIMD
    if (isa == RINGS_AVX2) first = norms_avx2(targets, represented, n, squares);
    if (isa == RINGS_AVX512F) first = norms_avx512f(targets, represented, n, squares);
#endif
    for (size_t i = first; i < n; ++i) {
        represented[i] = 0;
        for (uint32_t y = 0; 5 * y * y <= targets[i]; ++y) {
            if (squares[targets[i] - 5 * y * y]) {
                represented[i] = 1;
                break;
            }
        }
    }
    return RINGS_OK;
}
