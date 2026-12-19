#include "markov.h"

#include <string.h>

#if !defined(MC_SCALAR_ONLY) && (defined(__x86_64__) || defined(__i386__)) \
    && (defined(__GNUC__) || defined(__clang__))
#define MC_SIMD 1
#include <immintrin.h>
#define AVX2 __attribute__((target("avx2")))
#define AVX512 __attribute__((target("avx512f")))
#else
#define MC_SIMD 0
#endif

int mc_supported(int isa) {
    switch (isa) {
    case MC_SCALAR: return 1;
#if MC_SIMD
    case MC_AVX2: return __builtin_cpu_supports("avx2") != 0;
    case MC_AVX512F: return __builtin_cpu_supports("avx512f") != 0;
#endif
    default: return 0;
    }
}

static int distribution(size_t n, const int32_t *v) {
    int64_t sum = 0;
    int32_t signs = 0;
    for (size_t i = 0; i < n; ++i) {
        sum += v[i];
        signs |= v[i];
    }
    return signs >= 0 && sum == MC_SCALE;
}

/*
 * Validate each row during multiplication. Because v is already checked,
 * even a malformed matrix cannot overflow an output accumulator
 * (each absolute column sum weighted by v is at most 2^31 * 2^30).
 */
static int step_scalar(size_t n, const int32_t *p, const int32_t *v, int64_t *out) {
    for (size_t i = 0; i < n; ++i, p += n) {
        int64_t sum = 0;
        int32_t signs = 0;
        for (size_t j = 0; j < n; ++j) {
            sum += p[j];
            signs |= p[j];
            out[j] += (int64_t)v[i] * p[j];
        }
        if (signs < 0 || sum != MC_SCALE) return 0;
    }
    return 1;
}

#if MC_SIMD
static AVX2 int64_t sum4(__m256i a) {
    int64_t t[4];
    _mm256_storeu_si256((__m256i *)t, a);
    return t[0] + t[1] + t[2] + t[3];
}

static AVX2 int step_avx2(size_t n, const int32_t *p, const int32_t *v, int64_t *out) {
    for (size_t i = 0; i < n; ++i, p += n) {
        __m256i weight = _mm256_set1_epi64x(v[i]);
        __m256i rowsum = _mm256_setzero_si256();
        __m256i signs = _mm256_setzero_si256();
        size_t j = 0;
        for (; j + 4 <= n; j += 4) {
            __m256i x = _mm256_cvtepi32_epi64(_mm_loadu_si128((const __m128i *)(p + j)));
            rowsum = _mm256_add_epi64(rowsum, x);
            signs = _mm256_or_si256(signs, x);
            __m256i y = _mm256_loadu_si256((const __m256i *)(out + j));
            y = _mm256_add_epi64(y, _mm256_mul_epi32(weight, x));
            _mm256_storeu_si256((__m256i *)(out + j), y);
        }
        if (_mm256_movemask_epi8(_mm256_cmpgt_epi64(_mm256_setzero_si256(), signs))) return 0;
        int64_t sum = sum4(rowsum);
        for (; j < n; ++j) {
            if (p[j] < 0) return 0;
            sum += p[j];
            out[j] += (int64_t)v[i] * p[j];
        }
        if (sum != MC_SCALE) return 0;
    }
    return 1;
}

static AVX512 int step_avx512(size_t n, const int32_t *p, const int32_t *v, int64_t *out) {
    for (size_t i = 0; i < n; ++i, p += n) {
        __m512i weight = _mm512_set1_epi64(v[i]);
        __m512i rowsum = _mm512_setzero_si512();
        __m512i signs = _mm512_setzero_si512();
        size_t j = 0;
        for (; j + 8 <= n; j += 8) {
            __m512i x = _mm512_cvtepi32_epi64(_mm256_loadu_si256((const __m256i *)(p + j)));
            rowsum = _mm512_add_epi64(rowsum, x);
            signs = _mm512_or_si512(signs, x);
            __m512i y = _mm512_loadu_si512(out + j);
            y = _mm512_add_epi64(y, _mm512_mul_epi32(weight, x));
            _mm512_storeu_si512(out + j, y);
        }
        if (_mm512_cmplt_epi64_mask(signs, _mm512_setzero_si512())) return 0;
        int64_t sum = _mm512_reduce_add_epi64(rowsum);
        for (; j < n; ++j) {
            if (p[j] < 0) return 0;
            sum += p[j];
            out[j] += (int64_t)v[i] * p[j];
        }
        if (sum != MC_SCALE) return 0;
    }
    return 1;
}
#endif

int mc_step(int isa, size_t n, const int32_t *p, const int32_t *v, int64_t *out) {
    if (!mc_supported(isa) || !n || n > MC_MAX_STATES || !p || !v || !out
        || !distribution(n, v)) return 0;
    memset(out, 0, n * sizeof(*out));
#if MC_SIMD
    if (isa == MC_AVX2) return step_avx2(n, p, v, out);
    if (isa == MC_AVX512F) return step_avx512(n, p, v, out);
#endif
    return step_scalar(n, p, v, out);
}

int mc_project(size_t n, const int64_t *raw, int32_t *out) {
    if (!n || n > MC_MAX_STATES || !raw || !out) return 0;
    const int64_t one = (int64_t)MC_SCALE * MC_SCALE;
    int64_t total = 0;
    for (size_t i = 0; i < n; ++i) {
        if (raw[i] < 0 || raw[i] > one - total) return 0;
        int32_t before = (int32_t)(total / MC_SCALE);
        total += raw[i];
        out[i] = (int32_t)(total / MC_SCALE) - before;
    }
    return total == one;
}

/* Widen before subtraction so even rejected vectors cannot wrap around. */
static int l1_scalar(size_t n, const int32_t *v, const int32_t *w, int64_t *out) {
    int64_t sx = 0, sy = 0, dist = 0;
    int32_t signs = 0;
    for (size_t i = 0; i < n; ++i) {
        sx += v[i];
        sy += w[i];
        signs |= v[i] | w[i];
        int64_t d = (int64_t)v[i] - w[i];
        dist += d < 0 ? -d : d;
    }
    *out = dist;
    return signs >= 0 && sx == MC_SCALE && sy == MC_SCALE;
}

#if MC_SIMD
static AVX2 int l1_avx2(size_t n, const int32_t *v, const int32_t *w, int64_t *out) {
    const __m256i zero = _mm256_setzero_si256();
    __m256i a = zero, b = zero, acc = zero, signs = zero;
    size_t i = 0;
    for (; i + 4 <= n; i += 4) {
        __m256i x = _mm256_cvtepi32_epi64(_mm_loadu_si128((const __m128i *)(v + i)));
        __m256i y = _mm256_cvtepi32_epi64(_mm_loadu_si128((const __m128i *)(w + i)));
        a = _mm256_add_epi64(a, x);
        b = _mm256_add_epi64(b, y);
        signs = _mm256_or_si256(signs, _mm256_or_si256(x, y));
        __m256i d = _mm256_sub_epi64(x, y);
        __m256i neg = _mm256_cmpgt_epi64(zero, d);
        acc = _mm256_add_epi64(acc, _mm256_sub_epi64(_mm256_xor_si256(d, neg), neg));
    }
    if (_mm256_movemask_epi8(_mm256_cmpgt_epi64(zero, signs))) return 0;
    int64_t sx = sum4(a), sy = sum4(b), dist = sum4(acc);
    for (; i < n; ++i) {
        if (v[i] < 0 || w[i] < 0) return 0;
        sx += v[i];
        sy += w[i];
        int64_t d = (int64_t)v[i] - w[i];
        dist += d < 0 ? -d : d;
    }
    *out = dist;
    return sx == MC_SCALE && sy == MC_SCALE;
}

static AVX512 int l1_avx512(size_t n, const int32_t *v, const int32_t *w, int64_t *out) {
    const __m512i zero = _mm512_setzero_si512();
    __m512i a = zero, b = zero, acc = zero, signs = zero;
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
        __m512i x = _mm512_cvtepi32_epi64(_mm256_loadu_si256((const __m256i *)(v + i)));
        __m512i y = _mm512_cvtepi32_epi64(_mm256_loadu_si256((const __m256i *)(w + i)));
        a = _mm512_add_epi64(a, x);
        b = _mm512_add_epi64(b, y);
        signs = _mm512_or_si512(signs, _mm512_or_si512(x, y));
        acc = _mm512_add_epi64(acc, _mm512_abs_epi64(_mm512_sub_epi64(x, y)));
    }
    if (_mm512_cmplt_epi64_mask(signs, zero)) return 0;
    int64_t sx = _mm512_reduce_add_epi64(a), sy = _mm512_reduce_add_epi64(b);
    int64_t dist = _mm512_reduce_add_epi64(acc);
    for (; i < n; ++i) {
        if (v[i] < 0 || w[i] < 0) return 0;
        sx += v[i];
        sy += w[i];
        int64_t d = (int64_t)v[i] - w[i];
        dist += d < 0 ? -d : d;
    }
    *out = dist;
    return sx == MC_SCALE && sy == MC_SCALE;
}
#endif

int mc_l1(int isa, size_t n, const int32_t *v, const int32_t *w, int64_t *out) {
    if (!mc_supported(isa) || !n || n > MC_MAX_STATES || !v || !w || !out) return 0;
#if MC_SIMD
    if (isa == MC_AVX2) return l1_avx2(n, v, w, out);
    if (isa == MC_AVX512F) return l1_avx512(n, v, w, out);
#endif
    return l1_scalar(n, v, w, out);
}

/* Each partial row sum lies in [0, 2^30] after mc_step validates p. */
static int32_t leaving_scalar(size_t n, const int32_t *row, uint64_t outside) {
    int32_t sum = 0;
    for (size_t j = 0; j < n; ++j) {
        if ((outside >> j) & 1) sum += row[j];
    }
    return sum;
}

#if MC_SIMD
static AVX2 int32_t leaving_avx2(size_t n, const int32_t *row, uint64_t outside) {
    const __m256i bits = _mm256_setr_epi32(1, 2, 4, 8, 16, 32, 64, 128);
    __m256i acc = _mm256_setzero_si256();
    for (size_t j = 0; j < n; j += 8) {
        __m256i byte = _mm256_set1_epi32((int)((outside >> j) & 255));
        __m256i mask = _mm256_cmpeq_epi32(_mm256_and_si256(bits, byte), bits);
        acc = _mm256_add_epi32(acc, _mm256_maskload_epi32(row + j, mask));
    }
    int32_t t[8];
    _mm256_storeu_si256((__m256i *)t, acc);
    return t[0] + t[1] + t[2] + t[3] + t[4] + t[5] + t[6] + t[7];
}

static AVX512 int32_t leaving_avx512(size_t n, const int32_t *row, uint64_t outside) {
    __m512i acc = _mm512_setzero_si512();
    for (size_t j = 0; j < n; j += 16) {
        __mmask16 mask = (__mmask16)(outside >> j);
        acc = _mm512_add_epi32(acc, _mm512_maskz_loadu_epi32(mask, row + j));
    }
    return _mm512_reduce_add_epi32(acc);
}
#endif

int mc_scan(int isa, size_t n, const int32_t *p, const int32_t *pi,
            size_t count, const uint64_t *masks, struct mc_cut *out) {
    if (n < 2 || n > 64 || !count || count > SIZE_MAX / sizeof(*out)
        || !masks || !out) return 0;
    int64_t stationary[64];
    if (!mc_step(isa, n, p, pi, stationary)) return 0;
    for (size_t i = 0; i < n; ++i) {
        if (pi[i] <= 0 || stationary[i] != (int64_t)MC_SCALE * pi[i]) return 0;
    }
    int32_t (*leaving)(size_t, const int32_t *, uint64_t) = leaving_scalar;
#if MC_SIMD
    if (isa == MC_AVX2) leaving = leaving_avx2;
    if (isa == MC_AVX512F) leaving = leaving_avx512;
#endif
    const uint64_t full = UINT64_MAX >> (64 - n);
    for (size_t k = 0; k < count; ++k) {
        uint64_t mask = masks[k];
        if (!mask || mask >= full) return 0;
        int64_t mass = 0, flow = 0;
        for (size_t i = 0; i < n; ++i) {
            if ((mask >> i) & 1) {
                mass += pi[i];
                flow += (int64_t)pi[i] * leaving(n, p + n * i, full ^ mask);
            }
        }
        out[k] = (struct mc_cut){flow, mass};
    }
    return 1;
}
