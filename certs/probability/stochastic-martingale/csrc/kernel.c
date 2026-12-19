#include "kernel.h"

#if (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>
#define MC_SIMD 1
#else
#define MC_SIMD 0
#endif

int mc_available(int isa)
{
    switch (isa) {
    case MC_AUTO:
    case MC_SCALAR:
        return 1;
#if MC_SIMD
    case MC_AVX2:
        return !!__builtin_cpu_supports("avx2");
    case MC_AVX512F:
        return !!__builtin_cpu_supports("avx512f");
#endif
    default:
        return 0;
    }
}

int mc_best(void)
{
    if (mc_available(MC_AVX512F))
        return MC_AVX512F;
    return mc_available(MC_AVX2) ? MC_AVX2 : MC_SCALAR;
}

static int valid_shape(size_t n, size_t times)
{
    const size_t limit = PTRDIFF_MAX / sizeof(int64_t);
    return n > 0 && n <= INT64_MAX && n <= limit && times <= limit / n;
}

/*
 * Two limbs let large positive and negative terms cancel in any order.
 * Each leaf contributes at most 2^64 - 1 in magnitude, so the signed high
 * limb fits by the bound on n. Only the unsigned low limb wraps.
 */
struct wide {
    uint64_t low;
    int64_t high;
};

static void add(struct wide *s, int64_t x)
{
    uint64_t old = s->low;
    s->low += (uint64_t)x;
    s->high += (s->low < old) - (x < 0);
}

static void subtract(struct wide *s, int64_t x)
{
    uint64_t old = s->low;
    s->low -= (uint64_t)x;
    s->high += (x < 0) - (s->low > old);
}

static int paths_scalar(size_t first, size_t n, size_t times, int64_t initial,
                        int64_t threshold, const int64_t *step, int64_t *terminal,
                        int64_t *maximum, size_t *hits)
{
    for (size_t i = first; i < n; ++i) {
        int64_t x = initial, peak = x;
        for (size_t t = 0; t < times; ++t) {
            int64_t d = step[t*n + i];
            if ((d > 0 && x > INT64_MAX - d) || (d < 0 && x < INT64_MIN - d))
                return MC_OVERFLOW;
            x += d;
            if (x > peak)
                peak = x;
        }
        terminal[i] = x;
        maximum[i] = peak;
        *hits += peak >= threshold;
    }
    return MC_OK;
}

#if MC_SIMD
/* A signed addition overflows when both operands differ in sign from
 * their sum. Accumulate those sign bits even if a later step cancels. */
__attribute__((target("avx2")))
static int paths_avx2(size_t n, size_t times, int64_t initial, int64_t threshold,
                      const int64_t *step, int64_t *terminal, int64_t *maximum,
                      size_t *hits)
{
    size_t i = 0;
    __m256i limit = _mm256_set1_epi64x(threshold);
    for (; i + 4 <= n; i += 4) {
        __m256i x = _mm256_set1_epi64x(initial), peak = x;
        __m256i bad = _mm256_setzero_si256();
        for (size_t t = 0; t < times; ++t) {
            __m256i d = _mm256_loadu_si256((const __m256i *)(step + t*n + i));
            __m256i y = _mm256_add_epi64(x, d);
            __m256i signs = _mm256_and_si256(_mm256_xor_si256(x, y), _mm256_xor_si256(d, y));
            bad = _mm256_or_si256(bad, signs);
            peak = _mm256_blendv_epi8(peak, y, _mm256_cmpgt_epi64(y, peak));
            x = y;
        }
        if (_mm256_movemask_pd(_mm256_castsi256_pd(bad)))
            return MC_OVERFLOW;
        _mm256_storeu_si256((__m256i *)(terminal + i), x);
        _mm256_storeu_si256((__m256i *)(maximum + i), peak);
        __m256i miss = _mm256_cmpgt_epi64(limit, peak);
        unsigned mask = (unsigned)_mm256_movemask_pd(_mm256_castsi256_pd(miss));
        *hits += 4 - __builtin_popcount(mask);
    }
    return paths_scalar(i, n, times, initial, threshold, step, terminal, maximum, hits);
}

__attribute__((target("avx512f")))
static int paths_avx512(size_t n, size_t times, int64_t initial, int64_t threshold,
                        const int64_t *step, int64_t *terminal, int64_t *maximum,
                        size_t *hits)
{
    size_t i = 0;
    __m512i limit = _mm512_set1_epi64(threshold);
    for (; i + 8 <= n; i += 8) {
        __m512i x = _mm512_set1_epi64(initial), peak = x;
        __m512i bad = _mm512_setzero_si512();
        for (size_t t = 0; t < times; ++t) {
            __m512i d = _mm512_loadu_si512(step + t*n + i);
            __m512i y = _mm512_add_epi64(x, d);
            __m512i signs = _mm512_and_si512(_mm512_xor_si512(x, y), _mm512_xor_si512(d, y));
            bad = _mm512_or_si512(bad, signs);
            peak = _mm512_max_epi64(peak, y);
            x = y;
        }
        if (_mm512_cmplt_epi64_mask(bad, _mm512_setzero_si512()))
            return MC_OVERFLOW;
        _mm512_storeu_si512(terminal + i, x);
        _mm512_storeu_si512(maximum + i, peak);
        *hits += __builtin_popcount(_mm512_cmpge_epi64_mask(peak, limit));
    }
    return paths_scalar(i, n, times, initial, threshold, step, terminal, maximum, hits);
}
#endif

int mc_paths(int isa, size_t n, size_t times, int64_t initial, int64_t threshold,
             const int64_t *step, int64_t *terminal, int64_t *maximum,
             struct mc_stats *stats)
{
    if (!valid_shape(n, times) || (times && !step) || !terminal || !maximum || !stats)
        return MC_ARGUMENT;
    if (!mc_available(isa))
        return MC_UNSUPPORTED;
    if (isa == MC_AUTO)
        isa = mc_best();

    size_t hits = 0;
    int status;
    switch (isa) {
#if MC_SIMD
    case MC_AVX2:
        status = paths_avx2(n, times, initial, threshold, step, terminal, maximum, &hits);
        break;
    case MC_AVX512F:
        status = paths_avx512(n, times, initial, threshold, step, terminal, maximum, &hits);
        break;
#endif
    default:
        status = paths_scalar(0, n, times, initial, threshold, step, terminal, maximum, &hits);
    }
    if (status != MC_OK)
        return status;

    struct wide total = {0, 0};
    for (size_t i = 0; i < n; ++i)
        add(&total, terminal[i]);
    if (total.high == 0 && total.low <= INT64_MAX)
        stats->sum = (int64_t)total.low;
    else if (total.high == -1 && ~total.low <= INT64_MAX)
        stats->sum = -1 - (int64_t)~total.low;
    else
        return MC_OVERFLOW;
    stats->hits = hits;
    return MC_OK;
}

/* Compare each leaf with its left neighbor. Labels stay sorted, and
 * siblings must have the same past, present increment and next drift. */
enum row_fault { BAD_ATOM = 1, BAD_DRIFT = 2 };

static unsigned row_scalar(size_t first, size_t n, const int64_t *atom,
                           const int64_t *parent, const int64_t *past_step,
                           const int64_t *drift)
{
    unsigned flags = 0;
    for (size_t i = first; i < n; ++i) {
        if (atom[i-1] > atom[i])
            flags |= BAD_ATOM;
        if (atom[i-1] == atom[i]) {
            if (parent && (parent[i-1] != parent[i] || past_step[i-1] != past_step[i]))
                flags |= BAD_ATOM;
            if (drift[i-1] != drift[i])
                flags |= BAD_DRIFT;
        }
    }
    return flags;
}

#if MC_SIMD
__attribute__((target("avx2")))
static __m256i adjacent_equal(const int64_t *p)
{
    return _mm256_cmpeq_epi64(_mm256_loadu_si256((const __m256i *)(p - 1)),
                              _mm256_loadu_si256((const __m256i *)p));
}

__attribute__((target("avx2")))
static unsigned row_avx2(size_t n, const int64_t *atom, const int64_t *parent,
                         const int64_t *past_step, const int64_t *drift)
{
    size_t i = 1;
    __m256i invalid = _mm256_setzero_si256(), forged = invalid;
    for (; i + 4 <= n; i += 4) {
        __m256i left = _mm256_loadu_si256((const __m256i *)(atom + i - 1));
        __m256i right = _mm256_loadu_si256((const __m256i *)(atom + i));
        __m256i same = _mm256_cmpeq_epi64(left, right);
        invalid = _mm256_or_si256(invalid, _mm256_cmpgt_epi64(left, right));
        if (parent) {
            __m256i ok = _mm256_and_si256(adjacent_equal(parent+i), adjacent_equal(past_step+i));
            invalid = _mm256_or_si256(invalid, _mm256_andnot_si256(ok, same));
        }
        forged = _mm256_or_si256(forged, _mm256_andnot_si256(adjacent_equal(drift+i), same));
    }
    unsigned flags = row_scalar(i, n, atom, parent, past_step, drift);
    if (_mm256_movemask_epi8(invalid))
        flags |= BAD_ATOM;
    if (_mm256_movemask_epi8(forged))
        flags |= BAD_DRIFT;
    return flags;
}

__attribute__((target("avx512f")))
static __mmask8 adjacent_change(const int64_t *p)
{
    return _mm512_cmpneq_epi64_mask(_mm512_loadu_si512(p - 1), _mm512_loadu_si512(p));
}

__attribute__((target("avx512f")))
static unsigned row_avx512(size_t n, const int64_t *atom, const int64_t *parent,
                           const int64_t *past_step, const int64_t *drift)
{
    size_t i = 1;
    __mmask8 invalid = 0, forged = 0;
    for (; i + 8 <= n; i += 8) {
        __m512i left = _mm512_loadu_si512(atom + i - 1);
        __m512i right = _mm512_loadu_si512(atom + i);
        __mmask8 same = _mm512_cmpeq_epi64_mask(left, right);
        invalid |= _mm512_cmpgt_epi64_mask(left, right);
        if (parent)
            invalid |= same & (adjacent_change(parent+i) | adjacent_change(past_step+i));
        forged |= same & adjacent_change(drift+i);
    }
    unsigned flags = row_scalar(i, n, atom, parent, past_step, drift);
    if (invalid)
        flags |= BAD_ATOM;
    if (forged)
        flags |= BAD_DRIFT;
    return flags;
}
#endif

int mc_drift(int isa, size_t n, size_t times, const int64_t *step,
             const int64_t *atom, const int64_t *drift)
{
    if (!valid_shape(n, times) || (times && (!step || !atom || !drift)))
        return MC_ARGUMENT;
    if (!mc_available(isa))
        return MC_UNSUPPORTED;
    if (isa == MC_AUTO)
        isa = mc_best();
    if (times && atom[0] != atom[n-1])
        return MC_FILTRATION;

    for (size_t t = 0; t < times; ++t) {
        const int64_t *a = atom + t*n, *d = drift + t*n, *x = step + t*n;
        const int64_t *parent = t ? a - n : NULL, *past = t ? x - n : NULL;
        unsigned flags;
        switch (isa) {
#if MC_SIMD
        case MC_AVX2:
            flags = row_avx2(n, a, parent, past, d);
            break;
        case MC_AVX512F:
            flags = row_avx512(n, a, parent, past, d);
            break;
#endif
        default:
            flags = row_scalar(1, n, a, parent, past, d);
        }
        if (flags & BAD_ATOM)
            return MC_FILTRATION;
        if (flags & BAD_DRIFT)
            return MC_UNPREDICTABLE;

        struct wide residual = {0, 0};
        for (size_t i = 0; i < n; ++i) {
            add(&residual, x[i]);
            subtract(&residual, d[i]);
            if ((i + 1 == n || a[i] != a[i+1]) && (residual.high || residual.low))
                return MC_CONDITIONAL;
        }
    }
    return MC_OK;
}
