#include "kernels.h"

static void path_one(uint64_t bits, unsigned length, Paths *out, size_t i)
{
    int64_t h = 0, low = 0, below = 0, peaks = 0, previous = 0;
    for (unsigned j = 0; j < length; ++j) {
        int64_t up = bits & 1;
        bits >>= 1;
        peaks += previous && !up;
        previous = up;
        h += 2 * up - 1;
        if (h < low)
            low = h;
        below += h < up;  /* lower endpoint is new height minus up */
    }
    out->low[i] = low;
    out->height[i] = h;
    out->below[i] = below;
    out->peaks[i] = peaks;
}

static void paths_scalar(const uint64_t *words, size_t count, unsigned length, Paths *out)
{
    for (size_t i = 0; i < count; ++i)
        path_one(words[i], length, out, i);
}

static void sum_one(const Inputs *in, size_t n, Sums *out)
{
    const int64_t *c = in->cat + PAD;
    int64_t segner = 0, motzkin = 0;
    for (size_t k = 0; k <= n; ++k)
        segner += c[k] * c[n - k];
    for (size_t k = 0; 2 * k <= n; ++k)
        motzkin += c[k] * in->choose[k][n];
    out->segner[n] = segner;
    out->motzkin[n] = motzkin;
}

static void sums_scalar(const Inputs *in, size_t count, Sums *out)
{
    for (size_t n = 0; n < count; ++n)
        sum_one(in, n, out);
}

static const Engine scalar = {"scalar", paths_scalar, sums_scalar};

#if (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>

#define AVX2 __attribute__((target("avx2")))
#define AVX512F __attribute__((target("avx512f")))

AVX2 static void paths256(const uint64_t *words, size_t count, unsigned length, Paths *out)
{
    const __m256i zero = _mm256_setzero_si256(), one = _mm256_set1_epi64x(1);
    size_t i = 0;
    for (; i + 4 <= count; i += 4) {
        __m256i bits = _mm256_loadu_si256((const __m256i *)(words + i));
        __m256i h = zero, low = zero, below = zero, peaks = zero, prev = zero;
        for (unsigned j = 0; j < length; ++j) {
            __m256i up = _mm256_and_si256(bits, one);
            bits = _mm256_srli_epi64(bits, 1);
            peaks = _mm256_add_epi64(peaks, _mm256_andnot_si256(up, prev));
            prev = up;
            h = _mm256_add_epi64(h, _mm256_sub_epi64(_mm256_add_epi64(up, up), one));
            low = _mm256_blendv_epi8(low, h, _mm256_cmpgt_epi64(low, h));
            below = _mm256_sub_epi64(below, _mm256_cmpgt_epi64(up, h));
        }
        _mm256_storeu_si256((__m256i *)(out->low + i), low);
        _mm256_storeu_si256((__m256i *)(out->height + i), h);
        _mm256_storeu_si256((__m256i *)(out->below + i), below);
        _mm256_storeu_si256((__m256i *)(out->peaks + i), peaks);
    }
    for (; i < count; ++i)
        path_one(words[i], length, out, i);
}

AVX512F static void paths512(const uint64_t *words, size_t count, unsigned length, Paths *out)
{
    const __m512i zero = _mm512_setzero_si512(), one = _mm512_set1_epi64(1);
    size_t i = 0;
    for (; i + 8 <= count; i += 8) {
        __m512i bits = _mm512_loadu_si512(words + i);
        __m512i h = zero, low = zero, below = zero, peaks = zero;
        __mmask8 prev = 0;
        for (unsigned j = 0; j < length; ++j) {
            __mmask8 up = _mm512_test_epi64_mask(bits, one);
            bits = _mm512_srli_epi64(bits, 1);
            peaks = _mm512_mask_add_epi64(peaks, prev & ~up, peaks, one);
            prev = up;
            __m512i next = _mm512_mask_add_epi64(_mm512_sub_epi64(h, one), up, h, one);
            __mmask8 negative = _mm512_cmplt_epi64_mask(_mm512_min_epi64(h, next), zero);
            below = _mm512_mask_add_epi64(below, negative, below, one);
            h = next;
            low = _mm512_min_epi64(low, h);
        }
        _mm512_storeu_si512(out->low + i, low);
        _mm512_storeu_si512(out->height + i, h);
        _mm512_storeu_si512(out->below + i, below);
        _mm512_storeu_si512(out->peaks + i, peaks);
    }
    for (; i < count; ++i)
        path_one(words[i], length, out, i);
}

/* Multiply unsigned 32-bit limbs. The result is lo*lo plus the cross
   terms shifted by 32. A high*high contribution would exceed the proven
   bound C[32] = 55534064877048198 on each Segner term. */
AVX2 static inline __m256i product256(__m256i a, __m256i b)
{
    __m256i cross = _mm256_add_epi64(_mm256_mul_epu32(_mm256_srli_epi64(a, 32), b),
                                      _mm256_mul_epu32(a, _mm256_srli_epi64(b, 32)));
    return _mm256_add_epi64(_mm256_mul_epu32(a, b), _mm256_slli_epi64(cross, 32));
}

AVX512F static inline __m512i product512(__m512i a, __m512i b)
{
    __m512i cross = _mm512_add_epi64(_mm512_mul_epu32(_mm512_srli_epi64(a, 32), b),
                                      _mm512_mul_epu32(a, _mm512_srli_epi64(b, 32)));
    return _mm512_add_epi64(_mm512_mul_epu32(a, b), _mm512_slli_epi64(cross, 32));
}

/* Each lane computes a different n, with zero terms beyond that lane's
   support. In the Motzkin sum C[k] <= C[15] and binom(n,2k) <= binom(31,16),
   so both factors fit in 32 bits, with a 64-bit product and accumulator. */
AVX2 static void sums256(const Inputs *in, size_t count, Sums *out)
{
    const int64_t *c = in->cat + PAD;
    size_t i = 0;
    for (; i + 4 <= count; i += 4) {
        __m256i s = _mm256_setzero_si256(), m = _mm256_setzero_si256();
        for (size_t k = 0; k < i + 4; ++k) {
            __m256i a = _mm256_set1_epi64x(c[k]);
            __m256i b = _mm256_loadu_si256((const __m256i *)(c + i - k));
            s = _mm256_add_epi64(s, product256(a, b));
        }
        for (size_t k = 0; 2 * k < i + 4; ++k) {
            __m256i a = _mm256_set1_epi64x(c[k]);
            __m256i b = _mm256_loadu_si256((const __m256i *)(in->choose[k] + i));
            m = _mm256_add_epi64(m, _mm256_mul_epu32(a, b));
        }
        _mm256_storeu_si256((__m256i *)(out->segner + i), s);
        _mm256_storeu_si256((__m256i *)(out->motzkin + i), m);
    }
    for (; i < count; ++i)
        sum_one(in, i, out);
}

AVX512F static void sums512(const Inputs *in, size_t count, Sums *out)
{
    const int64_t *c = in->cat + PAD;
    size_t i = 0;
    for (; i + 8 <= count; i += 8) {
        __m512i s = _mm512_setzero_si512(), m = _mm512_setzero_si512();
        for (size_t k = 0; k < i + 8; ++k) {
            __m512i a = _mm512_set1_epi64(c[k]);
            __m512i b = _mm512_loadu_si512(c + i - k);
            s = _mm512_add_epi64(s, product512(a, b));
        }
        for (size_t k = 0; 2 * k < i + 8; ++k) {
            __m512i a = _mm512_set1_epi64(c[k]);
            __m512i b = _mm512_loadu_si512(in->choose[k] + i);
            m = _mm512_add_epi64(m, _mm512_mul_epu32(a, b));
        }
        _mm512_storeu_si512(out->segner + i, s);
        _mm512_storeu_si512(out->motzkin + i, m);
    }
    for (; i < count; ++i)
        sum_one(in, i, out);
}

static const Engine avx2 = {"avx2", paths256, sums256};
static const Engine avx512f = {"avx512f", paths512, sums512};
#endif

size_t available(const Engine *engines[MAX_ENGINES])
{
    size_t n = 0;
    engines[n++] = &scalar;
#if (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__))
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        engines[n++] = &avx2;
    if (__builtin_cpu_supports("avx512f"))
        engines[n++] = &avx512f;
#endif
    return n;
}

const Engine *dispatch(void)
{
    const Engine *engines[MAX_ENGINES];
    size_t count = available(engines);
    return engines[count - 1];
}
