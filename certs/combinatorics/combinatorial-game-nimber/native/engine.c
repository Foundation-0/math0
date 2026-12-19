#include "engine.h"

static void scalar_nim(size_t n, size_t k, const struct positions *p, struct moves *m)
{
    for (size_t i = 0; i < n; ++i) {
        word sum = 0;
        for (size_t j = 0; j < k; ++j)
            sum ^= p->heap[j][i];
        size_t index = k;
        word value = 0;
        if (sum != 0) {
            for (size_t j = 0; j < k; ++j) {
                word x = p->heap[j][i];
                if ((x ^ sum) < x) {
                    index = j;
                    value = x ^ sum;
                    break;
                }
            }
        }
        word post = 0;
        for (size_t j = 0; j < k; ++j)
            post ^= j == index ? value : p->heap[j][i];
        m->sum[i] = sum;
        m->index[i] = index;
        m->value[i] = value;
        m->post[i] = post;
    }
}

static void scalar_mex(size_t n, const word *mask, word *out)
{
    for (size_t i = 0; i < n; ++i) {
        word missing = ~mask[i];
        out[i] = missing == 0 ? 64 : (word)__builtin_ctzll(missing);
    }
}

static const struct engine scalar = {"scalar", scalar_nim, scalar_mex};

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>

#define AVX2 __attribute__((target("avx2")))
#define AVX512 __attribute__((target("avx512f")))

static AVX2 __m256i load4(const word *x)
{
    return _mm256_loadu_si256((const __m256i_u *)x);
}

static AVX2 void store4(word *x, __m256i v)
{
    _mm256_storeu_si256((__m256i_u *)x, v);
}

static AVX2 void nim4(size_t n, size_t k, const struct positions *p, struct moves *m)
{
    /* Peel a short prefix. Each vector lane owns a complete position. */
    scalar_nim(n % 4, k, p, m);
    const __m256i sign = _mm256_set1_epi64x(INT64_MIN);
    for (size_t i = n % 4; i < n; i += 4) {
        __m256i sum = _mm256_setzero_si256();
        for (size_t j = 0; j < k; ++j)
            sum = _mm256_xor_si256(sum, load4(&p->heap[j][i]));
        __m256i index = _mm256_set1_epi64x((long long)k);
        __m256i value = _mm256_setzero_si256();
        /* Descend so the lowest matching index overwrites all later matches.
           Flipping bit 63 maps unsigned order to signed order. */
        for (size_t j = k; j-- > 0;) {
            __m256i x = load4(&p->heap[j][i]);
            __m256i y = _mm256_xor_si256(x, sum);
            __m256i take = _mm256_cmpgt_epi64(_mm256_xor_si256(x, sign),
                                              _mm256_xor_si256(y, sign));
            index = _mm256_blendv_epi8(index, _mm256_set1_epi64x((long long)j), take);
            value = _mm256_blendv_epi8(value, y, take);
        }
        __m256i post = _mm256_setzero_si256();
        for (size_t j = 0; j < k; ++j) {
            __m256i replace = _mm256_cmpeq_epi64(index, _mm256_set1_epi64x((long long)j));
            __m256i x = _mm256_blendv_epi8(load4(&p->heap[j][i]), value, replace);
            post = _mm256_xor_si256(post, x);
        }
        store4(&m->sum[i], sum);
        store4(&m->index[i], index);
        store4(&m->value[i], value);
        store4(&m->post[i], post);
    }
}

static AVX512 void nim8(size_t n, size_t k, const struct positions *p, struct moves *m)
{
    scalar_nim(n % 8, k, p, m);
    for (size_t i = n % 8; i < n; i += 8) {
        __m512i sum = _mm512_setzero_si512();
        for (size_t j = 0; j < k; ++j)
            sum = _mm512_xor_si512(sum, _mm512_loadu_si512(&p->heap[j][i]));
        __m512i index = _mm512_set1_epi64((long long)k);
        __m512i value = _mm512_setzero_si512();
        for (size_t j = k; j-- > 0;) {
            __m512i x = _mm512_loadu_si512(&p->heap[j][i]);
            __m512i y = _mm512_xor_si512(x, sum);
            __mmask8 take = _mm512_cmplt_epu64_mask(y, x);
            index = _mm512_mask_set1_epi64(index, take, (long long)j);
            value = _mm512_mask_mov_epi64(value, take, y);
        }
        __m512i post = _mm512_setzero_si512();
        for (size_t j = 0; j < k; ++j) {
            __mmask8 keep = _mm512_cmpneq_epi64_mask(index, _mm512_set1_epi64((long long)j));
            __m512i x = _mm512_mask_loadu_epi64(value, keep, &p->heap[j][i]);
            post = _mm512_xor_si512(post, x);
        }
        _mm512_storeu_si512(&m->sum[i], sum);
        _mm512_storeu_si512(&m->index[i], index);
        _mm512_storeu_si512(&m->value[i], value);
        _mm512_storeu_si512(&m->post[i], post);
    }
}

/* x & ~(x+1) retains just the low run of ones, including all 64 at wrap.
   AVX2 counts nibbles by lookup, then sums eight bytes per lane. */
static AVX2 void mex4(size_t n, const word *mask, word *out)
{
    scalar_mex(n % 4, mask, out);
    const __m256i counts = _mm256_broadcastsi128_si256(
        _mm_setr_epi8(0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4));
    const __m256i nibble = _mm256_set1_epi8(15);
    for (size_t i = n % 4; i < n; i += 4) {
        __m256i x = load4(mask + i);
        x = _mm256_andnot_si256(_mm256_add_epi64(x, _mm256_set1_epi64x(1)), x);
        __m256i lo = _mm256_shuffle_epi8(counts, _mm256_and_si256(x, nibble));
        __m256i hi = _mm256_shuffle_epi8(counts, _mm256_and_si256(_mm256_srli_epi16(x, 4), nibble));
        store4(out + i, _mm256_sad_epu8(_mm256_add_epi8(lo, hi), _mm256_setzero_si256()));
    }
}

/* Fold the isolated first zero bit into the low half. The de Bruijn
   lookup inverts j -> ((2^j * 0x077cb531) >> 27) & 31 for j in [0,31].
   The permutation reads those five bits, keeping only even 32-bit outputs.
   A zero isolated bit means saturation. */
static AVX512 void mex8(size_t n, const word *mask, word *out)
{
    scalar_mex(n % 8, mask, out);
    const __m512i lo = _mm512_setr_epi32(
        0, 1, 28, 2, 29, 14, 24, 3, 30, 22, 20, 15, 25, 17, 4, 8);
    const __m512i hi = _mm512_setr_epi32(
        31, 27, 13, 23, 21, 19, 16, 7, 26, 12, 18, 6, 11, 5, 10, 9);
    for (size_t i = n % 8; i < n; i += 8) {
        __m512i x = _mm512_loadu_si512(mask + i);
        __m512i bit = _mm512_andnot_si512(x, _mm512_add_epi64(x, _mm512_set1_epi64(1)));
        __m512i fold = _mm512_or_si512(bit, _mm512_srli_epi64(bit, 32));
        __m512i hash = _mm512_mul_epu32(fold, _mm512_set1_epi32(0x077cb531));
        __m512i index = _mm512_srli_epi64(hash, 27);
        __m512i j = _mm512_maskz_permutex2var_epi32(0x5555, lo, index, hi);
        __mmask8 high = _mm512_cmpgt_epu64_mask(bit, _mm512_set1_epi64(UINT32_MAX));
        j = _mm512_mask_add_epi64(j, high, j, _mm512_set1_epi64(32));
        __mmask8 full = _mm512_cmpeq_epi64_mask(bit, _mm512_setzero_si512());
        _mm512_storeu_si512(out + i, _mm512_mask_set1_epi64(j, full, 64));
    }
}

static const struct engine avx2 = {"AVX2", nim4, mex4};
static const struct engine avx512 = {"AVX-512F", nim8, mex8};
#endif

size_t detect(const struct engine *list[ENGINES])
{
    size_t n = 0;
    list[n++] = &scalar;
#if defined(__x86_64__) || defined(__i386__)
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        list[n++] = &avx2;
    if (__builtin_cpu_supports("avx512f"))
        list[n++] = &avx512;
#endif
    return n;
}
