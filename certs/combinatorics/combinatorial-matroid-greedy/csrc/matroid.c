#include "matroid.h"

#if !defined(MG_SCALAR_ONLY) && (defined(__x86_64__) || defined(__i386__)) && \
    (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>
#define MG_X86 1
#else
#define MG_X86 0
#endif

int mg_supported(int isa)
{
    switch (isa) {
    case MG_AUTO:
    case MG_SCALAR:
        return 1;
#if MG_X86
    case MG_AVX2:
        return !!__builtin_cpu_supports("avx2");
    case MG_AVX512F:
        return !!__builtin_cpu_supports("avx512f");
#endif
    default:
        return 0;
    }
}

int mg_best(void)
{
    if (mg_supported(MG_AVX512F))
        return MG_AVX512F;
    return mg_supported(MG_AVX2) ? MG_AVX2 : MG_SCALAR;
}

static int prepare(int isa, size_t batch, uint32_t n, const int32_t *weights,
                   uint32_t *ranks, uint32_t *bases, uint32_t *order)
{
    if (isa < MG_AUTO || isa > MG_AVX512F || n > 32 ||
        batch > SIZE_MAX / (32 * sizeof(uint32_t)))
        return MG_INVALID;
    if (batch && (!ranks || !bases || (n && !weights)))
        return MG_INVALID;
    if (!mg_supported(isa))
        return MG_UNAVAILABLE;
    if (batch == 0)
        return MG_OK;

    /* Stable insertion sort avoids overflow at the signed extremes. */
    for (uint32_t i = 0; i < n; ++i) {
        uint32_t j = i;
        while (j && weights[order[j - 1]] < weights[i]) {
            order[j] = order[j - 1];
            --j;
        }
        order[j] = i;
    }
    return MG_OK;
}

static uint32_t top_bit(uint32_t x)
{
#if (defined(__GNUC__) || defined(__clang__)) && __SIZEOF_INT__ == 4
    return 31u - (uint32_t)__builtin_clz(x);
#else
    uint32_t k = 0;
    while ((x >>= 1) != 0)
        ++k;
    return k;
#endif
}

static uint32_t find(uint32_t *parent, uint32_t v)
{
    while (v != parent[v]) {
        parent[v] = parent[parent[v]];
        v = parent[v];
    }
    return v;
}

#if MG_X86
#define TARGET __attribute__((target("avx2")))
#define LANES 8
#define LINEAR linear8
#define GRAPHIC graphic8
#define VEC __m256i
#define MASK __m256i
#define ZERO() _mm256_setzero_si256()
#define LOAD(p) _mm256_loadu_si256((const __m256i_u *)(p))
#define STORE(p, x) _mm256_storeu_si256((__m256i_u *)(p), x)
#define MINIMUM _mm256_min_epu32
#define XOR _mm256_xor_si256
#define DIFFERENT(a, b) _mm256_xor_si256(_mm256_cmpeq_epi32(a, b), _mm256_set1_epi32(-1))
#define INCREMENT(x, mask) _mm256_sub_epi32(x, mask)
#define INSERT(x, mask, e) \
    _mm256_or_si256(x, _mm256_and_si256(mask, _mm256_set1_epi32((int)(UINT32_C(1) << (e)))))
#define MERGE(x, a, b) _mm256_blendv_epi8(x, b, _mm256_cmpeq_epi32(x, a))
#include "simd.inc"

#define TARGET __attribute__((target("avx512f")))
#define LANES 16
#define LINEAR linear16
#define GRAPHIC graphic16
#define VEC __m512i
#define MASK __mmask16
#define ZERO() _mm512_setzero_si512()
#define LOAD _mm512_loadu_si512
#define STORE _mm512_storeu_si512
#define MINIMUM _mm512_min_epu32
#define XOR _mm512_xor_si512
#define DIFFERENT _mm512_cmpneq_epi32_mask
#define INCREMENT(x, mask) _mm512_mask_add_epi32(x, mask, x, _mm512_set1_epi32(1))
#define INSERT(x, mask, e) \
    _mm512_mask_or_epi32(x, mask, x, _mm512_set1_epi32((int)(UINT32_C(1) << (e))))
#define MERGE(x, a, b) _mm512_mask_mov_epi32(x, _mm512_cmpeq_epi32_mask(x, a), b)
#include "simd.inc"
#endif

int mg_linear(int isa, size_t batch, uint32_t n, const uint32_t *columns,
              const int32_t *weights, uint32_t *ranks, uint32_t *bases)
{
    uint32_t order[32];
    if (batch && n && !columns)
        return MG_INVALID;
    int status = prepare(isa, batch, n, weights, ranks, bases, order);
    if (status != MG_OK || batch == 0)
        return status;

    size_t i = 0;
#if MG_X86
    if (isa == MG_AUTO)
        isa = mg_best();
    if (isa == MG_AVX512F)
        i = linear16(batch, n, columns, order, ranks, bases);
    else if (isa == MG_AVX2)
        i = linear8(batch, n, columns, order, ranks, bases);
#endif
    for (; i < batch; ++i) {
        uint32_t pivot[32] = {0}, rank = 0, basis = 0;
        for (uint32_t j = 0; j < n; ++j) {
            uint32_t e = order[j], x = columns[e * batch + i];
            while (x) {
                uint32_t k = top_bit(x);
                if (!pivot[k]) {
                    pivot[k] = x;
                    ++rank;
                    basis |= UINT32_C(1) << e;
                    break;
                }
                x ^= pivot[k];
            }
        }
        ranks[i] = rank;
        bases[i] = basis;
    }
    return MG_OK;
}

int mg_graphic(int isa, size_t batch, uint32_t n, uint32_t vertices,
               const uint32_t *u, const uint32_t *v, const int32_t *weights,
               uint32_t *ranks, uint32_t *bases)
{
    uint32_t order[32];
    if (vertices == 0 || vertices > 32 || (batch && n && (!u || !v)))
        return MG_INVALID;
    int status = prepare(isa, batch, n, weights, ranks, bases, order);
    if (status != MG_OK || batch == 0)
        return status;

    for (size_t j = 0; j < n * batch; ++j)
        if (u[j] >= vertices || v[j] >= vertices)
            return MG_INVALID;

    size_t i = 0;
#if MG_X86
    if (isa == MG_AUTO)
        isa = mg_best();
    if (isa == MG_AVX512F)
        i = graphic16(batch, n, u, v, order, ranks, bases);
    else if (isa == MG_AVX2)
        i = graphic8(batch, n, u, v, order, ranks, bases);
#endif
    for (; i < batch; ++i) {
        uint32_t parent[32], rank = 0, basis = 0;
        for (uint32_t k = 0; k < vertices; ++k)
            parent[k] = k;
        for (uint32_t j = 0; j < n; ++j) {
            uint32_t e = order[j];
            size_t pos = e * batch + i;
            uint32_t a = find(parent, u[pos]), b = find(parent, v[pos]);
            if (a != b) {
                parent[a] = b;
                ++rank;
                basis |= UINT32_C(1) << e;
            }
        }
        ranks[i] = rank;
        bases[i] = basis;
    }
    return MG_OK;
}
