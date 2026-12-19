#include "kernels.h"
#include <stdbool.h>

#if defined(__x86_64__) && !defined(SDP_SCALAR_ONLY) && defined(__GNUC__)
#define SIMD 1
#include <immintrin.h>
#else
#define SIMD 0
#endif

typedef int64_t matrix[SDP_ORDER][SDP_ORDER];

/* Each signed 64 x 64 product lies in [-2^126 + 2^63, 2^126].
 * Their difference fits signed 128 bits. Bareiss divisions are exact
 * by the determinant identity, and the previous pivot is always nonzero. */
static bool update(int64_t *entry, int64_t pivot, int64_t left,
                   int64_t right, int64_t previous)
{
    __int128 num = (__int128)*entry * pivot - (__int128)left * right;
    __int128 value = num / previous;
    if (value > INT64_MAX || value < INT64_MIN)
        return false;
    *entry = (int64_t)value;
    return true;
}

/* A zero pivot can precede a nonzero leading determinant. Recompute
 * such prefixes with row exchanges once indefiniteness is known. */
static bool prefix_det(const int64_t *input, size_t stride, unsigned n,
                       unsigned order, int64_t *det)
{
    matrix a;
    for (unsigned i = 0; i < order; ++i)
        for (unsigned j = 0; j < order; ++j)
            a[i][j] = input[(i*n+j)*stride];

    int64_t prev = 1;
    bool negate = false;
    for (unsigned k = 0; k < order; ++k) {
        unsigned r = k;
        while (r < order && a[r][k] == 0)
            ++r;
        if (r == order) {
            *det = 0;
            return true;
        }
        if (r != k) {
            negate = !negate;
            for (unsigned j = k; j < order; ++j) {
                int64_t tmp = a[k][j];
                a[k][j] = a[r][j];
                a[r][j] = tmp;
            }
        }
        for (unsigned i = k+1; i < order; ++i)
            for (unsigned j = k+1; j < order; ++j)
                if (!update(&a[i][j], a[k][k], a[i][k], a[k][j], prev))
                    return false;
        prev = a[k][k];
    }
    if (negate && prev == INT64_MIN)
        return false;
    *det = negate ? -prev : prev;
    return true;
}

/* Use a symmetric Bareiss pass to decide PSD and emit all leading
 * minors. After dropping a zero residual row, leading determinants
 * stay zero, but the remaining Schur complement still needs checking. */
static bool screen(const int64_t *input, size_t stride, unsigned n,
                   const int64_t *second, unsigned lanes, int64_t *output)
{
    matrix a;
    bool dropped = false, psd = true;
    int64_t prev = 1;
    unsigned start = 0;
    if (input[0] != 0) {
        output[0] = prev = input[0];
        psd = prev > 0;
        start = 1;
    }
    for (unsigned i = start; i < n; ++i)
        for (unsigned j = start; j <= i; ++j)
            a[i][j] = start ? second[(i*n+j)*lanes] : input[(i*n+j)*stride];

    for (unsigned k = start; k < n; ++k) {
        int64_t pivot = a[k][k];
        output[k*stride] = dropped ? 0 : pivot;
        if (pivot == 0) {
            for (unsigned i = k+1; i < n; ++i) {
                if (a[i][k] == 0)
                    continue;
                /* A negative 2 by 2 minor of the residual. */
                output[n*stride] = 0;
                for (unsigned j = k+1; j < n; ++j) {
                    output[j*stride] = 0;
                    if (!dropped && !prefix_det(input, stride, n, j+1, output+j*stride))
                        return false;
                }
                return true;
            }
            dropped = true;
            continue;
        }
        if (pivot < 0)
            psd = false;
        for (unsigned i = k+1; i < n; ++i)
            for (unsigned j = k+1; j <= i; ++j)
                if (!update(&a[i][j], pivot, a[i][k], a[j][k], prev))
                    return false;
        prev = pivot;
    }
    output[n*stride] = psd;
    return true;
}

#define BLOCK scalar_block
#define TARGET
#define LANES 1
#define V int64_t
#define LOAD(p) (*(p))
#define STORE(p,x) (*(p) = (x))
#define ZERO() INT64_C(0)
#define MUL(a,b) ((a)*(b))
#define ADD(a,b) ((a)+(b))
#define SUB(a,b) ((a)-(b))
#include "kernels.inc"

#if SIMD
#define BLOCK avx2_block
#define TARGET __attribute__((target("avx2")))
#define LANES 4
#define V __m256i
#define LOAD(p) _mm256_loadu_si256((const __m256i_u *)(p))
#define STORE(p,x) _mm256_storeu_si256((__m256i_u *)(p), (x))
#define ZERO _mm256_setzero_si256
#define MUL _mm256_mul_epi32
#define ADD _mm256_add_epi64
#define SUB _mm256_sub_epi64
#include "kernels.inc"

#define BLOCK avx512_block
#define TARGET __attribute__((target("avx512f")))
#define LANES 8
#define V __m512i
#define LOAD _mm512_loadu_si512
#define STORE _mm512_storeu_si512
#define ZERO _mm512_setzero_si512
#define MUL _mm512_mul_epi32
#define ADD _mm512_add_epi64
#define SUB _mm512_sub_epi64
#include "kernels.inc"
#endif

int sdp_supported(int isa)
{
#if SIMD
    if (isa == SDP_AVX2)
        return !!__builtin_cpu_supports("avx2");
    if (isa == SDP_AVX512F)
        return !!__builtin_cpu_supports("avx512f");
#endif
    return isa == SDP_SCALAR || isa == SDP_AUTO;
}

int sdp_batch(int isa, unsigned n, size_t count,
              const int64_t *input, int64_t *output)
{
    if (!input || !output || !n || n > SDP_ORDER || !count ||
        count > SIZE_MAX / sizeof(int64_t) / (4*n*n + 2*n + 3))
        return SDP_BAD_ARGUMENT;
    if (isa == SDP_AUTO) {
        isa = sdp_supported(SDP_AVX512F) ? SDP_AVX512F :
              sdp_supported(SDP_AVX2) ? SDP_AVX2 : SDP_SCALAR;
    }
    if (!sdp_supported(isa))
        return SDP_UNAVAILABLE;
    for (size_t i = 0; i < 4*n*n*count; ++i)
        if (input[i] < -SDP_LIMIT || input[i] > SDP_LIMIT)
            return SDP_RANGE;
    for (unsigned m = 0; m < 3; ++m)
        for (unsigned i = 0; i < n; ++i)
            for (unsigned j = 0; j < i; ++j)
                for (size_t b = 0; b < count; ++b)
                    if (input[(m*n*n+i*n+j)*count+b] != input[(m*n*n+j*n+i)*count+b])
                        return SDP_ASYMMETRIC;

    size_t b = 0;
#if SIMD
    if (isa == SDP_AVX512F) {
        for (; b+8 <= count; b += 8)
            if (!avx512_block(input+b, output+b, count, n))
                return SDP_OVERFLOW;
    } else if (isa == SDP_AVX2) {
        for (; b+4 <= count; b += 4)
            if (!avx2_block(input+b, output+b, count, n))
                return SDP_OVERFLOW;
    }
#endif
    for (; b < count; ++b)
        if (!scalar_block(input+b, output+b, count, n))
            return SDP_OVERFLOW;
    return SDP_OK;
}
