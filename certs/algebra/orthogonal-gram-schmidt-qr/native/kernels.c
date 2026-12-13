#include "kernels.h"

/*
 * Precondition checked by the caller: component magnitudes at most VMAX,
 * XMAX and QMAX respectively, with v nonzero. Every product in the kernels
 * has signed 32-bit factors, including d <= 129032 and |2(v.x)| <= 16646144.
 * The SIMD multiplies read the low signed 32 bits of each 64-bit lane and
 * produce a full signed 64-bit product. Doubling uses 64-bit addition.
 * |y_i| <= 3*129032*8192, |Gram_ij| <= 2^51, |projection_i| <= 2^40.
 * The first fixture has y[0] = 2642575360, exceeding INT32_MAX.
 */

static void reflect_one(const Inputs *a, Outputs *b, size_t k)
{
    int64_t d = 0, t = 0;
    for (int r = 0; r < DIM; ++r) {
        d += a->v[r][k] * a->v[r][k];
        t += a->v[r][k] * a->x[r][k];
    }
    for (int r = 0; r < DIM; ++r)
        b->y[r][k] = d * a->x[r][k] - 2 * t * a->v[r][k];
}

static void gram_one(const Inputs *a, Outputs *b, size_t k)
{
    for (int i = 0; i < COLS; ++i) {
        for (int j = i; j < COLS; ++j) {
            int64_t s = 0;
            for (int r = 0; r < DIM; ++r)
                s += a->q[i][r][k] * a->q[j][r][k];
            b->gram[i][j][k] = s;
            if (j != i)
                b->gram[j][i][k] = s;
        }
    }
}

static void project_one(const Inputs *a, Outputs *b, size_t k)
{
    for (int i = 0; i < COLS; ++i) {
        int64_t s = 0;
        for (int r = 0; r < DIM; ++r)
            s += a->q[i][r][k] * a->x[r][k];
        b->projection[i][k] = s;
    }
}

static void reflect_scalar(const Inputs *a, Outputs *b, size_t n)
{
    for (size_t k = 0; k < n; ++k)
        reflect_one(a, b, k);
}

static void gram_scalar(const Inputs *a, Outputs *b, size_t n)
{
    for (size_t k = 0; k < n; ++k)
        gram_one(a, b, k);
}

static void project_scalar(const Inputs *a, Outputs *b, size_t n)
{
    for (size_t k = 0; k < n; ++k)
        project_one(a, b, k);
}

static const Backend scalar = {
    "scalar", { reflect_scalar, gram_scalar, project_scalar }
};

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>

#define TARGET __attribute__((target("avx2")))
#define FN(name) name##_avx2
#define VEC __m256i
#define ZERO _mm256_setzero_si256
#define LOAD(p) _mm256_loadu_si256((const __m256i *)(p))
#define STORE(p, v) _mm256_storeu_si256((__m256i *)(p), v)
#define ADD _mm256_add_epi64
#define SUB _mm256_sub_epi64
#define MUL _mm256_mul_epi32
#include "vector.h"

#define TARGET __attribute__((target("avx512f")))
#define FN(name) name##_avx512f
#define VEC __m512i
#define ZERO _mm512_setzero_si512
#define LOAD _mm512_loadu_si512
#define STORE _mm512_storeu_si512
#define ADD _mm512_add_epi64
#define SUB _mm512_sub_epi64
#define MUL _mm512_mul_epi32
#include "vector.h"

static const Backend avx2 = {
    "AVX2", { reflect_avx2, gram_avx2, project_avx2 }
};
static const Backend avx512f = {
    "AVX-512F", { reflect_avx512f, gram_avx512f, project_avx512f }
};
#endif

size_t dispatch(const Backend *active[MAX_BACKENDS])
{
    size_t count = 0;
    active[count++] = &scalar;
#if defined(__x86_64__) || defined(__i386__)
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        active[count++] = &avx2;
    if (__builtin_cpu_supports("avx512f"))
        active[count++] = &avx512f;
#endif
    return count;
}
