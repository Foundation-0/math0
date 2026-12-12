#include "stencil.h"

#if !defined(STENCIL_PORTABLE) && (defined(__x86_64__) || defined(__i386__)) && \
    (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>
#define HAVE_X86 1
#else
#define HAVE_X86 0
#endif

/* Unit mesh. The largest absolute row sum of numerator weights is 40.
 * Every product and partial sum fits in signed 64 bits for all int32 inputs. */
struct coefficients {
    int center, west, east, north, south, diagonal, scale;
};

static const struct coefficients table[] = {
    [LAPLACE5]  = { -4,  1,  1,  1,  1, 0,  1 },
    [LAPLACE9]  = {-20,  4,  4,  4,  4, 1,  6 },
    [HELMHOLTZ] = { 11, -2, -2, -2, -2, 0,  2 },
    [HEAT]      = {  4,  1,  1,  1,  1, 0,  8 },
    [ADVDIFF]   = {  8,  3,  1,  1,  3, 0, 16 }
};

int stencil_supported(int path)
{
    if (path == AUTO || path == SCALAR)
        return 1;
#if HAVE_X86
    if (path == AVX2)
        return !!__builtin_cpu_supports("avx2");
    if (path == AVX512F)
        return !!__builtin_cpu_supports("avx512f");
#endif
    return 0;
}

static inline int64_t sample(const int32_t *input, ptrdiff_t rows, ptrdiff_t cols,
                             ptrdiff_t y, ptrdiff_t x, int boundary)
{
    if (y < 0 || y >= rows || x < 0 || x >= cols) {
        if (boundary == DIRICHLET)
            return 0;
        if (y < 0)
            y = boundary == PERIODIC ? rows - 1 : 0;
        if (y >= rows)
            y = boundary == PERIODIC ? 0 : rows - 1;
        if (x < 0)
            x = boundary == PERIODIC ? cols - 1 : 0;
        if (x >= cols)
            x = boundary == PERIODIC ? 0 : cols - 1;
    }
    return input[y * cols + x];
}

static int64_t edge(const int32_t *input, ptrdiff_t rows, ptrdiff_t cols,
                    ptrdiff_t y, ptrdiff_t x, int boundary, struct coefficients k)
{
#define POINT(dy, dx) sample(input, rows, cols, y + (dy), x + (dx), boundary)
    int64_t total = k.center * POINT(0, 0) + k.north * POINT(-1, 0)
                  + k.south * POINT(1, 0) + k.west * POINT(0, -1) + k.east * POINT(0, 1);
    if (k.diagonal)
        total += POINT(-1, -1) + POINT(-1, 1) + POINT(1, -1) + POINT(1, 1);
#undef POINT
    return total;
}

static inline int64_t interior(const int32_t *p, ptrdiff_t stride, struct coefficients k)
{
    int64_t total = (int64_t)p[0] * k.center
                  + (int64_t)p[-1] * k.west + (int64_t)p[1] * k.east
                  + (int64_t)p[-stride] * k.north + (int64_t)p[stride] * k.south;
    if (k.diagonal)
        total += (int64_t)p[-stride - 1] + p[-stride + 1] + p[stride - 1] + p[stride + 1];
    return total;
}

#if HAVE_X86
/* Widen before adding. mul_epi32 multiplies the signed low halves of the
 * 64-bit lanes. The last load (southeast) stops at the final grid column. */
#define LOAD4(p) _mm256_cvtepi32_epi64(_mm_loadu_si128((const __m128i_u *)(p)))
#define LOAD8(p) _mm512_cvtepi32_epi64(_mm256_loadu_si256((const __m256i_u *)(p)))
#define VECTOR_ROW(name, isa, lanes, vec, load, store, broadcast, mul, add)     \
__attribute__((target(isa)))                                                  \
static size_t name(const int32_t *row, int64_t *out, ptrdiff_t stride,        \
                   struct coefficients k)                                     \
{                                                                             \
    const vec c = broadcast(k.center), n = broadcast(k.north);                  \
    const vec w = broadcast(k.west), e = broadcast(k.east);                     \
    const vec s = broadcast(k.south);                                         \
    size_t x = 1;                                                             \
    for (; x + lanes < (size_t)stride; x += lanes) {                           \
        const int32_t *p = row + x;                                           \
        vec horizontal = add(mul(w, load(p - 1)), mul(e, load(p + 1)));        \
        vec vertical = add(mul(n, load(p - stride)), mul(s, load(p + stride)));\
        vec total = add(mul(c, load(p)), add(horizontal, vertical));            \
        if (k.diagonal) {                                                     \
            vec upper = add(load(p - stride - 1), load(p - stride + 1));       \
            vec lower = add(load(p + stride - 1), load(p + stride + 1));       \
            total = add(total, add(upper, lower));                            \
        }                                                                     \
        store((void *)(out + x), total);                                       \
    }                                                                         \
    return x;                                                                 \
}

VECTOR_ROW(row4, "avx2", 4, __m256i, LOAD4, _mm256_storeu_si256,
           _mm256_set1_epi32, _mm256_mul_epi32, _mm256_add_epi64)
VECTOR_ROW(row8, "avx512f", 8, __m512i, LOAD8, _mm512_storeu_si512,
           _mm512_set1_epi32, _mm512_mul_epi32, _mm512_add_epi64)
#endif

int stencil_apply(size_t rows, size_t cols, int op, int boundary, int path,
                  const int32_t *restrict input, int64_t *restrict numerator)
{
    if (!input || !numerator || rows == 0 || cols == 0 ||
        rows > PTRDIFF_MAX / sizeof(*numerator) / cols ||
        op < LAPLACE5 || op > ADVDIFF || boundary < DIRICHLET || boundary > PERIODIC)
        return INVALID_ARGUMENT;
    if (!stencil_supported(path))
        return NO_SUCH_PATH;
#if HAVE_X86
    if (path == AUTO)
        path = stencil_supported(AVX512F) ? AVX512F :
               stencil_supported(AVX2) ? AVX2 : SCALAR;
#endif

    const struct coefficients k = table[op];
    for (size_t y = 0; y < rows; ++y) {
        const int32_t *row = input + y * cols;
        int64_t *out = numerator + y * cols;
        if (y == 0 || y + 1 == rows || cols <= 2) {
            for (size_t x = 0; x < cols; ++x)
                out[x] = edge(input, rows, cols, y, x, boundary, k);
            continue;
        }
        out[0] = edge(input, rows, cols, y, 0, boundary, k);
        size_t x = 1;
#if HAVE_X86
        if (path == AVX2)
            x = row4(row, out, cols, k);
        else if (path == AVX512F)
            x = row8(row, out, cols, k);
#endif
        for (; x + 1 < cols; ++x)
            out[x] = interior(row + x, cols, k);
        out[cols - 1] = edge(input, rows, cols, y, cols - 1, boundary, k);
    }
    return k.scale;
}
