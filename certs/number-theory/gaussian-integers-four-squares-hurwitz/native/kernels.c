#include "batch.h"

#include <immintrin.h>

/*
 * Each input coordinate has magnitude at most 64. Thus N(a), N(b) <= 2^14,
 * N(ab) <= 2^28 and N(ab - ba) <= 4 N(ab) <= 2^30. All intermediate
 * products and sums fit in signed 32-bit lanes, including the commutator.
 */
static inline int32_t square(int32_t x)
{
    return x * x;
}

void scalar(const int32_t *in, int32_t *out, size_t stride, size_t n)
{
    for (size_t i = 0; i < n; ++i) {
        const int32_t w = in[i], x = in[stride + i];
        const int32_t y = in[2 * stride + i], z = in[3 * stride + i];
        const int32_t W = in[4 * stride + i], X = in[5 * stride + i];
        const int32_t Y = in[6 * stride + i], Z = in[7 * stride + i];

        const int32_t g = w*W - x*X, h = w*X + x*W;
        const int32_t r = g - y*Y - z*Z;
        const int32_t u = h + y*Z - z*Y;
        const int32_t v = w*Y + y*W + z*X - x*Z;
        const int32_t t = w*Z + z*W + x*Y - y*X;
        const int32_t U = h + Y*z - Z*y;
        const int32_t V = W*y + Y*w + Z*x - X*z;
        const int32_t T = W*z + Z*w + X*y - Y*x;
        const int32_t ga = square(w) + square(x), gb = square(W) + square(X);
        const int32_t a = ga + square(y) + square(z);
        const int32_t b = gb + square(Y) + square(Z);

        out[i] = r;
        out[stride + i] = u;
        out[2 * stride + i] = v;
        out[3 * stride + i] = t;
        out[4 * stride + i] = U;
        out[5 * stride + i] = V;
        out[6 * stride + i] = T;
        out[7 * stride + i] = square(r) + square(u) + square(v) + square(t);
        out[8 * stride + i] = a * b;
        out[9 * stride + i] = square(r) + square(U) + square(V) + square(T);
        out[10 * stride + i] = g;
        out[11 * stride + i] = h;
        out[12 * stride + i] = square(g) + square(h);
        out[13 * stride + i] = ga * gb;
        out[14 * stride + i] = square(u-U) + square(v-V) + square(t-T);
        out[15 * stride + i] = a ? a >> (__builtin_ctz((unsigned)a) & ~1) : 0;
    }
}

/* At most seven factors of four. Strip four, then two, then one per lane.
 * Zero is unchanged by any of these shifts. */
__attribute__((target("avx2")))
static inline __m256i reduce8(__m256i a)
{
    const __m256i zero = _mm256_setzero_si256();
    __m256i take = _mm256_cmpeq_epi32(_mm256_and_si256(a, _mm256_set1_epi32(255)), zero);
    a = _mm256_blendv_epi8(a, _mm256_srli_epi32(a, 8), take);
    take = _mm256_cmpeq_epi32(_mm256_and_si256(a, _mm256_set1_epi32(15)), zero);
    a = _mm256_blendv_epi8(a, _mm256_srli_epi32(a, 4), take);
    take = _mm256_cmpeq_epi32(_mm256_and_si256(a, _mm256_set1_epi32(3)), zero);
    return _mm256_blendv_epi8(a, _mm256_srli_epi32(a, 2), take);
}

__attribute__((target("avx512f")))
static inline __m512i reduce16(__m512i a)
{
    __mmask16 take = _mm512_testn_epi32_mask(a, _mm512_set1_epi32(255));
    a = _mm512_mask_srli_epi32(a, take, a, 8);
    take = _mm512_testn_epi32_mask(a, _mm512_set1_epi32(15));
    a = _mm512_mask_srli_epi32(a, take, a, 4);
    take = _mm512_testn_epi32_mask(a, _mm512_set1_epi32(3));
    return _mm512_mask_srli_epi32(a, take, a, 2);
}

/* Reversing the two quaternions changes only the sign of the cross product.
 * Instantiate the same calculation with eight or sixteen independent lanes. */
#define VECTOR_BLOCK(Vec, add, sub, mul, reduce)                                   \
    const Vec w = LOAD(0), x = LOAD(1), y = LOAD(2), z = LOAD(3);                  \
    const Vec W = LOAD(4), X = LOAD(5), Y = LOAD(6), Z = LOAD(7);                  \
    const Vec g = sub(mul(w,W), mul(x,X));                                         \
    const Vec sx = add(mul(w,X), mul(x,W));                                        \
    const Vec sy = add(mul(w,Y), mul(y,W));                                        \
    const Vec sz = add(mul(w,Z), mul(z,W));                                        \
    const Vec cx = sub(mul(y,Z), mul(z,Y));                                        \
    const Vec cy = sub(mul(z,X), mul(x,Z));                                        \
    const Vec cz = sub(mul(x,Y), mul(y,X));                                        \
    const Vec r = sub(g, add(mul(y,Y), mul(z,Z)));                                 \
    const Vec u = add(sx,cx), v = add(sy,cy), t = add(sz,cz);                      \
    const Vec U = sub(sx,cx), V = sub(sy,cy), T = sub(sz,cz);                      \
    const Vec ga = add(mul(w,w), mul(x,x)), gb = add(mul(W,W), mul(X,X));          \
    const Vec a = add(ga, add(mul(y,y), mul(z,z)));                                \
    const Vec b = add(gb, add(mul(Y,Y), mul(Z,Z)));                                \
    const Vec dx = sub(u,U), dy = sub(v,V), dz = sub(t,T);                         \
    STORE(0, r);                                                                   \
    STORE(1, u);                                                                   \
    STORE(2, v);                                                                   \
    STORE(3, t);                                                                   \
    STORE(4, U);                                                                   \
    STORE(5, V);                                                                   \
    STORE(6, T);                                                                   \
    STORE(7, add(add(mul(r,r), mul(u,u)), add(mul(v,v), mul(t,t))));               \
    STORE(8, mul(a,b));                                                            \
    STORE(9, add(add(mul(r,r), mul(U,U)), add(mul(V,V), mul(T,T))));               \
    STORE(10, g);                                                                  \
    STORE(11, sx);                                                                 \
    STORE(12, add(mul(g,g), mul(sx,sx)));                                          \
    STORE(13, mul(ga,gb));                                                         \
    STORE(14, add(add(mul(dx,dx), mul(dy,dy)), mul(dz,dz)));                       \
    STORE(15, reduce(a))

__attribute__((target("avx2")))
void avx2(const int32_t *in, int32_t *out, size_t stride, size_t n)
{
    size_t i = 0;
    for (; n - i >= 8; i += 8) {
#define LOAD(k) _mm256_loadu_si256((const __m256i_u *)(in + (k) * stride + i))
#define STORE(k, value) _mm256_storeu_si256((__m256i_u *)(out + (k) * stride + i), value)
        VECTOR_BLOCK(__m256i, _mm256_add_epi32, _mm256_sub_epi32, _mm256_mullo_epi32, reduce8);
#undef STORE
#undef LOAD
    }
    if (i < n)
        scalar(in + i, out + i, stride, n - i);
}

__attribute__((target("avx512f")))
void avx512f(const int32_t *in, int32_t *out, size_t stride, size_t n)
{
    size_t i = 0;
    for (; n - i >= 16; i += 16) {
#define LOAD(k) _mm512_loadu_si512(in + (k) * stride + i)
#define STORE(k, value) _mm512_storeu_si512(out + (k) * stride + i, value)
        VECTOR_BLOCK(__m512i, _mm512_add_epi32, _mm512_sub_epi32, _mm512_mullo_epi32, reduce16);
#undef STORE
#undef LOAD
    }
    if (i < n)
        scalar(in + i, out + i, stride, n - i);
}
