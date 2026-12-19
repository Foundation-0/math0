#include "e8.h"

static int64_t lookup(const struct lattice *e, int64_t key)
{
    return e->table[slot(key)] - STRIDE * key;
}

static bool scalar_pairs(const struct lattice *e, struct result *out)
{
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            int64_t dot = 0;
            for (int d = 0; d < D; ++d)
                dot += e->x[d][i] * e->x[d][j];
            if (dot % 4 || dot < -8 || dot > 8)
                return false;
            int64_t q = dot / 4;
            int64_t product = q * q;
            if ((q == 2) != (i == j) || (q == -2) != (i + j == N - 1))
                return false;
            if (i != j && i + j != N - 1 && product > 3)
                return false;
            int64_t image = lookup(e, e->key[j] - q * e->key[i]);
            if (image < 0 || image >= N)
                return false;
            out->dot[i][j] = dot;
            out->product[i][j] = product;
            out->image[i][j] = image;
        }
    }
    return true;
}

static bool scalar_orbit(const struct lattice *e, struct result *out)
{
    for (int j = 0; j < N; ++j) {
        int64_t v[D];
        for (int d = 0; d < D; ++d)
            v[d] = e->x[d][j];
        for (int t = 0; t < H; ++t) {
            for (int s = D - 1; s >= 0; --s) {
                int64_t dot = 0;
                for (int d = 0; d < D; ++d)
                    dot += v[d] * e->simple[s][d];
                if (dot % 4)
                    return false;
                for (int d = 0; d < D; ++d)
                    v[d] -= (dot / 4) * e->simple[s][d];
            }
            int64_t key = 0;
            for (int d = D - 1; d >= 0; --d)
                key = RADIX * key + v[d];
            int64_t image = lookup(e, key);
            if (image < 0 || image >= N || (image == j) != (t == H - 1))
                return false;
            out->orbit[t][j] = image;
        }
        for (int d = 0; d < D; ++d)
            if (v[d] != e->x[d][j])
                return false;
    }
    return true;
}

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>

/* Each SIMD lane holds one signed 64-bit value. The widening multiply
 * reads signed low halves. The bounded inputs fit in 32 bits, including
 * codes. No 64-bit multiply extension beyond AVX-512F is needed. */
#define TARGET __attribute__((target("avx2")))
#define VECTOR __m256i
#define SPLAT _mm256_set1_epi64x
#define MUL _mm256_mul_epi32
#define LOAD(p) _mm256_loadu_si256((const VECTOR *)(p))
#define STORE(p, v) _mm256_storeu_si256((VECTOR *)(p), (v))
#define FETCH(p, idx) _mm256_i64gather_epi64((const long long *)(p), (idx), 8)
#define PAIRS avx2_pairs
#define ORBIT avx2_orbit
#include "simd.inc"

#define TARGET __attribute__((target("avx512f")))
#define VECTOR __m512i
#define SPLAT _mm512_set1_epi64
#define MUL _mm512_mul_epi32
#define LOAD(p) _mm512_loadu_si512(p)
#define STORE(p, v) _mm512_storeu_si512((p), (v))
#define FETCH(p, idx) _mm512_i64gather_epi64((idx), (p), 8)
#define PAIRS avx512_pairs
#define ORBIT avx512_orbit
#include "simd.inc"
#endif

int available(struct engine engines[3])
{
    int count = 0;
    engines[count++] = (struct engine){"scalar", scalar_pairs, scalar_orbit};
#if defined(__x86_64__) || defined(__i386__)
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        engines[count++] = (struct engine){"avx2", avx2_pairs, avx2_orbit};
    if (__builtin_cpu_supports("avx512f"))
        engines[count++] = (struct engine){"avx512f", avx512_pairs, avx512_orbit};
#endif
    return count;
}
