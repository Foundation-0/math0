#include "engine.h"

#include <string.h>

static void scalar_apply(const struct graph *g, bool csr, bool lazy, size_t b,
                         const int64_t *restrict x, int64_t *restrict out)
{
    for (size_t i = 0; i < g->n; i++) {
        int64_t *row = out + i*b;
        for (size_t k = 0; k < b; k++)
            row[k] = lazy ? (int64_t)g->d * x[i*b + k] : 0;
        size_t first = csr ? g->off[i] : 0;
        size_t limit = csr ? g->off[i+1] : g->n;
        for (size_t p = first; p < limit; p++) {
            if (!csr && !g->adj[i*g->n + p])
                continue;
            size_t j = csr ? g->col[p] : p;
            for (size_t k = 0; k < b; k++)
                row[k] += x[j*b + k];
        }
    }
}

static void scalar_moments(size_t n, size_t b, const int64_t *restrict x,
                           const int64_t *restrict ax, int64_t *restrict q,
                           int64_t *restrict r)
{
    memset(q, 0, b * sizeof(*q));
    memset(r, 0, b * sizeof(*r));
    for (size_t i = 0; i < n; i++)
        for (size_t k = 0; k < b; k++) {
            size_t u = i*b + k;
            q[k] += x[u] * ax[u];
            r[k] += ax[u] * ax[u];
        }
}

static void scalar_cuts(size_t n, size_t b, const int64_t *restrict s,
                        const int64_t *restrict at, int64_t *restrict out)
{
    memset(out, 0, b*b * sizeof(*out));
    for (size_t a = 0; a < b; a++)
        for (size_t i = 0; i < n; i++)
            if (s[i*b + a])
                for (size_t k = 0; k < b; k++)
                    out[a*b + k] += at[i*b + k];
}

static const struct engine scalar = {
    "scalar", scalar_apply, scalar_moments, scalar_cuts
};

#if (defined(__i386__) || defined(__x86_64__)) && defined(__GNUC__)
#include <immintrin.h>

#define TARGET __attribute__((target("avx2")))
#define FN(name) avx2_##name
#define OP(name) _mm256_##name
#define V __m256i
#define LANES 4
#define LOAD(p) _mm256_loadu_si256((const __m256i_u *)(p))
#define STORE(p, x) _mm256_storeu_si256((__m256i_u *)(p), (x))
#include "vector.inc"

#define TARGET __attribute__((target("avx512f")))
#define FN(name) avx512f_##name
#define OP(name) _mm512_##name
#define V __m512i
#define LANES 8
#define LOAD(p) _mm512_loadu_si512(p)
#define STORE(p, x) _mm512_storeu_si512((p), (x))
#include "vector.inc"

#endif

size_t dispatch(const struct engine **engines)
{
    size_t count = 0;
    engines[count++] = &scalar;
#if (defined(__i386__) || defined(__x86_64__)) && defined(__GNUC__)
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        engines[count++] = &avx2_engine;
    if (__builtin_cpu_supports("avx512f"))
        engines[count++] = &avx512f_engine;
#endif
    return count;
}
