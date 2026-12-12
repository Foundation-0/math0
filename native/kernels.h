/* All lanes in a batch use the same graph, modulus and polynomial.
   Each vertex/edge column holds one label per assignment. */
#include <stdint.h>

enum {
    VERTICES = 16, EDGES = 24, GRID = 8192, ROWS = 8192,
    STRIDE = ROWS + 16  /* offset column starts by one cache line */
};

typedef struct {
    int nx, ny;
    int64_t c[EDGES + 1][EDGES + 1];
} Polynomial;

typedef struct {
    int n, m, k;
    int u[EDGES], v[EDGES];
    int32_t colour[VERTICES][STRIDE], flow[EDGES][STRIDE];
} Batch;

typedef void Evaluate(const Polynomial *, const int64_t *, const int64_t *, int64_t *, int);
typedef void Check(const Batch *, int32_t *, int);

typedef struct {
    const char *name;
    Evaluate *evaluate;
    Check *colour, *flow;
} Engine;

static void eval_scalar(const Polynomial *p, const int64_t *x, const int64_t *y,
                        int64_t *out, int count)
{
    for (int r = 0; r < count; ++r) {
        int64_t t = 0;
        for (int i = p->nx - 1; i >= 0; --i) {
            int64_t a = 0;
            for (int j = p->ny - 1; j >= 0; --j)
                a = a * y[r] + p->c[i][j];
            t = t * x[r] + a;
        }
        out[r] = t;
    }
}

static void colour_tail(const Batch *b, int32_t *out, int start, int count)
{
    for (int r = start; r < count; ++r) {
        int bad = 0;
        for (int e = 0; e < b->m; ++e)
            bad += b->colour[b->u[e]][r] == b->colour[b->v[e]][r];
        out[r] = bad;
    }
}

static void flow_tail(const Batch *b, int32_t *out, int start, int count)
{
    for (int r = start; r < count; ++r) {
        int bad = 0, balance[VERTICES] = {0};
        for (int e = 0; e < b->m; ++e) {
            int f = b->flow[e][r];
            bad += f == 0;
            balance[b->u[e]] += f;
            balance[b->v[e]] -= f;
        }
        for (int v = 0; v < b->n; ++v)
            bad += balance[v] % b->k != 0;
        out[r] = bad;
    }
}

static void colour_scalar(const Batch *b, int32_t *out, int count)
{
    colour_tail(b, out, 0, count);
}

static void flow_scalar(const Batch *b, int32_t *out, int count)
{
    flow_tail(b, out, 0, count);
}

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>
#define AVX2 __attribute__((target("avx2")))
#define AVX512F __attribute__((target("avx512f")))

/* Low 64 bits of the product via 32-bit halves. The high-high term
   vanishes modulo 2^64. The preflight bound makes the result exact. */
static AVX2 inline __m256i product4(__m256i a, __m256i b)
{
    __m256i hl = _mm256_mul_epu32(_mm256_srli_epi64(a, 32), b);
    __m256i lh = _mm256_mul_epu32(a, _mm256_srli_epi64(b, 32));
    __m256i cross = _mm256_slli_epi64(_mm256_add_epi64(hl, lh), 32);
    return _mm256_add_epi64(_mm256_mul_epu32(a, b), cross);
}

static AVX2 void eval4(const Polynomial *p, const int64_t *x, const int64_t *y,
                       int64_t *out, int count)
{
    int r = 0;
    for (; r + 4 <= count; r += 4) {
        __m256i vx = _mm256_loadu_si256((const __m256i *)(x + r));
        __m256i vy = _mm256_loadu_si256((const __m256i *)(y + r));
        __m256i t = _mm256_setzero_si256();
        for (int i = p->nx - 1; i >= 0; --i) {
            __m256i a = _mm256_setzero_si256();
            for (int j = p->ny - 1; j >= 0; --j)
                a = _mm256_add_epi64(product4(a, vy), _mm256_set1_epi64x(p->c[i][j]));
            t = _mm256_add_epi64(product4(t, vx), a);
        }
        _mm256_storeu_si256((__m256i *)(out + r), t);
    }
    eval_scalar(p, x + r, y + r, out + r, count - r);
}

static AVX2 void colour8(const Batch *b, int32_t *out, int count)
{
    int r = 0;
    for (; r + 8 <= count; r += 8) {
        __m256i bad = _mm256_setzero_si256();
        for (int e = 0; e < b->m; ++e) {
            __m256i u = _mm256_loadu_si256((const __m256i *)&b->colour[b->u[e]][r]);
            __m256i v = _mm256_loadu_si256((const __m256i *)&b->colour[b->v[e]][r]);
            bad = _mm256_sub_epi32(bad, _mm256_cmpeq_epi32(u, v));
        }
        _mm256_storeu_si256((__m256i *)(out + r), bad);
    }
    colour_tail(b, out, r, count);
}

/* Each incident edge maps a residue to [-k+1, 2k-2]. One conditional
   correction suffices. Apply the two updates in order, even on a loop. */
static AVX2 void flow8(const Batch *b, int32_t *out, int count)
{
    const __m256i zero = _mm256_setzero_si256(), k = _mm256_set1_epi32(b->k);
    const __m256i top = _mm256_set1_epi32(b->k - 1);
    int r = 0;
    for (; r + 8 <= count; r += 8) {
        __m256i balance[VERTICES], bad = zero;
        for (int v = 0; v < b->n; ++v)
            balance[v] = zero;
        for (int e = 0; e < b->m; ++e) {
            int u = b->u[e], v = b->v[e];
            __m256i f = _mm256_loadu_si256((const __m256i *)&b->flow[e][r]);
            bad = _mm256_sub_epi32(bad, _mm256_cmpeq_epi32(f, zero));
            __m256i a = _mm256_add_epi32(balance[u], f);
            balance[u] = _mm256_sub_epi32(a, _mm256_and_si256(k, _mm256_cmpgt_epi32(a, top)));
            __m256i d = _mm256_sub_epi32(balance[v], f);
            balance[v] = _mm256_add_epi32(d, _mm256_and_si256(k, _mm256_cmpgt_epi32(zero, d)));
        }
        for (int v = 0; v < b->n; ++v)
            bad = _mm256_sub_epi32(bad, _mm256_cmpgt_epi32(balance[v], zero));
        _mm256_storeu_si256((__m256i *)(out + r), bad);
    }
    flow_tail(b, out, r, count);
}

static AVX512F inline __m512i product8(__m512i a, __m512i b)
{
    __m512i hl = _mm512_mul_epu32(_mm512_srli_epi64(a, 32), b);
    __m512i lh = _mm512_mul_epu32(a, _mm512_srli_epi64(b, 32));
    __m512i cross = _mm512_slli_epi64(_mm512_add_epi64(hl, lh), 32);
    return _mm512_add_epi64(_mm512_mul_epu32(a, b), cross);
}

static AVX512F void eval8(const Polynomial *p, const int64_t *x, const int64_t *y,
                          int64_t *out, int count)
{
    int r = 0;
    for (; r + 8 <= count; r += 8) {
        __m512i vx = _mm512_loadu_si512(x + r), vy = _mm512_loadu_si512(y + r);
        __m512i t = _mm512_setzero_si512();
        for (int i = p->nx - 1; i >= 0; --i) {
            __m512i a = _mm512_setzero_si512();
            for (int j = p->ny - 1; j >= 0; --j)
                a = _mm512_add_epi64(product8(a, vy), _mm512_set1_epi64(p->c[i][j]));
            t = _mm512_add_epi64(product8(t, vx), a);
        }
        _mm512_storeu_si512(out + r, t);
    }
    eval_scalar(p, x + r, y + r, out + r, count - r);
}

static AVX512F void colour16(const Batch *b, int32_t *out, int count)
{
    const __m512i one = _mm512_set1_epi32(1);
    int r = 0;
    for (; r + 16 <= count; r += 16) {
        __m512i bad = _mm512_setzero_si512();
        for (int e = 0; e < b->m; ++e) {
            __m512i u = _mm512_loadu_si512(&b->colour[b->u[e]][r]);
            __m512i v = _mm512_loadu_si512(&b->colour[b->v[e]][r]);
            bad = _mm512_mask_add_epi32(bad, _mm512_cmpeq_epi32_mask(u, v), bad, one);
        }
        _mm512_storeu_si512(out + r, bad);
    }
    colour_tail(b, out, r, count);
}

static AVX512F void flow16(const Batch *b, int32_t *out, int count)
{
    const __m512i zero = _mm512_setzero_si512(), k = _mm512_set1_epi32(b->k);
    const __m512i one = _mm512_set1_epi32(1);
    int r = 0;
    for (; r + 16 <= count; r += 16) {
        __m512i balance[VERTICES], bad = zero;
        for (int v = 0; v < b->n; ++v)
            balance[v] = zero;
        for (int e = 0; e < b->m; ++e) {
            int u = b->u[e], v = b->v[e];
            __m512i f = _mm512_loadu_si512(&b->flow[e][r]);
            bad = _mm512_mask_add_epi32(bad, _mm512_cmpeq_epi32_mask(f, zero), bad, one);
            __m512i a = _mm512_add_epi32(balance[u], f);
            balance[u] = _mm512_mask_sub_epi32(a, _mm512_cmpge_epi32_mask(a, k), a, k);
            __m512i d = _mm512_sub_epi32(balance[v], f);
            balance[v] = _mm512_mask_add_epi32(d, _mm512_cmplt_epi32_mask(d, zero), d, k);
        }
        for (int v = 0; v < b->n; ++v)
            bad = _mm512_mask_add_epi32(bad, _mm512_cmpneq_epi32_mask(balance[v], zero), bad, one);
        _mm512_storeu_si512(out + r, bad);
    }
    flow_tail(b, out, r, count);
}
#endif

/* Exercise every supported implementation, including the scalar baseline.
   The feature probes include OS support for saving vector registers. */
static int dispatch(Engine engines[3])
{
    int n = 0;
    engines[n++] = (Engine){"scalar", eval_scalar, colour_scalar, flow_scalar};
#if defined(__x86_64__) || defined(__i386__)
    if (__builtin_cpu_supports("avx2"))
        engines[n++] = (Engine){"avx2", eval4, colour8, flow8};
    if (__builtin_cpu_supports("avx512f"))
        engines[n++] = (Engine){"avx512f", eval8, colour16, flow16};
#endif
    return n;
}
