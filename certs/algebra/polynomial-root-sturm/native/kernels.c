#include "kernels.h"
#include <immintrin.h>
#include <stdlib.h>

static void observe(word *prev, word *changes, word value)
{
    if (value != 0) {
        *changes += *prev != 0 && ((*prev < 0) != (value < 0));
        *prev = value;
    }
}

static void scalar_horner(const Grid *g, Samples *out, int n)
{
    for (int i = 0; i < n; ++i) {
        word prev = 0, v = 0;
        for (int j = 0; j < g->length; ++j) {
            word y = g->s[j][0];
            for (int k = 1; k <= g->degree[j]; ++k)
                y = y * g->x[i] + g->s[j][k];
            out->h[j][i] = y;
            observe(&prev, &v, y);
        }
        out->v[i] = v;
    }
}

static void scalar_bounds(const Batch *b, Counts *out, int n)
{
    for (int i = 0; i < n; ++i) {
        word lead = llabs(b->c[0][i]), largest = 0;
        word p = 0, m = 0, last_p = 0, last_m = 0;
        for (int k = 0; k <= b->degree; ++k) {
            word a = b->c[k][i];
            if (k && largest < llabs(a))
                largest = llabs(a);
            observe(&last_p, &p, a);
            /* A global sign does not change the count for p(-x). */
            observe(&last_m, &m, k % 2 ? -a : a);
        }
        out->positive[i] = p;
        out->negative[i] = m;
        out->inside[i] = llabs(b->x[i]) * lead <= (lead + largest) * b->d[i];
    }
}

#define AVX2 __attribute__((target("avx2")))
#define AVX512F __attribute__((target("avx512f")))

/* Neither target needs a packed 64 x 64 multiplier. Expand in base
   2^32 and keep the low 64 bits. Signed and unsigned products agree
   modulo 2^64, and preflight excludes out-of-range signed results. */
static inline AVX2 __m256i mul4(__m256i a, __m256i b)
{
    __m256i low = _mm256_mul_epu32(a, b);
    __m256i ab = _mm256_mul_epu32(a, _mm256_srli_epi64(b, 32));
    __m256i ba = _mm256_mul_epu32(b, _mm256_srli_epi64(a, 32));
    return _mm256_add_epi64(low, _mm256_slli_epi64(_mm256_add_epi64(ab, ba), 32));
}

static inline AVX512F __m512i mul8(__m512i a, __m512i b)
{
    __m512i low = _mm512_mul_epu32(a, b);
    __m512i ab = _mm512_mul_epu32(a, _mm512_srli_epi64(b, 32));
    __m512i ba = _mm512_mul_epu32(b, _mm512_srli_epi64(a, 32));
    return _mm512_add_epi64(low, _mm512_slli_epi64(_mm512_add_epi64(ab, ba), 32));
}

/* Two disjoint masks remember the last nonzero sign of each lane. */
typedef struct { __m256i pos, neg, changes; } State4;
typedef struct { __mmask8 pos, neg; __m512i changes; } State8;

static inline AVX2 void observe4(State4 *s, __m256i pos, __m256i neg)
{
    __m256i flip = _mm256_or_si256(_mm256_and_si256(pos, s->neg),
                                   _mm256_and_si256(neg, s->pos));
    s->changes = _mm256_sub_epi64(s->changes, flip);
    s->pos = _mm256_or_si256(_mm256_andnot_si256(neg, s->pos), pos);
    s->neg = _mm256_or_si256(_mm256_andnot_si256(pos, s->neg), neg);
}

static inline AVX512F void observe8(State8 *s, __mmask8 pos, __mmask8 neg)
{
    __mmask8 flip = (pos & s->neg) | (neg & s->pos);
    s->changes = _mm512_mask_add_epi64(s->changes, flip, s->changes, _mm512_set1_epi64(1));
    s->pos = (s->pos & ~neg) | pos;
    s->neg = (s->neg & ~pos) | neg;
}

static inline AVX2 __m256i load4(const word *src)
{
    return _mm256_loadu_si256((const void *)src);
}

static inline AVX2 void store4(word *dst, __m256i a)
{
    _mm256_storeu_si256((void *)dst, a);
}

static AVX2 void horner4(const Grid *g, Samples *out, int n)
{
    const __m256i z = _mm256_setzero_si256();
    for (int i = 0; i < n; i += 4) {
        State4 v = {z, z, z};
        __m256i x = load4(g->x + i);
        for (int j = 0; j < g->length; ++j) {
            __m256i y = _mm256_set1_epi64x(g->s[j][0]);
            for (int k = 1; k <= g->degree[j]; ++k)
                y = _mm256_add_epi64(mul4(x, y), _mm256_set1_epi64x(g->s[j][k]));
            store4(out->h[j] + i, y);
            observe4(&v, _mm256_cmpgt_epi64(y, z), _mm256_cmpgt_epi64(z, y));
        }
        store4(out->v + i, v.changes);
    }
}

static AVX512F void horner8(const Grid *g, Samples *out, int n)
{
    const __m512i z = _mm512_setzero_si512();
    for (int i = 0; i < n; i += 8) {
        State8 v = {0, 0, z};
        __m512i x = _mm512_loadu_si512(g->x + i);
        for (int j = 0; j < g->length; ++j) {
            __m512i y = _mm512_set1_epi64(g->s[j][0]);
            for (int k = 1; k <= g->degree[j]; ++k)
                y = _mm512_add_epi64(mul8(x, y), _mm512_set1_epi64(g->s[j][k]));
            _mm512_storeu_si512(out->h[j] + i, y);
            observe8(&v, _mm512_cmpgt_epi64_mask(y, z), _mm512_cmpgt_epi64_mask(z, y));
        }
        _mm512_storeu_si512(out->v + i, v.changes);
    }
}

static inline AVX2 __m256i abs4(__m256i a)
{
    const __m256i z = _mm256_setzero_si256();
    return _mm256_blendv_epi8(a, _mm256_sub_epi64(z, a), _mm256_cmpgt_epi64(z, a));
}

static AVX2 void bounds4(const Batch *b, Counts *out, int n)
{
    const __m256i z = _mm256_setzero_si256();
    for (int i = 0; i < n; i += 4) {
        State4 p = {z, z, z}, m = {z, z, z};
        __m256i lead = abs4(load4(b->c[0] + i)), largest = z;
        for (int k = 0; k <= b->degree; ++k) {
            __m256i a = load4(b->c[k] + i);
            __m256i pos = _mm256_cmpgt_epi64(a, z), neg = _mm256_cmpgt_epi64(z, a);
            observe4(&p, pos, neg);
            observe4(&m, k % 2 ? neg : pos, k % 2 ? pos : neg);
            if (k) {
                __m256i mag = abs4(a);
                largest = _mm256_blendv_epi8(largest, mag, _mm256_cmpgt_epi64(mag, largest));
            }
        }
        __m256i lhs = mul4(abs4(load4(b->x + i)), lead);
        __m256i rhs = mul4(_mm256_add_epi64(lead, largest), load4(b->d + i));
        store4(out->positive + i, p.changes);
        store4(out->negative + i, m.changes);
        store4(out->inside + i, _mm256_andnot_si256(_mm256_cmpgt_epi64(lhs, rhs),
                                                    _mm256_set1_epi64x(1)));
    }
}

static AVX512F void bounds8(const Batch *b, Counts *out, int n)
{
    const __m512i z = _mm512_setzero_si512();
    for (int i = 0; i < n; i += 8) {
        State8 p = {0, 0, z}, m = {0, 0, z};
        __m512i lead = _mm512_abs_epi64(_mm512_loadu_si512(b->c[0] + i)), largest = z;
        for (int k = 0; k <= b->degree; ++k) {
            __m512i a = _mm512_loadu_si512(b->c[k] + i);
            __mmask8 pos = _mm512_cmpgt_epi64_mask(a, z), neg = _mm512_cmpgt_epi64_mask(z, a);
            observe8(&p, pos, neg);
            observe8(&m, k % 2 ? neg : pos, k % 2 ? pos : neg);
            if (k)
                largest = _mm512_max_epi64(largest, _mm512_abs_epi64(a));
        }
        __m512i lhs = mul8(_mm512_abs_epi64(_mm512_loadu_si512(b->x + i)), lead);
        __m512i rhs = mul8(_mm512_add_epi64(lead, largest), _mm512_loadu_si512(b->d + i));
        _mm512_storeu_si512(out->positive + i, p.changes);
        _mm512_storeu_si512(out->negative + i, m.changes);
        _mm512_storeu_si512(out->inside + i,
                            _mm512_maskz_set1_epi64(_mm512_cmple_epi64_mask(lhs, rhs), 1));
    }
}

int dispatch(Engine engines[ENGINES])
{
    int count = 0;
    engines[count++] = (Engine){"scalar", scalar_horner, scalar_bounds};
    if (__builtin_cpu_supports("avx2"))
        engines[count++] = (Engine){"AVX2", horner4, bounds4};
    if (__builtin_cpu_supports("avx512f"))
        engines[count++] = (Engine){"AVX-512F", horner8, bounds8};
    return count;
}
