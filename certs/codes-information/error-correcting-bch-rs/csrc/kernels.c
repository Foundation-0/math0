#include "kernels.h"

#include <stdlib.h>
#include <string.h>

#if !defined(RS_PORTABLE) && (defined(__x86_64__) || defined(__i386__)) && \
    (defined(__GNUC__) || defined(__clang__))
#define RS_X86 1
#include <immintrin.h>
#else
#define RS_X86 0
#endif

/* The first 16 entries of full[] are also the low-nibble table. */
struct products {
    uint8_t full[256];
    uint8_t high[16];
};

struct rs_plan {
    unsigned n, k;
    struct products times[256];
    uint8_t matrix[];  /* (n-k) x k parity rows, then (n-k) x n check rows */
};

static void make_tables(rs_plan *p)
{
    for (unsigned a = 0; a < 256; ++a) {
        struct products *t = p->times + a;
        unsigned x = a;
        t->full[0] = 0;
        for (unsigned bit = 1; bit < 256; bit <<= 1) {
            for (unsigned b = 0; b < bit; ++b)
                t->full[bit + b] = (uint8_t)(t->full[b] ^ x);
            x = (x << 1) ^ ((x >> 7) * 0x11b);
        }
        for (unsigned hi = 0; hi < 16; ++hi)
            t->high[hi] = t->full[hi << 4];
    }
}

static uint8_t mul(const rs_plan *p, uint8_t a, uint8_t b)
{
    return p->times[a].full[b];
}

/* Product of the nonzero differences from the first count points.
 * For an interpolation node, this is the denominator of its basis term. */
static uint8_t differences(const rs_plan *p, const uint8_t *points,
                           uint8_t x, unsigned count)
{
    uint8_t product = 1;
    for (unsigned j = 0; j < count; ++j)
        if (x != points[j])
            product = mul(p, product, x ^ points[j]);
    return product;
}

rs_plan *rs_create(unsigned n, unsigned k)
{
    if (k == 0 || k >= n || n > 255)
        return NULL;
    rs_plan *p = malloc(sizeof(*p) + (size_t)(n - k) * (n + k));
    if (!p)
        return NULL;
    p->n = n;
    p->k = k;
    make_tables(p);

    uint8_t x[255], inv[256] = {0}, weights[255];
    x[0] = 1;
    for (unsigned i = 1; i < 255; ++i)
        x[i] = mul(p, x[i - 1], 3);
    for (unsigned i = 0; i < 255; ++i)
        inv[x[i]] = x[(255 - i) % 255];

    /* Evaluate the k Lagrange basis polynomials at each parity point. */
    for (unsigned i = 0; i < k; ++i)
        weights[i] = inv[differences(p, x, x[i], k)];
    uint8_t *out = p->matrix;
    for (unsigned j = k; j < n; ++j) {
        uint8_t numerator = differences(p, x, x[j], k);
        for (unsigned i = 0; i < k; ++i)
            *out++ = mul(p, numerator, mul(p, weights[i], inv[x[j] ^ x[i]]));
    }

    /* Dual weights now use all n points. H[j,i] = weight[i] * x[i]^j. */
    for (unsigned i = 0; i < n; ++i) {
        uint8_t h = inv[differences(p, x, x[i], n)];
        for (unsigned j = 0; j < n - k; ++j) {
            out[j * n + i] = h;
            h = mul(p, h, x[i]);
        }
    }
    return p;
}

void rs_free(rs_plan *p)
{
    free(p);
}

typedef void (*multiply_add)(uint8_t *, const uint8_t *, size_t,
                             const struct products *);

static void scalar(uint8_t *dst, const uint8_t *src, size_t len,
                   const struct products *t)
{
    for (size_t i = 0; i < len; ++i)
        dst[i] ^= t->full[src[i]];
}

#if RS_X86
__attribute__((target("avx2")))
static void avx2(uint8_t *dst, const uint8_t *src, size_t len,
                 const struct products *t)
{
    const __m256i lo = _mm256_broadcastsi128_si256(_mm_loadu_si128((const void *)t->full));
    const __m256i hi = _mm256_broadcastsi128_si256(_mm_loadu_si128((const void *)t->high));
    const __m256i mask = _mm256_set1_epi8(15);
    for (; len >= 32; len -= 32, src += 32, dst += 32) {
        __m256i a = _mm256_loadu_si256((const void *)src);
        __m256i b = _mm256_loadu_si256((const void *)dst);
        __m256i l = _mm256_shuffle_epi8(lo, _mm256_and_si256(a, mask));
        __m256i h = _mm256_shuffle_epi8(hi, _mm256_and_si256(_mm256_srli_epi16(a, 4), mask));
        _mm256_storeu_si256((void *)dst, _mm256_xor_si256(b, _mm256_xor_si256(l, h)));
    }
    scalar(dst, src, len, t);
}

__attribute__((target("avx512f")))
static void avx512f(uint8_t *dst, const uint8_t *src, size_t len,
                    const struct products *t)
{
    /* Expand to 16 dword lanes. VPERMD uses just the low four index bits,
     * so no byte-shuffle extension or explicit low-nibble mask is needed. */
    const __m512i lo = _mm512_cvtepu8_epi32(_mm_loadu_si128((const void *)t->full));
    const __m512i hi = _mm512_cvtepu8_epi32(_mm_loadu_si128((const void *)t->high));
    for (; len >= 16; len -= 16, src += 16, dst += 16) {
        __m512i a = _mm512_cvtepu8_epi32(_mm_loadu_si128((const void *)src));
        __m512i b = _mm512_cvtepu8_epi32(_mm_loadu_si128((const void *)dst));
        __m512i l = _mm512_permutexvar_epi32(a, lo);
        __m512i h = _mm512_permutexvar_epi32(_mm512_srli_epi32(a, 4), hi);
        __m512i result = _mm512_xor_si512(b, _mm512_xor_si512(l, h));
        _mm_storeu_si128((void *)dst, _mm512_cvtepi32_epi8(result));
    }
    scalar(dst, src, len, t);
}
#endif

static multiply_add select_kernel(int isa)
{
#if RS_X86
    /* Prefer the byte shuffles for automatic dispatch. */
    if ((isa == RS_AUTO || isa == RS_AVX2) && __builtin_cpu_supports("avx2"))
        return avx2;
    if ((isa == RS_AUTO || isa == RS_AVX512F) && __builtin_cpu_supports("avx512f"))
        return avx512f;
#endif
    if (isa == RS_AUTO || isa == RS_SCALAR)
        return scalar;
    return NULL;
}

int rs_available(int isa)
{
    return select_kernel(isa) != NULL;
}

static int transform(const rs_plan *p, int isa, size_t width, const uint8_t *in,
                     uint8_t *out, int syndrome)
{
    multiply_add mac = select_kernel(isa);
    if (!mac || !p || !in || !out || in == out || !width || width > SIZE_MAX / p->n)
        return -1;
    unsigned rows = p->n - p->k;
    unsigned cols = syndrome ? p->n : p->k;
    const uint8_t *coeff = p->matrix + (syndrome ? rows * p->k : 0);
    for (unsigned r = 0; r < rows; ++r) {
        memset(out, 0, width);
        for (unsigned i = 0; i < cols; ++i)
            mac(out, in + i * width, width, &p->times[*coeff++]);
        out += width;
    }
    return 0;
}

int rs_encode(const rs_plan *p, int isa, size_t width, const uint8_t *data,
              uint8_t *parity)
{
    return transform(p, isa, width, data, parity, 0);
}

int rs_syndrome(const rs_plan *p, int isa, size_t width, const uint8_t *word,
                uint8_t *syndromes)
{
    return transform(p, isa, width, word, syndromes, 1);
}
