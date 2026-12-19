#include "check.h"
#include <immintrin.h>
#include <string.h>

/* Adding one coordinate convolves with 1 + 2X + 2X^4 + 2X^9 + ...
   Each shifted copy has a different length, including singletons. */
typedef void add_pair(uint32_t *out, const uint32_t *in, size_t n);

__attribute__((target("avx2")))
static void pair8(uint32_t *out, const uint32_t *in, size_t n)
{
    size_t i = 0;
    for (; n - i >= 8; i += 8) {
        __m256i a = _mm256_loadu_si256((const __m256i_u *)(in + i));
        __m256i b = _mm256_loadu_si256((const __m256i_u *)(out + i));
        __m256i c = _mm256_add_epi32(b, _mm256_slli_epi32(a, 1));
        _mm256_storeu_si256((__m256i_u *)(out + i), c);
    }
    for (; i < n; ++i)
        out[i] += 2 * in[i];
}

__attribute__((target("avx512f")))
static void pair16(uint32_t *out, const uint32_t *in, size_t n)
{
    size_t i = 0;
    for (; n - i >= 16; i += 16) {
        __m512i a = _mm512_loadu_si512(in + i);
        __m512i b = _mm512_loadu_si512(out + i);
        _mm512_storeu_si512(out + i, _mm512_add_epi32(b, _mm512_slli_epi32(a, 1)));
    }
    if (i < n) {
        const __mmask16 mask = (__mmask16)((1u << (n - i)) - 1u);
        __m512i a = _mm512_maskz_loadu_epi32(mask, in + i);
        __m512i b = _mm512_maskz_loadu_epi32(mask, out + i);
        _mm512_mask_storeu_epi32(out + i, mask, _mm512_add_epi32(b, _mm512_add_epi32(a, a)));
    }
}

int check_counts(uint32_t reference[5][LIMIT + 1])
{
    add_pair *const methods[] = {pair8, pair16};
    for (size_t m = 0; m < 2; ++m) {
        uint32_t rows[2][LIMIT + 1] = {{1}};
        for (int k = 1; k <= 4; ++k) {
            const uint32_t *prev = rows[(k-1) % 2];
            uint32_t *next = rows[k % 2];
            memcpy(next, prev, sizeof rows[0]); /* coordinate zero */
            for (size_t x = 1; x*x <= LIMIT; ++x)
                methods[m](next + x*x, prev, LIMIT + 1 - x*x);
            if (memcmp(reference[k], next, sizeof rows[0]) != 0)
                return 0;
        }
    }
    return 1;
}
