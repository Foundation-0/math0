/* Exact signed matrix products. Each entry occupies a sign word (1 for
 * negative) followed by w magnitude limbs, least significant first. */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

enum { MAX_DIM = 512, MAX_LIMBS = 512, MAX_WORDS = 1 << 23 };

static int add_product(uint32_t *sum, const uint32_t *x, const uint32_t *y,
                       size_t w)
{
    for (size_t i = 0; i < w; ++i) {
        if (x[i] == 0)
            continue;
        uint64_t carry = 0;
        for (size_t j = 0; j < w; ++j) {
            /* (B-1)^2 + 2(B-1) = B^2-1, for B = 2^32. */
            uint64_t v = (uint64_t)x[i] * y[j] + sum[i + j] + carry;
            sum[i + j] = (uint32_t)v;
            carry = v >> 32;
        }
        for (size_t k = i + w; carry; ++k) {
            if (k >= 2 * w + 1)
                return -1;
            uint64_t v = (uint64_t)sum[k] + carry;
            sum[k] = (uint32_t)v;
            carry = v >> 32;
        }
    }
    return 0;
}

/* A, B and C are concatenated in row-major order. Return 0 for AB = C,
 * 1 for unequal matrices and -1 for a malformed or oversized request. */
int z_product(size_t m, size_t n, size_t p, size_t w,
              const uint32_t *packed, size_t words)
{
    if (m > MAX_DIM || n > MAX_DIM || p > MAX_DIM || !w || w > MAX_LIMBS)
        return -1;
    const size_t stride = w + 1;
    if (words > MAX_WORDS || words != stride * (m*n + n*p + m*p) ||
        (words && !packed) || (uint64_t)m*n*p*w*w > (UINT64_C(1) << 28))
        return -1;
    for (size_t offset = 0; offset < words; offset += stride) {
        if (packed[offset] > 1)
            return -1;
        if (packed[offset]) {
            uint32_t magnitude = 0;
            for (size_t k = 1; k <= w; ++k)
                magnitude |= packed[offset + k];
            if (!magnitude)
                return -1;
        }
    }
    if (!m || !p)
        return 0;

    const uint32_t *b = packed + m*n*stride;
    const uint32_t *c = b + n*p*stride;
    /* The positive and negative parts of each AB-C entry are individually
     * bounded by (n+1) B^(2w). Since n+1 < B, one extra limb suffices. */
    uint32_t sum[2][2 * MAX_LIMBS + 1];
    const size_t bytes = (2*w + 1) * sizeof(uint32_t);
    for (size_t i = 0; i < m; ++i) {
        for (size_t j = 0; j < p; ++j, c += stride) {
            memset(sum[0], 0, bytes);
            memset(sum[1], 0, bytes);
            memcpy(sum[1 - c[0]], c + 1, w * sizeof(uint32_t));
            for (size_t k = 0; k < n; ++k) {
                const uint32_t *x = packed + (i*n + k) * stride;
                const uint32_t *y = b + (k*p + j) * stride;
                if (add_product(sum[x[0] ^ y[0]], x + 1, y + 1, w))
                    return -1;
            }
            if (memcmp(sum[0], sum[1], bytes))
                return 1;
        }
    }
    return 0;
}
