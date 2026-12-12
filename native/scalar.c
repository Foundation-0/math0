#include "kernels.h"

/* Unsigned arithmetic also covers products above the signed 128-bit limit. */
__extension__ typedef unsigned __int128 uint128;

void scalar(size_t n, size_t stride, const uint64_t *restrict in, uint64_t *restrict out)
{
    for (size_t i = 0; i < n; ++i) {
        const uint64_t a = in[i];
        const uint64_t p1 = in[stride + i];
        const uint64_t p2 = in[2 * stride + i];
        const uint64_t q1 = in[3 * stride + i];
        const uint64_t q2 = in[4 * stride + i];
        const uint64_t d = in[5 * stride + i];
        const uint64_t p = a * p1 + p2;
        const uint64_t q = a * q1 + q2;
        const uint128 det = (uint128)p * q1 - (uint128)p1 * q;
        const uint128 norm = (uint128)p * p - (uint128)(d * q) * q;

        out[i] = p;
        out[stride + i] = q;
        out[2 * stride + i] = (uint64_t)det;
        out[3 * stride + i] = (uint64_t)(det >> 64);
        out[4 * stride + i] = (uint64_t)norm;
        out[5 * stride + i] = (uint64_t)(norm >> 64);
    }
}
