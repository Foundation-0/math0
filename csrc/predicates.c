#include "predicates.h"

/* Translating by the last point bounds every component by 28000.
   Both squared lengths and crosses fit signed 32 bits (2*28000^2).
   The three lifted products sum to at most 7375872000000000000
   in magnitude, including every partial sum. */
#define TERM_BOUND (8LL * DC_LIMIT * DC_LIMIT)
_Static_assert(TERM_BOUND <= INT32_MAX, "cross or lift may overflow");
_Static_assert(TERM_BOUND <= INT64_MAX / 3 / TERM_BOUND, "incircle may overflow");

static int valid(int32_t x)
{
    const uint32_t shifted = (uint32_t)x + DC_LIMIT;
    return shifted <= 2u * DC_LIMIT;
}

static int scalar(int pred, size_t i, size_t n, const int32_t *v, int32_t *out)
{
    for (; i < n; ++i) {
        const int32_t ax = v[i], ay = v[n+i], bx = v[2*n+i], by = v[3*n+i];
        const int32_t cx = v[4*n+i], cy = v[5*n+i];
        if (!(valid(ax) & valid(ay) & valid(bx) & valid(by) & valid(cx) & valid(cy)))
            return DC_RANGE;
        int64_t det;
        if (pred == DC_ORIENT2D) {
            det = (int64_t)(ax-cx) * (by-cy) - (int64_t)(ay-cy) * (bx-cx);
        } else {
            const int32_t dx = v[6*n+i], dy = v[7*n+i];
            if (!(valid(dx) & valid(dy)))
                return DC_RANGE;
            const int64_t x = ax-dx, y = ay-dy;
            const int64_t s = bx-dx, t = by-dy;
            const int64_t u = cx-dx, w = cy-dy;
            det = (x*x + y*y) * (s*w - t*u)
                + (s*s + t*t) * (u*y - w*x)
                + (u*u + w*w) * (x*t - y*s);
        }
        out[i] = (det > 0) - (det < 0);
    }
    return DC_OK;
}

#if !defined(DC_SCALAR_ONLY) && (defined(__x86_64__) || defined(__i386__)) \
    && (defined(__GNUC__) || defined(__clang__))
#define DC_X86 1
#include <immintrin.h>

#define LANES 8
#include "simd.inc"
#undef LANES

#define LANES 16
#include "simd.inc"
#undef LANES
#else
#define DC_X86 0
#endif

int dc_resolve(int backend)
{
#if DC_X86
    if ((backend == DC_AUTO || backend == DC_AVX512F)
            && __builtin_cpu_supports("avx512f"))
        return DC_AVX512F;
    if ((backend == DC_AUTO || backend == DC_AVX2)
            && __builtin_cpu_supports("avx2"))
        return DC_AVX2;
#endif
    if (backend == DC_SCALAR || backend == DC_AUTO)
        return DC_SCALAR;
    if (backend == DC_AVX512F || backend == DC_AVX2)
        return DC_UNSUPPORTED;
    return DC_INVALID;
}

int dc_batch(int pred, int backend, size_t n, const int32_t *v, int32_t *out)
{
    if ((pred != DC_ORIENT2D && pred != DC_INCIRCLE)
            || n > SIZE_MAX / (2 * (size_t)pred * sizeof(*v)) || (n && (!v || !out)))
        return DC_INVALID;
    const int path = dc_resolve(backend);
    if (path < 0)
        return path;
#if DC_X86
    if (path == DC_AVX512F)
        return avx512_batch(pred, n, v, out);
    if (path == DC_AVX2)
        return avx2_batch(pred, n, v, out);
#endif
    return scalar(pred, 0, n, v, out);
}
