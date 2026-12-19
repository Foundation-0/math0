#include "stiff.h"

#if (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__)) && !defined(STIFF_SCALAR_ONLY)
#include <immintrin.h>
#define STIFF_X86 1
#endif

int stiff_supported(int isa)
{
    switch (isa) {
    case STIFF_AUTO:
    case STIFF_SCALAR:
        return 1;
#ifdef STIFF_X86
    case STIFF_AVX2:
        return !!__builtin_cpu_supports("avx2");
    case STIFF_AVX512F:
        return !!__builtin_cpu_supports("avx512f");
#endif
    default:
        return 0;
    }
}

static int resolve(int isa)
{
    if (isa < STIFF_AUTO || isa > STIFF_AVX512F)
        return STIFF_INVALID;
    if (isa == STIFF_AUTO) {
        if (stiff_supported(STIFF_AVX512F))
            return STIFF_AVX512F;
        return stiff_supported(STIFF_AVX2) ? STIFF_AVX2 : STIFF_SCALAR;
    }
    return stiff_supported(isa) ? isa : STIFF_UNSUPPORTED;
}

static int bad_buffer(size_t n, const int64_t *p)
{
    return n && (!p || n > SIZE_MAX / sizeof(*p)
                 || (uintptr_t)p > UINTPTR_MAX - n * sizeof(*p));
}

static int overlaps(size_t n, const int64_t *a, const int64_t *b)
{
    uintptr_t i = (uintptr_t)a, j = (uintptr_t)b;
    return (i < j ? j - i : i - j) < n * sizeof(*a);
}

/* Factor for the state, or for the BDF2 numerator 4*u - v. */
static void factor(int method, int64_t x, int64_t *p, int64_t *q)
{
    switch (method) {
    case STIFF_BE:
        *p = 1;
        *q = 1 + x;
        break;
    case STIFF_CN:
        *p = 2 - x;
        *q = 2 + x;
        break;
    case STIFF_RADAU2:
        *p = 6 - 2*x;
        *q = 6 + 4*x + x*x;
        break;
    default:
        *p = 1;
        *q = 3 + 2*x;
        break;
    }
}

static void step_scalar(int method, size_t n, uint32_t steps, const int64_t *x,
                        int64_t *state, int64_t *prev)
{
    for (size_t i = 0; i < n; ++i) {
        int64_t p, q, u = state[i];
        factor(method, x[i], &p, &q);
        if (method == STIFF_BDF2) {
            int64_t v = prev[i];
            for (uint32_t k = 0; k < steps; ++k) {
                int64_t next = (4*u - v) / q;
                v = u;
                u = next;
            }
            prev[i] = v;
        } else {
            for (uint32_t k = 0; k < steps; ++k)
                u = u*p / q;
        }
        state[i] = u;
    }
}

static void margin_scalar(int method, size_t n, const int64_t *y, int64_t *out)
{
    for (size_t i = 0; i < n; ++i) {
        int64_t t = y[i] * y[i];
        switch (method) {
        case STIFF_E_BE:     out[i] = t; break;
        case STIFF_E_CN:     out[i] = 0; break;
        case STIFF_E_RADAU2: out[i] = t*t; break;
        case STIFF_E_EULER:  out[i] = -t; break;
        default:             out[i] = t*t*t*(8-t); break;
        }
    }
}

#ifdef STIFF_X86
/* ceil(p * 2^64 / q) in two base-2^32 digits. Identity lanes bypass it. */
static uint64_t multiplier(uint64_t p, uint64_t q)
{
    if (p == q)
        return 0;
    uint64_t first = p << 32;
    uint64_t second = (first % q) << 32;
    return ((first / q) << 32) + (second + q - 1) / q;
}

#define V __m256i
#define LANES 4
#define FN(name) name##_avx2
#define TARGET __attribute__((target("avx2")))
#define INTRIN(name) _mm256_##name
#define LOAD(p) _mm256_loadu_si256((const __m256i_u *)(p))
#define STORE(p, v) _mm256_storeu_si256((__m256i_u *)(p), (v))
#define SIGN(v) _mm256_cmpgt_epi64(_mm256_setzero_si256(), (v))
#define ZERO _mm256_setzero_si256()
#define SET1(v) _mm256_set1_epi64x(v)
#define XOR(a,b) _mm256_xor_si256((a), (b))
#define KEEP_ZERO(x,a,b) _mm256_blendv_epi8((b), (a), _mm256_cmpeq_epi64((x), ZERO))
#include "vector.inc"

#define V __m512i
#define LANES 8
#define FN(name) name##_avx512f
#define TARGET __attribute__((target("avx512f")))
#define INTRIN(name) _mm512_##name
#define LOAD(p) _mm512_loadu_si512(p)
#define STORE(p, v) _mm512_storeu_si512((p), (v))
#define SIGN(v) _mm512_srai_epi64((v), 63)
#define ZERO _mm512_setzero_si512()
#define SET1(v) _mm512_set1_epi64(v)
#define XOR(a,b) _mm512_xor_si512((a), (b))
#define KEEP_ZERO(x,a,b) _mm512_mask_mov_epi64((b), _mm512_cmpeq_epi64_mask((x), ZERO), (a))
#include "vector.inc"
#endif

int stiff_step(int isa, int method, size_t n, uint32_t steps, const int64_t *x,
               int64_t *state, int64_t *prev)
{
    isa = resolve(isa);
    if (isa < 0)
        return isa;
    if (method < STIFF_BE || method > STIFF_BDF2 || bad_buffer(n, x)
        || bad_buffer(n, state) || overlaps(n, x, state))
        return STIFF_INVALID;
    if (method == STIFF_BDF2 && (bad_buffer(n, prev) || overlaps(n, prev, x)
                               || overlaps(n, prev, state)))
        return STIFF_INVALID;
    for (size_t i = 0; i < n; ++i) {
        if (x[i] < 0 || x[i] > STIFF_X_MAX
            || state[i] < -STIFF_LIMIT || state[i] > STIFF_LIMIT)
            return STIFF_RANGE;
        if (method == STIFF_BDF2 && (prev[i] < -STIFF_LIMIT || prev[i] > STIFF_LIMIT))
            return STIFF_RANGE;
    }
    if (!n || !steps)
        return STIFF_OK;
#ifdef STIFF_X86
    if (isa == STIFF_AVX512F)
        step_avx512f(method, n, steps, x, state, prev);
    else if (isa == STIFF_AVX2)
        step_avx2(method, n, steps, x, state, prev);
    else
#endif
        step_scalar(method, n, steps, x, state, prev);
    return STIFF_OK;
}

int stiff_margin(int isa, int method, size_t n, const int64_t *y, int64_t *out)
{
    isa = resolve(isa);
    if (isa < 0)
        return isa;
    if (method < STIFF_E_BE || method > STIFF_E_RK4 || bad_buffer(n, y)
        || bad_buffer(n, out) || overlaps(n, y, out))
        return STIFF_INVALID;
    for (size_t i = 0; i < n; ++i)
        if (y[i] < -STIFF_Y_MAX || y[i] > STIFF_Y_MAX)
            return STIFF_RANGE;
    if (!n)
        return STIFF_OK;
#ifdef STIFF_X86
    if (isa == STIFF_AVX512F)
        margin_avx512f(method, n, y, out);
    else if (isa == STIFF_AVX2)
        margin_avx2(method, n, y, out);
    else
#endif
        margin_scalar(method, n, y, out);
    return STIFF_OK;
}

int stiff_nonnegative(size_t n, const int64_t *out)
{
    if (bad_buffer(n, out))
        return STIFF_INVALID;
    for (size_t i = 0; i < n; ++i)
        if (out[i] < 0)
            return 0;
    return 1;
}
