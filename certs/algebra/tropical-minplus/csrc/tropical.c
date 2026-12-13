#include "tropical.h"

#include <string.h>

#if !defined(TROP_PORTABLE) && (defined(__i386__) || defined(__x86_64__)) && \
    (defined(__GNUC__) || defined(__clang__))
#define TROP_X86 1
#include <immintrin.h>
#define AVX2 __attribute__((target("avx2")))
#define AVX512F __attribute__((target("avx512f")))
#else
#define TROP_X86 0
#endif

int trop_supported(int isa)
{
    switch (isa) {
    case TROP_AUTO:
    case TROP_SCALAR:
        return 1;
#if TROP_X86
    case TROP_AVX2:
        return __builtin_cpu_supports("avx2") != 0;
    case TROP_AVX512F:
        return __builtin_cpu_supports("avx512f") != 0;
#endif
    default:
        return 0;
    }
}

static int choose_isa(int isa)
{
    if (isa != TROP_AUTO)
        return trop_supported(isa) ? isa : -1;
    if (trop_supported(TROP_AVX512F))
        return TROP_AVX512F;
    return trop_supported(TROP_AVX2) ? TROP_AVX2 : TROP_SCALAR;
}

/* Refuse unrepresentable spans before any index or byte count is formed. */
static int fits(size_t rows, size_t cols, size_t width)
{
    return rows && cols && rows <= PTRDIFF_MAX / width / cols;
}

static int overlaps(const void *a, size_t a_bytes, const void *b, size_t b_bytes)
{
    uintptr_t x = (uintptr_t)a, y = (uintptr_t)b;
    return x <= y ? y - x < a_bytes : x - y < b_bytes;
}

#if TROP_X86
#define min256_32 _mm256_min_epi32
#define max256_32 _mm256_max_epi32
#define splat256_32 _mm256_set1_epi32
#define splat256_64 _mm256_set1_epi64x
typedef __mmask16 mask512_32;
typedef __mmask8 mask512_64;

/* AVX2 has signed 64-bit comparisons but lacks 64-bit minimum and maximum. */
static inline AVX2 __m256i min256_64(__m256i a, __m256i b)
{
    return _mm256_blendv_epi8(a, b, _mm256_cmpgt_epi64(a, b));
}

static inline AVX2 __m256i max256_64(__m256i a, __m256i b)
{
    return _mm256_blendv_epi8(b, a, _mm256_cmpgt_epi64(a, b));
}
#endif

/* Instantiate the same schedule and checks for both signed integer widths. */
#define JOIN_(a, b) a##b
#define JOIN(a, b) JOIN_(a, b)
#define FN(name) JOIN(name, BITS)

#define BITS 32
#define T int32_t
#define LOW INT32_MIN
#define HIGH INT32_MAX
#include "kernel.inc"
#undef HIGH
#undef LOW
#undef T
#undef BITS

#define BITS 64
#define T int64_t
#define LOW INT64_MIN
#define HIGH INT64_MAX
#include "kernel.inc"
