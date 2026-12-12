/* Scalar arithmetic also checks the operand range of each narrow multiply. */
static inline int64_t narrow(int64_t a, int64_t b)
{
#ifdef CHECK_RANGES
    if (a < INT32_MIN || a > INT32_MAX || b < INT32_MIN || b > INT32_MAX)
        fail("multiply input would truncate");
#endif
    return a * b;
}

#define ATTR
#define RUN scalar
#define WIDTH 1
#define WORD int64_t
#define SET(a) ((int64_t)(a))
#define ADD(a, b) ((a) + (b))
#define SUB(a, b) ((a) - (b))
#define MUL(a, b) ((a) * (b))
#define NARROW narrow
#define LOAD(ptr) (*(ptr))
#define STORE(ptr, val) (*(ptr) = (val))
#include "kernels.h"

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>

/* Split into 32-bit limbs. The high-high term vanishes modulo 2^64.
 * The low 64 bits of signed and unsigned products agree. */
#define ATTR __attribute__((target("avx2")))
static ATTR inline __m256i product4(__m256i a, __m256i b)
{
    __m256i lo = _mm256_mul_epu32(a, b);
    __m256i hi = _mm256_add_epi64(_mm256_mul_epu32(_mm256_srli_epi64(a, 32), b),
                                  _mm256_mul_epu32(a, _mm256_srli_epi64(b, 32)));
    return _mm256_add_epi64(lo, _mm256_slli_epi64(hi, 32));
}

#define RUN avx2
#define WIDTH 4
#define WORD __m256i
#define SET _mm256_set1_epi64x
#define ADD _mm256_add_epi64
#define SUB _mm256_sub_epi64
#define MUL product4
#define NARROW _mm256_mul_epi32
#define LOAD(ptr) _mm256_loadu_si256((const __m256i_u *)(ptr))
#define STORE(ptr, val) _mm256_storeu_si256((__m256i_u *)(ptr), (val))
#include "kernels.h"

#define ATTR __attribute__((target("avx512f")))
static ATTR inline __m512i product8(__m512i a, __m512i b)
{
    __m512i lo = _mm512_mul_epu32(a, b);
    __m512i hi = _mm512_add_epi64(_mm512_mul_epu32(_mm512_srli_epi64(a, 32), b),
                                  _mm512_mul_epu32(a, _mm512_srli_epi64(b, 32)));
    return _mm512_add_epi64(lo, _mm512_slli_epi64(hi, 32));
}

#define RUN avx512f
#define WIDTH 8
#define WORD __m512i
#define SET _mm512_set1_epi64
#define ADD _mm512_add_epi64
#define SUB _mm512_sub_epi64
#define MUL product8
#define NARROW _mm512_mul_epi32
#define LOAD _mm512_loadu_si512
#define STORE _mm512_storeu_si512
#include "kernels.h"
#endif

typedef void (*batch_fn)(const struct plan *, const struct inputs *,
                         struct results *, size_t, size_t);
struct backend {
    const char *name;
    batch_fn run;
};

static int dispatch(struct backend backends[3])
{
    int count = 0;
    backends[count++] = (struct backend){"scalar", scalar};
#if defined(__x86_64__) || defined(__i386__)
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        backends[count++] = (struct backend){"avx2", avx2};
    if (__builtin_cpu_supports("avx512f"))
        backends[count++] = (struct backend){"avx512f", avx512f};
#endif
    return count;
}
