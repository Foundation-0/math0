#include "dec.h"

#define NAME scalar
#define ATTR
#define LANES 1
#define REG int64_t
#define ZERO() INT64_C(0)
#define SPLAT(x) (x)
#define READ(p) (*(p))
#define WRITE(p, x) (*(p) = (x))
#define ADD(x, y) ((x) + (y))
#define SUB(x, y) ((x) - (y))
#define MUL(x, y) ((x) * (y))
#include "kernel.inc"

#if (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__))
#define X86_SIMD
#include <immintrin.h>

#define NAME avx2
#define ATTR __attribute__((target("avx2")))
#define LANES 4
#define REG __m256i
#define ZERO _mm256_setzero_si256
#define SPLAT _mm256_set1_epi64x
#define READ(p) _mm256_loadu_si256((const __m256i *)(p))
#define WRITE(p, x) _mm256_storeu_si256((__m256i *)(p), (x))
#define ADD _mm256_add_epi64
#define SUB _mm256_sub_epi64
#define MUL _mm256_mul_epi32
#include "kernel.inc"

#define NAME avx512f
#define ATTR __attribute__((target("avx512f")))
#define LANES 8
#define REG __m512i
#define ZERO _mm512_setzero_si512
#define SPLAT _mm512_set1_epi64
#define READ _mm512_loadu_si512
#define WRITE _mm512_storeu_si512
#define ADD _mm512_add_epi64
#define SUB _mm512_sub_epi64
#define MUL _mm512_mul_epi32
#include "kernel.inc"
#endif

/* Feature checks include operating system support for the register state. */
int engines(Engine available[3])
{
    int count = 0;
    available[count++] = (Engine){"scalar", scalar};
#ifdef X86_SIMD
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        available[count++] = (Engine){"avx2", avx2};
    if (__builtin_cpu_supports("avx512f"))
        available[count++] = (Engine){"avx512f", avx512f};
#endif
    return count;
}
