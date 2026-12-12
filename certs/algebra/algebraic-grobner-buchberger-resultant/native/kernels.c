#include "engine.h"

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>
#define X86 1
#endif

/* Keep target-specific instructions inside their attributed functions. */
#define cmp(a, b) pick(gt(a, b), splat(1), pick(gt(b, a), splat(-1), splat(0)))
#define first(a, b) pick(eq(a, splat(0)), b, a)

#define FN(name) scalar_##name
#define TARGET
#define LANES 1
#define Vec int64_t
#define load(p) (*(p))
#define store(p, x) (*(p) = (x))
#define splat(x) ((int64_t)(x))
#define add(a, b) ((a) + (b))
#define sub(a, b) ((a) - (b))
#define mul(a, b) ((a) * (b))
#define gt(a, b) ((a) > (b))
#define eq(a, b) ((a) == (b))
#define pick(m, a, b) ((m) ? (a) : (b))
#define quotient(a, b) ((a) / (b))
#include "kernel.inc"
#undef FN
#undef TARGET
#undef LANES
#undef Vec
#undef load
#undef store
#undef splat
#undef add
#undef sub
#undef mul
#undef gt
#undef eq
#undef pick
#undef quotient

#ifdef X86
#define FN(name) avx2_##name
#define TARGET __attribute__((target("avx2")))
#define LANES 4
#define Vec __m256i
#define load(p) _mm256_loadu_si256((const __m256i *)(p))
#define store(p, x) _mm256_storeu_si256((__m256i *)(p), (x))
#define splat _mm256_set1_epi64x
#define add _mm256_add_epi64
#define sub _mm256_sub_epi64
#define gt _mm256_cmpgt_epi64
#define eq _mm256_cmpeq_epi64
#define pick(m, a, b) _mm256_blendv_epi8((b), (a), (m))
#define mul32 _mm256_mul_epu32
#define left _mm256_slli_epi64
#define right _mm256_srli_epi64
#define mul avx2_mul
#define quotient avx2_quotient
#include "packed.inc"
#include "kernel.inc"
#undef FN
#undef TARGET
#undef LANES
#undef Vec
#undef load
#undef store
#undef splat
#undef add
#undef sub
#undef gt
#undef eq
#undef pick
#undef mul32
#undef left
#undef right
#undef mul
#undef quotient

#define FN(name) avx512_##name
#define TARGET __attribute__((target("avx512f")))
#define LANES 8
#define Vec __m512i
#define load(p) _mm512_loadu_si512(p)
#define store(p, x) _mm512_storeu_si512(p, x)
#define splat _mm512_set1_epi64
#define add _mm512_add_epi64
#define sub _mm512_sub_epi64
#define gt _mm512_cmpgt_epi64_mask
#define eq _mm512_cmpeq_epi64_mask
#define pick(m, a, b) _mm512_mask_blend_epi64((m), (b), (a))
#define mul32 _mm512_mul_epu32
#define left _mm512_slli_epi64
#define right _mm512_srli_epi64
#define mul avx512_mul
#define quotient avx512_quotient
#include "packed.inc"
#include "kernel.inc"
#endif

static const Engine scalar = {"scalar", 1, scalar_uni, scalar_multi};
#ifdef X86
static const Engine avx2 = {"avx2", 4, avx2_uni, avx2_multi};
static const Engine avx512 = {"avx512f", 8, avx512_uni, avx512_multi};
#endif

size_t available(const Engine *engines[3])
{
    size_t n = 0;
    engines[n++] = &scalar;
#ifdef X86
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        engines[n++] = &avx2;
    if (__builtin_cpu_supports("avx512f"))
        engines[n++] = &avx512;
#endif
    return n;
}

void univariate(const Engine *engine, int d, size_t count, const UniInput *in,
                UniOutput *out, Fault fault)
{
    size_t packed = count - count % engine->width;
    engine->uni(d, 0, packed, in, out, fault);
    if (packed < count)
        scalar.uni(d, packed, count, in, out, fault);
}

void multivariate(const Engine *engine, size_t count, const MultiInput *in,
                  MultiOutput *out, Fault fault)
{
    size_t packed = count - count % engine->width;
    engine->multi(0, packed, in, out, fault);
    if (packed < count)
        scalar.multi(packed, count, in, out, fault);
}
