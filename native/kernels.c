#include "native.h"

#include <string.h>

/* Compile the same unsigned arithmetic for scalar words and packed lanes.
   Only the functions using wide registers have a target attribute. */
#define LABEL "scalar"
#define FN(f) scalar_##f
#define TARGET
#define U32 uint32_t
#define U64 uint64_t
#include "batch.h"

#if defined(__i386__) || defined(__x86_64__)
typedef uint32_t words8 __attribute__((vector_size(32)));
typedef uint64_t pairs4 __attribute__((vector_size(32)));
#define LABEL "avx2"
#define FN(f) avx2_##f
#define TARGET __attribute__((target("avx2")))
#define U32 words8
#define U64 pairs4
#include "batch.h"

typedef uint32_t words16 __attribute__((vector_size(64)));
typedef uint64_t pairs8 __attribute__((vector_size(64)));
#define LABEL "avx512f"
#define FN(f) avx512_##f
#define TARGET __attribute__((target("avx512f")))
#define U32 words16
#define U64 pairs8
#include "batch.h"
#endif

size_t dispatch(const Engine *engines[3])
{
    size_t count = 0;
#if defined(__i386__) || defined(__x86_64__)
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx512f"))
        engines[count++] = &avx512_engine;
    if (__builtin_cpu_supports("avx2"))
        engines[count++] = &avx2_engine;
#endif
    engines[count++] = &scalar_engine;
    return count;
}
