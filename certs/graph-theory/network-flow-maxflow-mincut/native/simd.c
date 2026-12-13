#include "checks.h"
#include <string.h>

#if defined(__x86_64__) || defined(__i386__)
#define WIDTH 4
#define TARGET __attribute__((target("avx2")))
#define NAME(x) x##_avx2
#include "lanes.h"
#undef WIDTH
#undef TARGET
#undef NAME

#define WIDTH 8
#define TARGET __attribute__((target("avx512f")))
#define NAME(x) x##_avx512f
#include "lanes.h"
#undef WIDTH
#undef TARGET
#undef NAME
#endif

/* The compiler's feature probes account for OS register state support. */
size_t available(const Backend **list)
{
    size_t n = 0;
    list[n++] = &scalar;
#if defined(__x86_64__) || defined(__i386__)
    static const Backend avx2 = {"AVX2", flow_avx2, matching_avx2};
    static const Backend avx512f = {"AVX-512F", flow_avx512f, matching_avx512f};
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        list[n++] = &avx2;
    if (__builtin_cpu_supports("avx512f"))
        list[n++] = &avx512f;
#endif
    return n;
}
