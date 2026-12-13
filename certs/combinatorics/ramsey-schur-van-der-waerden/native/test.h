#ifndef TEST_H
#define TEST_H

#include "kernels.h"

#include <stdio.h>
#include <stdlib.h>

enum { PATHS = 3 };
static const Kernel *const paths[PATHS] = {&scalar, &avx2, &avx512f};

static void require_cpu(void)
{
    if (!__builtin_cpu_supports("avx2") || !__builtin_cpu_supports("avx512f")) {
        fputs("The full native comparison requires AVX2 and AVX-512F.\n", stderr);
        exit(EXIT_FAILURE);
    }
}

static uint64_t sample(void)
{
    static uint64_t state = UINT64_C(0xd1b54a32d192ed03);
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return state;
}

static uint64_t bit(unsigned i)
{
    return UINT64_C(1) << i;
}

static void random_graph(unsigned n, Batch *adj)
{
    for (unsigned i = 0; i < n; ++i)
        adj[i] = (Batch){0};
    for (unsigned i = 0; i < n; ++i) {
        for (unsigned j = i + 1; j < n; ++j) {
            uint64_t colours = sample();
            for (unsigned l = 0; l < LANES; ++l) {
                if (colours & bit(l)) {
                    adj[i].bits[l] |= bit(j);
                    adj[j].bits[l] |= bit(i);
                }
            }
        }
    }
}

#endif
