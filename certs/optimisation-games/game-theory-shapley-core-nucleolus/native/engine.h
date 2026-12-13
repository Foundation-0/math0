#ifndef GAME_ENGINE_H
#define GAME_ENGINE_H

#include <stdint.h>

enum { PLAYERS = 6, SETS = 1 << PLAYERS, LANES = 8 };
typedef int64_t Row[LANES];

/* Each column is an independent game. All eight have the same player count. */
typedef struct {
    unsigned n;
    Row v[SETS], x[PLAYERS], weight[SETS], denominator;
} Batch;

typedef struct {
    Row excess[SETS], shapley[PLAYERS];  /* Shapley is scaled by n! */
    Row core, convex, obstruction;
} Answer;

typedef struct {
    Answer answer;
    Row incidence[PLAYERS], lhs, rhs;
    Row slack[SETS * SETS];             /* S * 2^n + T */
} Result;

typedef void Kernel(const Batch *, Result *);
Kernel scalar;
#if defined(__x86_64__) || defined(__i386__)
#define HAVE_TARGETS 1
Kernel avx2, avx512f;
#endif

#endif
