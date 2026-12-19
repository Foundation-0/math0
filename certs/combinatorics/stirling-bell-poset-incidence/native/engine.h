#ifndef ENGINE_H
#define ENGINE_H

#include "kernels.h"

enum {
    STIRLING_PAIRS = 48, LATTICES = 12, VARIANTS = 4,
    INVERSE_PAIRS = STIRLING_PAIRS + LATTICES * VARIANTS,
    PAIRS = INVERSE_PAIRS + 1, MAX_WORDS = 203 * 208,
    BELL_ROWS = 512, MODULI = 9, TOUCHARD = (MODULI + 1) * BELL_ROWS,
    MARGINS = 600, VALLEYS = 44, HARPER = 2048, PATHS = 3
};

typedef struct {
    size_t n, stride;
    uint64_t *left, *right;
} Pair;

typedef struct {
    Pair pairs[PAIRS];
    uint64_t dense[2][33 * 40];
    uint64_t lhs[TOUCHARD], b0[TOUCHARD], b1[TOUCHARD], p[TOUCHARD], residues[TOUCHARD];
    uint64_t left[3 * HARPER], centre[3 * HARPER], right[3 * HARPER], signs[HARPER];
} Corpus;

extern const Kernels *const paths[PATHS];
extern const char *const names[PATHS];

_Noreturn void fail(const char *message);
void read_corpus(Corpus *data);
void release_corpus(Corpus *data);
void benchmark(const Corpus *data);

#endif
