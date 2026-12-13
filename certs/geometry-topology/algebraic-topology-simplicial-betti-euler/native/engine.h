#ifndef SIMPLICIAL_ENGINE_H
#define SIMPLICIAL_ENGINE_H

#include <stdint.h>

enum { LEVELS = 6, WIDTH = 2048, WORDS = (WIDTH + 63) / 64, PATHS = 3 };
/* The part number is the mask of required memberships. */
enum { UNION = 0, LEFT = 1, RIGHT = 2, BOTH = 3, PARTS };

typedef struct {
    int f[PARTS], rank, beta, delta;
    int32_t mask[WIDTH];              /* memberships in A and B */
    int face[WIDTH][LEVELS];          /* signed, one-based row numbers */
} Level;

typedef struct {
    int length, chi[PARTS];
    Level level[LEVELS];
} Complex;

typedef struct {
    const char *name;
    void (*product)(int rows, int terms, const int32_t *const column[],
                    const int sign[], int32_t *out);
    void (*add)(int words, uint64_t *x, const uint64_t *y);
    void (*euler)(int count, const int32_t *mask, int sign, int chi[PARTS]);
} Engine;

int engines(Engine out[PATHS]);
int rank_f2(const Engine *engine, int rows, int cols, uint64_t *matrix);

void pack(int k, const Level *level, int part, int rows, uint64_t *matrix);
void expand(int k, const Level *level, int rows, int32_t *matrix);
int chain(const Engine *engine, int rows, const int32_t *lower, int k, const Level *upper);
void require(int ok, const char *message);
void make_fan(Complex *example);
void benchmark(int count, const Engine paths[]);

#endif
