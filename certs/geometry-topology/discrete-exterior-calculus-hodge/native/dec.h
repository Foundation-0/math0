#ifndef DEC_H
#define DEC_H

#include <stdint.h>

enum { SECTORS = 7, V = 2 * SECTORS, E = 4 * SECTORS, F = 2 * SECTORS, BATCH = 64 };

typedef struct {
    int tail[E], head[E];
    int edge[F][3], sign[F][3];
    int64_t weight[E];
} Mesh;

/*
 * Each column is a certificate. The driver supplies bounded inputs only.
 * With M = 2^21, |alpha - 2^36| <= M, |beta| <= 6M, |coexact| <= 12M,
 * |harmonic| <= 3M, |flow| <= 17M. Even injected faults leave edge
 * components below 18M and weights at most 4. Every product takes factors
 * smaller than 72M < 2^31, so signed widening multiplies are exact.
 * The energy balance is bounded by 4 * E * 4 * (18M)^2 < 2^60.
 */
typedef int64_t Row[BATCH];

typedef struct {
    Row alpha[V], beta[F], flow[E], coexact[E], harmonic[E];
} Input;

typedef struct {
    Row gradient[E], curl[F], divergence[V], reconstructed[E];
    Row nil[F], coexact_error[E], harmonic_curl[F], harmonic_div[V], coexact_div[V];
    Row dot[3], energy[4], balance;
} Output;

typedef void Kernel(const Mesh *, const Input *, Output *);

typedef struct {
    const char *name;
    Kernel *run;
} Engine;

int engines(Engine available[3]);

#endif
