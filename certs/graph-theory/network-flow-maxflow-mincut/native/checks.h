#ifndef CHECKS_H
#define CHECKS_H

#include <stddef.h>
#include <stdint.h>

/* Each column holds a separate certificate. Unused edges and rows are zero. */
enum { LANES = 8, VERTICES = 60, EDGES = 4096 };
typedef struct { uint64_t x[LANES]; } Row;
typedef struct { Row u, v, capacity, flow; } Edge;
typedef struct {
    size_t n, m;  /* maxima over lanes */
    Row sink, value, side;
    Edge *edges;
} Flow;

typedef struct { Row adjacent, matched; } Choices;
typedef struct {
    size_t n;
    Row left_size, cover_l, cover_r, hall, deficit;
    Choices *rows;
} Bipartite;

enum FlowError {
    BOUNDS = 1, SOURCE = 2, SINK = 4, INTERIOR = 8,
    FORWARD = 16, BACKWARD = 32, CUT_VALUE = 64, PARTITION = 128
};
enum MatchingError {
    NONEDGE = 1, LEFT_REPEAT = 2, RIGHT_REPEAT = 4, UNCOVERED = 8,
    CARDINALITY = 16, DEFICIT = 32, HALL = 64
};

/* Compare computed quantities as well as error bits, even on valid packets.
   Flow: source outflow, cut capacity, sink inflow.
   Bipartite: matching size, cover size, neighborhood size. */
typedef struct { Row errors, primal, dual, witness; } Result;
typedef struct {
    const char *name;
    void (*flow)(const Flow *, Result *);
    void (*matching)(const Bipartite *, Result *);
} Backend;

extern const Backend scalar;
size_t available(const Backend **list);

#endif
