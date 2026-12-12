#ifndef TYPES_H
#define TYPES_H

#include <stdint.h>

typedef struct {
    int64_t area2, interior, boundary;
} Pick;

typedef struct {
    int64_t lo[3], hi[3], planes[16][4], nplanes;
    int64_t t, closed, interior, c6[4], h[4];
} Solid;

#endif
