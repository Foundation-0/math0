#ifndef NIMBER_ENGINE_H
#define NIMBER_ENGINE_H

#include <stddef.h>
#include <stdint.h>

enum { CAPACITY = 4104, HEAPS = 64, ENGINES = 3 };
typedef uint64_t word;

/* Column h stores heap h of all positions. Unused heaps may be zero-padded. */
struct positions {
    word heap[HEAPS][CAPACITY];
};

struct moves {
    word sum[CAPACITY];
    word index[CAPACITY];  /* k when there is no move to zero */
    word value[CAPACITY];  /* replacement, or zero if index == k */
    word post[CAPACITY];   /* XOR recomputed from the modified position */
};

/* The caller supplies n <= CAPACITY and k <= HEAPS. */
struct engine {
    const char *name;
    void (*nim)(size_t n, size_t k, const struct positions *, struct moves *);
    void (*mex)(size_t n, const word *mask, word *out);
};

/* Return all supported engines, scalar first and preferred dispatch last. */
size_t detect(const struct engine *list[ENGINES]);

#endif
