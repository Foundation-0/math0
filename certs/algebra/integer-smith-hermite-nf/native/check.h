#ifndef CHECK_H
#define CHECK_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum { MAX_DIM = 32, MAX_BATCH = 128 };

typedef struct {
    char kind;
    size_t m, n;
    int64_t *data;
} Record;

_Noreturn void fail(const char *reason);
void *allocate(size_t count, size_t size);
void select_engines(void);

/* Nonempty, like-shaped records with bounded dimensions. */
bool check(const Record *records, size_t count, bool inject_fault);
void benchmark(const Record *records, size_t count);

#endif
