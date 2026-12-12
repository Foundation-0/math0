#ifndef CHECK_H
#define CHECK_H

#include <stdint.h>
#include <stdio.h>

FILE *open_table(const char *dir, const char *name);
int read_row(FILE *f, int64_t *row, size_t count);
int end_table(FILE *f);

enum { LIMIT = 4096 };
int check_counts(uint32_t reference[5][LIMIT + 1]);
int check_theorems(const char *dir);
int check_algebra(const char *dir);
int check_batch(const char *path, int benchmark);

#endif
