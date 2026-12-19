#ifndef PARTITIONS_ENGINE_H
#define PARTITIONS_ENGINE_H
#include <stdint.h>

void report_coefficient(unsigned n, unsigned modulus, uint64_t coefficient);
void report_histogram(unsigned n, unsigned modulus, unsigned bucket,
                      int32_t rank_count, int32_t crank_count);

enum backend { SCALAR, AVX2, AVX512 };
const char *backend_name(enum backend mode);
double now_seconds(void);
void require(int ok, const char *what);
void series_check(enum backend mode, int benchmark);
void ferrers_check(enum backend mode, int benchmark);

#endif
