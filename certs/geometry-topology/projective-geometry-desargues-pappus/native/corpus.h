#ifndef CORPUS_H
#define CORPUS_H

#include "geometry.h"

void require(bool ok, const char *message);
void generate(Batch *b);
void boundary_cases(Batch *b);
bool bounded(const Batch *b);
void check_valid(const Batch *b, const Results *r);
void corrupt(Batch *b, Results *r);

#endif
