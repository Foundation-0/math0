#ifndef CERT_CORE_H
#define CERT_CORE_H

#include <stddef.h>
#include <string.h>

#define MAXV 32
#define MAX_EXP 65535

/* Values are normalized in the active field. Polynomials belong to the
   current record's arena. Treat them as immutable, including their terms. */
typedef __int128 Int;
typedef struct { Int num, den; } Rat;
typedef struct { Rat c; int e[MAXV]; } Term;
typedef struct { int len; Term *t; } Poly;

extern int n, prime;
void check(int condition, const char *message);
void *alloc(size_t bytes);
void *mark(void);
void release(void *position);
void reset_arena(void);

char **next(const char *tag, int count);
int nat(const char *s, int bound);
Rat rational(const char *s);
Poly *poly(const char *s);
void verify_record(const char *kind, const char *name);

Rat rat(Int a, Int b);
Rat radd(Rat a, Rat b);
Rat rsub(Rat a, Rat b);
Rat rmul(Rat a, Rat b);
Rat rdiv(Rat a, Rat b);
int req(Rat a, Rat b);

/* Exponents are in variable order. cmp returns positive for a > b.
   The storage order is always descending lex, even for grevlex proofs. */
int cmp(const int *a, const int *b, int grevlex);
int divides(const int *divisor, const int *dividend);
Term *lt(Poly *a, int grevlex);
int degree(Poly *a);  /* -1 for zero */
int eq(Poly *a, Poly *b);
Poly *zero(void);
Poly *one(void);
Poly *constant(int a);
Poly *var(int i);
Poly *mono(Rat c, const int *e);
Poly *add(Poly *a, Poly *b);
Poly *sub(Poly *a, Poly *b);
Poly *scale(Poly *a, Rat c);
Poly *mul(Poly *a, Poly *b);
Poly *power(Poly *a, int exponent);
Poly *exact_div(Poly *a, Poly *b);

#endif
