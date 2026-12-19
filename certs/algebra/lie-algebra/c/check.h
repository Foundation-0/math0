#ifndef LIE_CHECK_H
#define LIE_CHECK_H

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 Z;
enum { R = 10, NROOT = 240 };
typedef struct {
    const char *name;
    int n, a[R][R], d[R], adj[R][R], det;
    int h, dual, nr, roots[NROOT][R];
} System;

_Noreturn void fail(const char *reason);
static inline void check(bool valid, const char *reason) {
    if (!valid) fail(reason);
}
static inline Z add(Z a, Z b) {
    Z c;
    if (__builtin_add_overflow(a, b, &c)) fail("addition overflow");
    return c;
}
static inline Z sub(Z a, Z b) {
    Z c;
    if (__builtin_sub_overflow(a, b, &c)) fail("subtraction overflow");
    return c;
}
static inline Z mul(Z a, Z b) {
    Z c;
    if (__builtin_mul_overflow(a, b, &c)) fail("multiplication overflow");
    return c;
}
static inline int narrow(Z a) {
    check(a >= INT32_MIN && a <= INT32_MAX, "out of range");
    return (int)a;
}

void token(const char *expected);
void want(Z expected);
int take(int lo, int hi);
void endline(void);

void classification(System *s);
void geometry(System *s);
void representations(const System *s);
#endif
