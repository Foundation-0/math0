#include "natural.h"
#include <string.h>

void natural(Nat *out, Int a)
{
    require(a >= 0);
    out->w[0] = (uint64_t)a;
    out->w[1] = (uint64_t)((UInt)a >> 64);
    out->n = out->w[1] ? 2 : 1;
}

static void copy(Nat *out, const Nat *a)
{
    out->n = a->n;
    memcpy(out->w, a->w, a->n * sizeof(a->w[0]));
}

void times(Nat *out, const Nat *a, const Nat *b)
{
    require(out != a && out != b && a->n + b->n <= CAP);
    out->n = a->n + b->n;
    memset(out->w, 0, out->n * sizeof(out->w[0]));
    for (unsigned i = 0; i < a->n; ++i) {
        uint64_t carry = 0;
        for (unsigned j = 0; j < b->n; ++j) {
            /* At most (B-1)^2 + 2(B-1) = B^2-1, B = 2^64. */
            UInt t = (UInt)a->w[i] * b->w[j] + out->w[i+j] + carry;
            out->w[i+j] = (uint64_t)t;
            carry = (uint64_t)(t >> 64);
        }
        out->w[i + b->n] = carry;
    }
    while (out->n > 1 && !out->w[out->n-1]) --out->n;
}

int compare(const Nat *a, const Nat *b)
{
    if (a->n != b->n) return a->n > b->n ? 1 : -1;
    for (unsigned i = a->n; i > 0; --i)
        if (a->w[i-1] != b->w[i-1]) return a->w[i-1] > b->w[i-1] ? 1 : -1;
    return 0;
}

static void power(Nat *out, const Nat *a, unsigned exponent)
{
    Nat base, tmp;
    copy(&base, a);
    natural(out, 1);
    while (exponent) {
        if (exponent & 1) {
            times(&tmp, out, &base);
            copy(out, &tmp);
        }
        if ((exponent >>= 1) != 0) {
            times(&tmp, &base, &base);
            copy(&base, &tmp);
        }
    }
}

int power_test(const Nat *a, unsigned u, Int b, unsigned v)
{
    Nat left, right, base;
    natural(&base, b);
    power(&left, a, u);
    power(&right, &base, v);
    return compare(&left, &right);
}

void pell_norm(Int x, Int y, Int D, Int sign)
{
    Nat u, v, w, xx, yy, dyy;
    require(x > 0 && y > 0 && D > 0 && (sign == 1 || sign == -1));
    natural(&u, x);
    natural(&v, y);
    natural(&w, D);
    times(&xx, &u, &u);
    times(&yy, &v, &v);
    times(&dyy, &yy, &w);
    Nat *smaller = sign == 1 ? &dyy : &xx;
    unsigned i = 0;
    while (i < smaller->n && ++smaller->w[i] == 0) ++i;
    if (i == smaller->n) {
        require(i < CAP);
        smaller->w[smaller->n++] = 1;
    }
    require(compare(&xx, &dyy) == 0);
}
