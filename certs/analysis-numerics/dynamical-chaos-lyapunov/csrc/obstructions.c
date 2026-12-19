#include "cert.h"

#include <float.h>
#include <string.h>

_Static_assert(FLT_RADIX == 2 && FLT_MANT_DIG == 24 && DBL_MANT_DIG == 53
    && FLT_MAX_EXP == 128 && DBL_MAX_EXP == 1024
    && sizeof(float) == sizeof(uint32_t) && sizeof(double) == sizeof(uint64_t),
    "the obstruction verifier needs binary32 and binary64");

static bool collapse(const int64_t *f, unsigned slot)
{
    if ((f[0] != 1 && f[0] != 2 && f[0] != 4) || f[1] != 7 || f[5] != 10002
        || (slot && f[0] != (1 << (slot-1))))
        return false;
    int p = (int)f[0];
    double x = (double)p / 7;
    double scaled = x;
    int64_t den = 1;
    while (scaled != (int64_t)scaled && den < (INT64_C(1) << 55)) {
        scaled *= 2;
        den *= 2;
    }
    if (f[2] != (int64_t)scaled || f[3] != den)
        return false;
    int first = 0;
    for (int i = 1; i <= 10002; ++i) {
        p = 2*p % 7;
        x *= 2;
        if (x >= 1)
            x -= 1;
        if (x == 0 && !first)
            first = i;
        if ((p == f[0]) != (i%3 == 0) || (first && x != 0))
            return false;
    }
    return first && f[4] == first;
}

/* Volatile temporaries give each arithmetic operation its own rounding. */
#define RUN_FORMAT(T, U) do {                                              \
    T x = (T)f[1] / (T)f[2], y = x;                                        \
    int first = 0;                                                         \
    for (int i = 1; i <= 80; ++i) {                                        \
        volatile T a = 4*x, b = 1-x, c = 4*y, d = c*y;                      \
        x = a*b;                                                           \
        y = c-d;                                                           \
        if (x != y && !first)                                              \
            first = i;                                                     \
        if ((double)x - y >= 0.25 || (double)y - x >= 0.25) {              \
            U xb, yb;                                                      \
            memcpy(&xb, &x, sizeof xb);                                    \
            memcpy(&yb, &y, sizeof yb);                                    \
            return first == f[3] && i == f[4] && (int64_t)xb == f[5]       \
                && (int64_t)yb == f[6];                                    \
        }                                                                  \
    }                                                                      \
    return false;                                                          \
} while (0)

static bool reorder(const int64_t *f, unsigned slot)
{
    bool near_peak = f[1] == 249997 && f[2] == 500000;
    if (!near_peak && !(f[1] == 1 && f[2] == 7))
        return false;
    if (slot && (near_peak != (slot <= 2) || f[0] != (slot % 2 ? 32 : 64)))
        return false;
    if (f[0] == 32)
        RUN_FORMAT(float, uint32_t);
    if (f[0] == 64)
        RUN_FORMAT(double, uint64_t);
    return false;
}

static bool nonminimal(const int64_t *f, unsigned slot)
{
    int64_t p = f[0], q = f[1], claim = f[2], period = f[3];
    if (p <= 0 || p >= q || q > 65535 || period < 1 || period >= claim ||
        claim > 64 || claim % period || gcd64(p,q) != 1)
        return false;
    if (slot && (p != 1 || q != (slot == 1 ? 7 : 5) || claim != (slot == 1 ? 6 : 8)))
        return false;
    int64_t x = p;
    for (int i = 1; i <= period; ++i) {
        x = 2*x % q;
        if ((x == p) != (i == period))
            return false;
    }
    return true;
}

bool obstruction_check(const struct record *r, unsigned slot)
{
    switch (r->kind) {
    case COLLAPSE:
        return slot <= 3 && r->count == 6 && collapse(r->field, slot);
    case REORDER:
        return r->count == 7 && reorder(r->field, slot);
    case NONMINIMAL:
        return r->count == 4 && nonminimal(r->field, slot);
    default:
        return false;
    }
}
