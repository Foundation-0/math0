#include "cert.h"

/* Compute each order by stepping the two basis vectors until their first return. */
static int order(int n, int a, int d)
{
    int x = 1, y = 0, u = 0, v = 1;
    for (int k = 1; k <= n*n; ++k) {
        int xn = (a*x + y) % n, un = (a*u + v) % n;
        y = (x + d*y) % n;
        v = (u + d*v) % n;
        x = xn;
        u = un;
        if (x == 1 && !y && !u && v == 1)
            return k;
    }
    return 0;
}

static bool split(const int64_t *f)
{
    for (int i = 0; i < 7; ++i)
        if (f[i] < -10 || f[i] > 10)
            return false;
    int64_t a = f[0], b = f[1], d = f[2], e = f[3];
    int64_t u = f[4], v = f[5], w = f[6];
    if (d != 5 || e != 2 || w != 2 || b <= 0 || v == 0)
        return false;
    /* For s=(u+v sqrt(d))/w prove s^2+s-1=0 and lambda=2+s.
       This simultaneously handles the conjugate and fixes both eigendirections. */
    return u*u + d*v*v + u*w == w*w && 2*u*v + v*w == 0
        && a*w == e*(2*w + u) && b*w == e*v
        && 2*a == 3*e && a*a - d*b*b == e*e && a > e;
}

static bool baker(const int64_t *f, unsigned slot)
{
    static const int sizes[] = {1, 2, 3, 4, 8, 16};
    unsigned i = 0;
    while (i < 6 && sizes[i] != f[0])
        ++i;
    if (i == 6 || (slot && i + 1 != slot))
        return false;
    int n = sizes[i], counts[2] = {0};
    /* Enumerate destination cells and recover the unique source cell. */
    bool seen[512] = {false};
    for (int u = 0; u < n; ++u) {
        for (int v = 0; v < 2*n; ++v) {
            int x = u + n*(v/n), y = v % n;
            if (x % n != u || y + n*(x/n) != v || seen[n*x + y])
                return false;
            seen[n*x + y] = true;
            ++counts[x/n];
        }
    }
    return f[1] == 2*n*n && f[2] == counts[0] && f[3] == counts[1];
}

bool torus_check(const struct record *r, unsigned slot)
{
    const int64_t *f = r->field;
    switch (r->kind) {
    case AREA:
        /* In dimension two, A^T J A = (det A) J. Check the adjugate directly. */
        return r->count == 8 && f[0] == 2 && f[1] == 1 && f[2] == 1 && f[3] == 1
            && f[0]*f[3] - f[1]*f[2] == 1
            && f[4] == f[3] && f[5] == -f[1] && f[6] == -f[2] && f[7] == f[0];
    case SPLIT:
        return r->count == 7 && split(f);
    case CAT: {
        if (r->count != 3 || f[0] < 2 || f[0] > 64 || (slot && f[0] != slot + 1))
            return false;
        int n = (int)f[0];
        int p = order(n, 2, 1), pisano = order(n, 1, 0);
        return p && pisano && f[1] == p && f[2] == pisano
            && p == pisano / gcd64(2, pisano);
    }
    case BAKER:
        return r->count == 4 && baker(f, slot);
    case COLLISION:
        return r->count == 7 && f[0] == 2 && f[1] == 0 && f[2] == 0 && f[3] == 1
            && f[4] == 6 && f[5] > 0 && f[5] < f[4] && f[6] == 0
            && gcd64(f[0]*f[3], f[4]) > 1 && (f[0]*f[5]) % f[4] == 0;
    default:
        return false;
    }
}
