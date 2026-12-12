#include "cert.h"

static bool logistic(const int64_t *f, unsigned slot)
{
    int64_t a = f[0], b = f[1], k = f[2], p = f[3], s = f[4], q = f[5];
    int64_t m = f[6], d = f[7];
    if (a < 1 || a > 160 || b < 1 || b > 160 || a > 4*b ||
        q < 1 || q > 160 || p < 0 || p > s || s > q ||
        m < -10000 || m > 10000 || d < 1 || d > 10000)
        return false;
    if (gcd64(a,b) != 1 || gcd64(p,q) != 1 || gcd64(s,q) != 1 ||
        gcd64(m < 0 ? -m : m, d) != 1)
        return false;
    if (slot) {
        static const int parameters[][2] = {
            {1,2}, {1,1}, {3,2}, {3,2}, {2,1}, {2,1}, {5,2}, {5,2},
            {3,1}, {3,1}, {7,2}, {7,2}, {4,1}, {4,1}, {37,12}, {19,6},
            {49,15}, {7,2}, {133,36}, {39,10}
        };
        const int *param = parameters[slot - 1];
        if (a != param[0] || b != param[1] || k != 1 + (slot > 14))
            return false;
        if (k == 1 && (p != 0) != (slot >= 4 && slot % 2 == 0))
            return false;
    }
    if (a*p*(q-p) != b*q*s || a*s*(q-s) != b*q*p)
        return false;
    if (k == 1)
        return p == s && d*a*(q-2*p) == m*b*q;
    return k == 2 && p < s && a > 3*b
        && d*a*a*(q-2*p)*(q-2*s) == m*b*b*q*q
        && d*(4*b*b + 2*a*b - a*a) == m*b*b;
}

static bool threshold(const int64_t *f, unsigned slot)
{
    int64_t j = f[0], lo = f[1], hi = f[2], d = f[3];
    if (d != 1000000 || lo <= 0 || lo >= hi || hi >= 4*d || (slot && j != slot))
        return false;
    if (j == 1)
        return lo == d-1 && hi == d+1 && 2*d-lo > d && 2*d-hi < d;
    if (j == 2)
        return lo == 3*d-1 && hi == 3*d+1 && 2*d-lo > -d && 2*d-hi < -d;
    int64_t left = 4*d*d + 2*d*lo - lo*lo, right = 4*d*d + 2*d*hi - hi*hi;
    return j == 3 && lo > 3*d && hi-lo == 1
        && (lo-d)*(lo-d) < 6*d*d && (hi-d)*(hi-d) > 6*d*d
        && -d*d < left && left < d*d && right < -d*d;
}

static bool orbit(const int64_t *f, unsigned slot, bool tent)
{
    int64_t p = f[0], q = f[1], k = f[2];
    if (p < 0 || p >= q || q > 65535 || k < 1 || k > 16 || gcd64(p,q) != 1)
        return false;
    if (slot && tent) {
        int degree = slot <= 2 ? (int)slot : (int)(slot+3)/2;
        int offset = slot > 2 && slot % 2 ? -1 : 1;
        if (p != 2 || q != (1 << degree) + offset || k != degree)
            return false;
    } else if (slot) {
        static const int extras[] = {5, 9, 11, 13};
        int den = slot <= 16 ? (1 << slot) - 1 : extras[slot - 17];
        if (p != (slot > 1) || q != den)
            return false;
    }
    int64_t x = p, multiplier = 1;
    for (int i = 1; i <= k; ++i) {
        x *= 2;
        if (tent && x == q)
            return false;
        if (tent && x > q) {
            x = 2*q - x;
            multiplier *= -2;
        } else {
            if (!tent)
                x %= q;
            multiplier *= 2;
        }
        if ((x == p) != (i == k))
            return false;
    }
    return multiplier == f[3];
}

/* The shifted Chebyshev differential equation gives
   (j+1)(2j+1)c[j+1] = -2(n^2-j^2)c[j].
   Independently compose 4x(1-x) on the monomial basis. All intermediate
   convolutions use degree at most 8 as input and stay inside int64_t. */
static bool chebyshev(const struct record *r, unsigned slot)
{
    const int64_t *f = r->field;
    if (r->count < 3 || f[0] < 1 || f[0] > 16 || f[0]+2 != r->count)
        return false;
    int n = (int)f[0];
    if ((n & (n-1)) || (slot && n != (1 << (slot-1))))
        return false;
    int64_t l[17] = {0, 1};
    for (int degree = 1; degree < n; degree *= 2) {
        int64_t next[17] = {0};
        for (int i = 1; i <= degree; ++i) {
            next[i] += 4*l[i];
            for (int j = 1; j <= degree; ++j)
                next[i+j] -= 4*l[i]*l[j];
        }
        for (int i = 0; i <= 2*degree; ++i)
            l[i] = next[i];
    }
    int64_t c = 1;
    for (int j = 0; j <= n; ++j) {
        if (c != f[j+1] || c != (j == 0) - 2*l[j])
            return false;
        int64_t num = -2*(n*n-j*j)*c, den = (j+1)*(2*j+1);
        if (num % den)
            return false;
        c = num / den;
    }
    return true;
}

bool interval_check(const struct record *r, unsigned slot)
{
    const int64_t *f = r->field;
    switch (r->kind) {
    case LOGISTIC:
        return slot <= 20 && r->count == 8 && logistic(f, slot);
    case THRESHOLD:
        return r->count == 4 && threshold(f, slot);
    case TENT:
    case DOUBLING:
        return slot <= (r->kind == TENT ? 14u : 20u) && r->count == 4
            && orbit(f, slot, r->kind == TENT);
    case CRITICAL:
        /* The reduced peak, its endpoint image and the absorbing zero. */
        return r->count == 6 && f[0] == 1 && f[1] == 2 && f[2] == 1
            && f[3] == 1 && f[4] == 0 && f[5] == 1;
    case CHEBYSHEV:
        return slot <= 5 && chebyshev(r, slot);
    case FOLD: {
        if (r->count != 3 || f[0] < 0 || f[0] >= 4 || (slot && f[0] != slot-1))
            return false;
        /* On quarter j the two binary digits are a,b. After folding,
           the next tent branch is their exclusive or. */
        int a = (int)f[0]/2, b = (int)f[0]%2, t = a ^ b;
        int inner = 2-4*a, outer = 2-4*t, folded = 2-4*b;
        return f[1] == 2*folded && f[2] == 2*b - a*folded
            && f[1] == inner*outer && f[2] == 2*a*outer + 2*t;
    }
    default:
        return false;
    }
}
