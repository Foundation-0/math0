#ifndef HYPERBOLIC_CERT_VINBERG_H
#define HYPERBOLIC_CERT_VINBERG_H

#include <stdbool.h>
#include <stdint.h>

/* One time and at most nine spatial coordinates. All input bounds are
   enforced before arithmetic. See VINBERG.md for intermediate bounds. */
typedef __int128 vb_int;
typedef struct {
    vb_int x[10];
} vb_vector;

static vb_int vb_dot(int n, vb_vector a, vb_vector b)
{
    vb_int z = -a.x[0] * b.x[0];
    for (int i = 1; i <= n; ++i)
        z += a.x[i] * b.x[i];
    return z;
}

static vb_vector vb_reflect(int n, vb_vector e, vb_vector v)
{
    vb_int scale = (2 / vb_dot(n, e, e)) * vb_dot(n, e, v);
    for (int i = 0; i <= n; ++i)
        v.x[i] -= scale * e.x[i];
    return v;
}

static bool vb_equal(int n, vb_vector a, vb_vector b)
{
    for (int i = 0; i <= n; ++i)
        if (a.x[i] != b.x[i])
            return false;
    return true;
}

/* Check the isometry and positive sheet directly on the coordinate basis. */
static bool vb_mirror(int n, vb_vector e)
{
    vb_int norm = vb_dot(n, e, e);
    if (norm != 1 && norm != 2)
        return false;
    vb_vector col[10];
    for (int i = 0; i <= n; ++i) {
        vb_vector unit = {{0}};
        unit.x[i] = 1;
        col[i] = vb_reflect(n, e, unit);
        if (!vb_equal(n, vb_reflect(n, e, col[i]), unit))
            return false;
        for (int j = 0; j <= i; ++j)
            if (vb_dot(n, col[i], col[j]) != ((i == j) ? (i ? 1 : -1) : 0))
                return false;
    }
    return col[0].x[0] > 0;
}

/* Order zero denotes a parabolic pair. Apply the word to basis vectors
   individually, accumulating which powers act trivially on the whole space. */
static bool vb_word(int n, vb_vector a, vb_vector b, int64_t m)
{
    vb_int p = vb_dot(n, a, b);
    vb_int den = vb_dot(n, a, a) * vb_dot(n, b, b);
    if (p > 0)
        return false;
    int ratio;
    switch (m) {
    case 0: ratio = 4; break;
    case 2: ratio = 0; break;
    case 3: ratio = 1; break;
    case 4: ratio = 2; break;
    case 6: ratio = 3; break;
    default: return false;
    }
    if (4 * p * p != ratio * den)
        return false;

    unsigned moved = 0;
    int steps = m ? (int)m : 3;
    for (int j = 0; j <= n; ++j) {
        vb_vector unit = {{0}}, zero = {{0}};
        unit.x[j] = 1;
        vb_vector v = unit;
        for (int s = 0; s < steps; ++s) {
            vb_vector w = vb_reflect(n, a, vb_reflect(n, b, v));
            if (!m)
                for (int i = 0; i <= n; ++i)
                    w.x[i] -= v.x[i];
            if (!vb_equal(n, w, m ? unit : zero))
                moved |= 1U << s;
            v = w;
        }
    }
    /* Finite: first identity at m. Infinite: (A-I)^3=0 but (A-I)^2!=0. */
    return moved == (1U << (steps - 1)) - 1U;
}

/* Fraction-free symmetric elimination for a vertex link. All leading
   pivots must be positive except possibly the last, which may vanish. */
static bool vb_link(int n, const vb_vector *roots, int omit, bool ideal)
{
    vb_int h[9][9] = {{0}};
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            h[i][j] = vb_dot(n, roots[i + (i >= omit)], roots[j + (j >= omit)]);
    vb_int last = 1;
    for (int i = 0; i < n - 1; ++i) {
        vb_int d = h[i][i];
        if (d <= 0)
            return false;
        for (int j = i + 1; j < n; ++j)
            for (int k = i + 1; k < n; ++k) {
                vb_int num = d * h[j][k] - h[j][i] * h[i][k];
                if (num % last)
                    return false;
                h[j][k] = num / last;
            }
        last = d;
    }
    return ideal ? h[n-1][n-1] == 0 : h[n-1][n-1] > 0;
}

/* Paired with the inward inequalities these rays give -I. This proves
   independence and exhaustion of the cone, including all its vertices. */
static bool vb_closure(int n, const vb_vector *roots, int64_t ideals)
{
    int cusps = 0;
    for (int omit = 0; omit <= n; ++omit) {
        int len = (omit == n) ? 0 : omit + 1;
        vb_vector v = {{0}};
        v.x[0] = len == 0 ? 1 : (len < 3 ? len : 3);
        for (int j = 1; j <= len; ++j)
            v.x[j] = 1;
        for (int j = 0; j <= n; ++j)
            if (vb_dot(n, v, roots[j]) != -(j == omit))
                return false;
        vb_int q = vb_dot(n, v, v);
        if (q > 0 || !vb_link(n, roots, omit, q == 0))
            return false;
        cusps += q == 0;
    }
    return ideals == cusps;
}

static bool check_vinberg(const int64_t *args, int count)
{
    if (count < 3 || args[0] < 2 || args[0] > 9)
        return false;
    int n = (int)args[0];
    if (args[1] != n && args[1] != n + 1)
        return false;
    int k = (int)args[1];
    if (count != 3 + k * (n + 1) + k * (k - 1) / 2 + n + 1)
        return false;

    int cursor = 3;
    vb_vector roots[10] = {0};
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j <= n; ++j) {
            int64_t x = args[cursor++];
            if (x < -1 || x > 1)
                return false;
            roots[i].x[j] = x;
        }
        if (!vb_mirror(n, roots[i]))
            return false;
    }
    for (int i = 0; i < k; ++i)
        for (int j = i + 1; j < k; ++j)
            if (!vb_word(n, roots[i], roots[j], args[cursor++]))
                return false;

    /* Ordered spatial chamber. The shortest positive-height wall has
       time one and as many leading ones as its norm bound allows. */
    for (int i = 0; i < n; ++i)
        for (int j = 0; j <= n; ++j)
            if (roots[i].x[j] != (j == i + 2) - (j == i + 1))
                return false;
    vb_vector cap = {{1, 1, 1, 1}};
    vb_vector v = {{0}};
    for (int j = 0; j <= n; ++j) {
        int64_t x = args[cursor++];
        if (x < -1073741824 || x > 1073741824)
            return false;
        v.x[j] = x;
    }
    if (v.x[0] <= 0 || vb_dot(n, v, v) >= 0)
        return false;
    for (int i = 0; i < k; ++i)
        if (vb_dot(n, v, roots[i]) >= 0)
            return false;
    if (k == n + 1)
        return vb_equal(n, roots[n], cap) && vb_closure(n, roots, args[2]);

    /* Require a whole open patch of the ideal sphere beyond the cap. */
    vb_vector u = v;
    --u.x[0];
    if (args[2] != -1 || u.x[0] <= 0 || vb_dot(n, u, u) != 0 ||
        vb_dot(n, cap, u) <= 0 || vb_dot(n, cap, v) <= 0)
        return false;
    for (int i = 0; i < n; ++i)
        if (vb_dot(n, roots[i], u) >= 0)
            return false;
    return true;
}

#endif
