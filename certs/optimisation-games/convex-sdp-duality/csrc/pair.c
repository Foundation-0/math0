/* Verify a rational minimization SDP from a flat common-denominator frame.
 * The frame contains A[0..m), b, C, X, y, Lx, dx, Ls, ds, p, d in row order.
 * Matrix entries are integers divided by scale. No elimination or allocation.
 */
#include <stddef.h>
#include <stdint.h>

typedef __int128 wide;

enum { LIMIT = 10000000, MAX_N = 16, MAX_M = 160 };

static int factor_ok(size_t n, int64_t scale, const int64_t *lower,
                     const int64_t *diagonal, const wide *scaled_matrix) {
    for (size_t i = 0; i < n; ++i) {
        if (diagonal[i] < 0 || lower[i*n+i] != scale) return 0;
        for (size_t j = 0; j < n; ++j) {
            if (j > i && lower[i*n+j] != 0) return 0;
            wide value = 0;
            for (size_t k = 0; k < n; ++k)
                value += (wide)lower[i*n+k] * diagonal[k] * lower[j*n+k];
            if (value != scaled_matrix[i*n+j] * scale) return 0;
        }
    }
    return 1;
}

/* All accumulated terms are bounded by n^2*(m+1)*LIMIT^3 < 2^86.
 * A successful return verifies feasibility and claimed objectives. When
 * optimal=1 it also requires an exactly complementary, zero-gap pair. */
int verify_pair(size_t n, size_t m, int64_t scale, int optimal,
                const int64_t *frame, size_t length) {
    if (!frame || n == 0 || n > MAX_N || m > MAX_M || scale <= 0 || scale > LIMIT
        || (optimal != 0 && optimal != 1)) return 0;
    size_t size = n*n;
    if (length != (m+4)*size + 2*m + 2*n + 2) return 0;
    for (size_t i = 0; i < length; ++i)
        if (frame[i] < -LIMIT || frame[i] > LIMIT) return 0;

    const int64_t *a = frame, *b = a + m*size, *c = b + m, *x = c + size;
    const int64_t *y = x + size, *lx = y + m, *dx = lx + size;
    const int64_t *ls = dx + n, *ds = ls + size;
    wide primal = 0, dual = 0;
    wide s[MAX_N*MAX_N], xx[MAX_N*MAX_N];
    for (size_t h = 0; h < size; ++h) {
        if (c[h] != c[(h%n)*n+h/n]) return 0;
        s[h] = (wide)c[h]*scale;
        xx[h] = (wide)x[h]*scale;
        primal += (wide)c[h]*x[h];
    }
    for (size_t k = 0; k < m; ++k) {
        wide rhs = 0;
        const int64_t *ak = a + k*size;
        for (size_t h = 0; h < size; ++h) {
            if (ak[h] != ak[(h%n)*n+h/n]) return 0;
            rhs += (wide)ak[h]*x[h];
            s[h] -= (wide)y[k]*ak[h];
        }
        if (rhs != (wide)b[k]*scale) return 0;
        dual += (wide)b[k]*y[k];
    }
    if (primal != (wide)ds[n]*scale || dual != (wide)ds[n+1]*scale || primal < dual)
        return 0;
    if (!factor_ok(n, scale, lx, dx, xx) || !factor_ok(n, scale, ls, ds, s))
        return 0;
    if (!optimal) return 1;
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = 0; j < n; ++j) {
            wide product = 0;
            for (size_t k = 0; k < n; ++k)
                product += (wide)x[i*n+k] * s[k*n+j];
            if (product != 0) return 0;
        }
    }
    return primal == dual;
}
