/* Row LLL via leading and bordered Gram determinants. */
#include "check.h"

enum { N = 5, M = 6 };
typedef struct {
    Int a[N][M];
} Matrix;

static Matrix read_block(int n, int m, Int limit)
{
    Matrix block = {0};
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < m; ++j)
            block.a[i][j] = bounded(-limit, limit);
    return block;
}

/* Fraction-free elimination with column pivots, on a private copy. */
static Int determinant(Matrix h, int n)
{
    Int sign = 1, divisor = 1;
    for (int k = 0; k < n - 1; ++k) {
        int p = k;
        while (p < n && h.a[k][p] == 0) ++p;
        if (p == n) return 0;
        if (p != k) {
            for (int i = k; i < n; ++i) {
                Int t = h.a[i][p];
                h.a[i][p] = h.a[i][k];
                h.a[i][k] = t;
            }
            sign = -sign;
        }
        Int pivot = h.a[k][k];
        for (int i = k + 1; i < n; ++i) {
            for (int j = k + 1; j < n; ++j) {
                Int t = sub(mul(pivot, h.a[i][j]), mul(h.a[i][k], h.a[k][j]));
                require(t % divisor == 0);
                h.a[i][j] = t / divisor;
            }
        }
        divisor = pivot;
    }
    return mul(sign, h.a[n-1][n-1]);
}

static void reduced_basis(const Matrix *r, int n, int m, int num, int den)
{
    Matrix g = {0};
    Int d[N+1] = {1};
    Int budget = 100000000000000000LL;
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j <= i; ++j) {
            Int dot = 0;
            for (int k = 0; k < m; ++k)
                dot = add(dot, mul(r->a[i][k], r->a[j][k]));
            g.a[i][j] = g.a[j][i] = dot;
        }
        require(g.a[i][i] > 0 && g.a[i][i] <= budget);
        budget /= g.a[i][i];
        d[i+1] = determinant(g, i + 1);
        require(d[i+1] > 0);

        /* Replace the last column of the leading (j+1)-square minor.
           Cramer's rule yields mu[i,j] = numerator / d[j+1]. */
        for (int j = 0; j < i; ++j) {
            Matrix border = g;
            for (int k = 0; k <= j; ++k) border.a[k][j] = g.a[k][i];
            Int numerator = determinant(border, j + 1);
            Int twice = mul(2, numerator);
            require(-d[j+1] <= twice && twice <= d[j+1]);
            if (j == i - 1) {
                Int lhs = mul(num, mul(d[i], d[i]));
                Int rhs = mul(den, add(mul(d[i+1], d[i-1]), mul(numerator, numerator)));
                require(lhs <= rhs);
            }
        }
    }
}

static int nonsquare(int d)
{
    /* Only called for 2 <= d <= 42. */
    int k = 1;
    while (k*k < d) ++k;
    return k*k != d;
}

static Int square(Int x) { return mul(x, x); }

/* Test z^2 <= T^2 (x + y sqrt(ab)) with z, x, y all nonnegative. */
static int lower(Int z, Int scale, Int x, Int y, Int ab)
{
    Int delta = sub(square(z), mul(square(scale), x));
    return delta <= 0 || square(delta) <= mul(ab, square(mul(square(scale), y)));
}

static void relation(const Matrix *basis, const Matrix *u)
{
    Int scale = bounded(1, 100000);
    int row = (int)bounded(0, 4);
    int a = (int)bounded(2, 6);
    int b = (int)bounded(a + 1, 7);
    require(nonsquare(a) && nonsquare(b) && nonsquare(a*b));

    Int x = 1, y = 0;
    int sum = a + b;
    for (int j = 0; j <= 4; ++j) {
        for (int i = 0; i <= 4; ++i) require(basis->a[j][i] == (i == j));
        Int z = basis->a[j][5];
        require(z >= 0 && lower(z, scale, x, y, a*b));
        require(!lower(z + 1, scale, x, y, a*b));
        Int old_x = x;
        x = add(mul(sum, x), mul(2*a*b, y));
        y = add(mul(2, old_x), mul(sum, y));
    }

    /* Expand in the independent basis 1, sqrt(a), sqrt(b), sqrt(ab).
       The coefficient checks below use |c[i]| <= 10^4 and a,b <= 7. */
    const Int *c = u->a[row];
    require(c[4] == 1);
    require(c[0] + sum*c[2] + sum*sum + 4*a*b == 0);
    require(c[1] + (a+3*b)*c[3] == 0);
    require(c[1] + (3*a+b)*c[3] == 0);
    require(2*c[2] + 4*sum == 0);
}

static int within(const Int *row, const int *rad, int n, Int k)
{
    if (row[0] <= 0) return 0;
    for (int j = 1; j < n; ++j) {
        Int target = mul(rad[j], square(row[0]*k));
        Int center = row[j]*k;
        if (center <= 0 || square(center-1) >= target || square(center+1) <= target)
            return 0;
    }
    return 1;
}

static void simultaneous(const Matrix *basis, const Matrix *u, int n)
{
    Int scale = bounded(1, 100000);
    int index = (int)bounded(0, n-1);
    Int k = bounded(1, 1000);
    int rad[N] = {1};
    Int bound = 1;
    require(basis->a[0][0] == 1);
    for (int j = 1; j < n; ++j) {
        rad[j] = (int)bounded(rad[j-1]+1, 7);
        require(nonsquare(rad[j]));
        Int z = basis->a[0][j];
        Int target = mul(rad[j], square(scale));
        require(z >= 0 && square(z) <= target && target < square(z+1));
        bound *= k;
    }
    for (int i = 1; i < n; ++i)
        for (int j = 0; j < n; ++j)
            require(basis->a[i][j] == (i == j ? -scale : 0));

    const Int *row = u->a[index];
    require(row[0] <= bound && within(row, rad, n, k));
    require(!within(row, rad, n, k+1));
}

void lattice(void)
{
    int mode = (int)bounded(0, 2);
    int n = (int)bounded(2, N);
    int m = (int)bounded(n, M);
    int num = (int)bounded(3, 99);
    int den = (int)bounded(4, 100);
    require((num == 3 && den == 4) || (num == 99 && den == 100));

    Matrix basis = read_block(n, m, 100000000);
    Matrix u = read_block(n, n, 10000);
    Matrix r = read_block(n, m, 100000000);
    Int det = determinant(u, n);
    require(det == 1 || det == -1);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < m; ++j) {
            Int entry = 0;
            for (int k = 0; k < n; ++k)
                entry = add(entry, mul(u.a[i][k], basis.a[k][j]));
            require(entry == r.a[i][j]);
        }
    }
    reduced_basis(&r, n, m, num, den);
    if (mode == 1) {
        require(n == 5 && m == 6);
        relation(&basis, &u);
    }
    if (mode == 2) {
        require(n == m && n >= 3);
        simultaneous(&basis, &u, n);
    }
}
