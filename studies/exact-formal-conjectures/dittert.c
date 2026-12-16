/* Exact small blocks of the shifted Hessian in a contrast basis. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

static void check(int test)
{
    if (!test) {
        fputs("inconsistent curvature certificate\n", stderr);
        exit(EXIT_FAILURE);
    }
}

static int64_t power(int64_t x, int k)
{
    int64_t p = 1;
    for (int i = 0; i < k; ++i)
        p *= x;
    return p;
}

static void fraction(int64_t x, int64_t y)
{
    int64_t a = x, b = y;
    check(x >= 0 && y > 0);
    while (b) {
        int64_t r = a % b;
        a = b;
        b = r;
    }
    printf("[%" PRId64 ",%" PRId64 "]", x/a, y/a);
}

static void block(int comma, int64_t x, int64_t y, int64_t z)
{
    check(x > 0 && x*z > y*y);
    printf("%s[%" PRId64 ",%" PRId64 ",%" PRId64 "]", comma ? "," : "", x, y, z);
}

static void scalar(int comma, int64_t x)
{
    check(x > 0);
    printf("%s[%" PRId64 "]", comma ? "," : "", x);
}

/* The blocks represent d(32H − I). For disjoint entries the
   permanent part is a complementary permanent, depending only on which
   of the distinguished row and column have been deleted. */
static void curvature(int n, int face, int64_t d, int64_t fact, int64_t core)
{
    int m = n-1, k = n-2;
    int contrasts = m-face;
    if (face) {
        int64_t a = fact*power(k, k), b = fact*m*power(k, k-1);
        int64_t loss = 2*b*m*m*m*k - core*m*m*k*k;
        int64_t x = 32*(d*m*m*m*n-loss) - d*m*m*n;
        int64_t y = 32*(a*m*m*m*m-loss) - d*m*m;
        block(0, x, y, x);
        for (int i = 1; i <= contrasts; ++i) {
            int h = i*(i+1);
            for (int j = 0; j < 2; ++j)
                block(1, h*31*d, h*32*m*(d-b), h*(32*(d*m*m-m*k*core)-m*d));
        }
    } else {
        int64_t row = n*(32*(n*d-m*core)-d);
        for (int i = 1; i <= contrasts; ++i) {
            scalar(i > 1, i*(i+1)*row);
            scalar(1, i*(i+1)*row);
        }
    }
    if (face && n == 3) {
        check(core == 0);
        return;
    }
    for (int i = 1; i <= contrasts; ++i)
        for (int j = 1; j <= contrasts; ++j)
            scalar(1, i*(i+1)*j*(j+1)*(32*core-d));
}

/* Positive binary64 operations on this finite data set, in units of 2^-68.
   All nonzero intermediates exceed 2^-16. Round to nearest, ties to even. */
typedef unsigned __int128 Wide;
#define UNIT ((Wide)1 << 68)

static Wide rounded(Wide num, Wide den)
{
    if (!num)
        return 0;
    Wide q = num/den, unit = 1;
    check(q >= ((Wide)1 << 52));
    while (q >= ((Wide)1 << 53)) {
        q >>= 1;
        unit <<= 1;
    }
    Wide twice = 2*(num % (den*unit));
    if (twice > den*unit || (twice == den*unit && (q & 1)))
        ++q;
    return q*unit;
}

static Wide multiply(Wide x, Wide y)
{
    /* The second argument is a matrix entry or a row or column sum. */
    check(x <= 2*UNIT && y <= 2*UNIT && y % 4096 == 0);
    return rounded(x*(y >> 12), UNIT >> 12);
}

static void accumulate(Wide a[5][5], int n, int i, int used, Wide x, Wide *sum)
{
    if (i == n) {
        *sum = rounded(*sum + x, 1);
        return;
    }
    for (int j = 0; j < n; ++j)
        if (!(used & (1 << j)))
            accumulate(a, n, i+1, used | (1 << j), multiply(x, a[i][j]), sum);
}

static int64_t phi_units(int n, int face, int step)
{
    Wide a[5][5], rows = UNIT, cols = UNIT, permanent = 0;
    int m = n-1, s = face ? m*m : n;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            int u = !face ? 1 : (i && j) ? m-1 : (i || j) ? m : 0;
            int64_t t = (int64_t)u << 30;
            if (i >= face && i <= face+1 && j >= face && j <= face+1)
                t += (i == j ? s : -s)*step;
            a[i][j] = rounded((Wide)t << 38, s);
        }
    for (int i = 0; i < n; ++i) {
        Wide r = 0, c = 0;
        for (int j = 0; j < n; ++j) {
            r = rounded(r + a[i][j], 1);
            c = rounded(c + a[j][i], 1);
        }
        rows = multiply(rows, r);
        cols = multiply(cols, c);
    }
    accumulate(a, n, 0, 0, UNIT, &permanent);
    Wide phi = rounded(rounded(rows + cols, 1) - permanent, 1);
    check(phi >= UNIT && phi < 2*UNIT);
    return (int64_t)(phi >> 16);
}

static void box(int n, int face)
{
    int m = n-1, k = n-2, bits = 2*n+8;
    int64_t d = power(face ? m*m : n, k), fact = k == 3 ? 6 : k;
    int64_t core = !face ? fact : k == 1 ? 0 :
        (k-1)*(k-1)*m*m*power(k, k-2); /* (k−2)! = 1 here */
    printf("{\"n\":%d,\"face\":%d,\"blocks\":[", n, face);
    curvature(n, face, d, fact, core);
    printf("],\"radius_bits\":%d,\"contraction\":", bits);
    int width = face && n == 3 ? 2 : 1;
    int64_t num = 32*n*k*width*(2*n*n*m*power(9, k-1) + m*m*fact*power(5, k-1));
    int64_t den = power(8, k-1) << bits;
    check(num < den && 8*n*width <= (1 << bits));
    fraction(num, den);
    printf(",\"gap\":");
    int64_t v = power(n, n), uniform = fact*m*n;
    int64_t base = face ? fact*power(k, k) : uniform;
    int64_t scale = face ? d : v;
    check((base*v > uniform*scale) == face);
    int64_t gap = base*v - uniform*scale;
    fraction(gap, scale*v);
    printf(",\"quadratic\":");
    fraction(2*core, d);
    printf(",\"ulps\":%" PRId64, phi_units(n, face, 0) - phi_units(n, face, 1));
    if (face) {
        int64_t bound = 2*(2*power(9, m) + fact*m*power(5, m));
        int64_t units = power(8, m) << bits;
        check(8*n*(width+1) <= (1 << bits) && gap*units > bound*scale*v);
        printf(",\"inward_floor\":");
        fraction(gap*units - bound*scale*v, scale*v*units);
    }
    putchar('}');
}

void dittert(void)
{
    putchar('[');
    for (int n = 3; n <= 5; ++n) {
        if (n > 3)
            putchar(',');
        box(n, 0);
        putchar(',');
        box(n, 1);
    }
    puts("]");
}

/* Embed a centred 3 by 3 perturbation X/2^30 in order five. The exact
   defect times 125·2^90 is 3·2^30 ‖X‖² + 10 per(X). Inputs in [−1024,1023]. */
int64_t dittert_gap(int a, int b, int c, int d)
{
    int e = -a-b, f = -c-d, g = -a-c, h = -b-d, i = -g-h;
    int norm = a*a + b*b + e*e + c*c + d*d + f*f + g*g + h*h + i*i;
    int64_t perm = (int64_t)i*(a*d+b*c) + (int64_t)h*(a*f+c*e) + (int64_t)g*(b*f+d*e);
    return (INT64_C(3) << 30)*norm + 10*perm;
}
