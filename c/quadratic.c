#include "check.h"

static int nonsquare(int d)
{
    int root = 1;
    while ((root + 1) * (root + 1) <= d) ++root;
    require(root * root < d);
    return root;
}

/* For the quotient (r + sqrt(d))/s, return its floor and advance
   to the reciprocal of its fractional part. All states have |r| < sqrt(d). */
static int advance(int d, int root, int *r, int *s)
{
    int a = (root + *r) / *s;
    *r = a * *s - *r;
    int t = d - *r * *r;
    require(t > 0 && t % *s == 0);
    *s = t / *s;
    return a;
}

static void pell(void)
{
    int d = bounded(2, 1000);
    int root = nonsquare(d);
    require(take() == root);
    int n = bounded(1, 100);
    int period[100];
    for (int i = 0; i < n; ++i)
        period[i] = bounded(1, 62);

    int r = 0, s = 1;
    Int p = 1, q = 0, pp = 0, qq = 1;
    int end = n * (1 + n % 2);
    for (int i = 0; i < end; ++i) {
        int a = advance(d, root, &r, &s);
        require(a == (i ? period[(i - 1) % n] : root));
        Int x = add(mul(a, p), pp);
        Int y = add(mul(a, q), qq);
        pp = p;
        qq = q;
        p = x;
        q = y;
        /* At convergent i the signed norm is (-1)^(i+1) s. */
        require((s == 1) == ((i + 1) % n == 0));
        if (s == 1) {
            require(r == root && period[n - 1] == 2 * root);
            int sign = i % 2 ? 1 : -1;
            require(take() == sign);
            Int cx = take();
            Int cy = take();
            pell_norm(cx, cy, d, sign);
            require(cx == p && cy == q);
        }
    }
}

static int gcd_int(int a, int b)
{
    while (b != 0) {
        int c = a % b;
        a = b;
        b = c;
    }
    return a;
}

/* Sign of a - b sqrt(d). Squares are taken only after resolving signs. */
static int difference(Int a, Int b, int d)
{
    if (b < 0) return -difference(neg(a), neg(b), d);
    if (a < 0) return -1;
    Int x = mul(a, a);
    Int y = mul(mul(b, b), d);
    return (x > y) - (x < y);
}

static void legendre(void)
{
    int d = bounded(2, 1000);
    int root = nonsquare(d);
    int r = bounded(0, root);
    int s = bounded(1, 1000);
    require((d - r*r) % s == 0);
    int p = bounded(1, 100000000);
    int q = bounded(1, 1000000);
    require(gcd_int(p, q) == 1);

    Int a = 2 * (Int)q * ((Int)s*p - (Int)r*q);
    Int b = 2 * (Int)q*q;
    int passes = difference(a + s, b, d) > 0 && difference(a - s, b, d) < 0;
    /* |bd - a sqrt(d)| compared with s^2. */
    int sharp = difference(b*d - s*s, a, d);
    if (sharp < 0) sharp = -difference(b*d + s*s, a, d);

    Int h = 1, k = 0, u = 0, v = 1;
    int index = -1;
    for (int n = 0; k <= q; ++n) {
        int digit = advance(d, root, &r, &s);
        Int x = add(mul(digit, h), u);
        Int y = add(mul(digit, k), v);
        u = h;
        v = k;
        h = x;
        k = y;
        if (x == p && y == q) {
            index = n;
            break;
        }
    }
    require(take() == index && (!passes || index >= 0));
    require(take() == passes && take() == sharp);
}

/* Left multiplication in reverse order gives the matrix of the
   cyclic word. The lower left entry scales its two fixed points. */
static Int phase(const int *digits, int n, int start, Int *trace)
{
    Int a = 1, b = 0, c = 0, e = 1;
    for (int i = n - 1; i >= 0; --i) {
        int k = digits[(start + i) % n];
        Int x = k * a + c;
        Int y = k * b + e;
        c = a;
        e = b;
        a = x;
        b = y;
    }
    require(a * e - b * c == 1 && c > 0);
    *trace = a + e;
    return c;
}

static void markov(void)
{
    int bound = bounded(2, 200);
    int count = bounded(1, 200);
    int previous = 0;
    /* Complete enumeration, independent of word generation or tree descent. */
    for (int m = 1; m <= bound; ++m) {
        for (int a = 1; a <= m; ++a) {
            for (int b = a; b <= m; ++b) {
                if (a*a + b*b + m*m != 3*a*b*m) continue;
                require(m > previous && count-- > 0);
                previous = m;
                require(take() == m && take() == a && take() == b);
                int n = bounded(2, 16);
                require(n % 2 == 0);
                int digits[16];
                for (int i = 0; i < n; ++i) digits[i] = bounded(1, 3);
                int attained = 0;
                for (int i = 0; i < n; ++i) {
                    Int trace;
                    Int c = phase(digits, n, i, &trace);
                    require(take() == c && trace == 3*m && c >= m);
                    if (c == m) attained = 1;
                }
                require(attained);
                int denom = 9*m*m - 4;
                int g = gcd_int(m*m, denom);
                require(take() == m*m/g && take() == denom/g);
            }
        }
    }
    require(count == 0);
}

static int endpoint(int first, int second)
{
    int digits[2];
    digits[0] = bounded(first, first);
    digits[1] = bounded(second, second);
    int square = bounded(10, 15);
    int attained = 0;
    for (int i = 0; i < 2; ++i) {
        Int trace;
        Int c = phase(digits, 2, i, &trace);
        Int margin = square * c*c - trace*trace + 4;
        require(margin >= 0);
        attained |= margin == 0;
    }
    require(attained);
    return square;
}

static void gap(void)
{
    int k = bounded(2, 2);
    int lo = endpoint(k, 1);
    int hi = endpoint(k + 1, k + 1);
    require(lo == k*k + 4*k && lo < hi && hi < (k + 2)*(k + 2));
    /* If digits are <= k+1, both tails are <= u/v. A mixed
       neighbourhood of a k+1 then forces the sum to exceed sqrt(hi). */
    int u = k + 2;
    int v = k + 3;
    require(take() == u && take() == v);
    int x = k*v + u;
    int y = x + v;
    int num = (k + 1)*x*y + v*(x + y);
    int den = x*y;
    require(take() == num && take() == den && num*num > hi*den*den);
}

void quadratic(void)
{
    switch ((int)bounded(1, 4)) {
    case 1: pell(); break;
    case 2: legendre(); break;
    case 3: markov(); break;
    case 4: gap(); break;
    }
}
