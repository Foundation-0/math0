/* Check a full rational torsion table, using cleared chord equations. */
#include "check.h"

enum { CAP = 1000000000 };
typedef struct { int affine; Int x, y; } Point;

static Point read_point(Int A, Int B, Int discr)
{
    Point P;
    P.affine = (int)bounded(0, 1);
    P.x = bounded(-CAP, CAP);
    P.y = bounded(-CAP, CAP);
    if (!P.affine) {
        require(P.x == 0 && P.y == 0);
    } else {
        Int x = P.x, yy = P.y * P.y;
        require(yy == (x*x + A)*x + B);
        if (yy) require(discr % yy == 0 && (discr / -16) % yy == 0);
    }
    return P;
}

static int same(Point P, Point Q)
{
    return P.affine == Q.affine && P.x == Q.x && P.y == Q.y;
}

/* Test P + Q = R. For a line of slope t/u a third intersection
   at -R must satisfy both the root sum and the line equation.
   The largest products are t*t <= (3*10^18 + 32^4 * 10^9)^2 < 2^123. */
static int chord(Int A, Point P, Point Q, Point R)
{
    if (!P.affine) return same(Q, R);
    if (!Q.affine) return same(P, R);

    Int t, u;
    if (P.x == Q.x) {
        if (P.y == -Q.y) return !R.affine;
        t = 3*P.x*P.x + A;
        u = 2*P.y;
    } else {
        t = Q.y - P.y;
        u = Q.x - P.x;
    }
    return R.affine && u != 0 &&
           (P.x + Q.x + R.x)*u*u == t*t &&
           (P.y + R.y)*u == (P.x - R.x)*t;
}

/* Replace x=X/h^2, y=Y/h^3 by (X,Y) on the isomorphic curve with
   coefficients A*h^4 and B*h^6. No torsion hypothesis on these points. */
static void rational_sum(Int A, Int B)
{
    Int h = bounded(2, 32);
    Int a = A*h*h*h*h, b = B*h*h*h*h*h*h;
    Point triple[3];
    int nonintegral = 0;
    for (int i = 0; i < 3; ++i) {
        Int x = bounded(-CAP, CAP);
        Int y = bounded(-CAP, CAP);
        require(y*y == (x*x + a)*x + b);
        if (x % (h*h) || y % (h*h*h)) nonintegral = 1;
        triple[i] = (Point){1, x, y};
    }
    require(nonintegral && chord(a, triple[0], triple[1], triple[2]));
}

/* Enumerate pairs in the residue field and include the unique infinity. */
static int reduction(Int A, Int B, Int discr, int p)
{
    for (int j = 2; j*j <= p; ++j) require(p % j != 0);
    require(discr % p != 0);
    int points = 1;
    for (int x = 0; x < p; ++x) {
        Int rhs = ((x*x + A)*x + B) % p;
        for (int y = 0; y < p; ++y) points += (rhs - y*y) % p == 0;
    }
    require(take() == points);
    return points;
}

void torsion(void)
{
    int d = (int)bounded(1, 2);
    int n = (int)bounded(1, 12);
    require(d == 1 ? n != 11 : n % 2 == 0 && n <= 8);
    Int A = bounded(-CAP, CAP);
    Int B = bounded(-CAP, CAP);
    Int discr = -16 * (4*A*A*A + 27*B*B);
    require(discr != 0 && take() == discr);

    int p = (int)bounded(5, 97);
    int r = reduction(A, B, discr, p);
    int q = (int)bounded(p+1, 97);
    int s = reduction(A, B, discr, q);
    require(r % q != 0 && s % p != 0);
    while (s) {
        int rem = r % s;
        r = s;
        s = rem;
    }
    require(r == d*n);

    Point table[16];
    for (int i = 0; i < d*n; ++i) {
        table[i] = read_point(A, B, discr);
        require(table[i].affine == (i != 0));
        for (int j = 0; j < i; ++j) require(!same(table[i], table[j]));
    }
    for (int i = 0; i < d*n; ++i) {
        for (int j = 0; j < d*n; ++j) {
            int row = (i/n + j/n) % d;
            int col = (i + j) % n;
            require(chord(A, table[i], table[j], table[n*row + col]));
        }
    }
    int extras = (int)bounded(0, 4);
    for (int i = 0; i < extras; ++i) rational_sum(A, B);
}
