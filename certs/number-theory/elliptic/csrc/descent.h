/* Two-isogeny descent over Q. All search domains come from the six fixed n. */
static int d_gcd(int a, int b)
{
    while (b) {
        int rem = a % b;
        a = b;
        b = rem;
    }
    return a;
}

static int d_squarefree(int a)
{
    for (int k = 2; k*k <= a; ++k)
        if (a % (k*k) == 0) return 0;
    return 1;
}

/* Enumerate every primitive residue pair, without choosing a chart. */
static int d_possible(int b, int d, int p, int m)
{
    int fourth[343], square[343] = {0};
    check(0 < m && m <= 343, "quartic modulus");
    for (int i = 0; i < m; ++i) {
        int s = i*i % m;
        square[s] = 1;
        fourth[i] = s*s % m;
    }
    for (int u = 0; u < m; ++u) {
        for (int v = 0; v < m; ++v) {
            if (u % p == 0 && v % p == 0) continue;
            int t = (d*fourth[u] + (b/d)*fourth[v]) % m;
            if (square[t < 0 ? t + m : t]) return 1;
        }
    }
    return 0;
}

static int d_obstruction(int b, int d)
{
    const int primes[] = {2, 3, 5, 7};
    for (size_t i = 0; i < LENGTH(primes); ++i) {
        int p = primes[i];
        if ((2*b) % p) continue;
        int m = p == 2 ? 16 : p*p*p;
        if (!d_possible(b, d, p, m)) return m;
    }
    return 0;
}

static int d_coverings(int n, int b)
{
    int count = 0, bound = b < 0 ? -b : b;
    for (int d = -bound; d <= bound; ++d) {
        if (!d || b % d || !d_squarefree(d < 0 ? -d : d)) continue;
        if (b > 0 && d < 0) continue;  /* real obstruction */
        int m = d_obstruction(b, d);
        if (m) {
            emit("quartic %d %d %d obstruction %d\n", n, b, d, m);
            continue;
        }

        /* Every class here lifts at infinity or on the affine patch v=1. */
        int u = 1, v = 0, w = 1;
        if (d != 1) {
            v = 1;
            for (u = 0; u <= 3; ++u) {
                int t = d*u*u*u*u + b/d;
                for (w = 0; w*w < t; ++w) {}
                if (w*w == t) break;
            }
            check(u <= 3, "quartic survivor needs rational witness");
            int x = d*(u*u), y = d*u*w;
            check(y*y == x*(x*x + b), "quartic map");
        }
        check(d*w*w == d*d*u*u*u*u + b*v*v*v*v, "quartic equation");
        emit("quartic %d %d %d point %d %d %d\n", n, b, d, u, v, w);
        ++count;
    }
    check(count > 0 && !(count & (count-1)), "isogeny Selmer order");
    return count;
}

static int d_reduction(int n, int p)
{
    int roots[19] = {0};
    check(p <= 19 && n % p != 0, "torsion reduction");
    for (int y = 0; y < p; ++y) ++roots[y*y % p];
    int size = 0;
    for (int x = 0; x < p; ++x) {
        int f = x*(x*x - n*n) % p;
        size += roots[(f+p) % p];
    }
    return size + 1;
}

/* Integer coordinates (X/Z^2, Y/Z^3) and common denominator D for the sides. */
static void d_triangle(int n, int a, int b, int c, int D)
{
    check(a > 0 && b > 0 && c > 0 && D > 0, "positive triangle");
    check(a*a + b*b == c*c, "Pythagorean identity");
    check(a*b == 2*n*D*D, "triangle area");
    int num = n*(a+c), g = d_gcd(num, b);
    int X = num/g, Z = 1;
    while (Z*Z < b/g) ++Z;
    check(Z*Z == b/g && X > n*Z*Z, "point abscissa");
    int Y = 2*n*X*Z*D/b, k = n*Z*Z;
    check(Y > 0 && Y*Y == X*(X*X - k*k), "triangle point");
    check(a*Y*Z == D*(X*X - k*k), "first leg");
    check(b*Y == 2*n*X*Z*D, "second leg");
    check(c*Y*Z == D*(X*X + k*k), "hypotenuse");

    /* Largest numerator in this family is 16513^2, within signed 32 bits. */
    int sum = k*k + X*X;
    int top = sum*sum, bottom = 4*Y*Y*Z*Z;
    int h = d_gcd(top, bottom);
    check(bottom/h > 1, "nonintegral double");
    emit("triangle %d %d %d %d %d %d %d %d %d %d %d\n",
         n, a, b, c, D, X, Z*Z, Y, Z*Z*Z, top/h, bottom/h);
}

static void descent_rows(void)
{
    const int triangles[][4] = {{9,40,41,6}, {3,4,5,1}, {175,288,337,60}};
    for (int n = 1; n <= 7; ++n) {
        if (n == 4) continue;
        int source = d_coverings(n, -n*n);
        int target = d_coverings(n, 4*n*n);
        int dim = 0;
        for (int k = source * target; k > 1; k /= 2) ++dim;
        int rank = dim - 2;
        check(rank == (n > 4), "descent rank");
        int a = d_reduction(n, 11), b = d_reduction(n, 19);
        check(a % 19 && b % 11 && d_gcd(a,b) == 4, "torsion bound");
        emit("descent %d %d %d %d %d %d %d\n", n, source, target, dim, rank, a, b);
        if (rank) {
            const int *t = triangles[n-5];
            d_triangle(n, t[0], t[1], t[2], t[3]);
        }
    }
}
