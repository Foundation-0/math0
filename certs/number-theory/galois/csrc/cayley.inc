/*
 * Recover the six integral Cayley coefficients by evaluating at split
 * primes. The input is a monic quintic from the fixed collection.
 */
static int cy_radius(const int *f)
{
    require(f[5] == 1, "Cayley expects a monic quintic");
    for (int j = 0; j < 5; ++j)
        require(-20 <= f[j] && f[j] <= 20, "quintic coefficient bound");
    for (int r = 1; r <= 3; ++r) {
        int sum = 0, power = 1;
        for (int j = 0; j < 5; ++j) {
            sum += power * abs(f[j]);
            power *= r;
        }
        /* Dividing by r^5 gives a decreasing bound on all larger circles.
           Thus |root| < r and |theta| < (10 r^2)^2 for every pentagon. */
        if (sum < power) return 100*r*r*r*r;
    }
    require(0, "quintic root bound");
    return 0;
}

/* For p < 10^5, a convolution coefficient has magnitude < 5*10^10.
   The four reductions add at most 4*20*p in magnitude. */
static void cy_mul(int64_t a[5], const int64_t b[5], const int *f, int p)
{
    int64_t t[9] = {0};
    for (int j = 0; j < 5; ++j)
        for (int k = 0; k < 5; ++k)
            t[j+k] += a[j]*b[k];
    for (int j = 8; j >= 5; --j) {
        int64_t top = t[j] % p;
        for (int k = 0; k < 5; ++k)
            t[j-5+k] -= top*f[k];
    }
    for (int j = 0; j < 5; ++j) a[j] = t[j] % p;
}

static int cy_split(const int *f, int p, int roots[5])
{
    /* Filter candidates by f | x^p - x before searching for the roots. */
    int64_t x[5] = {0, 1}, u[5] = {1};
    for (int e = p; e; e >>= 1) {
        if (e & 1) cy_mul(u, x, f, p);
        if (e > 1) cy_mul(x, x, f, p);
    }
    for (int j = 0; j < 5; ++j)
        if ((u[j] - (j == 1)) % p) return 0;

    int n = 0;
    for (int t = 0; t < p; ++t) {
        int64_t val = 1;
        for (int j = 4; j >= 0; --j) val = (val*t + f[j]) % p;
        if (!val) {
            require(n < 5, "excess quintic roots");
            roots[n++] = t;
        }
    }
    require(n == 5, "incomplete modular splitting");
    return 1;
}

static void cy_residues(const int r[5], int p, int h[7])
{
    /* Each affine orbit of pentagon labellings has exactly one with
       labels 0,1 first. A step of 2 swaps edges and diagonals. */
    int n = 0;
    h[0] = 1;
    for (int a = 2; a < 5; ++a) {
        for (int b = 2; b < 5; ++b) {
            if (a == b) continue;
            int w[5] = {0, 1, a, b, 9-a-b};
            int64_t delta = 0;
            for (int j = 0; j < 5; ++j)
                delta += (int64_t)r[w[j]] * (r[w[(j+1)%5]] - r[w[(j+2)%5]]);
            delta %= p;
            int64_t theta = delta*delta % p;
            h[++n] = 1;
            for (int j = n-1; j >= 0; --j) {
                int lower = j ? h[j-1] : 0;
                h[j] = (int)((lower - theta*h[j] % p + p) % p);
            }
        }
    }
}

static void cayley(const int *f, i128 out[7])
{
    int radius = cy_radius(f);
    i128 bound = 1, mod = 1;
    for (int j = 0; j < 6; ++j) {
        bound *= 1 + radius;
        out[j] = 0;
    }
    out[6] = 1;
    /* The coefficients are symmetric integral polynomials in the roots.
       Their absolute sum is at most (1+radius)^6. Before the final
       lift, mod <= 2*8101^6, so every lift fits in signed 128 bits. */
    for (int p = 5; p < 100000 && mod <= 2*bound; p += 2) {
        int roots[5], h[7];
        if (!is_prime(p) || !cy_split(f, p, roots)) continue;
        cy_residues(roots, p, h);
        int64_t inv = 1, base = (int64_t)(mod % p);
        for (int e = p-2; e; e >>= 1) {
            if (e & 1) inv = inv * base % p;
            base = base * base % p;
        }
        require(mod * inv % p == 1, "Cayley CRT inverse");
        for (int j = 0; j < 6; ++j) {
            int64_t diff = h[j] - (int64_t)(out[j] % p) + p;
            out[j] += mod * (diff*inv % p);
        }
        mod *= p;
    }
    require(mod > 2*bound, "insufficient split primes for reconstruction");
    for (int j = 0; j < 6; ++j) {
        if (out[j] > mod/2) out[j] -= mod;
        require(-bound <= out[j] && out[j] <= bound, "Cayley coefficient bound");
    }
}

/* Every rational root is integral by monicity. Binomial bounds ensure
   that the absolute value of each Horner prefix is at most (2*8100)^6. */
static int cayley_roots(const int *f, const i128 h[7], int roots[6])
{
    int radius = cy_radius(f), n = 0;
    i128 limit = 1;
    require(h[6] == 1, "nonmonic sextic");
    for (int j = 5; j >= 0; --j) {
        limit = limit * (j+1) * radius / (6-j);
        require(-limit <= h[j] && h[j] <= limit, "sextic symmetric bound");
    }
    for (int t = 1-radius; t < radius; ++t) {
        i128 val = 1;
        for (int j = 5; j >= 0; --j) val = val*t + h[j];
        if (!val) {
            require(n < 6, "too many rational roots");
            roots[n++] = t;
        }
    }
    return n;
}
