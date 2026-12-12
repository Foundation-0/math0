/* The caller pins small monic depressed quartics before entering this file. */
static i128 q4_value(const int *f, int degree, int x)
{
    i128 y = f[degree];
    while (degree > 0)
        y = y * x + f[--degree];
    return y;
}

static void q4_irreducible(const int *f)
{
    int p = f[2], q = f[1], r = f[0];
    require(f[4] == 1 && f[3] == 0 && r != 0, "quartic shape");
    /* By Gauss's lemma both a linear root and the constant term of a
       monic quadratic divisor must be signed divisors of r. */
    for (int b = -abs(r); b <= abs(r); ++b) {
        if (b == 0 || r % b != 0)
            continue;
        require(q4_value(f, 4, b) != 0, "quartic linear factor");
        /* (x^2 + ax + b)(x^2 - ax + c) forces c = r/b, a^2 = b+c-p.
           Squaring q = a(c-b) tests both possible signs, including a=0. */
        int c = r / b;
        i128 a2 = b + c - p;
        require(!square(a2) || a2 * (c - b) * (c - b) != (i128)q * q,
                "quartic quadratic factor");
    }
}

/* Extract all integer roots of the separable monic resolvent. A remaining
   quadratic or cubic is irreducible by the rational root theorem. */
static int q4_factors(const int *res, int *first)
{
    int bound = 1;
    for (int i = 0; i < 3; ++i)
        if (abs(res[i]) >= bound)
            bound = 1 + abs(res[i]);  /* Cauchy root bound, even if res[0] = 0 */
    int fac[3][4] = {0}, degrees[3] = {0}, rest[4];
    memcpy(rest, res, sizeof rest);
    int roots = 0, degree = 3;
    for (int y = -bound; y <= bound; ++y) {
        if (q4_value(res, 3, y) != 0)
            continue;
        require(roots < 3, "excess resolvent roots");
        if (roots == 0)
            *first = y;
        fac[roots][0] = -y;
        fac[roots][1] = 1;
        degrees[roots++] = 1;
        int quotient[4] = {0};
        for (int k = degree - 1; k >= 0; --k)
            quotient[k] = rest[k + 1] + y * quotient[k + 1];
        require(rest[0] + y * quotient[0] == 0, "resolvent division");
        memcpy(rest, quotient, sizeof rest);
        --degree;
    }
    require(degree != 1 && rest[degree] == 1, "incomplete resolvent factors");
    int count = roots;
    if (degree != 0) {
        memcpy(fac[count], rest, sizeof rest);
        degrees[count++] = degree;
    }

    expect("ZFACT");
    number(count);
    i128 product[4] = {1};
    int total = 0;
    for (int i = 0; i < count; ++i) {
        i128 next[4] = {0};
        number(degrees[i]);
        for (int k = 0; k <= degrees[i]; ++k) {
            number(fac[i][k]);
            for (int j = 0; j <= total; ++j)
                next[j + k] += product[j] * fac[i][k];
        }
        total += degrees[i];
        memcpy(product, next, sizeof next);
    }
    endrow();
    for (int k = 0; k <= 3; ++k)
        require(product[k] == res[k], "resolvent product");
    return roots;
}

static const char *quartic(const int *f, i128 disc)
{
    q4_irreducible(f);
    int p = f[2], q = f[1], r = f[0];
    int res[4] = {4 * p * r - q * q, -4 * r, -p, 1};
    require(disc != 0 && discriminant(res, 3) == disc, "resolvent discriminant");
    expect("RES3");
    for (int k = 0; k <= 3; ++k)
        number(res[k]);
    endrow();

    int y = 0;
    int roots = q4_factors(res, &y);
    i128 block = 0;
    const char *group;
    if (roots == 0) {
        group = square(disc) ? "A4" : "S4";
    } else if (roots == 3) {
        require(square(disc), "split resolvent parity");
        group = "V4";
    } else {
        /* For the invariant pairing ab|cd, the block character acts on
           a+b = -(c+d), or on ab-cd when both block sums vanish. Only in
           C4 does it coincide with the sign character. */
        block = y != p ? y - p : (i128)y * y - 4 * r;
        require(block != 0 && !square(block) && !square(disc), "block character");
        group = square(disc * block) ? "C4" : "D4";
    }
    expect("BLOCK");
    number(block);
    endrow();
    return group;
}
