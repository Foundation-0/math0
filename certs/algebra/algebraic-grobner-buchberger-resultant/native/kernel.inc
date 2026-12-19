/* Instantiated for one, four and eight lanes. No loads past the packed prefix. */
static TARGET void FN(uni)(int d, size_t i, size_t end,
                           const UniInput *in, UniOutput *out, Fault fault)
{
    int n = 2 * d - 1;
    unsigned full = (1u << n) - 1;
    const Vec zero = splat(0);
    for (; i < end; i += LANES) {
        Vec f[5] = {0}, g[4] = {0}, u[3] = {0}, v[4] = {0};
        for (int k = 0; k <= d; ++k)
            f[k] = load(&in->f[k][i]);
        for (int k = 0; k < d; ++k)
            g[k] = mul(splat(k + 1), f[k + 1]);
        if (fault == BAD_DERIVATIVE)
            g[0] = add(g[0], splat(1));

        /* Sylvester matrix, columns first. Shift descending f and f'. */
        Vec col[7][7] = {0};
        for (int r = 0; r < d - 1; ++r)
            for (int k = 0; k <= d; ++k)
                col[r + k][r] = f[d - k];
        for (int r = 0; r < d; ++r)
            for (int k = 0; k < d; ++k)
                col[r + k][r + d - 1] = g[d - 1 - k];

        /* minor[mask] uses rows in mask and the first popcount(mask) columns.
           Expand on its final column. The last selected row has positive sign. */
        Vec minor[128];
        minor[0] = splat(1);
        for (unsigned mask = 1; mask <= full; ++mask) {
            int c = __builtin_popcount(mask) - 1;
            Vec total = zero;
            for (unsigned rows = mask; rows; rows &= rows - 1) {
                int r = __builtin_ctz(rows);
                total = sub(mul(col[c][r], minor[mask ^ (1u << r)]), total);
            }
            minor[mask] = total;
        }
        Vec result = minor[full];
        if (fault == BAD_DET)
            result = add(result, splat(1));
        store(&out->value[DET][i], result);
        Vec disc = quotient(result, f[d]);
        if ((d * (d - 1) / 2) & 1)
            disc = sub(zero, disc);
        if (fault == BAD_DISC)
            disc = sub(zero, disc);
        store(&out->value[DISC][i], disc);

        /* Row of adj(S) for the constant coefficient, in ascending order. */
        for (int r = 0; r < n; ++r) {
            Vec t = minor[full ^ (1u << r)];
            if (r & 1)
                t = sub(zero, t);
            if (r < d - 1)
                u[d - 2 - r] = t;
            else
                v[n - 1 - r] = t;
        }
        if (fault == BAD_U)
            u[0] = add(u[0], splat(1));
        if (fault == BAD_V)
            v[0] = add(v[0], splat(1));
        for (int k = 0; k < d - 1; ++k)
            store(&out->value[U0 + k][i], u[k]);
        for (int k = 0; k < d; ++k)
            store(&out->value[V0 + k][i], v[k]);

        for (int j = -3; j <= 3; ++j) {
            Vec x = splat(j), fx = f[d], gx = g[d - 1], ux = u[d - 2], vx = v[d - 1];
            for (int k = d - 1; k >= 0; --k)
                fx = add(mul(fx, x), f[k]);
            for (int k = d - 2; k >= 0; --k) {
                gx = add(mul(gx, x), g[k]);
                vx = add(mul(vx, x), v[k]);
            }
            for (int k = d - 3; k >= 0; --k)
                ux = add(mul(ux, x), u[k]);
            Vec lhs = add(mul(ux, fx), mul(vx, gx));
            if (fault == BAD_GRID && j == 2)
                lhs = add(lhs, splat(1));
            store(&out->value[GRID + j + 3][i], lhs);
        }
    }
}

static TARGET void FN(multi)(size_t i, size_t end, const MultiInput *in,
                             MultiOutput *out, Fault fault)
{
    const Vec zero = splat(0), one = splat(1);
    for (; i < end; i += LANES) {
        Vec ax = load(&in->field[AX][i]), bx = load(&in->field[BX][i]);
        Vec ay = load(&in->field[AY][i]), by = load(&in->field[BY][i]);
        Vec az = load(&in->field[AZ][i]), bz = load(&in->field[BZ][i]);
        Vec dx = cmp(ax, bx), dy = cmp(ay, by), dz = cmp(az, bz);
        Vec deg = cmp(add(add(ax, ay), az), add(add(bx, by), bz));
        Vec lex = first(dx, first(dy, dz));
        Vec rev = sub(zero, first(dz, first(dy, dx)));
        Vec grlex = first(deg, lex), grevlex = first(deg, rev);
        Vec divides = pick(gt(ax, bx), zero, pick(gt(ay, by), zero, pick(gt(az, bz), zero, one)));
        if (fault == BAD_LEX)
            lex = sub(zero, lex);
        if (fault == BAD_GRLEX)
            grlex = lex;
        if (fault == BAD_GREVLEX)
            grevlex = grlex;
        if (fault == BAD_DIVIDES)
            divides = sub(one, divides);
        store(&out->value[LEX][i], lex);
        store(&out->value[GRLEX][i], grlex);
        store(&out->value[GREVLEX][i], grevlex);
        store(&out->value[DIVIDES][i], divides);

        Vec a = load(&in->field[A][i]), b = load(&in->field[B][i]);
        Vec x = load(&in->field[X][i]), y = load(&in->field[Y][i]), z = load(&in->field[Z][i]);
        Vec yy = mul(y, y), zz = mul(z, z);
        Vec ay2 = mul(a, yy), bz2 = mul(b, zz);
        Vec p = sub(x, ay2), q = sub(yy, bz2);
        Vec s = sub(mul(yy, p), mul(x, q));
        Vec cof = sub(mul(bz2, p), mul(ay2, q));
        Vec h2 = mul(a, add(y, bz2));
        Vec f2 = sub(y, bz2), f3 = sub(sub(x, mul(a, mul(bz2, bz2))), one);
        Vec unit = sub(add(p, mul(h2, f2)), f3);
        if (fault == BAD_S)
            s = add(s, x);
        if (fault == BAD_Q)
            cof = sub(zero, cof);
        if (fault == BAD_UNIT)
            unit = add(unit, f3);
        store(&out->value[SPOLY][i], s);
        store(&out->value[COFACTORS][i], cof);
        store(&out->value[UNIT][i], unit);
    }
}
