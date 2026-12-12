/* Independent four-dimensional witnesses, with rational interval arithmetic.
   Both endpoints are integer multiples of 10^-18. */
typedef struct { i128 lo, hi; } interval4;
static const i128 scale4 = 1000000000000000000LL;

static interval4 point4(i128 x)
{
    return (interval4){x, x};
}

static interval4 add4(interval4 a, interval4 b)
{
    return (interval4){a.lo + b.lo, a.hi + b.hi};
}

/* C integer division rounds towards zero. Enlarge at either inexact end. */
static interval4 mul4(interval4 x, i128 factor)
{
    CHECK(-10 * scale4 <= x.lo && x.lo <= x.hi && x.hi <= 10 * scale4);
    CHECK(-10 * scale4 <= factor && factor <= 10 * scale4);
    i128 a = factor * (factor < 0 ? x.hi : x.lo);
    i128 b = factor * (factor < 0 ? x.lo : x.hi);
    return (interval4){a / scale4 - (a % scale4 < 0),
                       b / scale4 + (b % scale4 > 0)};
}

static void gap_check(void)
{
    const i128 s = scale4;
    const i128 node[] = {-827548728792190000LL, -409134511004420000LL,
                         -131819400439090000LL, 500000000000000000LL};
    const i128 mass[] = {3169774489107716045LL, 4805310571163228937LL,
                         7442808460143241438LL, 9140535577151131892LL};

    /* Dual moments of delta_1 plus four masses in [-1, 1/2]. */
    interval4 moment[49];
    for (int k = 0; k <= 48; ++k)
        moment[k] = point4((k + 1) * s);
    for (int i = 0; i < 4; ++i) {
        CHECK(mass[i] > 0 && node[i] >= -s && 2 * node[i] <= s);
        CHECK(4 * node[i] * node[i] <= 3 * s * s);
        interval4 u = point4(0), v = point4(s);
        for (int k = 0; k <= 48; ++k) {
            moment[k] = add4(moment[k], mul4(v, mass[i]));
            interval4 next = add4(mul4(v, 2 * node[i]), (interval4){-u.hi, -u.lo});
            u = v;
            v = next;
        }
    }
    for (int k = 1; k <= 48; ++k)
        CHECK(moment[k].lo >= 0);
    /* |U_k(node)| <= 2, so k+1 >= 50 suffices for every larger k. */
    CHECK(2 * (moment[0].hi - s) < 50 * s);
    CHECK(moment[0].lo * 100000000000LL > 2555842909756LL * s);

    /* Primal product of t-1/2, three squares and a positive quadratic. */
    const i128 b = -2237005280471395000LL, c = 1496700613380985158LL;
    CHECK(4 * c * s > b * b);
    interval4 p[8] = {{0}}, f[10] = {{0}}, coeff[10] = {{0}};
    p[0] = point4(s);
    for (int i = 0; i < 7; ++i) {
        const i128 root = i < 6 ? node[i / 2] : s / 2;
        for (int j = i + 1; j >= 0; --j)
            p[j] = add4(mul4(p[j], -root), j ? p[j - 1] : point4(0));
    }
    for (int j = 0; j <= 7; ++j) {
        f[j] = add4(f[j], mul4(p[j], c));
        f[j + 1] = add4(f[j + 1], mul4(p[j], b));
        f[j + 2] = add4(f[j + 2], p[j]);
    }
    /* Accumulate t^j in the U basis using 2t U_k = U_{k+1} + U_{k-1}. */
    int power[11] = {1};
    for (int j = 0; j <= 9; ++j) {
        int next[11] = {0};
        for (int k = 0; k <= j; ++k) {
            coeff[k] = add4(coeff[k], mul4(f[j], (s >> j) * power[k]));
            next[k + 1] += power[k];
            if (k)
                next[k - 1] += power[k];
        }
        memcpy(power, next, sizeof power);
    }
    i128 value = 0;
    for (int k = 0; k <= 9; ++k) {
        CHECK(coeff[k].lo >= 0);
        value += (k + 1) * coeff[k].hi;
    }
    CHECK(coeff[0].lo > 0);
    CHECK(value * 100000000000LL < 2555842909758LL * coeff[0].lo);
}
