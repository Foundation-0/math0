/*
 * Independent finite transport verifier. Build with a C11 compiler providing
 * signed __int128 and checked integer arithmetic builtins. No external solver.
 */
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char *path;

_Noreturn static void reject(const char *reason)
{
    fprintf(stderr, "%s: %s\n", path, reason);
    exit(1);
}

static void require(bool ok, const char *reason)
{
    if (!ok)
        reject(reason);
}

/* Use a symmetric signed range, so negation and absolute value are total.
 * Keep fractions reduced with positive denominators. Any unrepresentable
 * intermediate stops verification, even if a final result might fit.
 */
typedef __int128 Int;
typedef struct { Int num, den; } Q;
static const Q zero = {0, 1}, one = {1, 1};

static Int checked(Int x)
{
    const Int max = ((((Int)1 << 126) - 1) << 1) + 1;
    require(x >= -max, "integer out of range");
    return x;
}

static Int plus(Int a, Int b)
{
    Int c;
    if (__builtin_add_overflow(a, b, &c))
        reject("addition overflow");
    return checked(c);
}

static Int times(Int a, Int b)
{
    Int c;
    if (__builtin_mul_overflow(a, b, &c))
        reject("multiplication overflow");
    return checked(c);
}

static Int gcd(Int a, Int b)
{
    if (a < 0)
        a = -a;
    while (b) {
        Int r = a % b;
        a = b;
        b = r;
    }
    return a;
}

static Q integer(int x)
{
    return (Q){x, 1};
}

static Q add(Q a, Q b)
{
    if (!a.num) return b;
    if (!b.num) return a;
    Int d = gcd(a.den, b.den);
    Int n = plus(times(a.num, b.den / d), times(b.num, a.den / d));
    Int h = gcd(n, d);
    return (Q){n / h, times(a.den / d, b.den / h)};
}

static Q sub(Q a, Q b)
{
    return add(a, (Q){-b.num, b.den});
}

static Q mul(Q a, Q b)
{
    if (!a.num || !b.num) return zero;
    Int h = gcd(a.num, b.den), k = gcd(b.num, a.den);
    return (Q){times(a.num / h, b.num / k), times(a.den / k, b.den / h)};
}

static Q square(Q a)
{
    return mul(a, a);
}

static bool same(Q a, Q b)
{
    return a.num == b.num && a.den == b.den;
}

static bool less(Q a, Q b)
{
    return sub(a, b).num < 0;
}

static void print_int(Int n)
{
    if (n < 0) {
        putchar('-');
        n = -n;
    }
    if (n >= 10)
        print_int(n / 10);
    putchar('0' + (int)(n % 10));
}

static void print_q(Q q)
{
    print_int(q.num);
    if (q.den != 1) {
        putchar('/');
        print_int(q.den);
    }
}

/* The parser consumes literals and decimal digits. There is no implicit
 * whitespace skipping, floating conversion or simplification of input.
 */
static const char *cursor;

static void expect(const char *s)
{
    size_t n = strlen(s);
    require(strncmp(cursor, s, n) == 0, "unexpected field or delimiter");
    cursor += n;
}

static bool digit(char c)
{
    return c >= '0' && c <= '9';
}

static Int natural(void)
{
    require(digit(*cursor), "expected unsigned integer");
    if (*cursor == '0')
        require(!digit(cursor[1]), "leading zero");
    Int n = 0;
    int digits = 0;
    do {
        require(++digits <= 18, "integer exceeds 18 digits");
        n = plus(times(n, 10), *cursor++ - '0');
    } while (digit(*cursor));
    return n;
}

static int index_in(int lo, int hi)
{
    expect(" ");
    Int v = natural();
    require(v >= lo && v <= hi, "index or dimension out of range");
    return (int)v;
}

static Q rational(void)
{
    expect(" ");
    bool negative = *cursor == '-';
    if (negative)
        cursor++;
    Int n = natural(), d = 1;
    require(!negative || n != 0, "negative zero");
    if (*cursor == '/') {
        cursor++;
        d = natural();
        require(d > 1 && gcd(n, d) == 1, "noncanonical fraction");
    }
    return (Q){negative ? -n : n, d};
}

static void read_list(const char *label, Q *a, int count)
{
    expect(label);
    for (int i = 0; i < count; i++)
        a[i] = rational();
    expect("\n");
}

static Q scalar(const char *label)
{
    Q a;
    read_list(label, &a, 1);
    return a;
}

static Q sum(const Q *a, int count)
{
    Q total = zero;
    for (int i = 0; i < count; i++)
        total = add(total, a[i]);
    return total;
}

static Q dot(const Q *a, const Q *b, int count)
{
    Q total = zero;
    for (int i = 0; i < count; i++)
        total = add(total, mul(a[i], b[i]));
    return total;
}

enum { DIM = 32, CELLS = DIM * DIM, MAX_BYTES = 65536 };
typedef struct {
    int m, n;
    Q mu[DIM], nu[DIM], cost[CELLS], plan[CELLS], f[DIM], g[DIM], value;
} Problem;

static void read_indices(const char *label, int *idx, int size, int bound)
{
    expect(label);
    for (int i = 0; i < size; i++)
        idx[i] = index_in(0, bound - 1);
    expect("\n");
}

static void distinct(const int *idx, int count)
{
    for (int i = 1; i < count; i++)
        for (int j = 0; j < i; j++)
            require(idx[i] != idx[j], "repeated index");
}

/* The same mass checks apply to primal, perturbed and regularized plans,
 * and to the row and column sums of a doubly stochastic matrix.
 */
static void coupling(int m, int n, const Q *mu, const Q *nu, const Q *plan)
{
    for (int i = 0; i < m; i++)
        require(same(sum(plan + i * n, n), mu[i]), "row sum");
    for (int j = 0; j < n; j++) {
        Q total = zero;
        for (int i = 0; i < m; i++) {
            Q mass = plan[i * n + j];
            require(mass.num >= 0, "negative mass");
            total = add(total, mass);
        }
        require(same(total, nu[j]), "column sum");
    }
}

/* Each support pair (i,j) permits an arc j -> k of weight C_ik - C_ij.
 * Keeping the cheapest parallel arc preserves the existence of a negative
 * cycle. A zero denominator marks an absent arc and never enters arithmetic.
 */
static void check_cycles(const Problem *p, const Q *plan, bool pairs_only)
{
    int n = p->n;
    Q d[DIM][DIM] = {0};
    for (int j = 0; j < n; j++)
        d[j][j] = zero;
    for (int i = 0; i < p->m; i++) {
        const Q *row = p->cost + i * n;
        for (int j = 0; j < n; j++) {
            if (plan[i * n + j].num <= 0)
                continue;
            for (int k = 0; k < n; k++) {
                Q change = sub(row[k], row[j]);
                if (!d[j][k].den || less(change, d[j][k]))
                    d[j][k] = change;
            }
        }
    }
    if (pairs_only) {
        for (int j = 0; j < n; j++)
            for (int k = j + 1; k < n; k++)
                if (d[j][k].den && d[k][j].den)
                    require(add(d[j][k], d[k][j]).num >= 0, "improving pair");
        return;
    }

    /* Floyd-Warshall includes arbitrary cycle lengths, even when there
     * are ties or a target has zero mass. */
    for (int k = 0; k < n; k++)
        for (int i = 0; i < n; i++) {
            if (!d[i][k].den)
                continue;
            for (int j = 0; j < n; j++) {
                if (!d[k][j].den)
                    continue;
                Q path_cost = add(d[i][k], d[k][j]);
                if (!d[i][j].den || less(path_cost, d[i][j]))
                    d[i][j] = path_cost;
            }
        }
    for (int j = 0; j < n; j++)
        require(d[j][j].num >= 0, "negative support cycle");
}

static void primal_dual(Problem *p)
{
    int m = p->m, n = p->n;
    read_list("mu", p->mu, m);
    read_list("nu", p->nu, n);
    read_list("cost", p->cost, m * n);
    read_list("plan", p->plan, m * n);
    read_list("f", p->f, m);
    read_list("g", p->g, n);
    p->value = scalar("value");

    require(same(sum(p->mu, m), one) && same(sum(p->nu, n), one), "unit mass");
    coupling(m, n, p->mu, p->nu, p->plan);
    check_cycles(p, p->plan, false);
    for (int i = 0; i < m; i++)
        for (int j = 0; j < n; j++) {
            int cell = i * n + j;
            Q dual = add(p->f[i], p->g[j]);
            require(!less(p->cost[cell], dual), "dual infeasible");
            if (p->plan[cell].num > 0)
                require(same(dual, p->cost[cell]), "support slack");
        }
    require(same(dot(p->cost, p->plan, m * n), p->value), "primal cost");
    Q dual = add(dot(p->mu, p->f, m), dot(p->nu, p->g, n));
    require(same(dual, p->value), "dual cost");
}

static void improving_cycle(const Problem *p, int length)
{
    int m = p->m, n = p->n, row[3], col[3];
    Q bad[CELLS];
    read_list("bad", bad, m * n);
    read_indices("rows", row, length, m);
    read_indices("cols", col, length, n);
    distinct(row, length);
    distinct(col, length);
    Q amount = scalar("amount"), drop = scalar("drop");
    require(amount.num > 0 && drop.num > 0, "nonpositive move or saving");
    coupling(m, n, p->mu, p->nu, bad);
    if (length == 3)
        check_cycles(p, bad, true);
    require(same(sub(dot(bad, p->cost, m * n), p->value), drop), "wrong cost drop");
    Q change = zero;
    for (int k = 0; k < length; k++) {
        int from = row[k] * n + col[k];
        int to = row[k] * n + col[(k + 1) % length];
        require(!less(bad[from], amount), "insufficient mass");
        bad[from] = sub(bad[from], amount);
        bad[to] = add(bad[to], amount);
        change = add(change, sub(p->cost[to], p->cost[from]));
    }
    require(change.num < 0 && same(add(drop, mul(change, amount)), zero), "cycle cost");
    for (int t = 0; t < m * n; t++)
        require(same(bad[t], p->plan[t]), "wrong plan after cycle");
}

/* Intersect source and target quantile intervals. This computes every
 * entry, including zeros at common breakpoints and null atoms.
 */
static void line(const Problem *p, int power)
{
    int m = p->m, n = p->n;
    Q x[DIM], y[DIM], northwest[CELLS], a[DIM + 1], b[DIM + 1];
    read_list("x", x, m);
    read_list("y", y, n);
    read_list("northwest", northwest, m * n);
    Q reference = scalar("reference");
    a[0] = b[0] = zero;
    for (int i = 0; i < m; i++) {
        require(!i || less(x[i-1], x[i]), "source order");
        a[i+1] = add(a[i], p->mu[i]);
    }
    for (int j = 0; j < n; j++) {
        require(!j || less(y[j-1], y[j]), "target order");
        b[j+1] = add(b[j], p->nu[j]);
    }
    for (int i = 0; i < m; i++)
        for (int j = 0; j < n; j++) {
            int cell = i * n + j;
            Q c = p->cost[cell], distance = sub(x[i], y[j]);
            if (distance.num < 0)
                distance.num = -distance.num;
            if (power == 0)
                require(c.num >= 0 && same(square(c), distance), "square root cost");
            else
                require(same(c, power == 1 ? distance : square(distance)), "line cost");
            Q left = less(a[i], b[j]) ? b[j] : a[i];
            Q right = less(a[i+1], b[j+1]) ? a[i+1] : b[j+1];
            Q mass = less(left, right) ? sub(right, left) : zero;
            require(same(northwest[cell], mass), "quantile coupling");
        }
    require(same(dot(northwest, p->cost, m * n), reference), "quantile cost");
    if (power == 0)
        require(less(p->value, reference), "no strict quantile gap");
    else
        require(same(p->value, reference), "suboptimal quantile coupling");
}

static void positive_marginals(const Problem *p)
{
    for (int i = 0; i < p->m; i++)
        require(p->mu[i].num > 0, "nonpositive source mass");
    for (int j = 0; j < p->n; j++)
        require(p->nu[j].num > 0, "nonpositive target mass");
}

static int orientation(const Q *a, const Q *b, const Q *c)
{
    Q left = mul(sub(b[0], a[0]), sub(c[1], a[1]));
    Q right = mul(sub(b[1], a[1]), sub(c[0], a[0]));
    Q area = sub(left, right);
    return (area.num > 0) - (area.num < 0);
}

/* Proper intersections are an additional geometric restriction. Shared
 * endpoints and collinear paths give a zero orientation and are allowed.
 */
static bool crosses(const Q *a, const Q *b, const Q *c, const Q *d)
{
    return orientation(a, b, c) * orientation(a, b, d) < 0 &&
           orientation(c, d, a) * orientation(c, d, b) < 0;
}

static void brenier(const Problem *p)
{
    int m = p->m, n = p->n, map[DIM];
    Q x[2 * DIM], y[2 * DIM], psi[DIM], conjugate[DIM];
    const Q half = {1, 2};
    require(n >= 2, "too few targets");
    positive_marginals(p);
    read_list("x", x, 2 * m);
    read_list("y", y, 2 * n);
    read_list("psi", psi, m);
    read_list("conjugate", conjugate, n);
    read_indices("map", map, m, n);
    Q margin = scalar("margin"), minimum = zero;
    for (int j = 0; j < n; j++) {
        Q norm = dot(y + 2*j, y + 2*j, 2);
        require(same(conjugate[j], mul(half, sub(norm, p->g[j]))), "target conjugate");
    }
    for (int i = 0; i < m; i++) {
        Q norm = dot(x + 2*i, x + 2*i, 2);
        require(same(psi[i], mul(half, sub(norm, p->f[i]))), "source potential");
        for (int j = 0; j < n; j++) {
            Q dx = sub(x[2*i], y[2*j]), dy = sub(x[2*i+1], y[2*j+1]);
            int cell = i * n + j;
            require(same(p->cost[cell], add(square(dx), square(dy))), "Euclidean cost");
            Q slack = sub(add(psi[i], conjugate[j]), dot(x + 2*i, y + 2*j, 2));
            if (map[i] == j) {
                require(same(p->plan[cell], p->mu[i]), "missing assigned mass");
                require(!slack.num, "Fenchel equality");
            } else {
                require(!p->plan[cell].num, "off-map mass");
                require(slack.num > 0, "cell tie or misassignment");
                if (!minimum.num || less(slack, minimum))
                    minimum = slack;
            }
        }
    }
    require(same(margin, minimum), "wrong cell margin");
    for (int i = 0; i < m; i++)
        for (int k = 0; k < i; k++)
            require(!crosses(x + 2*i, y + 2*map[i], x + 2*k, y + 2*map[k]),
                    "transverse transport crossing");
}

static bool pushes_forward(const Problem *p, const int *map)
{
    Q total[6];
    for (int j = 0; j < p->n; j++)
        total[j] = zero;
    for (int i = 0; i < p->m; i++)
        total[map[i]] = add(total[map[i]], p->mu[i]);
    for (int j = 0; j < p->n; j++)
        if (!same(total[j], p->nu[j]))
            return false;
    return true;
}

static Q map_cost(const Problem *p, const int *map)
{
    Q total = zero;
    for (int i = 0; i < p->m; i++)
        total = add(total, mul(p->mu[i], p->cost[i * p->n + map[i]]));
    return total;
}

static void monge(const Problem *p, bool gap_case)
{
    require(p->m <= 6 && p->n <= 6, "map family too large");
    positive_marginals(p);
    int maps = 1, count = 0, map[6];
    for (int i = 0; i < p->m; i++)
        maps *= p->n;
    expect("count");
    int claimed = index_in(0, maps);
    expect("\n");

    Q minimum = zero;
    for (int code = 0; code < maps; code++) {
        int v = code;
        for (int i = 0; i < p->m; i++) {
            map[i] = v % p->n;
            v /= p->n;
        }
        if (!pushes_forward(p, map))
            continue;
        Q cost = map_cost(p, map);
        if (!count || less(cost, minimum))
            minimum = cost;
        count++;
    }
    require(count == claimed, "incorrect number of maps");
    if (!gap_case) {
        require(!count, "a feasible map exists");
        return;
    }
    require(count > 0, "empty map family");
    read_indices("map", map, p->m, p->n);
    Q best = scalar("best"), gap = scalar("gap");
    require(pushes_forward(p, map), "infeasible map");
    require(same(minimum, best) && same(map_cost(p, map), best), "map optimum");
    require(gap.num > 0 && same(sub(best, p->value), gap), "map gap");
}

static void sinkhorn(const Problem *p)
{
    int n = p->n;
    require(p->m == n && (n == 2 || n == 3), "invalid symmetric problem size");
    Q delta = scalar("delta"), r = scalar("ratio");
    require(delta.num > 0 && r.num > 0 && less(r, one), "invalid Gibbs parameters");
    Q gibbs[9], factors[3];
    read_list("gibbs", gibbs, n * n);
    Q bias = scalar("bias");
    read_list("factors", factors, 3);
    Q divergence = scalar("divergence");

    Q off = mul(integer(n - 1), r);
    Q z = add(one, off), inverse = {z.den, z.num};
    Q uniform = {1, n}, diagonal = mul(uniform, inverse);
    for (int i = 0; i < n; i++) {
        require(same(p->mu[i], uniform) && same(p->nu[i], uniform), "uniform marginals");
        for (int j = 0; j < n; j++) {
            int cell = i * n + j;
            Q mass = i == j ? diagonal : mul(r, diagonal);
            require(same(p->cost[cell], i == j ? zero : delta), "symmetric cost");
            require(same(gibbs[cell], mass), "Gibbs probability");
        }
    }
    coupling(n, n, p->mu, p->nu, gibbs);
    require(!p->value.num, "self optimum");
    require(bias.num > 0 && same(bias, mul(delta, mul(off, inverse))), "bias formula");
    require(same(bias, sub(dot(gibbs, p->cost, n * n), p->value)), "transport bias");

    /* With KL relative to the product measure, exp(OT_e / e) = n / Z.
     * Compare products to eliminate the logarithms in 2 S_e / e.
     */
    Q factor = mul(integer(n), inverse);
    require(less(one, factor), "nonpositive regularized self cost");
    for (int i = 0; i < 3; i++)
        require(same(factors[i], factor), "regularized factor");
    require(same(square(factors[0]), mul(factors[1], factors[2])), "self cancellation");
    require(!divergence.num, "nonzero divergence");
}

static Q birkhoff(int m, int n)
{
    require(m == n && 3 <= n && n <= 8, "invalid Birkhoff order");
    Q matrix[64], reconstructed[64], ones[8];
    read_list("matrix", matrix, n * n);
    for (int i = 0; i < n; i++)
        ones[i] = one;
    coupling(n, n, ones, ones, matrix);
    for (int t = 0; t < n * n; t++)
        reconstructed[t] = zero;
    expect("terms");
    int terms = index_in(1, (n - 1) * (n - 1) + 1);
    expect("\n");

    int perm[50][8];
    Q total = zero;
    for (int k = 0; k < terms; k++) {
        expect("term");
        Q weight = rational();
        require(weight.num > 0, "nonpositive weight");
        total = add(total, weight);
        for (int i = 0; i < n; i++) {
            int j = index_in(0, n - 1);
            perm[k][i] = j;
            int cell = i * n + j;
            reconstructed[cell] = add(reconstructed[cell], weight);
        }
        expect("\n");
        distinct(perm[k], n);
        for (int h = 0; h < k; h++) {
            int i = 0;
            while (i < n && perm[h][i] == perm[k][i])
                i++;
            require(i != n, "duplicate permutation");
        }
    }
    require(same(total, one), "weight sum");
    for (int t = 0; t < n * n; t++)
        require(same(matrix[t], reconstructed[t]), "permutation mixture");
    return integer(terms);
}

static void verify(const char *data, bool report)
{
    cursor = data;
    expect("OT1 ");
    char kind[16];
    const char *end = strchr(cursor, ' ');
    require(end && end - cursor < (int)sizeof kind, "malformed kind");
    size_t len = (size_t)(end - cursor);
    memcpy(kind, cursor, len);
    kind[len] = '\0';
    cursor = end;
    Problem p;
    p.m = index_in(1, DIM);
    p.n = index_in(1, DIM);
    expect("\n");
    if (!strcmp(kind, "birkhoff")) {
        p.value = birkhoff(p.m, p.n);
    } else {
        primal_dual(&p);
        if (!strcmp(kind, "line1"))
            line(&p, 1);
        else if (!strcmp(kind, "line2"))
            line(&p, 2);
        else if (!strcmp(kind, "concave"))
            line(&p, 0);
        else if (!strcmp(kind, "cycle2"))
            improving_cycle(&p, 2);
        else if (!strcmp(kind, "cycle3"))
            improving_cycle(&p, 3);
        else if (!strcmp(kind, "brenier"))
            brenier(&p);
        else if (!strcmp(kind, "impossible"))
            monge(&p, false);
        else if (!strcmp(kind, "gap"))
            monge(&p, true);
        else if (!strcmp(kind, "sinkhorn"))
            sinkhorn(&p);
        else
            require(!strcmp(kind, "general"), "unknown kind");
    }
    require(!*cursor, "trailing bytes");
    if (report) {
        printf("OK %s ", kind);
        print_q(p.value);
        putchar('\n');
    }
}

static int repeat_count(const char *s)
{
    int n = 0;
    while (*s) {
        if (!digit(*s) || n > 100000)
            return 0;
        n = 10 * n + (*s++ - '0');
    }
    return n <= 1000000 ? n : 0;
}

int main(int argc, char **argv)
{
    int repeats = 1, first = 1;
    if (argc > 2 && !strcmp(argv[1], "--repeat")) {
        repeats = repeat_count(argv[2]);
        first = 3;
    }
    if (first >= argc || !repeats || (argc == 2 && !strcmp(argv[1], "--repeat"))) {
        fprintf(stderr, "usage: %s [--repeat N] FILE ...\n", argv[0]);
        return 2;
    }
    for (int run = 0; run < repeats; run++)
        for (int i = first; i < argc; i++) {
            path = argv[i];
            FILE *stream = fopen(path, "rb");
            if (!stream) {
                perror(path);
                return 2;
            }
            char data[MAX_BYTES + 1];
            size_t bytes = fread(data, 1, sizeof data, stream);
            int failed = ferror(stream);
            if (fclose(stream) || failed) {
                fprintf(stderr, "%s: input error\n", path);
                return 2;
            }
            require(bytes <= MAX_BYTES, "oversize input");
            require(!memchr(data, '\0', bytes), "embedded NUL");
            data[bytes] = '\0';
            verify(data, run == 0);
        }
    return fflush(stdout) || ferror(stdout) ? 2 : 0;
}
