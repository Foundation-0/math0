/* Independent streaming verifier. One complete, bounded proof per line. */
#include <limits.h>
#include <stdint.h>
#include <setjmp.h>
#include <stdio.h>
#include <string.h>

typedef __int128 I;
typedef struct { I n, d; } Q;
static const I max_i = ((((I)1 << 126) - 1) * 2 + 1);

static jmp_buf reject;
static void check(int condition)
{
    if (!condition) longjmp(reject, 1);
}

/* Excluding the asymmetric minimum makes every negation well-defined. */
static I product(I a, I b)
{
    I z;
    check(!__builtin_mul_overflow(a, b, &z) && z >= -max_i);
    return z;
}

static I sum(I a, I b)
{
    I z;
    check(!__builtin_add_overflow(a, b, &z) && z >= -max_i);
    return z;
}

static I gcd_i(I a, I b)
{
    if (a < 0) a = -a;
    while (b) {
        I t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static Q q(int n) { return (Q){n, 1}; }
static Q neg(Q a) { return (Q){-a.n, a.d}; }
static int eq(Q a, Q b) { return a.n == b.n && a.d == b.d; }

/* Keep checked arithmetic out of deeply nested determinant loops. */
static __attribute__((noinline)) Q add(Q a, Q b)
{
    I g = gcd_i(a.d, b.d);
    I n = sum(product(a.n, b.d / g), product(b.n, a.d / g));
    I h = gcd_i(n, g);
    return (Q){n / h, product(a.d / g, b.d / h)};
}

static Q sub(Q a, Q b) { return add(a, neg(b)); }

static __attribute__((noinline)) Q mul(Q a, Q b)
{
    I g = gcd_i(a.n, b.d), h = gcd_i(b.n, a.d);
    return (Q){product(a.n / g, b.n / h), product(a.d / h, b.d / g)};
}

static __attribute__((noinline)) Q divide(Q a, Q b)
{
    check(b.n != 0);
    if (b.n < 0) return mul(a, (Q){-b.d, -b.n});
    return mul(a, (Q){b.d, b.n});
}

/* Compare continued fractions without forming cross-products. */
static __attribute__((noinline)) int cmp(Q a, Q b)
{
    if (eq(a, b)) return 0;
    if (a.n < 0 && b.n >= 0) return -1;
    if (a.n >= 0 && b.n < 0) return 1;
    int dir = a.n < 0 ? -1 : 1;
    if (dir < 0) { a = neg(a); b = neg(b); }
    for (;;) {
        I x = a.n / a.d, y = b.n / b.d;
        if (x != y) return x > y ? dir : -dir;
        I r = a.n % a.d, s = b.n % b.d;
        if (!r || !s) return r ? dir : -dir; /* reduced and unequal */
        a = (Q){a.d, r};
        b = (Q){b.d, s};
        dir = -dir;
    }
}

enum { LIMIT = 1 << 20 };
static char line[LIMIT + 1], *next;
static int fields;

static const char *token(void)
{
    check(next && *next && ++fields <= 65536);
    char *s = next;
    next = strchr(s, ' ');
    if (next) *next++ = 0;
    check(*s != 0);
    return s;
}

static void expect(const char *word) { check(strcmp(token(), word) == 0); }

static I digits(const char **p)
{
    const char *s = *p;
    check(*s >= '0' && *s <= '9');
    check(*s != '0' || s[1] < '0' || s[1] > '9');
    I n = 0;
    do {
        n = sum(product(n, 10), *s - '0');
        ++s;
    } while (*s >= '0' && *s <= '9');
    *p = s;
    return n;
}

static Q parse(const char *s)
{
    int negative = (*s == '-');
    s += negative;
    I n = digits(&s), d = 1;
    if (*s == '/') {
        ++s;
        d = digits(&s);
        check(d > 1 && gcd_i(n, d) == 1);
    }
    check(!*s && (!negative || n));
    return (Q){negative ? -n : n, d};
}

static __attribute__((noinline)) Q read_q(void) { return parse(token()); }
static __attribute__((noinline)) int integer(int lo, int hi)
{
    Q x = read_q();
    check(x.d == 1 && x.n >= lo && x.n <= hi);
    return (int)x.n;
}

static int optional_q(Q *out)
{
    const char *s = token();
    if (!strcmp(s, "X")) return 0;
    *out = parse(s);
    return 1;
}

enum { V = 64, N = 32 };
typedef struct { int i, j; Q w; } Arc;
typedef struct { int finite; Q w; } Distance;

static uint64_t bit(int i) { return UINT64_C(1) << i; }

/* Compute reachability in the equality graph. An equality arc belongs
 * to a critical cycle exactly when its head can reach its tail. */
static int critical_period(int n, const uint64_t *tight)
{
    uint64_t reach[V], processed = 0;
    for (int i = 0; i < n; ++i) reach[i] = tight[i];
    for (int k = 0; k < n; ++k)
        for (int i = 0; i < n; ++i)
            if (reach[i] & bit(k)) reach[i] |= reach[k];

    expect("CRITICAL");
    int remaining = integer(0, n * n);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            if ((tight[i] & bit(j)) && (reach[j] & bit(i))) {
                integer(i, i);
                integer(j, j);
                --remaining;
            }
        }
    }
    check(remaining == 0);

    /* Within each cyclic component take the gcd of level differences
       along arcs, then combine the component periods by lcm. */
    int period = 0;
    for (int root = 0; root < n; ++root) {
        if ((processed & bit(root)) || !(reach[root] & bit(root))) continue;
        int queue[V], depth[V], head = 0, tail = 0, g = 0;
        depth[root] = 0;
        queue[tail++] = root;
        processed |= bit(root);
        while (head < tail) {
            int i = queue[head++];
            for (int j = 0; j < n; ++j) {
                if (!(tight[i] & bit(j)) || !(reach[j] & bit(root))) continue;
                if (!(processed & bit(j))) {
                    depth[j] = depth[i] + 1;
                    processed |= bit(j);
                    queue[tail++] = j;
                }
                g = (int)gcd_i(depth[i] + 1 - depth[j], g);
            }
        }
        check(g > 0);
        if (!period) period = 1;
        I lcm = product(period / gcd_i(period, g), g);
        check(lcm <= INT_MAX);
        period = (int)lcm;
    }
    return period;
}

/* Independent closure via intermediate-vertex elimination. */
static void verify_star(int n, int sign, Distance path[V][V])
{
    expect("STAR");
    for (int i = 0; i < n; ++i) path[i][i] = (Distance){1, q(0)};
    for (int k = 0; k < n; ++k) {
        for (int i = 0; i < n; ++i) {
            if (!path[i][k].finite) continue;
            for (int j = 0; j < n; ++j) {
                if (!path[k][j].finite) continue;
                Q via = add(path[i][k].w, path[k][j].w);
                Distance *p = &path[i][j];
                if (!p->finite || sign * cmp(via, p->w) > 0)
                    *p = (Distance){1, via};
            }
        }
    }
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            if (path[i][j].finite) check(eq(read_q(), path[i][j].w));
            else expect("X");
}

static void verify_spectral(void)
{
    const char *mode = token();
    int sign = strcmp(mode, "max") == 0 ? 1 : -1;
    check(sign == 1 || !strcmp(mode, "min"));
    int n = integer(1, V), m = integer(0, n * n);
    Arc arcs[V * V];
    Distance path[V][V] = {0};
    uint64_t tight[V] = {0}, seen = 0;
    int last = -1;
    for (int k = 0; k < m; ++k) {
        int i = integer(0, n - 1), j = integer(0, n - 1);
        check(i * n + j > last);
        last = i * n + j;
        Q w = read_q();
        arcs[k] = (Arc){i, j, w};
        path[i][j] = (Distance){1, w};
    }
    expect("MEAN");
    Q mean = q(0);
    int finite = optional_q(&mean);
    expect("CYCLE");
    int cycle[V], length = integer(finite, finite ? n : 0);
    for (int k = 0; k < length; ++k) {
        int i = integer(0, n - 1);
        check(!(seen & bit(i)));
        seen |= bit(i);
        cycle[k] = i;
    }
    expect("POT");
    if (finite) {
        Q total = q(0), x[V];
        for (int k = 0; k < length; ++k) {
            Distance edge = path[cycle[k]][cycle[(k + 1) % length]];
            check(edge.finite);
            total = add(total, edge.w);
        }
        check(eq(total, mul(mean, q(length))));
        for (int i = 0; i < n; ++i) x[i] = read_q();
        for (int k = 0; k < m; ++k) {
            int i = arcs[k].i, j = arcs[k].j;
            int slack = sign * cmp(add(mean, x[i]), add(arcs[k].w, x[j]));
            check(slack >= 0);
            if (!slack) tight[i] |= bit(j);
        }
    } else {
        int rank[V];
        for (int i = 0; i < n; ++i) rank[i] = integer(0, n - 1);
        for (int k = 0; k < m; ++k)
            check(rank[arcs[k].i] < rank[arcs[k].j]);
    }
    int period = critical_period(n, tight);
    expect("PERIOD");
    integer(period, period);
    if (finite && sign * cmp(mean, q(0)) > 0) expect("DIVERGES");
    else verify_star(n, sign, path);
}

static void permutation(int n, Q matrix[N][N], Q target, int *perm,
                        const int *other)
{
    uint64_t seen = 0;
    int distinct = 0;
    Q weight = q(0);
    for (int i = 0; i < n; ++i) {
        int j = integer(0, n - 1);
        check(!(seen & bit(j)));
        seen |= bit(j);
        weight = add(weight, matrix[i][j]);
        perm[i] = j;
        if (other && j != other[i]) distinct = 1;
    }
    check(eq(weight, target));
    check(!other || distinct);
}

static void dual(int n, Q matrix[N][N], const int *perm, int ban, Q target)
{
    Q u[N], total = q(0);
    for (int i = 0; i < n; ++i) {
        u[i] = read_q();
        total = add(total, u[i]);
    }
    for (int j = 0; j < n; ++j) {
        Q v = read_q();
        total = add(total, v);
        for (int i = 0; i < n; ++i) {
            if (i == ban && j == perm[i]) continue;
            int slack = cmp(add(u[i], v), matrix[i][j]);
            check(slack >= 0);
            if (ban < 0 && j == perm[i]) check(slack == 0);
        }
    }
    check(eq(total, target));
}

static void verify_assignment(void)
{
    int n = integer(1, N), perm[N], rival[N];
    Q matrix[N][N];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) matrix[i][j] = read_q();
    expect("BEST");
    Q best = read_q();
    permutation(n, matrix, best, perm, NULL);
    dual(n, matrix, perm, -1, best);
    if (n == 1) {
        expect("SINGLE");
        return;
    }
    const char *kind = token();
    if (!strcmp(kind, "TIE")) {
        permutation(n, matrix, best, rival, perm);
        return;
    }
    check(!strcmp(kind, "GAP"));
    Q gap = read_q();
    check(gap.n > 0);
    Q second = sub(best, gap);
    permutation(n, matrix, second, rival, perm);
    for (int i = 0; i < n; ++i) {
        expect("BAN");
        Q bound = read_q();
        check(cmp(bound, second) <= 0);
        dual(n, matrix, perm, i, bound);
    }
}

#include "geometry.h"

static int valid(void)
{
    if (setjmp(reject)) return 0;
    next = line;
    fields = 0;
    const char *op = token();
    if (!strcmp(op, "GRAPH")) verify_spectral();
    else if (!strcmp(op, "ASSIGN")) verify_assignment();
    else if (!strcmp(op, "NEWTON")) verify_newton();
    else if (!strcmp(op, "RELU")) verify_relu();
    else return 0;
    return next == NULL;
}

/* In batch mode each verdict is independent. A rejected record also
   sets the process exit status, even if a later record is valid. */
int main(int argc, char **argv)
{
    int batch = argc == 2 && !strcmp(argv[1], "--batch");
    if (argc != 1 && !batch) return 2;
    int any = 0, failed = 0;
    for (;;) {
        size_t n = 0;
        int c, good = 1;
        while ((c = getchar()) != EOF && c != '\n') {
            if (c < 32 || c > 126 || n >= LIMIT - 1) good = 0;
            else line[n++] = (char)c;
        }
        if (any && c == EOF && !n && good) break;
        any = 1;
        line[n] = 0;
        if (!batch && getchar() != EOF) good = 0;
        good = good && c == '\n' && !ferror(stdin) && valid();
        if (puts(good ? "OK" : "REJECT") < 0) return 2;
        if (!good) failed = 1;
        if (!batch || c == EOF) break;
    }
    return failed || ferror(stdin) || fflush(stdout) == EOF;
}
