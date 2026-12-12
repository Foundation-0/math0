#include "kernels.h"
#include <errno.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Fixed workspaces. Length and degree checks precede every indexed read. */
static Grid grid, benchmark_grid;
static Batch batch;
static Samples samples, want;
static Counts counts, expected;
static Engine engines[ENGINES];
static int available;
static size_t mutations;

static bool number(char **p, word *out)
{
    char *s = *p;
    if (*s != '[' && *s != ',')
        return false;
    ++s;
    const char *digit = s + (*s == '-');
    if (*digit < '0' || *digit > '9' ||
        (*digit == '0' && (s != digit || (digit[1] >= '0' && digit[1] <= '9'))))
        return false;
    errno = 0;
    intmax_t v = strtoimax(s, p, 10);
    /* Every input must also have a representable absolute value. */
    if (errno || v < -INT64_MAX || v > INT64_MAX)
        return false;
    *out = (word)v;
    return true;
}

static bool multiply(word a, word b, word *out)
{
    return !__builtin_mul_overflow(a, b, out) && *out != INT64_MIN;
}

static bool add(word a, word b, word *out)
{
    return !__builtin_add_overflow(a, b, out) && *out != INT64_MIN;
}

typedef struct {
    int degree;
    word a[TERMS];  /* ascending powers */
} Poly;

static word gcd(word a, word b)
{
    a = llabs(a);
    b = llabs(b);
    while (b) {
        word r = a % b;
        a = b;
        b = r;
    }
    return a;
}

static bool primitive(Poly *p)
{
    while (p->degree >= 0 && !p->a[p->degree])
        --p->degree;
    if (p->degree < 0)
        return false;
    word content = 0;
    for (int j = 0; j <= p->degree; ++j)
        content = gcd(content, p->a[j]);
    for (int j = 0; j <= p->degree; ++j)
        p->a[j] /= content;
    return true;
}

static bool equal(const Poly *a, const Poly *b)
{
    return a->degree == b->degree &&
           !memcmp(a->a, b->a, (size_t)(a->degree + 1) * sizeof(word));
}

/* Check the derivative and signed remainders up to positive scale.
   Cancel the leading gcd before each elimination to limit growth.
   A zero remainder before the terminal constant is a failure. */
static bool valid_chain(Poly rows[], int length)
{
    for (int j = 0; j < length; ++j)
        if (!primitive(&rows[j]))
            return false;
    Poly derivative = {.degree = rows[0].degree - 1};
    for (int i = 1; i <= rows[0].degree; ++i)
        if (!multiply(i, rows[0].a[i], &derivative.a[i-1]))
            return false;
    if (!primitive(&derivative) || !equal(&derivative, &rows[1]))
        return false;
    for (int j = 2; j < length; ++j) {
        Poly r = rows[j-2];
        const Poly *b = &rows[j-1];
        while (r.degree >= b->degree) {
            word x = r.a[r.degree], y = b->a[b->degree];
            word g = gcd(x, y), scale = llabs(y) / g;
            word factor = (y < 0 ? x : -x) / g;
            int shift = r.degree - b->degree;
            for (int i = 0; i <= r.degree; ++i) {
                word t = 0;
                if (!multiply(r.a[i], scale, &r.a[i]) ||
                    (i >= shift && !multiply(b->a[i-shift], factor, &t)) ||
                    !add(r.a[i], t, &r.a[i]))
                    return false;
            }
            if (!primitive(&r))
                return false;
        }
        for (int i = 0; i <= r.degree; ++i)
            r.a[i] = -r.a[i];
        if (!equal(&r, &rows[j]))
            return false;
    }
    return true;
}

/* Reference traversal from low powers to high powers. Check the cleared
   bound at once by floor division, independently of packed comparisons. */
static bool reference_column(int i)
{
    int last[2] = {0}, changes[2] = {0};
    word largest = 0;
    for (int k = batch.degree; k >= 0; --k) {
        word a = batch.c[k][i];
        if (!a)
            continue;
        if (k && llabs(a) > largest)
            largest = llabs(a);
        int sign = a < 0 ? -1 : 1;
        for (int reflected = 0; reflected < 2; ++reflected) {
            if (reflected && (batch.degree - k) % 2)
                sign = -sign;
            changes[reflected] += last[reflected] * sign < 0;
            last[reflected] = sign;
        }
    }
    word lead = llabs(batch.c[0][i]), threshold, product;
    if (!lead || !add(lead, largest, &threshold) ||
        !multiply(batch.d[i], threshold, &threshold) ||
        !multiply(llabs(batch.x[i]), lead, &product))
        return false;
    expected.positive[i] = changes[0];
    expected.negative[i] = changes[1];
    expected.inside[i] = llabs(batch.x[i]) <= threshold / lead;
    return true;
}

/* Check every multiply and add before invoking any optimized kernel. */
static bool reference_grid(int i)
{
    int last = 0, variation = 0;
    for (int j = 0; j < grid.length; ++j) {
        word value = grid.s[j][0];
        for (int k = 1; k <= grid.degree[j]; ++k) {
            if (!multiply(value, grid.x[i], &value) ||
                !add(value, grid.s[j][k], &value))
                return false;
        }
        want.h[j][i] = value;
        if (value) {
            int sign = value < 0 ? -1 : 1;
            variation += last * sign < 0;
            last = sign;
        }
    }
    want.v[i] = variation;
    return true;
}

/* Canonical compact JSON arrays. Each point gives x, V, inside, then
   one exact scaled value for every polynomial. */
static bool parse_row(char *line, int *size)
{
    char *p = line;
    word d, length, n, raw[TERMS] = {0};
    if (*p != '[' || strchr(p + 1, '[') ||
        !number(&p, &d) || d <= 0 || (d & (d - 1)) ||
        !number(&p, &length) || length < 2 || length > TERMS ||
        !number(&p, &n) || n < 1 || n > POINTS)
        return false;
    grid.length = (int)length;
    Poly rows[TERMS] = {0};
    for (int j = 0; j < length; ++j) {
        word degree;
        if (!number(&p, &degree) || degree < 0 || degree >= TERMS ||
            (j && degree >= grid.degree[j-1]) ||
            (j == 1 && degree != grid.degree[0] - 1) ||
            (j == length - 1 && degree != 0))
            return false;
        rows[j].degree = grid.degree[j] = (int)degree;
        for (int k = (int)degree; k >= 0; --k) {
            word a;
            if (!number(&p, &a) || (!k && !a))
                return false;
            rows[j].a[degree-k] = a;
            if (j == 0)
                raw[k] = a;
            for (int e = 0; e < k; ++e)
                if (!multiply(a, d, &a))
                    return false;
            grid.s[j][k] = a;
        }
    }
    if (!valid_chain(rows, grid.length))
        return false;
    word positive, negative;
    if (!number(&p, &positive) || !number(&p, &negative))
        return false;
    batch.degree = grid.degree[0];
    for (int i = 0; i < n; ++i) {
        word v, inside;
        if (!number(&p, &grid.x[i]) || !number(&p, &v) || !number(&p, &inside))
            return false;
        for (int k = 0; k <= batch.degree; ++k)
            batch.c[k][i] = raw[k];
        batch.x[i] = grid.x[i];
        batch.d[i] = d;
        if (!reference_grid(i) || !reference_column(i) ||
            v != want.v[i] || inside != expected.inside[i] ||
            positive != expected.positive[i] || negative != expected.negative[i])
            return false;
        for (int j = 0; j < length; ++j) {
            word h;
            if (!number(&p, &h) || h != want.h[j][i])
                return false;
        }
    }
    /* Vector tails read only copies of an already-validated point. */
    for (int i = (int)n; i % 8; ++i) {
        batch.x[i] = grid.x[i] = grid.x[0];
        batch.d[i] = d;
        for (int k = 0; k <= batch.degree; ++k)
            batch.c[k][i] = raw[k];
    }
    *size = (int)n;
    return p[0] == ']' && p[1] == '\0';
}

static bool same_samples(int n)
{
    size_t bytes = (size_t)n * sizeof(word);
    if (memcmp(want.v, samples.v, bytes))
        return false;
    for (int j = 0; j < grid.length; ++j)
        if (memcmp(want.h[j], samples.h[j], bytes))
            return false;
    return true;
}

static bool same_counts(int n)
{
    size_t bytes = (size_t)n * sizeof(word);
    return !memcmp(expected.positive, counts.positive, bytes) &&
           !memcmp(expected.negative, counts.negative, bytes) &&
           !memcmp(expected.inside, counts.inside, bytes);
}

static bool fault(word *slot, bool (*same)(int), int n)
{
    *slot ^= 1;
    bool rejected = !same(n);
    *slot ^= 1;
    mutations += rejected;
    return rejected;
}

static bool verify(int n, bool with_grid)
{
    for (int k = 0; k < available; ++k) {
        /* Poison outputs between runs to catch omitted lanes and stores. */
        if (with_grid) {
            memset(&samples, 0x5a, sizeof samples);
            engines[k].horner(&grid, &samples, n);
            if (!same_samples(n) ||
                !fault(&samples.v[n-1], same_samples, n))
                return false;
            for (int j = 0; j < grid.length; ++j)
                if (!fault(&samples.h[j][n-1], same_samples, n))
                    return false;
        }
        memset(&counts, 0x5a, sizeof counts);
        engines[k].bounds(&batch, &counts, n);
        if (!same_counts(n) ||
            !fault(&counts.positive[0], same_counts, n) ||
            !fault(&counts.negative[n-1], same_counts, n) ||
            !fault(&counts.inside[n/2], same_counts, n))
            return false;
    }
    return true;
}

static bool reject_corruption(void)
{
    /* Positive control p=x^2-1 at x=2. */
    char baseline[] = "[1,3,1,2,-1,0,1,1,0,1,0,1,1,1,2,0,1,3,2,1]";
    int n;
    if (!parse_row(baseline, &n) || !verify(n, true))
        return false;

    /* Mutate one digit in every field. At this point all three values
       are nonzero, so coefficient mutations change an exact value. */
    for (char *s = baseline; *s; ++s) {
        if (*s >= '0' && *s <= '9') {
            ++*s;
            if (parse_row(baseline, &n))
                return false;
            --*s;
            ++mutations;
        }
    }
    char *bad[] = {
        "[]", "[1,2,4097]", "[3,2,1]", "[1,22,1]", "[1,2,1,21]",
        "[1,2,1,1,0,0,0,1,0,0,0,0,1,0,1]", /* zero lead */
        "[1,2,1,1,-9223372036854775808,1]", "[9223372036854775808]",
        "[2,2,1,1,4611686018427387904,1,0,1,0,0,0,0,1,0,1]", /* scaling */
        "[1,2,1,1,0,4611686018427387904,0,1,0,0,2,0,1,0,1]", /* product */
        "[1,2,1,1,1,1,0,1,0,0,9223372036854775807,0,0,0,1]", /* sum */
        "[1,2,1,1,1,9223372036854775807,0,1,0,0,0,0,1,1,1]", /* bound */
        "[1,2,1,1,0,1,0,1,0,0,0,0,1,0]", /* missing term */
        "[1,2,1,1,0,1,0,1,0,0,0,0,1,0,1]x",
        "[1[2,1,1,0,1,0,1,0,0,0,0,1,0,1]",
        "[1,2,1,1,-0,1,0,1,0,0,0,0,1,0,1]",
        /* Internally consistent samples from invalid chains. */
        "[1,2,1,1,0,1,0,-1,0,0,0,0,1,0,-1]", /* wrong derivative */
        "[1,3,1,2,-1,0,1,1,0,1,0,-1,1,1,2,1,1,3,2,-1]", /* wrong remainder */
        "[1,3,1,2,0,0,1,1,0,1,0,1,0,0,1,0,1,1,1,1]" /* repeated root */
    };
    for (size_t i = 0; i < sizeof bad / sizeof *bad; ++i) {
        if (parse_row(bad[i], &n))
            return false;
        ++mutations;
    }
    return true;
}

/* Independent polynomials in adjacent lanes. Deliberately vary the signs,
   internal zeros, high bits, denominators and both sides of the bound. */
enum { MIXED = 2048 };
static bool mixed_batch(void)
{
    batch.degree = TERMS - 1;
    for (int i = 0; i < MIXED; ++i) {
        batch.d[i] = (word)1 << (i % 12);
        batch.x[i] = (i % 2 ? -1 : 1) * (word)(i % 37) * batch.d[i] / 8;
        for (int k = 0; k <= batch.degree; ++k) {
            unsigned u = ((unsigned)i * 131u + (unsigned)k * 97u) * 2654435761u;
            word a = ((word)u << 4) + k + 1;
            if (k && u % 5 == 0)
                a = 0;
            batch.c[k][i] = u & (1u << 26) ? -a : a;
        }
        if (!reference_column(i))
            return false;
    }
    return verify(MIXED, false);
}

/* Time just the kernels. Calls use identical inputs and output layouts. */
static double measure(const Engine *e, int n, bool horner)
{
    double times[3];
    unsigned repeats = 1;
    for (int j = 0; j < 3; ++j) {
        double span;
        do {
            clock_t start = clock();
            for (unsigned i = 0; i < repeats; ++i) {
                if (horner)
                    e->horner(&benchmark_grid, &samples, n);
                else
                    e->bounds(&batch, &counts, n);
            }
            clock_t stop = clock();
            if (start == (clock_t)-1 || stop == (clock_t)-1 || stop < start)
                return -1;
            span = (double)(stop - start) / CLOCKS_PER_SEC;
            if (span < 0.02) {
                if (repeats > (1u << 28))
                    return -1;
                repeats *= 2;
            }
        } while (span < 0.02);
        times[j] = 1e9 * span / (repeats * (double)n);
    }
    for (int i = 0; i < 3; ++i)
        for (int j = i + 1; j < 3; ++j)
            if (times[i] > times[j]) {
                double temp = times[i];
                times[i] = times[j];
                times[j] = temp;
            }
    return times[1];
}

static bool benchmark(int n, bool horner)
{
    double base = 0;
    printf("%s n=%d degree=%d", horner ? "Horner/V" : "Descartes/Cauchy",
           n, horner ? benchmark_grid.degree[0] : batch.degree);
    for (int i = 0; i < available; ++i) {
        double cost = measure(&engines[i], n, horner);
        if (cost <= 0)
            return false;
        if (!i)
            base = cost;
        printf(" %s %.2f ns/point (%.2fx)", engines[i].name, cost, base / cost);
    }
    putchar('\n');
    return true;
}

static bool run(FILE *file, bool bench)
{
    /* Enough for 4096 points with up to 24 signed words per point. */
    static char line[2200000];
    size_t rows = 0, points = 0, evaluations = 0, used = 0;
    int bench_n = 0, best = 0;
    int ch;
    while ((ch = fgetc(file)) != EOF) {
        if (ch != '\n') {
            if (!ch || used + 1 >= sizeof line)
                return false;
            line[used++] = (char)ch;
            continue;
        }
        line[used] = '\0';
        used = 0;
        int n;
        if (!parse_row(line, &n) || !verify(n, true)) {
            fprintf(stderr, "Rejected row %zu\n", rows + 1);
            return false;
        }
        ++rows;
        points += (size_t)n;
        evaluations += (size_t)n * grid.length;
        int work = 0;
        for (int j = 0; j < grid.length; ++j)
            work += grid.degree[j];
        if (!bench_n || (n >= 128 && (bench_n < 128 || work > best))) {
            benchmark_grid = grid;
            bench_n = n;
            best = work;
        }
    }
    if (ferror(file) || used || !rows || !mixed_batch())
        return false;
    printf("Native rows=%zu points=%zu Horner=%zu mixed=%d faults_rejected=%zu\n",
           rows, points, evaluations, MIXED, mutations);
    for (int i = 0; i < available; ++i)
        printf("%s differing_bits=0\n", engines[i].name);
    return !bench || (benchmark(bench_n, true) && benchmark(MIXED, false));
}

int main(int argc, char **argv)
{
    if (argc != 2 && !(argc == 3 && !strcmp(argv[2], "--bench"))) {
        fputs("usage: native FILE [--bench]\n", stderr);
        return EXIT_FAILURE;
    }
    available = dispatch(engines);
    if (!reject_corruption()) {
        fputs("Mutation self-test failed\n", stderr);
        return EXIT_FAILURE;
    }
    FILE *file = fopen(argv[1], "rb");
    if (!file) {
        perror("native data");
        return EXIT_FAILURE;
    }
    bool ok = run(file, argc == 3);
    if (fclose(file) || !ok) {
        fputs("Native verification failed\n", stderr);
        return EXIT_FAILURE;
    }
    return EXIT_SUCCESS;
}
