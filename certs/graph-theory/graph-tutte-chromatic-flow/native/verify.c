/* Consume the numeric stream exported by the independent integer verifier. */
#include <ctype.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "kernels.h"

enum { GRAPHS = 128, PAIRS = 128 };
static Engine engines[3];
static int engine_count, points, rows;
static int64_t xs[GRID], ys[GRID], observed[GRID + 8];
static int32_t violations[ROWS + 16];
static Polynomial poly[GRAPHS];
static int64_t expected[GRAPHS][GRID];
static Batch batch, largest;
static int largest_id = -1;

static void require(int ok, const char *message)
{
    if (!ok) {
        fprintf(stderr, "native: %s\n", message);
        exit(EXIT_FAILURE);
    }
}

/* Checked decimal conversion. Never pass an out-of-range value through
   a scanf integer conversion. The signed domain is symmetric about zero. */
static int next_token(FILE *in)
{
    int c;
    do {
        c = getc(in);
    } while (isspace(c));
    return c;
}

static int64_t number(FILE *in, int64_t lo, int64_t hi)
{
    int c = next_token(in);
    int negative = c == '-';
    if (negative)
        c = getc(in);
    require(isdigit(c), "missing or malformed integer");
    int64_t value = 0;
    do {
        int d = c - '0';
        require(value <= (INT64_MAX - d) / 10, "integer overflow");
        value = 10 * value + d;
        c = getc(in);
    } while (isdigit(c));
    require(c == EOF || isspace(c), "malformed token");
    if (negative)
        value = -value;
    require(lo <= value && value <= hi, "integer out of range");
    return value;
}

static int64_t bounded_step(int64_t a, int64_t factor, int64_t b)
{
    require(!factor || a <= (INT64_MAX - b) / factor, "unsafe Horner intermediate");
    return a * factor + b;
}

/* Nonnegative coefficients let us bound every multiply and sum by
   replacing x,y with their absolute values before any kernel executes. */
static int64_t bound(const Polynomial *p, int64_t x, int64_t y)
{
    x = x < 0 ? -x : x;
    y = y < 0 ? -y : y;
    int64_t t = 0;
    for (int i = p->nx - 1; i >= 0; --i) {
        int64_t a = 0;
        for (int j = p->ny - 1; j >= 0; --j)
            a = bounded_step(a, y, p->c[i][j]);
        t = bounded_step(t, x, a);
    }
    return t;
}

static int same64(const int64_t *a, const int64_t *b, int count)
{
    return memcmp(a, b, sizeof(*a) * (size_t)count) == 0;
}

static int same32(const int32_t *a, const int32_t *b, int count)
{
    return memcmp(a, b, sizeof(*a) * (size_t)count) == 0;
}

static void check_grid(int id, const int64_t *x, const int64_t *y, int reference)
{
    for (int r = 0; r < points; ++r)
        bound(&poly[id], x[r], y[r]);
    for (int i = 0; i < engine_count; ++i) {
        /* Unwritten lanes cannot inherit the preceding engine's answers. */
        for (int r = 0; r < points + 8; ++r)
            observed[r] = INT64_MIN;
        engines[i].evaluate(&poly[id], x, y, observed, points);
        require(same64(observed, expected[reference], points), "Tutte or dual mismatch");
        for (int r = points; r < points + 8; ++r)
            require(observed[r] == INT64_MIN, "Tutte tail overrun");
    }
}

static void check_rows(Check *kernel, const Batch *b, const int32_t *want, const char *message)
{
    for (int r = 0; r < rows + 16; ++r)
        violations[r] = -1;
    kernel(b, violations, rows);
    require(same32(violations, want, rows), message);
    for (int r = rows; r < rows + 16; ++r)
        require(violations[r] == -1, "assignment tail overrun");
}

/* Check labels before narrowing them. Vertex balances in the scalar
   implementation lie in [-96,96], and the maximum bad count is 40. */
static void assignments(FILE *in, Batch *b)
{
    int32_t want_colour[ROWS], want_flow[ROWS];
    for (int r = 0; r < rows; ++r) {
        for (int v = 0; v < b->n; ++v)
            b->colour[v][r] = number(in, 0, b->k - 1);
        want_colour[r] = number(in, 0, b->m);
        for (int e = 0; e < b->m; ++e)
            b->flow[e][r] = number(in, 0, b->k - 1);
        want_flow[r] = number(in, 0, b->m + b->n);
    }
    for (int i = 0; i < engine_count; ++i) {
        check_rows(engines[i].colour, b, want_colour, "colour count mismatch");
        check_rows(engines[i].flow, b, want_flow, "flow count mismatch");
    }
}

static void graph(FILE *in, int id)
{
    Polynomial *p = &poly[id];
    batch.n = number(in, 1, VERTICES);
    batch.m = number(in, 0, EDGES);
    p->nx = number(in, 1, EDGES + 1);
    p->ny = number(in, 1, EDGES + 1);
    for (int e = 0; e < batch.m; ++e) {
        batch.u[e] = number(in, 0, batch.n - 1);
        batch.v[e] = number(in, 0, batch.n - 1);
    }
    int64_t subsets = INT64_C(1) << batch.m;
    for (int i = 0; i < p->nx; ++i)
        for (int j = 0; j < p->ny; ++j)
            p->c[i][j] = number(in, 0, subsets);
    require(bound(p, 2, 2) == subsets, "T(2,2) mismatch");
    for (int r = 0; r < points; ++r)
        expected[id][r] = number(in, -INT64_MAX, INT64_MAX);
    check_grid(id, xs, ys, id);
    for (int k = 2; k <= 5; ++k) {
        batch.k = k;
        assignments(in, &batch);
    }
    if (largest_id < 0 || batch.m > largest.m) {
        largest_id = id;
        largest = batch;
    }
}

static void verify(FILE *in)
{
    int left[PAIRS], right[PAIRS];
    number(in, 1, 1);
    int graphs = number(in, 1, GRAPHS);
    int pairs = number(in, 1, PAIRS);
    points = number(in, 17, GRID);
    rows = number(in, 33, ROWS);
    for (int r = 0; r < points; ++r) {
        xs[r] = number(in, -1024, 1024);
        ys[r] = number(in, -1024, 1024);
    }
    for (int d = 0; d < pairs; ++d) {
        left[d] = number(in, 0, graphs - 1);
        right[d] = number(in, 0, graphs - 1);
    }
    for (int id = 0; id < graphs; ++id)
        graph(in, id);
    require(next_token(in) == EOF && !ferror(in), "trailing data or read error");
    for (int d = 0; d < pairs; ++d) {
        int a = left[d], b = right[d];
        for (int i = 0; i <= EDGES; ++i)
            for (int j = 0; j <= EDGES; ++j)
                require(poly[a].c[i][j] == poly[b].c[j][i], "dual coefficient mismatch");
        check_grid(b, ys, xs, a);
    }
    printf("native per engine: graphs=%d T=%d dual=%d colour=%d flow=%d differing_bits=0\n",
           graphs, graphs * points, pairs * points, graphs * 4 * rows, graphs * 4 * rows);
}

/* Mutate the representation one bit at a time, including the sign bit. */
static void toggle(void *buffer, int bit)
{
    unsigned char *bytes = buffer;
    bytes[bit / CHAR_BIT] ^= (unsigned char)(1u << (bit % CHAR_BIT));
}

static int faults64(int64_t *out, const int64_t *expected_values, int count)
{
    for (int bit = 0; bit < 64 * count; ++bit) {
        toggle(out, bit);
        require(!same64(out, expected_values, count), "missed 64-bit lane fault");
        toggle(out, bit);
    }
    return 64 * count;
}

static int faults32(int32_t *out, const int32_t *expected_values, int count)
{
    for (int bit = 0; bit < 32 * count; ++bit) {
        toggle(out, bit);
        require(!same32(out, expected_values, count), "missed 32-bit lane fault");
        toggle(out, bit);
    }
    return 32 * count;
}

/* Independent wide-integer fixtures and single-fault injections. Test
   the same full-buffer comparators used by the certificate checks. */
static int mutations(const Engine *engine)
{
    enum { N = 35 };
    int64_t x[N], y[N], want[N], t[N];
    int32_t zero[N] = {0}, bad[N];
    Polynomial cycle = {.nx = 15, .ny = 2}, bond = {.nx = 2, .ny = 15};
    cycle.c[0][1] = bond.c[1][0] = 1;
    for (int j = 1; j <= 14; ++j)
        cycle.c[j][0] = bond.c[0][j] = 1;
    for (int r = 0; r < N; ++r) {
        x[r] = (r & 1) ? 17 : -17;
        y[r] = r - 17;
        /* Sum of powers 1..14 at +/-17 for C15. */
        want[r] = y[r] + ((r & 1) ? INT64_C(178901440719363486) : INT64_C(159023502861656432));
    }
    engine->evaluate(&cycle, x, y, t, N);
    require(same64(t, want, N), "wide cycle fixture");
    int caught = faults64(t, want, N);
    engine->evaluate(&bond, y, x, t, N);
    require(same64(t, want, N), "wide bond fixture");
    caught += faults64(t, want, N);
    t[N - 1] ^= INT64_C(1) << 60;
    require(!same64(t, want, N), "missed tail bit flip");
    ++cycle.c[1][0];
    engine->evaluate(&cycle, x, y, t, N);
    require(!same64(t, want, N), "missed coefficient fault");
    engine->evaluate(&bond, x, y, t, N);
    require(!same64(t, want, N), "missed dual-axis fault");

    Batch *b = &batch;
    b->n = b->m = b->k = 3;
    for (int e = 0; e < 3; ++e) {
        b->u[e] = e;
        b->v[e] = (e + 1) % 3;
        for (int r = 0; r < N; ++r) {
            b->colour[e][r] = e;
            b->flow[e][r] = 1;
        }
    }
    engine->colour(b, bad, N);
    require(same32(bad, zero, N), "triangle colouring fixture");
    caught += faults32(bad, zero, N);
    b->colour[0][15] = 2;
    engine->colour(b, bad, N);
    require(!same32(bad, zero, N) && bad[15] == 1, "missed colour collision");
    engine->flow(b, bad, N);
    require(same32(bad, zero, N), "triangle flow fixture");
    caught += faults32(bad, zero, N);
    b->flow[0][7] = 2;
    engine->flow(b, bad, N);
    require(!same32(bad, zero, N) && bad[7] == 2, "missed Kirchhoff fault");
    b->flow[0][7] = 1;
    for (int e = 0; e < 3; ++e)
        b->flow[e][16] = 0;
    engine->flow(b, bad, N);
    require(!same32(bad, zero, N) && bad[16] == 3, "missed zero flow");
    return caught + 6;
}

static volatile int64_t sink;

static double timing(const Engine *engine, int operation, int runs)
{
    clock_t start = clock();
    if (operation == 0) {
        for (int r = 0; r < runs; ++r) {
            engine->evaluate(&poly[largest_id], xs, ys, observed, points);
            sink = observed[r % points];
        }
    } else {
        Check *kernel = operation == 1 ? engine->colour : engine->flow;
        for (int r = 0; r < runs; ++r) {
            kernel(&largest, violations, rows);
            sink = violations[r % rows];
        }
    }
    clock_t end = clock();
    require(start != (clock_t)-1 && end >= start, "clock failed");
    return (double)(end - start) / CLOCKS_PER_SEC;
}

static double median_ns(const Engine *engine, int operation)
{
    int runs = 1;
    while (timing(engine, operation, runs) < 0.005) {
        require(runs < (1 << 25), "clock resolution");
        runs *= 2;
    }
    double times[5];
    for (int i = 0; i < 5; ++i) {
        double elapsed = timing(engine, operation, runs);
        int j = i;
        while (j > 0 && times[j - 1] > elapsed) {
            times[j] = times[j - 1];
            --j;
        }
        times[j] = elapsed;
    }
    require(times[2] > 0, "invalid timing");
    return 1e9 * times[2] / runs / (operation == 0 ? points : rows);
}

static void benchmark(void)
{
    const char *names[] = {"horner", "colour", "flow"};
    printf("median CPU ns/case (n=%d m=%d k=%d)\n", largest.n, largest.m, largest.k);
    for (int op = 0; op < 3; ++op) {
        double baseline = median_ns(&engines[0], op);
        printf("%s scalar=%.3f", names[op], baseline);
        for (int i = 1; i < engine_count; ++i) {
            double ns = median_ns(&engines[i], op);
            printf(" %s=%.3f (%.2fx)", engines[i].name, ns, baseline / ns);
        }
        putchar('\n');
    }
}

int main(int argc, char **argv)
{
    require(argc == 2 || (argc == 3 && strcmp(argv[2], "--bench") == 0),
            "usage: verify INPUT [--bench]");
    FILE *in = fopen(argv[1], "rb");
    require(in != NULL, "cannot open input");
    engine_count = dispatch(engines);
    verify(in);
    require(fclose(in) == 0, "cannot close input");
    for (int i = 0; i < engine_count; ++i) {
        int caught = mutations(&engines[i]);
        printf("%s PASS mutations=%d\n", engines[i].name, caught);
    }
    if (argc == 3)
        benchmark();
    return EXIT_SUCCESS;
}
