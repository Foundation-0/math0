#include "engine.h"

#include <ctype.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Width 35 exercises complete vectors and scalar tails on both backends. */
enum { B = 35, STEPS = 4, FIELDS = 5 };
enum stage { PASS, POWER, AV, RAYLEIGH, NORM, AT, CUT, LAZY };

struct fault {
    enum stage stage;
    bool tail;
};

struct inputs {
    int64_t identity[MAX_N*MAX_N], v[MAX_N*B], s[MAX_N*B], t[MAX_N*B], x[MAX_N*B];
};

struct results {
    int64_t power[STEPS][MAX_N*MAX_N], av[MAX_N*B], at[MAX_N*B], q[B], r[B];
    int64_t cut[B*B], lazy[STEPS][MAX_N*B], fields[FIELDS];
};

static struct inputs in;
static struct results ref;
static struct graph graph;
static size_t mutations, comparisons;

static int token(FILE *f)
{
    int c;
    do {
        c = fgetc(f);
    } while (c != EOF && isspace(c));
    return c;
}

/* Limit magnitude before multiplication, including for malformed records. */
static bool integer(FILE *f, int64_t *value)
{
    int c = token(f);
    bool neg = c == '-';
    if (neg)
        c = fgetc(f);
    if (!isdigit(c))
        return false;
    int64_t a = 0;
    do {
        int digit = c - '0';
        if (a > (INT64_MAX - digit) / 10)
            return false;
        a = 10*a + digit;
        c = fgetc(f);
    } while (isdigit(c));
    if (c != EOF && !isspace(c))
        return false;
    *value = neg ? -a : a;
    return true;
}

static bool decode(struct graph *g)
{
    size_t n = g->n, d = g->d;
    if (!d || d >= n || d > MAX_D || n > MAX_N)
        return false;
    memset(g->adj, 0, n*n);
    for (size_t i = 0; i < n; i++) {
        g->off[i] = i*d;
        for (size_t p = i*d; p < (i+1)*d; p++) {
            size_t j = g->col[p];
            if (j >= n || i == j || (p > i*d && j <= g->col[p-1]))
                return false;
            g->adj[i*n + j] = 1;
        }
    }
    g->off[n] = n*d;
    for (size_t i = 0; i < n; i++)
        for (size_t j = 0; j < i; j++)
            if (g->adj[i*n + j] != g->adj[j*n + i])
                return false;
    return true;
}

static bool read_graph(FILE *f, struct graph *g, int64_t *fields)
{
    int64_t n, d, j;
    if (!integer(f, &n) || !integer(f, &d) ||
        n < 2 || n > MAX_N || d < 1 || d > MAX_D || d >= n)
        return false;
    g->n = (size_t)n;
    g->d = (size_t)d;
    for (size_t p = 0; p < g->n*g->d; p++) {
        if (!integer(f, &j) || j < 0 || j >= n)
            return false;
        g->col[p] = (uint16_t)j;
    }
    for (size_t a = 0; a < FIELDS; a++)
        if (!integer(f, &fields[a]))
            return false;
    return decode(g);
}

void circulant(struct graph *g, size_t n, size_t degree)
{
    if (!degree || degree%2 || degree >= n || degree > MAX_D || n > MAX_N)
        abort();
    g->n = n;
    g->d = degree;
    size_t pos = 0;
    for (size_t i = 0; i < n; i++)
        for (size_t j = 0; j < n; j++) {
            size_t step = (n + i - j) % n;
            if (step && (step <= degree/2 || step >= n-degree/2))
                g->col[pos++] = (uint16_t)j;
        }
    if (pos != n*degree || !decode(g))
        abort();
}

/* Independent oracle. Scatter along unoriented edges in both directions,
   traversing the strict lower triangle. */
static void scatter(const struct graph *g, size_t b, const int64_t *src,
                    int64_t *dst, bool lazy)
{
    size_t n = g->n;
    memset(dst, 0, n*b * sizeof(*dst));
    for (size_t i = 0; i < n; i++)
        for (size_t j = 0; j < i; j++)
            if (g->adj[i*n + j])
                for (size_t k = 0; k < b; k++) {
                    int64_t a = src[i*b + k], z = src[j*b + k];
                    dst[i*b + k] += lazy ? a + z : z;
                    dst[j*b + k] += lazy ? a + z : a;
                }
}

static void prepare(const struct graph *g)
{
    size_t n = g->n;
    memset(in.identity, 0, n*n * sizeof(int64_t));
    for (size_t i = 0; i < n; i++) {
        in.identity[i*n + i] = 1;
        for (size_t k = 0; k < B; k++) {
            size_t u = i*B + k;
            int64_t z = (int64_t)((i+1)*(k+11)*151 % 262143) - 131071;
            in.v[u] = k ? z : (int64_t)(i%7) - 3;
            in.s[u] = k ? (i*17 + k*k + i*k)%23 < k%23 : i%2 == 0;
            in.t[u] = k ? (i*i + 13*k + i*k)%31 <= k%31 : i%3 == 0;
            in.x[u] = k ? z*4096 : i == 0;
        }
    }
    for (size_t step = 0; step < STEPS; step++) {
        scatter(g, n, step ? ref.power[step-1] : in.identity, ref.power[step], false);
        scatter(g, B, step ? ref.lazy[step-1] : in.x, ref.lazy[step], true);
    }
    scatter(g, B, in.v, ref.av, false);
    scatter(g, B, in.t, ref.at, false);
    for (size_t k = 0; k < B; k++) {
        ref.q[k] = ref.r[k] = 0;
        for (size_t i = 0; i < n; i++) {
            size_t u = i*B + k;
            ref.q[k] += ref.av[u] * in.v[u];
            ref.r[k] += ref.av[u] * ref.av[u];
        }
    }
    /* Count ordered edges directly, independently of the AT product. */
    memset(ref.cut, 0, sizeof(ref.cut));
    for (size_t i = 0; i < n; i++)
        for (size_t j = 0; j < n; j++)
            if (g->adj[i*n + j])
                for (size_t a = 0; a < B; a++)
                    if (in.s[i*B + a])
                        for (size_t k = 0; k < B; k++)
                            ref.cut[a*B + k] += in.t[j*B + k];
    ref.fields[0] = 0;
    for (size_t i = 0; i < n; i++)
        ref.fields[0] += ref.power[STEPS-1][i*n + i];
    ref.fields[1] = ref.q[0];
    ref.fields[2] = ref.r[0];
    ref.fields[3] = ref.cut[0];
    ref.fields[4] = ref.lazy[STEPS-1][0];
}

static bool match(enum stage stage, struct fault fault, int64_t *out,
                  const int64_t *expected, size_t size)
{
    if (stage == fault.stage) {
        if (fault.tail)
            out[size-1] ^= 1;
        else
            out[1] ^= INT64_C(1) << 41;
    }
    if (fault.stage == PASS)
        comparisons += size;
    return memcmp(out, expected, size * sizeof(*out)) == 0;
}

static enum stage exercise(const struct graph *g, const struct engine *e,
                           bool csr, struct fault fault)
{
    static int64_t scratch[2][MAX_N*MAX_N];
    int64_t q[B], r[B], cuts[B*B];
    size_t n = g->n;
    for (size_t step = 0; step < STEPS; step++) {
        int64_t *y = scratch[step%2];
        e->apply(g, csr, false, n, step ? scratch[1-step%2] : in.identity, y);
        if (!match(POWER, fault, y, ref.power[step], n*n))
            return POWER;
    }
    e->apply(g, csr, false, B, in.v, scratch[0]);
    if (!match(AV, fault, scratch[0], ref.av, n*B))
        return AV;
    e->moments(n, B, in.v, scratch[0], q, r);
    if (!match(RAYLEIGH, fault, q, ref.q, B))
        return RAYLEIGH;
    if (!match(NORM, fault, r, ref.r, B))
        return NORM;
    e->apply(g, csr, false, B, in.t, scratch[0]);
    if (!match(AT, fault, scratch[0], ref.at, n*B))
        return AT;
    e->cuts(n, B, in.s, scratch[0], cuts);
    if (!match(CUT, fault, cuts, ref.cut, B*B))
        return CUT;
    for (size_t step = 0; step < STEPS; step++) {
        int64_t *y = scratch[step%2];
        e->apply(g, csr, true, B, step ? scratch[1-step%2] : in.x, y);
        if (!match(LAZY, fault, y, ref.lazy[step], n*B))
            return LAZY;
    }
    return PASS;
}

static bool valid_fields(const int64_t *fields)
{
    return memcmp(fields, ref.fields, sizeof(ref.fields)) == 0;
}

static bool malformed_records(void)
{
    const char *const bad[] = {
        "9223372036854775808 1", "-4 1", "513 2", "129 129", "2 0",
        "4 1 -1", "4 1 4", "2 1 1 0 2 -1 1 0", "2 1 1 0 2 -1 1 0 9x",
        "2 1 1 0 2 -1 1 0 -"
    };
    int64_t fields[FIELDS];
    for (size_t i = 0; i < sizeof(bad)/sizeof(bad[0]); i++) {
        FILE *f = tmpfile();
        if (!f)
            return false;
        bool rejected = fputs(bad[i], f) >= 0 && !fseek(f, 0, SEEK_SET)
                        && !read_graph(f, &graph, fields) && !ferror(f);
        if (fclose(f) || !rejected)
            return false;
        mutations++;
    }
    return true;
}

static bool negative_tests(const struct engine **engines, size_t count)
{
    struct graph *g = &graph;
    circulant(g, 19, 4);
    prepare(g);
    for (size_t i = 0; i < count; i++)
        for (int csr = 0; csr <= 1; csr++) {
            if (exercise(g, engines[i], csr, (struct fault){0}) != PASS)
                return false;
            for (enum stage fault = POWER; fault <= LAZY; fault++)
                for (int tail = 0; tail <= 1; tail++) {
                    struct fault mutation = {fault, tail};
                    if (exercise(g, engines[i], csr, mutation) != fault)
                        return false;
                    mutations++;
                }
        }
    for (size_t i = 0; i < FIELDS; i++) {
        int64_t bad[FIELDS];
        memcpy(bad, ref.fields, sizeof(bad));
        bad[i] ^= 1;
        if (valid_fields(bad))
            return false;
        mutations++;
    }

    /* The first row is [1, 2, 17, 18]. Break symmetry, uniqueness,
       looplessness, range and the dimension bounds separately. */
    const uint16_t replacements[] = {3, 2, 0, 19};
    const size_t indices[] = {1, 0, 0, 3};
    for (size_t i = 0; i < sizeof(indices)/sizeof(indices[0]); i++) {
        size_t p = indices[i];
        uint16_t old = g->col[p];
        g->col[p] = replacements[i];
        if (decode(g))
            return false;
        g->col[p] = old;
        mutations++;
    }
    g->n = MAX_N+1;
    if (decode(g))
        return false;
    mutations++;
    return malformed_records();
}

static int verify(FILE *f, const struct engine **engines, size_t count)
{
    int64_t records;
    if (!integer(f, &records) || records < 1 || records > 10000)
        return EXIT_FAILURE;
    for (int64_t k = 0; k < records; k++) {
        int64_t fields[FIELDS];
        if (!read_graph(f, &graph, fields))
            return EXIT_FAILURE;
        prepare(&graph);
        if (!valid_fields(fields)) {
            fprintf(stderr, "reference mismatch at record %" PRId64 "\n", k+1);
            return EXIT_FAILURE;
        }
        for (size_t i = 0; i < count; i++)
            for (int csr = 0; csr <= 1; csr++) {
                enum stage fail = exercise(&graph, engines[i], csr, (struct fault){0});
                if (fail != PASS) {
                    fprintf(stderr, "record %" PRId64 " %s csr=%d failed stage %d\n",
                            k+1, engines[i]->name, csr, fail);
                    return EXIT_FAILURE;
                }
            }
    }
    if (token(f) != EOF || ferror(f) || !negative_tests(engines, count))
        return EXIT_FAILURE;
    printf("native graphs=%" PRId64 " engines=", records);
    for (size_t i = 0; i < count; i++)
        printf("%s%s", i ? "," : "", engines[i]->name);
    printf(" formats=dense,csr int64_checks=%zu differing_bits=0 mutations=%zu PASS\n",
           comparisons, mutations);
    return EXIT_SUCCESS;
}

int main(int argc, char **argv)
{
    const struct engine *engines[MAX_ENGINES];
    size_t count = dispatch(engines);
    if (argc != 2) {
        fputs("usage: native FILE | --bench\n", stderr);
        return EXIT_FAILURE;
    }
    if (strcmp(argv[1], "--bench") == 0)
        return benchmark(engines, count);
    FILE *f = fopen(argv[1], "r");
    if (!f) {
        perror(argv[1]);
        return EXIT_FAILURE;
    }
    int status = verify(f, engines, count);
    if (fclose(f) || status != EXIT_SUCCESS) {
        fputs("native verification failed\n", stderr);
        return EXIT_FAILURE;
    }
    return EXIT_SUCCESS;
}
