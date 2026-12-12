#include "kernels.h"

#include <ctype.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { MAX_N = 8192, MAX_CASES = 4096 };

struct simplex {
    int dim, v[3], low;
};

struct complex {
    int n, nv, ne, nt, words;
    uint64_t *d;
    int64_t *edge;
    int (*triangle)[3];
};

struct reduction {
    uint64_t *r;
    int *pivots, *owner;
};

static const struct engine *engines[MAX_ENGINES];
static int count;

static void require(bool ok, const char *message)
{
    if (!ok) {
        fprintf(stderr, "FAIL: %s\n", message);
        exit(EXIT_FAILURE);
    }
}

static void *allocate(size_t n, size_t size)
{
    void *ptr = calloc(n ? n : 1, size);
    require(ptr != NULL, "allocation");
    return ptr;
}

/* Parse bounded integers without overflowing even on malformed records. */
static int token(FILE *file)
{
    int c;
    do {
        c = fgetc(file);
    } while (isspace(c));
    bool negative = c == '-';
    if (negative)
        c = fgetc(file);
    require(isdigit(c), "expected integer");
    int value = 0;
    do {
        value = 10 * value + (c - '0');
        require(value <= MAX_N, "integer out of range");
        c = fgetc(file);
    } while (isdigit(c));
    require(c == EOF || isspace(c), "invalid separator");
    return negative ? -value : value;
}

static void release(struct complex *x)
{
    free(x->edge);
    free(x->triangle);
    free(x->d);
}

static int find(const struct simplex *s, int end, const int v[3])
{
    for (int i = 0; i < end; ++i)
        if (s[i].v[0] == v[0] && s[i].v[1] == v[1] && s[i].v[2] == v[2])
            return i;
    return -1;
}

/* Recover the boundary from the order alone. slots[j] is the index of
   simplex j in the separate oriented basis for its dimension. */
static bool construct(struct complex *x, const struct simplex *s, int n)
{
    *x = (struct complex){.n = n, .words = (n + 63) / 64};
    int slots[MAX_N];
    int sizes[3] = {0};
    for (int j = 0; j < n; ++j) {
        int dim = s[j].dim;
        if (dim < 0 || dim > 2 || find(s, j, s[j].v) >= 0)
            return false;
        for (int k = 0; k < 3; ++k) {
            int v = s[j].v[k];
            if (k > dim && v != -1)
                return false;
            if (k <= dim && (v < 0 || v >= n || (k && v <= s[j].v[k - 1])))
                return false;
        }
        slots[j] = sizes[dim]++;
    }
    x->nv = sizes[0];
    x->ne = sizes[1];
    x->nt = sizes[2];
    x->d = allocate(n * x->words, sizeof *x->d);
    x->edge = allocate(x->nv * x->ne, sizeof *x->edge);
    x->triangle = allocate(x->nt, sizeof *x->triangle);
    for (int j = 0; j < n; ++j) {
        if (s[j].dim == 0)
            continue;
        for (int k = 0; k <= s[j].dim; ++k) {
            int v[3] = {-1, -1, -1};
            for (int r = 0; r < s[j].dim; ++r)
                v[r] = s[j].v[r + (r >= k)];
            int i = find(s, j, v);
            if (i < 0)
                return false;
            x->d[j * x->words + i / 64] |= UINT64_C(1) << (i % 64);
            if (s[j].dim == 1)
                x->edge[slots[j] * x->nv + slots[i]] = k == 0 ? 1 : -1;
            else
                x->triangle[slots[j]][k] = slots[i];
        }
    }
    return true;
}

static bool chain(const struct engine *e, const struct complex *x)
{
    int64_t out[MAX_N];
    for (int j = 0; j < x->nt; ++j) {
        const int *f = x->triangle[j];
        e->compose(out, x->edge + x->nv * f[0], x->edge + x->nv * f[1],
                   x->edge + x->nv * f[2], x->nv);
        for (int i = 0; i < x->nv; ++i)
            if (out[i] != 0)
                return false;
    }
    return true;
}

static struct reduction workspace(const struct complex *x)
{
    return (struct reduction){
        .r = allocate(x->n * x->words, sizeof(uint64_t)),
        .pivots = allocate(x->n, sizeof(int)),
        .owner = allocate(x->n, sizeof(int))
    };
}

static void discard(struct reduction z)
{
    free(z.r);
    free(z.pivots);
    free(z.owner);
}

/* Every XOR must strictly lower the pivot. Reject a pivot whose row
   was itself a death, as well as any pivot outside the strict triangle. */
static int reduce(const struct engine *e, const struct complex *x, struct reduction z)
{
    memcpy(z.r, x->d, x->n * x->words * sizeof *z.r);
    int ops = 0;
    for (int j = 0; j < x->n; ++j) {
        z.owner[j] = -1;
        uint64_t *dst = z.r + j * x->words;
        int prev = j;
        for (;;) {
            int p = e->low(dst, x->words);
            if (p < -1 || p >= prev)
                return -1;
            if (p == -1 || z.owner[p] == -1) {
                if (p >= 0) {
                    if (z.pivots[p] != -1)
                        return -1;
                    z.owner[p] = j;
                }
                z.pivots[j] = p;
                break;
            }
            e->add(dst, z.r + z.owner[p] * x->words, x->words);
            ++ops;
            prev = p;
        }
    }
    return ops;
}

static bool identical(const struct complex *x, struct reduction a, struct reduction b)
{
    return memcmp(a.r, b.r, x->n * x->words * sizeof *a.r) == 0 &&
           memcmp(a.pivots, b.pivots, x->n * sizeof *a.pivots) == 0;
}

/* Decode the independently certified support of one column of R. */
static bool pack(uint64_t *column, int j, int low, int nz, const int *rows)
{
    int prev = -1;
    for (int i = 0; i < nz; ++i) {
        int r = rows[i];
        if (r <= prev || r >= j)
            return false;
        column[r / 64] |= UINT64_C(1) << (r % 64);
        prev = r;
    }
    return prev == low;
}

static bool expected(const struct complex *x, struct reduction z,
                     const struct simplex *s, const uint64_t *columns)
{
    for (int i = 0; i < x->n; ++i)
        if (s[i].low != z.pivots[i])
            return false;
    return memcmp(columns, z.r, x->n * x->words * sizeof *z.r) == 0;
}

static int certify(const struct complex *x, const struct simplex *s, const uint64_t *columns)
{
    struct reduction ref = workspace(x), other = workspace(x);
    int ops = reduce(engines[0], x, ref);
    require(ops >= 0, "scalar reduction");
    if (s)
        require(expected(x, ref, s, columns), "external column or pivot mismatch");
    for (int i = 0; i < count; ++i) {
        require(chain(engines[i], x), "nonzero integer boundary product");
        if (i > 0)
            require(reduce(engines[i], x, other) == ops && identical(x, ref, other),
                    "different reduced column or pivot");
    }
    discard(ref);
    discard(other);
    return ops;
}

static void verify_file(const char *path)
{
    FILE *file = fopen(path, "r");
    require(file != NULL, "open input");
    int cases = token(file);
    require(cases > 0 && cases <= MAX_CASES, "case count");
    int total = 0;
    long long cells = 0, ops = 0;
    for (int i = 0; i < cases; ++i) {
        int n = token(file);
        require(n > 0, "simplex count");
        struct simplex *s = allocate(n, sizeof *s);
        int words = (n + 63) / 64;
        uint64_t *columns = allocate(n * words, sizeof *columns);
        for (int j = 0; j < n; ++j) {
            s[j].dim = token(file);
            for (int k = 0; k < 3; ++k)
                s[j].v[k] = token(file);
            s[j].low = token(file);
            int nz = token(file), rows[MAX_N];
            require(nz >= 0 && nz <= j, "invalid support size");
            for (int k = 0; k < nz; ++k)
                rows[k] = token(file);
            require(pack(columns + j * words, j, s[j].low, nz, rows), "invalid support");
        }
        struct complex x;
        require(construct(&x, s, n), "malformed filtration");
        ops += certify(&x, s, columns);
        total += n;
        cells += x.nv * x.nt;
        release(&x);
        free(columns);
        free(s);
    }
    int c;
    do {
        c = fgetc(file);
    } while (isspace(c));
    require(c == EOF && !ferror(file), "trailing input or read error");
    require(fclose(file) == 0, "close input");
    printf("cases=%d simplices=%d integer_cells=%lld xors=%lld\n", cases, total, cells, ops);
}

static uint32_t draw(uint32_t *state)
{
    *state ^= *state << 13;
    *state ^= *state >> 17;
    *state ^= *state << 5;
    return *state;
}

static void shuffle(struct simplex *s, int n, uint32_t *state)
{
    for (int i = n - 1; i > 0; --i) {
        int j = draw(state) % (i + 1);
        struct simplex tmp = s[i];
        s[i] = s[j];
        s[j] = tmp;
    }
}

/* Take the vertices and all edges, then a sample of distinct triangles.
   Shuffling within dimensions produces longer pivot collision chains. */
static struct complex wide_case(void)
{
    enum { V = 65, N = 4096, E = V * (V - 1) / 2, T = E * (V - 2) / 3 };
    struct simplex *s = allocate(V + E + T, sizeof *s);
    int k = 0;
    for (int a = 0; a < V; ++a)
        s[k++] = (struct simplex){0, {a, -1, -1}, -1};
    for (int a = 0; a < V; ++a)
        for (int b = a + 1; b < V; ++b)
            s[k++] = (struct simplex){1, {a, b, -1}, -1};
    for (int a = 0; a < V; ++a)
        for (int b = a + 1; b < V; ++b)
            for (int c = b + 1; c < V; ++c)
                s[k++] = (struct simplex){2, {a, b, c}, -1};
    uint32_t state = 123456789;
    shuffle(s + V, E, &state);
    shuffle(s + V + E, T, &state);
    struct complex x;
    require(construct(&x, s, N), "generated filtration");
    free(s);
    return x;
}

static void kernel_tests(const struct engine *e)
{
    enum { WIDTH = 73 };
    uint32_t state = 123;
    for (int n = 1; n <= WIDTH; ++n) {
        uint64_t u[WIDTH + 2] = {0}, v[WIDTH + 2], ref[WIDTH + 2] = {0};
        int64_t a[WIDTH], b[WIDTH], c[WIDTH], out[WIDTH];
        require(e->low(u + 1, n) == -1, "low of zero");
        /* Exercise every possible top bit, including unaligned tails. */
        for (int bit = 0; bit < n * 64; ++bit) {
            u[1 + bit / 64] |= UINT64_C(1) << (bit % 64);
            require(e->low(u + 1, n) == bit, "pivot bit index");
        }
        for (int j = 0; j < n; ++j) {
            v[j + 1] = ((uint64_t)draw(&state) << 32);
            v[j + 1] |= draw(&state);
            ref[j + 1] = ~v[j + 1];
            a[j] = (int)(draw(&state) % 3) - 1;
            b[j] = (int)(draw(&state) % 3) - 1;
            c[j] = (int)(draw(&state) % 3) - 1;
        }
        e->add(u + 1, v + 1, n);
        require(memcmp(u, ref, sizeof u) == 0, "word or sentinel mismatch");
        e->compose(out, a, b, c, n);
        for (int j = 0; j < n; ++j)
            require(out[j] == a[j] + c[j] - b[j], "nonzero signed product");
    }
}

static void dropped_xor(uint64_t *dst, const uint64_t *src, int n)
{
    (void)dst;
    (void)src;
    (void)n;
}

static int mutations(struct complex *wide)
{
    const struct simplex original[] = {
        {0, {0, -1, -1}, -1}, {0, {1, -1, -1}, -1}, {0, {2, -1, -1}, -1},
        {1, {0, 1, -1}, 1}, {1, {0, 2, -1}, 2}, {1, {1, 2, -1}, -1},
        {2, {0, 1, 2}, 5}
    };
    enum { N = sizeof original / sizeof *original };
    struct simplex s[N];
    const struct simplex changes[] = {
        {1, {2, 1, -1}, -1}, {1, {1, 1, -1}, -1}, {1, {1, 2, 3}, -1},
        {1, {0, 2, -1}, -1}, {1, {1, 3, -1}, -1}, {3, {1, 2, 3}, -1},
        {0, {3, -1, -1}, -1}, {0, {N, -1, -1}, -1}
    };
    struct complex x;
    int caught = 0;
    for (size_t i = 0; i < sizeof changes / sizeof *changes; ++i) {
        memcpy(s, original, sizeof s);
        s[5] = changes[i];
        require(!construct(&x, s, N), "accepted malformed simplex or missing face");
        release(&x);
        ++caught;
    }
    memcpy(s, original, sizeof s);
    require(construct(&x, s, N), "triangle fixture");
    uint64_t columns[N] = {0, 0, 0, 3, 5, 0, 56};
    require(certify(&x, s, columns) == 2, "triangle XOR count");
    struct reduction ref = workspace(&x), z = workspace(&x);
    require(reduce(engines[0], &x, ref) == 2, "triangle reference");
    const int invalid[][2] = {{-1, 5}, {5, 5}, {5, 3}, {3, 6}, {3, 4}};
    for (size_t i = 0; i < sizeof invalid / sizeof *invalid; ++i) {
        uint64_t bits = 0;
        require(!pack(&bits, 6, 5, 2, invalid[i]), "accepted invalid support");
        ++caught;
    }
    columns[6] ^= 1;
    require(!expected(&x, ref, s, columns), "accepted false support with correct pivot");
    ++caught;
    columns[6] ^= 1;
    s[6].low = 4;
    require(!expected(&x, ref, s, columns), "accepted false pivot");
    ++caught;
    for (int i = 0; i < count; ++i) {
        struct engine bad = *engines[i];
        bad.add = dropped_xor;
        require(reduce(&bad, &x, z) == -1, "accepted stalled reduction");
        require(reduce(engines[i], &x, z) == 2, "triangle reduction");
        z.r[6] ^= 1;
        require(!identical(&x, ref, z), "accepted flipped nonpivot bit");
        z.r[6] ^= 1;
        z.pivots[6] = -1;
        require(!identical(&x, ref, z), "accepted pivot corruption");
        x.edge[0] *= -1;
        require(!chain(engines[i], &x), "accepted reversed incidence");
        x.edge[0] *= -1;
        x.triangle[0][0] = 0;
        require(!chain(engines[i], &x), "accepted incorrect face");
        x.triangle[0][0] = 2;
        /* Perturb the first vector lane, outside the scalar tail. */
        int64_t *entry = wide->edge + wide->nv * wide->triangle[0][0];
        int64_t saved = *entry;
        *entry = saved == 0 ? 1 : 0;
        require(!chain(engines[i], wide), "accepted wide incidence corruption");
        *entry = saved;
        caught += 6;
    }
    discard(ref);
    discard(z);
    release(&x);
    return caught;
}

static double elapsed(clock_t start)
{
    clock_t end = clock();
    require(start != (clock_t)-1 && end > start, "unavailable CPU timer");
    return (double)(end - start) / CLOCKS_PER_SEC;
}

enum { ROUNDS = 7, WORDS = 256, ADDS = 200001, REDUCTIONS = 5, PRODUCTS = 100 };

static double median(double t[ROUNDS])
{
    for (int i = 1; i < ROUNDS; ++i) {
        double x = t[i];
        int j = i;
        while (j > 0 && t[j - 1] > x) {
            t[j] = t[j - 1];
            --j;
        }
        t[j] = x;
    }
    return t[ROUNDS / 2];
}

static void benchmark(const struct complex *x, int ops)
{
    struct reduction ref = workspace(x), z = workspace(x);
    require(reduce(engines[0], x, ref) == ops, "benchmark reference");
    double adds[MAX_ENGINES][ROUNDS], runs[MAX_ENGINES][ROUNDS], products[MAX_ENGINES][ROUNDS];
    uint64_t a[WORDS], b[WORDS];
    for (int i = 0; i < WORDS; ++i)
        b[i] = (uint64_t)i * 17 + 1;
    for (int r = 0; r < ROUNDS; ++r) {
        for (int j = 0; j < count; ++j) {
            int i = (j + r) % count;
            const struct engine *e = engines[i];
            memset(a, 0, sizeof a);
            clock_t start = clock();
            for (int k = 0; k < ADDS; ++k)
                e->add(a, b, WORDS);
            adds[i][r] = elapsed(start);
            require(memcmp(a, b, sizeof a) == 0, "timed XOR");
            start = clock();
            for (int k = 0; k < REDUCTIONS; ++k)
                require(reduce(e, x, z) == ops, "timed reduction");
            runs[i][r] = elapsed(start);
            require(identical(x, ref, z), "timed bit mismatch");
            start = clock();
            for (int k = 0; k < PRODUCTS; ++k)
                require(chain(e, x), "timed boundary product");
            products[i][r] = elapsed(start);
        }
    }
    printf("CPU medians over %d rounds, %d XORs of %d words, %d reductions, %d products\n",
           ROUNDS, ADDS, WORDS, REDUCTIONS, PRODUCTS);
    for (int i = 0; i < count; ++i) {
        double u = median(adds[i]), v = median(runs[i]), w = median(products[i]);
        printf("%-8s xor_ns=%.2f speedup=%.3fx reduction_ms=%.3f speedup=%.3fx "
               "product_us=%.2f speedup=%.3fx\n",
               engines[i]->name, 1e9 * u / ADDS, adds[0][ROUNDS / 2] / u,
               1e3 * v / REDUCTIONS, runs[0][ROUNDS / 2] / v,
               1e6 * w / PRODUCTS, products[0][ROUNDS / 2] / w);
    }
    discard(ref);
    discard(z);
}

int main(int argc, char **argv)
{
    bool bench = argc == 2 && strcmp(argv[1], "bench") == 0;
    require(bench || (argc == 3 && strcmp(argv[1], "verify") == 0),
            "usage: verify FILE | bench");
    count = select_engines(engines);
    printf("engines:");
    for (int i = 0; i < count; ++i)
        printf(" %s", engines[i]->name);
    printf("\n");
    if (!bench) {
        verify_file(argv[2]);
        for (int i = 0; i < count; ++i)
            kernel_tests(engines[i]);
    }
    struct complex x = wide_case();
    int ops = certify(&x, NULL, NULL);
    if (!bench)
        printf("native_mutations_rejected=%d\n", mutations(&x));
    printf("wide_simplices=%d words=%d xors=%d differing_bits=0\n", x.n, x.words, ops);
    if (bench)
        benchmark(&x, ops);
    release(&x);
    return EXIT_SUCCESS;
}
