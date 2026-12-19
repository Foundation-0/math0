/* Exact planar crossings and integer evaluations at reduced rational points. */
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>
#define X86 1
#endif

enum { MAX_M = 25, MAX_V = 14, WORDS = 128, MAX_POINTS = 1280, EVENTS = 3 };
typedef struct { int u, v; } Bond;
typedef struct {
    int m, vertices;
    Bond edges[2][MAX_M];  /* primal and dual, indexed by the same bit */
} Box;
typedef struct { uint64_t open[MAX_M][WORDS]; } Block;
typedef struct { uint64_t primal[WORDS], dual[WORDS], bad[WORDS]; } Bits;
typedef int64_t Histogram[MAX_M + 1];
typedef struct { int m; bool crossing; Histogram c[4]; } Table;
typedef struct { int n, padded; int64_t a[MAX_POINTS], d[MAX_POINTS]; } Points;
typedef struct { int64_t x[MAX_POINTS], y[MAX_POINTS], first[MAX_POINTS], second[MAX_POINTS]; } Values;

#define SUFFIX _scalar
#define TARGET
#define WORD uint64_t
#define NUMBER int64_t
#define LANES 1
#define EMPTY(x) ((x) == 0)
#define SPLAT(x) (x)
#define LOW_PRODUCT(x, y) ((x) * (y))
#include "simd_kernels.h"

#ifdef X86
#define SUFFIX _avx2
#define TARGET __attribute__((target("avx2")))
#define WORD __m256i
#define NUMBER __m256i
#define LANES 4
#define EMPTY(x) _mm256_testz_si256((x), (x))
#define SPLAT(x) _mm256_set1_epi64x(x)
#define LOW_PRODUCT _mm256_mul_epu32
#define LOW(x) _mm256_srli_epi64((x), 32)
#define HIGH(x) _mm256_slli_epi64((x), 32)
#include "simd_kernels.h"

#define SUFFIX _avx512
#define TARGET __attribute__((target("avx512f")))
#define WORD __m512i
#define NUMBER __m512i
#define LANES 8
#define EMPTY(x) (_mm512_test_epi64_mask((x), (x)) == 0)
#define SPLAT(x) _mm512_set1_epi64(x)
#define LOW_PRODUCT _mm512_mul_epu32
#define LOW(x) _mm512_srli_epi64((x), 32)
#define HIGH(x) _mm512_slli_epi64((x), 32)
#include "simd_kernels.h"
#endif

typedef struct {
    const char *name;
    void (*cross)(const Box *, const Block *, Bits *, int);
    void (*evaluate)(const Table *, const Points *, Values *);
} Engine;
static Engine engines[3] = {{"scalar", cross_scalar, evaluate_scalar}};
static int active = 1, mutations;

static void dispatch(void)
{
#ifdef X86
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        engines[active++] = (Engine){"avx2", cross_avx2, evaluate_avx2};
    if (__builtin_cpu_supports("avx512f"))
        engines[active++] = (Engine){"avx512f", cross_avx512, evaluate_avx512};
#endif
    for (int i = 0; i < active; ++i)
        printf("backend=%s ", engines[i].name);
    printf("selected=%s\n", engines[active - 1].name);
}

static void require(bool condition, const char *message)
{
    if (!condition) {
        fprintf(stderr, "FAIL %s\n", message);
        exit(EXIT_FAILURE);
    }
}

static int64_t choose(int n, int k)
{
    int64_t result = 1;
    for (int i = 1; i <= k; ++i)
        result = result * (n - i + 1) / i;
    return result;
}

/* Wire the left and right sides individually. Rotating dual coordinates
 * makes 0 and 1 the top and bottom exterior vertices in the dual. */
static int vertex(int n, int x, int y)
{
    return x == 0 ? 0 : x == n ? 1 : 2 + (x - 1) * n + y;
}

static Box box_for(int n)
{
    Box g = {.vertices = 2 + n * (n - 1)};
    for (int y = 0; y < n; ++y)
        for (int x = 0; x < n; ++x) {
            g.edges[0][g.m] = (Bond){vertex(n,x,y), vertex(n,x+1,y)};
            g.edges[1][g.m++] = (Bond){vertex(n,y,x), vertex(n,y+1,x)};
        }
    for (int y = 0; y < n - 1; ++y)
        for (int x = 1; x < n; ++x) {
            g.edges[0][g.m] = (Bond){vertex(n,x,y), vertex(n,x,y+1)};
            g.edges[1][g.m++] = (Bond){vertex(n,y+1,x-1), vertex(n,y+1,x)};
        }
    require(g.m == n*n + (n-1)*(n-1), "box size");
    return g;
}

static void fill_block(Block *in, int m, int base, int words)
{
    for (int e = 0; e < m; ++e) {
        if (e < 6) {
            uint64_t pattern = 0;
            for (int bit = 0; bit < 64; ++bit)
                if ((bit >> e) & 1)
                    pattern |= UINT64_C(1) << bit;
            for (int i = 0; i < words; ++i)
                in->open[e][i] = pattern;
        } else {
            for (int i = 0; i < words; ++i)
                in->open[e][i] = ((base + i) >> (e - 6)) & 1 ? UINT64_MAX : 0;
        }
    }
}

/* Independent row/column breadth-first search without wiring, with one
 * word per vertex. Dual lookup transposes the primal bond indices. */
static uint64_t reach(int n, const Block *in, int i, bool dual)
{
    uint64_t seen[4][5] = {0}, next[4][5];
    for (int y = 0; y < n; ++y)
        seen[y][0] = UINT64_MAX;
    for (int depth = 0; depth < n*(n-1) + 1; ++depth) {
        memcpy(next, seen, sizeof(seen));
        for (int y = 0; y < n; ++y) {
            for (int x = 0; x < n; ++x) {
                uint64_t h = dual ? ~in->open[x*n+y][i] : in->open[y*n+x][i];
                next[y][x+1] |= seen[y][x] & h;
                next[y][x] |= seen[y][x+1] & h;
                if (x && y + 1 < n) {
                    int e = n*n + (dual ? (x-1)*(n-1)+y : y*(n-1)+x-1);
                    uint64_t v = dual ? ~in->open[e][i] : in->open[e][i];
                    next[y+1][x] |= seen[y][x] & v;
                    next[y][x] |= seen[y+1][x] & v;
                }
            }
        }
        if (memcmp(seen, next, sizeof(seen)) == 0)
            break;
        memcpy(seen, next, sizeof(seen));
    }
    uint64_t result = 0;
    for (int y = 0; y < n; ++y)
        result |= seen[y][n];
    return result;
}

static bool bits_match(const Bits *actual, const Bits *expected, int words)
{
    for (int i = 0; i < words; ++i)
        if (actual->bad[i] || actual->primal[i] != expected->primal[i]
                || actual->dual[i] != expected->dual[i])
            return false;
    return true;
}

static Table crossings(int n)
{
    Box g = box_for(n);
    Table t = {.m = g.m, .crossing = true};
    int count = 1 << g.m;
    /* Small boxes repeat on unused lanes. Only the first count bits enter c. */
    int words = count < 512 ? 8 : WORDS;
    for (int base = 0; base * 64 < count; base += words) {
        Block in;
        Bits reference, result;
        fill_block(&in, g.m, base, words);
        for (int i = 0; i < words; ++i) {
            uint64_t p = reach(n, &in, i, false), q = reach(n, &in, i, true);
            require((p ^ q) == UINT64_MAX, "planar alternative");
            reference.primal[i] = p;
            reference.dual[i] = q;
            while (p) {
                int config = (base + i) * 64 + __builtin_ctzll(p);
                if (config < count)
                    ++t.c[0][__builtin_popcount((unsigned)config)];
                p &= p - 1;
            }
        }
        for (int j = 0; j < active; ++j) {
            engines[j].cross(&g, &in, &result, words);
            require(bits_match(&result, &reference, words), engines[j].name);
            if (!base) {
                result.dual[0] ^= 1;
                require(!bits_match(&result, &reference, words), "dual mutation");
                ++mutations;
                /* Remove every outgoing dual edge at the source. A closed
                 * configuration must now violate the alternative. */
                Box broken = g;
                for (int e = 0; e < g.m; ++e)
                    if (!broken.edges[1][e].u)
                        broken.edges[1][e].v = 0;
                engines[j].cross(&broken, &in, &result, words);
                require((result.bad[0] & 1) && !bits_match(&result, &reference, words),
                        "dual topology mutation");
                ++mutations;
            }
        }
    }
    for (int k = 0; k <= g.m; ++k) {
        t.c[1][k] = t.c[0][g.m-k];
        require(t.c[0][k] + t.c[1][k] == choose(g.m,k), "coefficient complement");
    }
    printf("box=%dx%d m=%d configurations=%d xor_failures=0 differing_bits=0\n",
           n, n+1, g.m, count);
    return t;
}

/* Three increasing events on an ordinary grid of width three. */
static int events_for(int rows, const Bond *edges, int m, int mask)
{
    int link[9] = {0}, size = 3 * rows;
    for (int i = 0; i < size; ++i)
        link[i] = 1 << i;
    for (int e = 0; e < m; ++e)
        if (mask & (1 << e)) {
            int u = edges[e].u, v = edges[e].v;
            link[u] |= 1 << v;
            link[v] |= 1 << u;
        }
    for (int k = 0; k < size; ++k)
        for (int i = 0; i < size; ++i)
            if (link[i] & (1 << k))
                link[i] |= link[k];

    int result = 0;
    for (int i = 0; i < rows; ++i)
        for (int j = 0; j < rows; ++j)
            if (link[3*i] & (1 << (3*j+2)))
                result |= 1;
    if ((link[0] | link[1] | link[2]) & (7 << (size-3)))
        result |= 2;
    if (link[0] & (1 << (size-1)))
        result |= 4;
    return result;
}

static void grid_tables(int rows, Table tables[6])
{
    Bond edges[12];
    int events[4096], m = 0;
    for (int v = 0; v < rows*3; ++v) {
        if (v % 3 != 2)
            edges[m++] = (Bond){v, v+1};
        if (v+3 < rows*3)
            edges[m++] = (Bond){v, v+3};
    }
    for (int pair = 0; pair < 6; ++pair)
        tables[pair] = (Table){.m = m};
    for (int mask = 0; mask < (1 << m); ++mask) {
        int k = __builtin_popcount((unsigned)mask);
        events[mask] = events_for(rows, edges, m, mask);
        /* Witnesses can absorb unused open edges by monotonicity. Every
         * disjoint occurrence therefore admits an ordered bipartition. */
        int witnesses[EVENTS] = {0};
        for (int s = mask; ; s = (s-1) & mask) {
            for (int i = 0; i < EVENTS; ++i)
                if (events[s] & (1 << i))
                    witnesses[i] |= events[mask ^ s];
            if (!s)
                break;
        }
        int pair = 0;
        for (int i = 0; i < EVENTS; ++i)
            for (int j = i; j < EVENTS; ++j) {
                Histogram *c = tables[pair++].c;
                int x = (events[mask] >> i) & 1, y = (events[mask] >> j) & 1;
                c[0][k] += x;
                c[1][k] += y;
                c[2][k] += x * y;
                c[3][k] += (witnesses[i] >> j) & 1;
            }
    }
    for (int pair = 0; pair < 6; ++pair) {
        Histogram *c = tables[pair].c;
        for (int k = 0; k <= 2*m; ++k) {
            int64_t fkg = 0, bk = 0;
            for (int i = 0; i <= m; ++i) {
                int j = k - i;
                if (j < 0 || j > m)
                    continue;
                int64_t prod = c[0][i] * c[1][j];
                fkg += c[2][i] * choose(m,j) - prod;
                bk += prod - c[3][i] * choose(m,j);
            }
            require(fkg >= 0 && bk >= 0, "FKG/BK coefficient");
        }
    }
}

static int gcd(int a, int b)
{
    while (b) {
        int rem = a % b;
        a = b;
        b = rem;
    }
    return a;
}

/* With nonnegative coefficients bounded by C(m,k), every numerator is
 * <= b^m. Full FKG/BK products are <= b^(2m). For d >= 1, intermediate
 * Horner sums are bounded by the final sum. For d = 0, reduction gives
 * a = b = 1 and each intermediate is just a coefficient. */
static Points points_for(const Table *t, int limit)
{
    Points p = {0};
    int exponent = t->crossing ? t->m : 2*t->m;
    int64_t bound = 1;
    for (int i = 0; i < exponent; ++i) {
        require(bound <= INT64_MAX / limit, "integer range");
        bound *= limit;
    }
    for (int b = 1; b <= limit; ++b)
        for (int a = 0; a <= b; ++a)
            if (gcd(a,b) == 1) {
                require(p.n < MAX_POINTS, "point capacity");
                p.a[p.n] = a;
                p.d[p.n++] = b-a;
            }
    p.padded = (p.n + 7) & ~7;
    for (int i = p.n; i < p.padded; ++i)
        p.d[i] = 1;
    return p;
}

static int64_t power(int64_t base, int n)
{
    int64_t value = 1;
    for (int i = 0; i < n; ++i)
        value *= base;
    return value;
}

/* Direct sum of homogeneous monomials, without the Horner recurrence. */
static int64_t direct(const Histogram c, int m, int64_t a, int64_t d)
{
    int64_t sum = 0;
    for (int k = 0; k <= m; ++k)
        sum += c[k] * power(a,k) * power(d,m-k);
    return sum;
}

static bool agrees(const Table *t, const Points *p, const Values *v)
{
    for (int i = 0; i < p->padded; ++i) {
        int64_t a = p->a[i], d = p->d[i], z = power(a+d, t->m);
        int64_t x = direct(t->c[0], t->m, a, d);
        int64_t y = t->crossing ? direct(t->c[0], t->m, d, a)
                                : direct(t->c[1], t->m, a, d);
        if (v->x[i] != x || v->y[i] != y)
            return false;
        if (t->crossing) {
            if (v->first[i] || v->second[i] || z-x-y)
                return false;
        } else {
            int64_t fkg = direct(t->c[2], t->m, a, d) * z - x*y;
            int64_t bk = x*y - direct(t->c[3], t->m, a, d) * z;
            if (fkg < 0 || bk < 0 || v->first[i] != fkg || v->second[i] != bk)
                return false;
        }
    }
    return true;
}

static int check_table(const Table *t, int limit)
{
    Points p = points_for(t, limit);
    for (int k = 0; k <= t->m; ++k)
        for (int j = 0; j < 4; ++j)
            require(t->c[j][k] >= 0 && t->c[j][k] <= choose(t->m,k),
                    "histogram range");

    for (int i = 0; i < active; ++i) {
        Engine e = engines[i];
        Values v;
        e.evaluate(t, &p, &v);
        require(agrees(t, &p, &v), e.name);
        v.x[p.n - 1] ^= 1;
        require(!agrees(t, &p, &v), "numerator mutation");
        ++mutations;

        Table broken = *t;
        if (t->crossing) {
            broken.c[0][0] = 1;
            e.evaluate(&broken, &p, &v);
            require(v.first[0] == -1 && !agrees(&broken, &p, &v), "duality mutation");
            ++mutations;
        } else {
            broken.c[2][t->m] = 0;
            e.evaluate(&broken, &p, &v);
            require(v.first[1] == -1 && !agrees(&broken, &p, &v), "FKG mutation");
            broken = *t;
            broken.c[3][0] = 1;
            e.evaluate(&broken, &p, &v);
            require(v.second[0] == -1 && !agrees(&broken, &p, &v), "BK mutation");
            mutations += 2;
        }
    }
    return p.n;
}

static void print_histogram(const Histogram c, int m)
{
    for (int i = 0; i <= m; ++i)
        printf(" %" PRId64, c[i]);
    putchar('\n');
}

static void print_pairs(int rows, const Table tables[6])
{
    const char *names[] = {"LR", "TB", "NW-SE"};
    int pair = 0;
    for (int i = 0; i < EVENTS; ++i)
        for (int j = i; j < EVENTS; ++j) {
            const Table *t = &tables[pair++];
            for (int k = 2; k <= 3; ++k) {
                printf("counts %dx3 %s %s %s", rows, names[i], names[j],
                       k == 2 ? "joint" : "disjoint");
                print_histogram(t->c[k], t->m);
            }
        }
}

static volatile uint64_t sink;

/* Median CPU seconds for identical prebuilt batches. Sweep and arithmetic
 * are timed separately. Each iteration consumes a rotating output lane. */
static void benchmark(const Table *crossing, const Table *event)
{
    enum { REPS = 4096, ROUNDS = 5 };
    Box box = box_for(3);
    Block in;
    fill_block(&in, box.m, 0, WORDS);
    Points pc = points_for(crossing, 28), pe = points_for(event, 22);
    for (int task = 0; task < 2; ++task) {
        double baseline = 0;
        for (int j = 0; j < active; ++j) {
            Engine e = engines[j];
            double times[ROUNDS];
            Bits bits;
            Values v;
            for (int r = 0; r < ROUNDS; ++r) {
                clock_t start = clock();
                if (task == 0) {
                    for (int i = 0; i < REPS; ++i) {
                        e.cross(&box, &in, &bits, WORDS);
                        sink ^= bits.primal[i % WORDS] | bits.bad[i % WORDS];
                    }
                } else {
                    for (int i = 0; i < REPS; ++i) {
                        e.evaluate(crossing, &pc, &v);
                        sink ^= (uint64_t)v.x[i % pc.n];
                        e.evaluate(event, &pe, &v);
                        sink ^= (uint64_t)(v.first[i % pe.n] ^ v.second[i % pe.n]);
                    }
                }
                clock_t stop = clock();
                require(start != (clock_t)-1 && stop > start, "benchmark clock");
                double dt = (double)(stop - start) / CLOCKS_PER_SEC;
                int pos = r;
                while (pos > 0 && times[pos-1] > dt) {
                    times[pos] = times[pos-1];
                    --pos;
                }
                times[pos] = dt;
            }
            double median = times[ROUNDS/2];
            if (!j)
                baseline = median;
            printf("bench=%s backend=%s batches=%d median_cpu_s=%.6f speedup=%.2fx\n",
                   task ? "bernstein" : "planar", e.name, REPS, median, baseline/median);
        }
    }
}

int main(int argc, char **argv)
{
    bool tables = argc == 2 && strcmp(argv[1], "--tables") == 0;
    bool bench = argc == 2 && strcmp(argv[1], "--bench") == 0;
    if (argc != 1 && !tables && !bench) {
        fputs("usage: simd [--tables|--bench]\n", stderr);
        return EXIT_FAILURE;
    }

    dispatch();
    const int limits[] = {0, 32, 64, 28, 5};
    int dualities = 0, correlations = 0;
    Table boxes[4], grids[2][6];
    for (int n = 1; n <= 4; ++n) {
        Table *t = &boxes[n-1];
        *t = crossings(n);
        dualities += check_table(t, limits[n]);
        if (tables) {
            printf("counts box %d", n);
            print_histogram(t->c[0], t->m);
        }
    }
    for (int rows = 2; rows <= 3; ++rows) {
        Table *pairs = grids[rows-2];
        grid_tables(rows, pairs);
        for (int pair = 0; pair < 6; ++pair)
            correlations += check_table(&pairs[pair], rows == 2 ? 22 : 6);
        if (tables)
            print_pairs(rows, pairs);
    }
    printf("int64 duality=%d FKG=%d BK=%d differing_bits=0 mutations_rejected=%d\n",
           dualities, correlations, correlations, mutations);
    if (bench)
        benchmark(&boxes[2], &grids[0][1]);
    return EXIT_SUCCESS;
}
