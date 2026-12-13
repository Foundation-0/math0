#include "engine.h"

#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* One bounded, single-threaded workspace, reused across the entire stream. */
static Complex example;
static int32_t dense[WIDTH * WIDTH];
static uint64_t packed[WIDTH * WORDS], reference[LEVELS][PARTS][WIDTH * WORDS];
static int case_number;

void require(int ok, const char *message) {
    if (!ok) {
        fprintf(stderr, "case %d, %s\n", case_number, message);
        exit(EXIT_FAILURE);
    }
}

static int token(void) {
    int c;
    do c = getchar(); while (isspace(c));
    return c;
}

/* Check bounds before using any dimension, subscript or signed incidence. */
static int number(int min, int max) {
    int c = token(), sign = 1, n = 0;
    if (c == '-') {
        sign = -1;
        c = getchar();
    }
    require(isdigit(c), "integer expected");
    do {
        require(n < 1000000, "integer too large");
        n = n * 10 + (c - '0');
        c = getchar();
    } while (isdigit(c));
    require(c == EOF || isspace(c), "invalid token");
    n *= sign;
    require(min <= n && n <= max, "integer out of range");
    return n;
}

static void read_case(Complex *x) {
    x->length = number(1, LEVELS);
    for (int k = 0; k < x->length; ++k) {
        Level *s = x->level + k;
        int n = s->f[UNION] = number(1, WIDTH);
        s->rank = number(0, n);
        s->beta = number(0, n);
        for (int j = LEFT; j < PARTS; ++j)
            s->f[j] = number(0, n);
        s->delta = number(0, s->beta);
    }
    for (int j = 0; j < PARTS; ++j)
        x->chi[j] = number(-LEVELS*WIDTH, LEVELS*WIDTH);
    for (int k = 0; k < x->length; ++k) {
        Level *s = x->level + k;
        for (int i = 0; i < s->f[UNION]; ++i)
            s->mask[i] = number(1, 3);
    }
    for (int k = 1; k < x->length; ++k) {
        Level *s = x->level + k;
        int rows = x->level[k-1].f[UNION];
        for (int i = 0; i < s->f[UNION]; ++i) {
            for (int j = 0; j <= k; ++j) {
                int row = (j & 1) ? number(-rows, -1) : number(1, rows);
                for (int t = 0; t < j; ++t)
                    require(abs(s->face[i][t]) != abs(row), "duplicate row");
                s->face[i][j] = row;
            }
        }
    }
}

/* Subcomplex boundaries keep the ambient row coordinates. Closure ensures
   the extra rows vanish. Counts are checked before selecting the columns. */
void pack(int k, const Level *s, int part, int rows, uint64_t *matrix) {
    int words = (rows + 63) / 64;
    memset(matrix, 0, sizeof(*matrix) * words * s->f[part]);
    int col = 0;
    for (int i = 0; i < s->f[UNION]; ++i) {
        if ((s->mask[i] & part) != part)
            continue;
        for (int j = 0; j <= k; ++j) {
            int row = abs(s->face[i][j]) - 1;
            matrix[col*words + row/64] |= UINT64_C(1) << (row % 64);
        }
        ++col;
    }
}

void expand(int k, const Level *s, int rows, int32_t *matrix) {
    memset(matrix, 0, sizeof(*matrix) * rows * s->f[UNION]);
    for (int i = 0; i < s->f[UNION]; ++i) {
        for (int j = 0; j <= k; ++j) {
            int row = s->face[i][j];
            matrix[i*rows + abs(row)-1] = row > 0 ? 1 : -1;
        }
    }
}

int chain(const Engine *engine, int rows, const int32_t *lower, int k, const Level *upper) {
    static const int32_t zero[WIDTH] = {0};
    int32_t out[WIDTH];
    for (int i = 0; i < upper->f[UNION]; ++i) {
        const int32_t *col[LEVELS];
        int sign[LEVELS];
        for (int j = 0; j <= k; ++j) {
            int row = upper->face[i][j];
            col[j] = lower + (abs(row)-1)*rows;
            sign[j] = row > 0 ? 1 : -1;
        }
        engine->product(rows, k+1, col, sign, out);
        if (memcmp(out, zero, sizeof(*out) * rows))
            return 0;
    }
    return 1;
}

enum Verdict { PASS, COVER, COUNTS, EULER, CHAIN, RANK, BITS, BETTI, CONNECTING };

static int mv(const int v[PARTS]) {
    return v[UNION] == v[LEFT] + v[RIGHT] - v[BOTH];
}

/* The parser has checked all sizes and index ranges. The oracle stream
   supplies independent ranks, dimensions and alternating sums. */
static enum Verdict check(const Complex *x, const Engine *engine, int compare) {
    int chi[PARTS] = {0}, rank[LEVELS+1][PARTS] = {{0}};
    for (int k = 0; k < x->length; ++k) {
        const Level *s = x->level + k;
        int sign = (k & 1) ? -1 : 1;
        int contribution[PARTS] = {0};
        engine->euler(s->f[UNION], s->mask, sign, contribution);
        for (int j = 0; j < PARTS; ++j) {
            if (contribution[j] != sign * s->f[j])
                return COUNTS;
            chi[j] += contribution[j];
        }
        if (!mv(contribution))
            return COUNTS;
        if (!k)
            continue;
        const Level *lower = x->level + k - 1;
        for (int i = 0; i < s->f[UNION]; ++i) {
            for (int j = 0; j <= k; ++j) {
                int row = abs(s->face[i][j]) - 1;
                if (s->mask[i] & ~lower->mask[row])
                    return COVER;
            }
        }
        if (k >= 2) {
            int rows = x->level[k-2].f[UNION];
            expand(k-1, lower, rows, dense);
            if (!chain(engine, rows, dense, k, s))
                return CHAIN;
        }
        int rows = lower->f[UNION];
        for (int j = 0; j < PARTS; ++j) {
            pack(k, s, j, rows, packed);
            rank[k][j] = rank_f2(engine, rows, s->f[j], packed);
            size_t bytes = sizeof(*packed) * ((rows+63)/64) * s->f[j];
            if (!compare)
                memcpy(reference[k][j], packed, bytes);
            else if (memcmp(reference[k][j], packed, bytes))
                return BITS;
        }
    }
    if (!mv(chi) || memcmp(x->chi, chi, sizeof(chi)))
        return EULER;

    /* A connecting class is represented by a common boundary in A and B,
       modulo boundaries in their intersection. The sum of the two boundary
       spaces is the boundary space of the union. */
    int delta[LEVELS+1] = {0};
    for (int k = 0; k < x->length; ++k) {
        const int *r = rank[k];
        if (r[UNION] != x->level[k].rank)
            return RANK;
        delta[k] = r[LEFT] + r[RIGHT] - r[UNION] - r[BOTH];
        if (delta[k] < 0 || delta[k] != x->level[k].delta)
            return CONNECTING;
    }
    int alternating[PARTS] = {0}, target = 0;
    for (int k = 0; k < x->length; ++k) {
        const Level *s = x->level + k;
        int beta[PARTS];
        for (int j = 0; j < PARTS; ++j) {
            beta[j] = s->f[j] - rank[k][j] - rank[k+1][j];
            if (beta[j] < 0)
                return BETTI;
            alternating[j] += (k & 1) ? -beta[j] : beta[j];
        }
        if (beta[UNION] != s->beta)
            return BETTI;
        if (delta[k] > target || delta[k] > beta[UNION] ||
            beta[UNION] != beta[LEFT] + beta[RIGHT] - beta[BOTH] + delta[k] + delta[k+1])
            return CONNECTING;
        target = beta[BOTH];
    }
    return memcmp(alternating, chi, sizeof(chi)) ? EULER : PASS;
}

static void replay(const Complex *x, int n, const Engine paths[]) {
    for (int i = 0; i < n; ++i) {
        enum Verdict result = check(x, paths+i, i != 0);
        if (result != PASS) {
            const char *reason[] = {
                "pass", "cover closure", "membership totals", "Euler characteristic",
                "boundary product", "binary rank", "packed column mismatch", "Betti number",
                "Mayer-Vietoris connecting rank"
            };
            fprintf(stderr, "%s failed on %s\n", paths[i].name, reason[result]);
            require(0, "certificate rejected");
        }
    }
}

/* Successful chain checks give only zero residuals. Also test non-zero
   products and dense XORs at every tail length, with guards on both ends. */
static void probe(const Engine *engine) {
    enum { SIZE = WORDS + 2 };
    int32_t data[LEVELS][SIZE];
    const int32_t *col[LEVELS];
    int sign[LEVELS];
    uint64_t y[SIZE];
    for (int j = 0; j < LEVELS; ++j) {
        col[j] = data[j] + 1;
        sign[j] = j & 1 ? -1 : 1;
        for (int i = 0; i < SIZE; ++i)
            data[j][i] = ((i + j*j) % 5) % 3 - 1;
    }
    for (int n = 1; n <= WORDS; ++n) {
        int32_t got[SIZE], expected[SIZE];
        uint64_t x[SIZE], sum[SIZE];
        for (int i = 0; i < SIZE; ++i) {
            got[i] = expected[i] = 99;
            x[i] = UINT64_C(0xaaaa55555555aaaa) + i;
            y[i] = UINT64_C(0x123456789abcdef0) - i;
            sum[i] = i && i <= n ? x[i] ^ y[i] : x[i];
        }
        engine->add(n, x+1, y+1);
        require(!memcmp(x, sum, sizeof(x)), "packed XOR or guard mismatch");
        for (int m = 1; m <= LEVELS; ++m) {
            for (int i = 1; i <= n; ++i) {
                got[i] = 99;
                expected[i] = 0;
                for (int j = 0; j < m; ++j)
                    expected[i] += sign[j] * data[j][i];
            }
            engine->product(n, m, col, sign, got+1);
            require(!memcmp(got, expected, sizeof(got)), "signed product or guard mismatch");
        }
    }
}

static void mutations(int n, const Engine paths[]) {
    Complex *x = &example;
    make_fan(x);
    replay(x, n, paths);
    Level *v = x->level, *e = v+1, *t = v+2;
    int last = t->f[UNION] - 1;
    /* Flipping the last spoke changes row zero and the final unpadded row.
       Substituting a rim from the opposite disc violates cover closure. */
    struct Fault {
        int *cell, value;
        enum Verdict why;
    } tests[] = {
        {&v->rank, 1, RANK}, {&e->rank, 0, RANK}, {&t->rank, 1, RANK},
        {&v->beta, 0, BETTI}, {&e->beta, 1, BETTI}, {&t->beta, 1, BETTI},
        {&e->delta, 1, CONNECTING},
        {&v->f[LEFT], 1, COUNTS}, {&e->f[RIGHT], 1, COUNTS},
        {&t->f[BOTH], 1, COUNTS}, {&t->mask[last], 3, COUNTS},
        {&x->chi[UNION], 0, EULER}, {&x->chi[LEFT], 0, EULER},
        {&x->chi[RIGHT], 0, EULER}, {&x->chi[BOTH], 0, EULER},
        {&t->face[0][0], t->face[last][0], COVER},
        {&e->face[0][0], -e->face[0][0], CHAIN},
        {&t->face[0][1], -t->face[0][1], CHAIN},
        {&t->face[last][1], -t->face[last][1], CHAIN},
        {&t->face[last][0], t->face[last-1][0], CHAIN}
    };
    size_t total = sizeof(tests)/sizeof(*tests);
    for (size_t j = 0; j < total; ++j) {
        int saved = *tests[j].cell;
        require(saved != tests[j].value, "ineffective mutation");
        *tests[j].cell = tests[j].value;
        for (int i = 0; i < n; ++i)
            require(check(x, paths+i, 0) == tests[j].why, "mutation escaped expected check");
        *tests[j].cell = saved;
    }
    /* A whole top-dimensional column may be negated without breaking d². */
    for (int j = 0; j < 3; ++j)
        t->face[last][j] = -t->face[last][j];
    replay(x, n, paths);
    printf("native mutations %zu/%zu killed per path (%d paths)\n", total, total, n);
}

int main(int argc, char **argv) {
    Engine paths[PATHS];
    int n = engines(paths);
    require(argc == 1 || (argc == 2 && !strcmp(argv[1], "--bench")), "unknown option");
    if (n != PATHS)
        puts("Some SIMD paths are unavailable on this processor.");
    if (argc == 2) {
        benchmark(n, paths);
        return EXIT_SUCCESS;
    }
    for (int i = 0; i < n; ++i)
        probe(paths+i);
    int count = number(1, 1000000);
    int degrees = 0;
    long long connecting = 0;
    for (case_number = 1; case_number <= count; ++case_number) {
        read_case(&example);
        replay(&example, n, paths);
        degrees += example.length;
        for (int k = 0; k < example.length; ++k)
            connecting += example.level[k].delta;
    }
    require(token() == EOF && !ferror(stdin), "trailing input or read error");
    printf("native replay %d complexes", count);
    for (int i = 0; i < n; ++i)
        printf(" %s", paths[i].name);
    if (n > 1)
        printf(", 0 differing bits");
    putchar('\n');
    printf("Mayer-Vietoris %d degrees, sum of connecting ranks %lld\n", degrees, connecting);
    case_number = 0;
    mutations(n, paths);
    return EXIT_SUCCESS;
}
