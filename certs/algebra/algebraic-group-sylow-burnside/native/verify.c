#include "kernels.h"

#include <ctype.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    MAX_PAIRS = MAX_ORDER * MAX_ORDER,
    MAX_TRIPLES = MAX_PAIRS * MAX_ORDER,
    MAX_WORDS = 390625 /* 5^8 */
};

typedef struct {
    int n, id, inv[MAX_ORDER];
    int64_t table[MAX_PAIRS];
} Group;

static Engine engines[MAX_ENGINES];
static size_t paths;
static Equations laws;
static int64_t bench_small[24*24], bench_large[MAX_PAIRS];
static bool have_small, have_large;
static int64_t reference[MAX_TRIPLES], candidate[MAX_TRIPLES];
static size_t triples, products, colour_tests, sylow_rows, subgroup_count;

static void require(bool ok, const char *reason) {
    if (!ok) {
        fprintf(stderr, "native rejection: %s\n", reason);
        exit(EXIT_FAILURE);
    }
}

/* The wire format is a sequence of bounded unsigned decimal tokens. */
static int space_skip(void) {
    int c;
    do {
        c = getchar();
    } while (isspace(c));
    return c;
}

static int read_int(int low, int high) {
    int c = space_skip(), value = 0;
    require(isdigit(c), "expected integer");
    do {
        value = value*10 + c - '0'; /* largest bound is 5^8 */
        require(value <= high, "integer above bound");
        c = getchar();
    } while (isdigit(c));
    require(c == EOF || isspace(c), "invalid separator");
    require(value >= low, "integer below bound");
    return value;
}

static void equation(int x, int y, int z, int expected) {
    size_t i = laws.count;
    require(i < MAX_EQUATIONS, "too many equations");
    laws.x[i] = x;
    laws.y[i] = y;
    laws.z[i] = z;
    laws.expected[i] = expected;
    ++laws.count;
}

static int mul(const Group *g, int a, int b) {
    return (int)g->table[a*g->n+b];
}

static int conjugate(const Group *g, int a, int b) {
    return mul(g, mul(g,a,b), g->inv[a]);
}

static void verify_table(Group *g) {
    int n = g->n;
    for (int i = 0; i < n*n; ++i)
        g->table[i] = read_int(0, n-1);
    for (int a = 0; a < n; ++a) {
        bool row[MAX_ORDER] = {0}, column[MAX_ORDER] = {0};
        int inverses = 0;
        require(mul(g,a,g->id) == a && mul(g,g->id,a) == a, "identity");
        for (int b = 0; b < n; ++b) {
            int ab = mul(g,a,b), ba = mul(g,b,a);
            require(!row[ab] && !column[ba], "cancellation");
            row[ab] = column[ba] = true;
            if (ab == g->id && ba == g->id) {
                g->inv[a] = b;
                ++inverses;
            }
        }
        require(inverses == 1, "inverse");
    }
    size_t count = (size_t)n*n*n;
    engines[0].associate(n, g->table, reference);
    for (size_t i = 0; i < count; ++i)
        require(reference[i] == 0, "associativity");
    for (size_t j = 1; j < paths; ++j) {
        memset(candidate, 0xff, count*sizeof(*candidate));
        engines[j].associate(n, g->table, candidate);
        require(memcmp(reference, candidate, count*sizeof(*reference)) == 0,
                "associativity bits");
    }
    triples += count;
}

static void verify_classes(const Group *g) {
    int n = g->n, center = read_int(1, n), count = read_int(1, n);
    bool covered[MAX_ORDER] = {0};
    int noncentral = 0;
    for (int i = 0; i < count; ++i) {
        int x = read_int(0,n-1), size = read_int(1,n), centralizer = read_int(1,n);
        bool orbit[MAX_ORDER] = {0};
        int distinct = 0, commute = 0;
        for (int a = 0; a < n; ++a) {
            int y = conjugate(g,a,x);
            require(!covered[y], "overlapping classes");
            distinct += !orbit[y];
            orbit[y] = true;
            commute += mul(g,x,a) == mul(g,a,x);
        }
        for (int a = 0; a < n; ++a)
            covered[a] |= orbit[a];
        require(distinct == size && commute == centralizer, "class or centralizer");
        equation(size, centralizer, 0, n);
        if (distinct > 1)
            noncentral += n/centralizer;
    }
    for (int a = 0; a < n; ++a)
        require(covered[a], "missing class");
    equation(1, center, noncentral, n);
}

static bool prime(int p) {
    for (int i = 2; i*i <= p; ++i)
        if (p%i == 0)
            return false;
    return p >= 2;
}

static bool conjugates(const Group *g, int a, const bool *left, const bool *right) {
    for (int b = 0; b < g->n; ++b)
        if (left[b] && !right[conjugate(g,a,b)])
            return false;
    return true; /* both sets have the same size */
}

static void verify_sylow(const Group *g, int p) {
    int n = g->n, power = read_int(p,n), count = read_int(1,n);
    int cofactor = n;
    while (cofactor%p == 0)
        cofactor /= p;
    require(power == n/cofactor, "maximal prime power");
    equation(count/p, p, 1, count);
    equation(cofactor/count, count, 0, cofactor);

    bool member[MAX_ORDER][MAX_ORDER] = {{0}};
    for (int i = 0; i < count; ++i) {
        int normalizer = read_int(1,n);
        for (int j = 0; j < power; ++j) {
            int a = read_int(0,n-1);
            require(!member[i][a], "repeated subgroup element");
            member[i][a] = true;
        }
        require(member[i][g->id], "missing subgroup identity");
        for (int j = 0; j < i; ++j)
            require(memcmp(member[i], member[j], sizeof(member[i])) != 0,
                    "duplicate subgroup");
        for (int a = 0; a < n; ++a)
            if (member[i][a])
                for (int b = 0; b < n; ++b)
                    if (member[i][b])
                        require(member[i][mul(g,a,b)], "subgroup closure");
        int stabilizer = 0;
        for (int a = 0; a < n; ++a)
            stabilizer += conjugates(g, a, member[i], member[i]);
        require(normalizer == stabilizer, "normalizer");
        equation(count, stabilizer, 0, n);
    }
    for (int i = 0; i < count; ++i) {
        for (int j = 0; j < count; ++j) {
            int a = 0;
            while (a < n && !conjugates(g, a, member[i], member[j]))
                ++a;
            require(a < n, "Sylow conjugacy");
        }
    }
    subgroup_count += count;
    ++sylow_rows;
}

static void verify_group(void) {
    Group g;
    g.n = read_int(1,MAX_ORDER);
    g.id = read_int(0,g.n-1);
    verify_table(&g);
    if (g.n == 24 && !have_small) {
        memcpy(bench_small, g.table, sizeof(bench_small));
        have_small = true;
    }
    if (g.n == MAX_ORDER && !have_large) {
        memcpy(bench_large, g.table, sizeof(bench_large));
        have_large = true;
    }
    verify_classes(&g);
    bool seen[MAX_ORDER+1] = {0};
    int rows = read_int(0,g.n);
    for (int i = 0; i < rows; ++i) {
        int p = read_int(2,g.n);
        require(prime(p) && g.n%p == 0 && !seen[p], "prime divisor");
        verify_sylow(&g,p);
        seen[p] = true;
    }
    for (int p = 2; p <= g.n; ++p)
        if (g.n%p == 0 && prime(p))
            require(seen[p], "missing prime");
}

static void verify_laws(void) {
    size_t bytes = laws.count*sizeof(*reference);
    engines[0].residuals(&laws, reference);
    for (size_t i = 0; i < laws.count; ++i)
        require(reference[i] == 0, "class equation or Sylow arithmetic");
    for (size_t j = 1; j < paths; ++j) {
        memset(candidate, 0xff, bytes);
        engines[j].residuals(&laws, candidate);
        require(memcmp(reference, candidate, bytes) == 0, "equation bits");
    }
}

static bool matches(const Product *out, const Sites *p) {
    for (int j = 0; j < WIDTH; ++j)
        if (out->v[j] != p->v[j])
            return false;
    return true;
}

static void verify_products(int n, const Sites *perms) {
    static Sites left[MAX_PAIRS], right[MAX_PAIRS];
    static Product out[MAX_PAIRS], other[MAX_PAIRS];
    static uint8_t identity[MAX_PAIRS], flags[MAX_PAIRS];
    for (int a = 0; a < n; ++a)
        for (int b = 0; b < n; ++b) {
            left[a*n+b] = perms[a];
            right[a*n+b] = perms[b];
        }
    size_t count = (size_t)n*n;
    engines[0].compose(count, left, right, out, identity);
    for (size_t j = 1; j < paths; ++j) {
        memset(other, 0xff, count*sizeof(*other));
        memset(flags, 0xff, count);
        engines[j].compose(count, left, right, other, flags);
        require(memcmp(out, other, count*sizeof(*out)) == 0, "composition bits");
        require(memcmp(identity, flags, count) == 0, "inverse bits");
    }
    for (int a = 0; a < n; ++a) {
        int inverses = 0;
        for (int b = 0; b < n; ++b) {
            int c = 0;
            while (c < n && !matches(&out[a*n+b], &perms[c]))
                ++c;
            require(c < n, "action closure");
            inverses += identity[a*n+b] && identity[b*n+a];
        }
        require(inverses == 1, "action inverse");
    }
    products += count;
}

static void verify_action(void) {
    static Sites words[MAX_WORDS];
    Sites perms[MAX_ORDER];
    int degree = read_int(1,WIDTH), n = read_int(1,MAX_ORDER), k = read_int(2,5);
    int count = 1;
    for (int j = 0; j < degree; ++j)
        count *= k;
    int orbits = read_int(1,count), expected[MAX_ORDER];
    for (int i = 0; i < n; ++i) {
        bool used[WIDTH] = {0};
        for (int j = 0; j < WIDTH; ++j) {
            int image = j < degree ? read_int(0,degree-1) : j;
            require(!used[image], "permutation");
            used[image] = true;
            perms[i].v[j] = (uint8_t)image;
        }
        for (int j = 0; j < i; ++j)
            require(memcmp(&perms[i], &perms[j], sizeof(Sites)) != 0, "duplicate action");
        expected[i] = read_int(1,count);
    }
    verify_products(n, perms);
    for (int i = 0; i < count; ++i) {
        int value = i;
        for (int j = 0; j < WIDTH; ++j) {
            words[i].v[j] = (uint8_t)(value%k);
            value /= k;
        }
    }
    int64_t total = 0;
    size_t bytes = count*sizeof(*reference);
    for (int i = 0; i < n; ++i) {
        engines[0].fixed(count, words, perms[i], reference);
        for (size_t j = 1; j < paths; ++j) {
            memset(candidate, 0xff, bytes);
            engines[j].fixed(count, words, perms[i], candidate);
            require(memcmp(reference, candidate, bytes) == 0, "fixed bits");
        }
        int64_t fixed = 0;
        for (int j = 0; j < count; ++j)
            fixed += reference[j];
        require(fixed == expected[i], "fixed count");
        total += fixed;
    }
    require(total == (int64_t)n*orbits, "Burnside");
    colour_tests += n*count;
}

/* Corrupt inputs before the kernels. Compare negative and positive residuals,
   single-lane errors, the second half of a pair, and the odd scalar tail. */
static void table_fault(int n) {
    int64_t table[MAX_PAIRS];
    for (int i = 0; i < n*n; ++i)
        table[i] = (i/n+i%n)%n;
    table[2*n+3] = 6; /* (2+3)+1 differs from 2+(3+1) */
    engines[0].associate(n, table, reference);
    require(reference[(2*n+3)*n+1] == 1, "faulty triple escaped");
    for (size_t j = 1; j < paths; ++j) {
        engines[j].associate(n, table, candidate);
        require(memcmp(reference,candidate,n*n*n*sizeof(*candidate)) == 0, "triple fault bits");
    }
}

static int fault_tests(void) {
    enum { N = 11 };
    table_fault(29); /* four register blocks and a tail */
    table_fault(117); /* all eight lookup blocks and a tail */

    static Equations bad;
    bad.count = N;
    Sites left[N], inverse[N], words[N];
    for (int i = 0; i < N; ++i) {
        bad.x[i] = 5;
        bad.y[i] = 12;
        bad.z[i] = i;
        bad.expected[i] = 60+i;
        left[i] = (Sites){{1,2,3,4,5,6,7,0}};
        inverse[i] = (Sites){{7,0,1,2,3,4,5,6}};
        words[i] = (Sites){{0}};
    }
    for (int fault = 0; fault < N; ++fault) {
        bad.expected[fault] += 1;
        words[fault].v[3] = 1;
        inverse[fault].v[0] = 0;
        inverse[fault].v[1] = 7;
        for (size_t j = 0; j < paths; ++j) {
            Product output[N];
            int64_t flags[N], errors[N];
            uint8_t identity[N];
            engines[j].compose(N, left, inverse, output, identity);
            engines[j].fixed(N, words, left[0], flags);
            engines[j].residuals(&bad, errors);
            for (int i = 0; i < N; ++i) {
                require(identity[i] == (i != fault), "inverse fault");
                require(flags[i] == (i != fault), "colour fault");
                require(errors[i] == -(i == fault), "equation fault");
                for (int k = 0; k < WIDTH; ++k) {
                    int target = i == fault && k < 2 ? 1-k : k;
                    require(output[i].v[k] == target, "product fault");
                }
            }
        }
        bad.expected[fault] -= 1;
        words[fault].v[3] = 0;
        inverse[fault].v[0] = 7;
        inverse[fault].v[1] = 0;
    }
    return 2+3*N;
}

int main(int argc, char **argv) {
    bool timed = argc == 2 && strcmp(argv[1],"--bench") == 0;
    require(argc == 1 || timed, "usage: verifier [--bench]");
    paths = detect(engines);
    int groups = read_int(1,256);
    for (int i = 0; i < groups; ++i)
        verify_group();
    verify_laws();
    int actions = read_int(1,256);
    for (int i = 0; i < actions; ++i)
        verify_action();
    require(space_skip() == EOF && !ferror(stdin), "trailing data or read error");
    int faults = fault_tests();
    printf("native groups=%d actions=%d Sylow_rows=%zu subgroups=%zu\n",
           groups, actions, sylow_rows, subgroup_count);
    for (size_t j = 0; j < paths; ++j)
        printf("%s triples=%zu equations=%zu products=%zu colour_tests=%zu "
               "faults=%d differing_bits=0 PASS\n", engines[j].name, triples,
               laws.count, products, colour_tests, faults);
    if (timed) {
        require(have_small && have_large, "benchmark requires orders 24 and 120");
        benchmark(paths, engines, &laws, bench_small, bench_large);
    }
    return EXIT_SUCCESS;
}
