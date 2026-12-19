#include "walk.h"

const Method methods[ENGINES] = {
    { SCALAR, "scalar", scalar },
    { AVX2, "AVX2", avx2 },
    { AVX512F, "AVX-512F", avx512f }
};

int supported(enum Engine engine)
{
    switch (engine) {
    case SCALAR: return 1;
    case AVX2: return __builtin_cpu_supports("avx2") != 0;
    case AVX512F: return __builtin_cpu_supports("avx512f") != 0;
    default: return 0;
    }
}

static void edge(Graph *g, int a, int b)
{
    g->neighbour[a][g->degree[a]++] = b;
    g->neighbour[b][g->degree[b]++] = a;
    g->total += 2;
}

static void clique(Graph *g, int start, int length)
{
    for (int i = start; i < start + length; ++i)
        for (int j = i + 1; j < start + length; ++j)
            edge(g, i, j);
}

/* Evaluate the cycle or barbell gap polynomial with all denominators
   cleared. On the listed graphs the first two roots are more than one
   grid step apart, so the first sign change isolates the smaller root. */
static int64_t polynomial(int n, int t, int d, int barbell)
{
    if (barbell) {
        const int m = n / 2;
        return 2*d*d - (m*m + m - 1)*t*d + m*(m-1)*t*t;
    }
    /* Scaled Chebyshev U polynomials at x = 1 - t/d. */
    int64_t previous = 0, current = 1;
    for (int i = 1; i <= (n-1)/2; ++i) {
        int64_t next = 2*(d-t)*current - d*d*previous;
        previous = current;
        current = next;
    }
    return current + (n % 2 ? d*previous : 0);
}

static void enclose(Graph *g, int barbell)
{
    g->grid = 120;
    for (int t = 1; t <= 2*g->grid; ++t) {
        int64_t p = polynomial(g->n, t, g->grid, barbell);
        if (p <= 0) {
            g->low = t - (p < 0);
            g->high = t;
            return;
        }
    }
}

/* No input bytes select array bounds or supply edges. Use the known cut
   ratios here, then test every admissible cut against them in the verifier. */
Graph graph_at(int index)
{
    Graph g = { .numerator = 1 };
    if (index < 10) {
        g.n = index == 9 ? 16 : index + 2;
        clique(&g, 0, g.n);
        g.numerator = (g.n + 1) / 2;
        g.denominator = g.n - 1;
        g.grid = g.n - 1;
        g.low = g.high = g.n;
    } else if (index < 21) {
        g.n = index == 20 ? 16 : index - 7;
        for (int i = 0; i < g.n; ++i)
            edge(&g, i, (i + 1) % g.n);
        g.denominator = g.n / 2;
        enclose(&g, 0);
    } else if (index < 27) {
        int m = index == 26 ? 8 : index - 19;
        g.n = 2 * m;
        clique(&g, 0, m);
        clique(&g, m, m);
        edge(&g, m - 1, m);
        g.denominator = m * (m - 1) + 1;
        enclose(&g, 1);
    } else if (index < 31) {
        g.denominator = index - 26;
        g.n = 1 << g.denominator;
        g.grid = g.denominator;
        g.low = g.high = 2;
        for (int i = 0; i < g.n; ++i)
            for (int b = 1; b < g.n; b *= 2)
                if ((i & b) == 0)
                    edge(&g, i, i + b);
    } else {
        g.n = 10;
        g.denominator = 3;
        g.grid = 3;
        g.low = g.high = 2;
        for (int i = 0; i < 5; ++i) {
            edge(&g, i, (i + 1) % 5);
            edge(&g, 5 + i, 5 + (i + 2) % 5);
            edge(&g, i, 5 + i);
        }
    }
    for (int d = g.n; d > 1; --d) {
        if (g.numerator % d == 0 && g.denominator % d == 0) {
            g.numerator /= d;
            g.denominator /= d;
            break;
        }
    }
    for (int i = 0; i < g.n; ++i)
        g.second += (i + 1) * (i + 1) * g.degree[i];
    return g;
}
