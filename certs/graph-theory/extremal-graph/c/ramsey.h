#ifndef RAMSEY_H
#define RAMSEY_H

/* Fixed sizes. All masks use at most 18 bits, all counts fit in 32 bits. */
typedef struct {
    unsigned n;
    unsigned adj[17];
} RmGraph;

static unsigned rm_choose(unsigned n, unsigned k) {
    unsigned a = 1;
    for (unsigned i = 1; i <= k; ++i)
        a = a * (n + 1 - i) / i;
    return a;
}

static unsigned rm_size(unsigned set) {
    unsigned size = 0;
    for (; set; set &= set - 1) ++size;
    return size;
}

static unsigned rm_first(unsigned set) {
    require(set != 0, "empty vertex selection");
    unsigned i = 0;
    while ((set & 1) == 0) {
        set >>= 1;
        ++i;
    }
    return i;
}

/* Next larger mask of equal population, for nonempty subsets. */
static unsigned rm_next(unsigned set) {
    unsigned last = set & (~set + 1u);
    unsigned carry = set + last;
    return carry | (((set ^ carry) >> 2) / last);
}

static bool rm_clique(const RmGraph *g, unsigned set, unsigned red) {
    while (set) {
        unsigned i = rm_first(set);
        set &= set - 1;
        if ((g->adj[i] & set) != (red ? set : 0)) return false;
    }
    return true;
}

static void rm_check_graph(const RmGraph *g) {
    for (unsigned i = 0; i < g->n; ++i) {
        require(!(g->adj[i] >> g->n) && !(g->adj[i] & (1u << i)), "bad adjacency mask");
        for (unsigned j = 0; j < i; ++j)
            require(((g->adj[i] >> j) & 1) == ((g->adj[j] >> i) & 1), "directed edge");
    }
}

static void rm_flip(RmGraph *g, unsigned i, unsigned j) {
    g->adj[i] ^= 1u << j;
    g->adj[j] ^= 1u << i;
}

static void rm_recolour(RmGraph *g, unsigned s, unsigned t) {
    unsigned n = g->n;
    for (unsigned d = 1; d <= n / 2; ++d) {
        unsigned colour = 1 - ((g->adj[0] >> d) & 1);
        unsigned k = colour ? s : t;
        unsigned hits = 0, example = 0;
        for (unsigned i = 0; i < (2 * d == n ? d : n); ++i) {
            unsigned j = (i + d) % n;
            rm_flip(g, i, j);
            unsigned count = 0;
            for (unsigned m = (1u << k) - 1; m < (1u << n); m = rm_next(m)) {
                if (!rm_clique(g, m, colour)) continue;
                require((m & (1u << i)) && (m & (1u << j)), "flip missed the new clique");
                if (!i && !count) example = m;
                ++count;
            }
            if (i == 0) hits = count;
            require(count == hits, "inconsistent cyclic recolouring");
            rm_flip(g, i, j);
        }
        require(hits == (n == 17 ? 3u : d == 4 ? 0u : d == 3 ? 2u : 1u),
                "unexpected recolouring count");
        start("ramsey-flip");
        field(n); field(d); field(colour); field(hits); field(example);
        finish();
    }
}

static void rm_paley_map(const RmGraph *g) {
    unsigned seen = 0, map[17];
    start("paley-map");
    for (unsigned i = 0; i < 17; ++i) {
        map[i] = (unsigned)field(3 * i % 17);
        seen |= 1u << map[i];
    }
    finish();
    require(seen == (1u << 17) - 1, "Paley permutation failed");
    for (unsigned i = 0; i < 17; ++i) {
        unsigned image = 0;
        for (unsigned m = g->adj[i]; m; m &= m - 1)
            image |= 1u << map[rm_first(m)];
        require(image == (seen ^ g->adj[map[i]] ^ (1u << map[i])),
                "Paley neighbourhood complement failed");
    }
}

static bool rm_contains_triangle(unsigned set, const unsigned *triangles, unsigned size) {
    for (unsigned i = 0; i < size; ++i)
        if ((set & triangles[i]) == triangles[i]) return true;
    return false;
}

static void rm_extend(const RmGraph *g) {
    unsigned tri[2][680], counts[2] = {0}, outcomes[4] = {0};
    unsigned total = 1u << 17;
    for (unsigned m = 7; m < total; m = rm_next(m))
        for (unsigned c = 0; c < 2; ++c)
            if (rm_clique(g, m, c)) tri[c][counts[c]++] = m;
    require(counts[0] == 68 && counts[1] == 68, "Paley triangle census");
    for (unsigned red = 0; red < total; ++red) {
        unsigned blue = (total - 1) ^ red;
        unsigned r = rm_contains_triangle(red, tri[1], counts[1]);
        unsigned b = rm_contains_triangle(blue, tri[0], counts[0]);
        ++outcomes[r + 2 * b];
    }
    require(!outcomes[0], "extension escaped both colours");
    start("ramsey-extend");
    field(18); field(counts[1]); field(counts[0]);
    field(outcomes[1]); field(outcomes[2]); field(outcomes[3]);
    field(total | tri[1][0]); field(total | tri[0][0]);
    finish();
}

static bool rm_edge(unsigned n, unsigned d) {
    /* d is the absolute difference. Fold it about the cycle midpoint. */
    unsigned a = d <= n - d ? d : n - d;
    switch (n) {
    case 5: return a == 1;
    case 8: return a == 1 || a == 4;
    case 13: return a == 1 || a == 5;
    default: {
        bool residue = false;
        for (unsigned x = 1; x < 17; ++x)
            residue |= x * x % 17 == d;
        require(residue == (a == 1 || a == 2 || a == 4 || a == 8),
                "Paley residue list");
        return residue;
    }
    }
}

static void rm_lower(unsigned n, unsigned s, unsigned t, unsigned degree) {
    RmGraph g = {n, {0}};
    start("ramsey");
    field(n); field(s); field(t); field(degree);
    field(rm_choose(n, s)); field(rm_choose(n, t)); field(0); field(0);
    for (unsigned i = 0; i < n; ++i) {
        unsigned row = 0;
        for (unsigned j = 0; j < n; ++j)
            if (rm_edge(n, i > j ? i - j : j - i)) row |= 1u << j;
        g.adj[i] = (unsigned)field(row);
        require(rm_size(g.adj[i]) == degree, "wrong Ramsey degree");
    }
    finish();
    rm_check_graph(&g);
    for (unsigned c = 0; c < 2; ++c) {
        unsigned k = c ? s : t, tried = 0;
        for (unsigned m = (1u << k) - 1; m < (1u << n); m = rm_next(m)) {
            ++tried;
            require(!rm_clique(&g, m, c), "monochromatic clique");
        }
        require(tried == rm_choose(n, k), "incomplete clique scan");
    }
    if (n == 17) rm_paley_map(&g);
    if (n == 8 || n == 17) rm_recolour(&g, s, t);
    if (n == 17) rm_extend(&g);
}

static void rm_upper(const unsigned lower[6][6]) {
    unsigned bound[6][6] = {{0}};
    for (unsigned t = 3; t <= 5; ++t) {
        start("ramsey-base");
        field(2); field(t); field(t); field(rm_choose(t, 2));
        finish();
        bound[2][t] = bound[t][2] = t;
    }
    for (unsigned s = 3; s <= 4; ++s) {
        for (unsigned t = s; t <= (s == 3 ? 5u : 4u); ++t) {
            unsigned a = bound[s-1][t], b = bound[s][t-1];
            require(a && b, "missing Ramsey premise");
            unsigned parity = ((a | b) & 1) == 0;
            unsigned n = a + b - parity;
            unsigned forced = 0, degree_sum = 0;
            for (unsigned red = 0; red < n; ++red) {
                unsigned blue = n - 1 - red;
                if (red >= a || blue >= b) continue;
                require(red == a - 1 && blue == b - 1, "unresolved degree split");
                degree_sum = n * red;
                ++forced;
            }
            require(forced == parity && (!forced || (degree_sum & 1)),
                    "Ramsey handshake obstruction");
            require(n == lower[s][t], "lower and upper bounds differ");
            start("ramsey-step");
            field(s); field(t); field(a); field(b); field(n); field(parity); field(degree_sum);
            finish();
            bound[s][t] = bound[t][s] = n;
        }
    }
}

/* Polynomial interpolation with independent, bounded evaluation grids. */
static void rm_identities(void) {
    i128 weights[4];
    start("turan-degree");
    for (unsigned i = 0; i < 4; ++i) {
        weights[i] = field(1);
        require(weights[i] >= 0, "negative degree weight");
    }
    finish();
    for (int p = 2; p <= 5; ++p)
        for (int z = 1; z <= 2; ++z)
            for (int w = 0; w <= 2; w += 2)
                for (int h = 0; h <= 1; ++h) {
                    int r = p + w, n = p + z;
                    int sum = p * (p - 1) + z * (p - 1) - h;
                    i128 gap = add(mul(w, add(mul(weights[0], p), mul(weights[1], z))),
                                   mul(h, add(mul(weights[2], p), mul(weights[3], w))));
                    require(gap == p * n * (r - 1) - r * sum, "degree averaging polynomial");
                }

    start("turan-difference");
    i128 leading = field(1), correction = field(-1);
    finish();
    for (int q = 1; q <= 3; ++q)
        for (int r = 5; r <= 8; ++r)
            for (int b = 3; b <= 5; ++b) {
                int n = q * r + b;
                i128 first = mul(leading, (r - 1) * (2 * n - 1));
                i128 second = mul(correction, r + 1 - 2 * b);
                require(add(first, second) == 2 * r * (n - 1 - q),
                        "balanced partition polynomial");
            }
}

/* Index every candidate clique by its sole missing edge, when there is one. */
static void rm_turan(unsigned n, unsigned r) {
    unsigned sizes[5] = {0}, m = 0, expected = 0, missing = 0;
    RmGraph g = {n, {0}};
    for (unsigned i = 0; i < n; ++i) ++sizes[i % r];
    for (unsigned i = 0; i < r; ++i) {
        require(sizes[i] == n / r + (i < n % r), "unbalanced partition");
        unsigned product = 1;
        for (unsigned j = 0; j < r; ++j)
            if (j != i) product *= sizes[j];
        unsigned pairs = sizes[i] * (sizes[i] - 1) / 2;
        expected += product * pairs;
        missing += pairs;
    }
    m = rm_choose(n, 2) - missing;
    unsigned b = n % r;
    require(2 * r * m + b * (r - b) == (r - 1) * n * n, "Turán edge formula");
    start("turan");
    field(n); field(r); field(m); field(rm_choose(n, r + 1));
    field(0); field(missing); field(expected);
    for (unsigned i = 0; i < n; ++i) {
        unsigned row = 0;
        for (unsigned j = 0; j < n; ++j)
            if (i % r != j % r) row |= 1u << j;
        g.adj[i] = (unsigned)field(row);
    }
    finish();
    rm_check_graph(&g);

    unsigned ways[15][15] = {{0}}, example[15][15] = {{0}};
    unsigned scanned = 0;
    for (unsigned set = (1u << (r + 1)) - 1; set < (1u << n); set = rm_next(set)) {
        unsigned absent = 0, x = 0, y = 0;
        ++scanned;
        for (unsigned rest = set; rest && absent < 2; ) {
            unsigned i = rm_first(rest);
            rest &= rest - 1;
            unsigned absent_here = rest & ~g.adj[i];
            if (absent_here) {
                absent += rm_size(absent_here);
                x = i;
                y = rm_first(absent_here);
            }
        }
        require(absent != 0, "forbidden Turán clique");
        if (absent == 1) {
            ++ways[x][y];
            example[x][y] = set;
        }
    }
    require(scanned == rm_choose(n, r + 1), "incomplete Turán scan");
    unsigned pairs = 0, total = 0;
    for (unsigned i = 0; i < n; ++i)
        for (unsigned j = i + 1; j < n; ++j) {
            if (g.adj[i] & (1u << j)) continue;
            unsigned need = 1;
            for (unsigned k = 0; k < r; ++k)
                if (k != i % r) need *= sizes[k];
            require(ways[i][j] == need && need > 0, "Turán saturation count");
            rm_flip(&g, i, j);
            require(rm_clique(&g, example[i][j], 1), "failed saturation witness");
            rm_flip(&g, i, j);
            ++pairs;
            total += ways[i][j];
        }
    require(pairs == missing && total == expected, "Turán saturation totals");
}

static void verify_ramsey(void) {
    static const unsigned specs[][4] = {
        {5, 3, 3, 2}, {8, 3, 4, 3}, {13, 3, 5, 4}, {17, 4, 4, 8}
    };
    unsigned lower[6][6] = {{0}};
    for (unsigned i = 0; i < 4; ++i) {
        const unsigned *spec = specs[i];
        rm_lower(spec[0], spec[1], spec[2], spec[3]);
        lower[spec[1]][spec[2]] = spec[0] + 1;
    }
    rm_upper(lower);
    rm_identities();
    for (unsigned n = 6; n <= 15; ++n)
        for (unsigned r = 2; r <= 5; ++r)
            rm_turan(n, r);
}

#endif
