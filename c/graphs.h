/* A graph has one parent mask per node. No bit index exceeds 15. */
enum { GRAPH_N = 16 };

typedef struct {
    unsigned moral, up, down;
} GraphReach;

/* Each family inside the ancestral graph is a clique after moralization.
   Flood whole cliques, excluding observed vertices from the flood. */
static unsigned graph_moral(int n, const unsigned *p, unsigned x, unsigned y, unsigned z) {
    unsigned ancestors = x | y | z, previous;
    do {
        previous = ancestors;
        for (int v = 0; v < n; ++v)
            if (ancestors & (1u << v)) ancestors |= p[v];
    } while (previous != ancestors);

    unsigned seen = x;
    do {
        previous = seen;
        for (int v = 0; v < n; ++v) {
            unsigned child = 1u << v;
            unsigned family = child | p[v];
            if ((ancestors & child) && (seen & family)) seen |= family & ~z;
        }
    } while (previous != seen);
    return seen;
}

/* Compute the least fixed point of Bayes-ball transitions. An observation
   reflects a downward arrival upward, including at an observed descendant. */
static GraphReach graph_exhaust(int n, const unsigned *p, unsigned x, unsigned y, unsigned z) {
    require(n > 0 && n <= GRAPH_N, "graph size");
    unsigned all = (1u << n) - 1;
    require(x && y && !(x & y) && !((x | y) & z) && !((x | y | z) & ~all),
            "graph query");
    unsigned ordered = 0, previous;
    do {
        previous = ordered;
        for (int v = 0; v < n; ++v)
            if (!(p[v] & ~ordered)) ordered |= 1u << v;
    } while (previous != ordered);
    require(ordered == all, "missing parent or cycle");

    unsigned up = x, down = 0;
    for (;;) {
        unsigned next_up = up, next_down = down;
        unsigned to_parents = (up & ~z) | (down & z);
        unsigned to_children = (up | down) & ~z;
        for (int v = 0; v < n; ++v) {
            if ((1u << v) & to_parents) next_up |= p[v];
            if (p[v] & to_children) next_down |= 1u << v;
        }
        if (next_up == up && next_down == down) break;
        up = next_up;
        down = next_down;
    }
    unsigned moral = graph_moral(n, p, x, y, z);
    require(((moral & y) == 0) == (((up | down) & y) == 0),
            "Bayes ball disagrees with moralization");
    return (GraphReach){moral, up, down};
}

static bool separated(int n, const unsigned *parents, unsigned x, unsigned y, unsigned z) {
    return !(graph_exhaust(n, parents, x, y, z).moral & y);
}

typedef struct {
    const char *name;
    int n;
    unsigned p[GRAPH_N], x, y, z;
    const char *claim;
} GraphCase;

/* Explicit post-surgery parent lists. The verifier accepts any valid
   ordering and path witnesses for the statement bound to each label. */
static const GraphCase graph_cases[] = {
    {"cycle_loop", 1, {1}, 0, 0, 0, "CYCLE"},
    {"cycle_triangle", 3, {4,1,2}, 0, 0, 0, "CYCLE"},
    {"chain_open", 3, {0,1,2}, 1, 4, 0, "OPEN"},
    {"chain_blocked", 3, {0,1,2}, 1, 4, 2, "SEP"},
    {"fork_open", 3, {0,1,1}, 2, 4, 0, "OPEN"},
    {"fork_blocked", 3, {0,1,1}, 2, 4, 1, "SEP"},
    {"collider_closed", 3, {0,0,3}, 1, 2, 0, "SEP"},
    {"collider_open", 3, {0,0,3}, 1, 2, 4, "OPEN"},
    {"collider_descendant", 4, {0,0,3,4}, 1, 2, 8, "OPEN"},
    {"simpson_crude", 3, {0,1,1}, 2, 4, 0, "OPEN"},
    {"simpson_adjusted", 3, {0,1,1}, 2, 4, 1, "SEP"},
    {"mbias_empty", 5, {0,0,1,3,2}, 4, 16, 0, "SEP"},
    {"mbias_adjusted", 5, {0,0,1,3,2}, 4, 16, 8, "OPEN"},
    {"front_confounding", 4, {0,1,0,5}, 2, 8, 0, "OPEN"},
    {"front_r1", 4, {0,0,2,5}, 8, 2, 4, "SEP"},
    {"front_r2_x", 4, {0,1,0,5}, 4, 2, 0, "SEP"},
    {"front_r2_xm", 4, {0,0,2,1}, 8, 4, 2, "SEP"},
    {"front_r3_x", 4, {0,0,0,5}, 8, 2, 4, "SEP"},
    {"front_r3_m", 4, {0,1,0,5}, 2, 4, 0, "SEP"},
    {"front_r2_m", 4, {0,1,2,1}, 8, 4, 2, "SEP"},
    {"napkin_adjust", 6, {0,0,3,4,1,18}, 48, 8, 4, "SEP"},
    {"napkin_exchange", 6, {0,0,3,0,9,2}, 32, 16, 8, "SEP"},
    {"napkin_delete", 6, {0,0,3,0,0,18}, 32, 8, 16, "SEP"},
    {"sets_closed", 10, {128,5,0,20,256,2,8,0,0,32}, 129, 272, 512, "SEP"},
    {"sets_open", 10, {128,5,0,20,256,2,8,0,0,32}, 129, 272, 576, "OPEN"},
};

typedef struct {
    int len, v[GRAPH_N];
} GraphPath;

static GraphPath graph_path(Reader *r, int n) {
    GraphPath path = {number(r, n), {0}};
    require(path.len > 0, "empty path");
    unsigned used = 0;
    for (int i = 0; i < path.len; ++i) {
        path.v[i] = number(r, n - 1);
        unsigned bit = 1u << path.v[i];
        require(!(used & bit), "repeated path vertex");
        used |= bit;
    }
    return path;
}

static void graph_active(Reader *r, const GraphCase *g) {
    GraphPath trail = graph_path(r, g->n);
    require((g->x & (1u << trail.v[0])) && (g->y & (1u << trail.v[trail.len-1])),
            "trail endpoints");
    bool forward = false;
    for (int i = 1; i < trail.len; ++i) {
        int a = trail.v[i-1], b = trail.v[i];
        bool backward = (g->p[a] & (1u << b)) != 0;
        bool next_forward = (g->p[b] & (1u << a)) != 0;
        require(backward || next_forward, "absent trail edge");
        if (i > 1 && forward && backward) {
            GraphPath witness = graph_path(r, g->n);
            require(witness.v[0] == a && (g->z & (1u << witness.v[witness.len-1])),
                    "collider path endpoints");
            for (int j = 1; j < witness.len; ++j)
                require(g->p[witness.v[j]] & (1u << witness.v[j-1]), "collider path edge");
        } else if (i > 1) {
            require(!(g->z & (1u << a)), "conditioned noncollider");
        }
        forward = next_forward;
    }
}

static void verify_graph(const char *name, Reader *r) {
    const GraphCase *g = NULL;
    for (size_t i = 0; i < sizeof graph_cases / sizeof *graph_cases; ++i)
        if (strcmp(name, graph_cases[i].name) == 0) g = graph_cases + i;
    require(g != NULL, "unknown graph");
    int n = number(r, GRAPH_N);
    require(n == g->n, "graph size mismatch");
    int limit = (1 << n) - 1;
    for (int i = 0; i < n; ++i)
        require((unsigned)number(r, limit) == g->p[i], "unexpected graph parents");

    const char *mode = take(r);
    if (strcmp(g->claim, "CYCLE") == 0) {
        require(strcmp(mode, "CYCLE") == 0, "expected cycle");
        GraphPath cycle = graph_path(r, n);
        for (int i = 0; i < cycle.len; ++i) {
            int next = cycle.v[(i + 1) % cycle.len];
            require(g->p[next] & (1u << cycle.v[i]), "missing cycle edge");
        }
        return;
    }
    require(strcmp(mode, "DAG") == 0, "expected DAG");
    int rank[GRAPH_N] = {0};
    for (int i = 1; i <= n; ++i) {
        int v = number(r, n - 1);
        require(rank[v] == 0, "repeated vertex in ordering");
        rank[v] = i;
    }
    for (int v = 0; v < n; ++v)
        for (int a = 0; a < n; ++a)
            if (g->p[v] & (1u << a)) require(rank[a] < rank[v], "invalid ordering");

    require((unsigned)number(r, limit) == g->x && (unsigned)number(r, limit) == g->y &&
            (unsigned)number(r, limit) == g->z && strcmp(take(r), g->claim) == 0,
            "unexpected graph query");
    GraphReach reached = graph_exhaust(n, g->p, g->x, g->y, g->z);
    if (strcmp(g->claim, "SEP") == 0) {
        require(!(reached.moral & g->y), "target reachable");
        require((unsigned)number(r, limit) == reached.moral &&
                (unsigned)number(r, limit) == reached.up &&
                (unsigned)number(r, limit) == reached.down, "incorrect reachable sets");
    } else {
        require(reached.moral & g->y, "target unreachable");
        graph_active(r, g);
    }
}
