/* Independent polynomial paths on at most 14 elements. Coefficient sums
   are bounded by 2^14. All specialization arguments here are small. */
enum { TP_N = 14, TP_CAP = 32 };
typedef struct { int c[TP_N+1][TP_N+1]; } tp_poly;
typedef struct {
    char name[40];
    int n, rank[1<<TP_N];
    tp_poly poly;
} tp_entry;
static tp_entry tp_data[TP_CAP];
static int tp_size;

static void register_matroid(const char *name, int n, const int *ranks) {
    require(n >= 0 && n <= TP_N && tp_size < TP_CAP, "catalogue bounds");
    tp_entry *t = &tp_data[tp_size++];
    require(strlen(name) < sizeof t->name, "matroid name");
    strcpy(t->name, name);
    t->n = n;
    memcpy(t->rank, ranks, (1<<n)*sizeof(int));
}

static tp_entry *tp_find(const char *key) {
    for (int k = 0; k < tp_size; ++k)
        if (!strcmp(key, tp_data[k].name)) return &tp_data[k];
    require(0, "missing matroid");
    return NULL;
}

/* Work on an interval [low, high]. Contracted elements are in low.
   The pending monomial x^i y^j is paid out only at the leaves. */
static void tp_interval(const int *r, int low, int high, int i, int j, tp_poly *p) {
    if (low == high) {
        ++p->c[i][j];
        return;
    }
    int diff = low ^ high, e = diff & -diff;
    if (r[low|e] == r[low])
        tp_interval(r, low, high^e, i, j+1, p);
    else if (r[high^e] < r[high])
        tp_interval(r, low|e, high, i+1, j, p);
    else {
        tp_interval(r, low, high^e, i, j, p);
        tp_interval(r, low|e, high, i, j, p);
    }
}

/* Use the reverse ordering. Test closure to find active elements,
   without forming any minor or consulting deletion-contraction. */
static int tp_activity(const int *r, int n, tp_poly *p) {
    int full = (1<<n)-1, total = 0, k = r[full];
    for (int b = 0; b <= full; ++b) {
        if (r[b] != k) continue;
        int size = 0;
        for (int bits = b; bits; bits &= bits - 1) ++size;
        if (size != k) continue;
        int in = 0, out = 0;
        for (int e = 1; e <= full; e *= 2) {
            int active = 1;
            if (b & e) {
                /* No earlier outside element can extend B-e. */
                for (int f = 2*e; f <= full; f *= 2)
                    if (!(f & b) && r[(b^e)|f] == k) active = 0;
                in += active;
            } else {
                /* The fundamental circuit avoids earlier elements
                   iff e is spanned by the later part of the basis. */
                int later = b & (e-1);
                out += r[later|e] == r[later];
            }
        }
        ++p->c[in][out];
        ++total;
    }
    return total;
}

static long long tp_eval(const tp_poly *p, int x, int y) {
    long long total = 0;
    for (int i = TP_N; i >= 0; --i) {
        long long row = 0;
        for (int j = TP_N; j >= 0; --j) row = row*y + p->c[i][j];
        total = total*x + row;
    }
    return total;
}

static tp_poly tp_compute(const int *r, int n) {
    tp_poly polynomial = {0}, activity = {0};
    tp_interval(r, 0, (1<<n)-1, 0, 0, &polynomial);
    int bases = tp_activity(r, n, &activity);
    for (int i = 0; i <= n; ++i)
        for (int j = 0; j <= n; ++j)
            require(polynomial.c[i][j] >= 0 && polynomial.c[i][j] == activity.c[i][j],
                    "Tutte activities");
    require(tp_eval(&polynomial,1,1) == bases &&
            tp_eval(&polynomial,2,2) == (1<<n), "Tutte normalization");
    return polynomial;
}

static void tp_emit(const char *name, const tp_poly *p) {
    int terms = 0;
    for (int i = 0; i <= TP_N; ++i)
        for (int j = 0; j <= TP_N; ++j) terms += p->c[i][j] != 0;
    start("tutte.%s", name);
    num(terms);
    for (int i = 0; i <= TP_N; ++i)
        for (int j = 0; j <= TP_N; ++j)
            if (p->c[i][j]) { num(i); num(j); num(p->c[i][j]); }
    end();
    start("values.%s", name);
    num(tp_eval(p,1,1)); num(tp_eval(p,2,0)); num(tp_eval(p,0,2)); num(tp_eval(p,2,2));
    end();
}

static void tp_structure(void) {
    const char *pairs[][2] = {
        {"U25","U35"}, {"F7","F7dual"}, {"F7m","F7mdual"}, {"K33","K33dual"}
    };
    for (int h = 0; h < 4; ++h) {
        const tp_poly *a = &tp_find(pairs[h][0])->poly, *b = &tp_find(pairs[h][1])->poly;
        for (int i = 0; i <= TP_N; ++i)
            for (int j = 0; j <= TP_N; ++j)
                require(a->c[i][j] == b->c[j][i], "Tutte duality");
    }
    const tp_poly *a = &tp_find("F7")->poly, *b = &tp_find("F7m")->poly;
    const tp_poly *s = &tp_find("sum")->poly;
    for (int i = 0; i <= TP_N; ++i)
        for (int j = 0; j <= TP_N; ++j) {
            int coefficient = 0;
            for (int k = 0; k <= i; ++k)
                for (int l = 0; l <= j; ++l)
                    coefficient += a->c[k][l]*b->c[i-k][j-l];
            require(coefficient == s->c[i][j], "Tutte direct sum");
        }
}

/* Compare degree + 1 consecutive evaluations with direct counts, starting
   at zero for colors and one for flows. Use Horner substitution. */
static long long tp_value(const int *c, int d, int z) {
    long long a = 0;
    for (int i = d; i >= 0; --i) a = a*z + c[i];
    return a;
}

static void tp_univariate(const tp_poly *p, int d, int flow, int *out) {
    int offset = !flow;
    for (int j = d-offset; j >= 0; --j) {
        for (int l = d; l > offset; --l) out[l] -= out[l-1];
        out[offset] += flow ? p->c[0][j] : p->c[j][0];
    }
    if ((d-offset)%2) for (int i = 0; i <= d; ++i) out[i] = -out[i];
}

typedef struct { int v, m, u[10], w[10]; } tp_graph;

static int tp_color(const tp_graph *g, int k, int at, int *colors) {
    if (at == g->v) return 1;
    int forbidden = 0, total = 0;
    for (int e = 0; e < g->m; ++e)
        if (g->w[e] == at) forbidden |= 1<<colors[g->u[e]];
    for (int c = 0; c < k; ++c) if (!(forbidden & (1<<c))) {
        colors[at] = c;
        total += tp_color(g, k, at+1, colors);
    }
    return total;
}

/* For each non-root vertex, the first edge down to a lower label
   is a parent edge. Assign chord values freely in Z/k, then conservation
   forces the unique value on each parent edge, from leaves to root. */
static int tp_flows(const tp_graph *g, int k) {
    int tree = 0, parent[6] = {0}, total = 0, limit = 1;
    for (int v = 1; v < g->v; ++v) {
        int e = 0;
        while (e < g->m && g->w[e] != v) ++e;
        require(e < g->m, "no descending tree");
        tree |= 1<<e;
        parent[v] = g->u[e];
    }
    for (int j = g->v - 1; j < g->m; ++j) limit *= k-1;
    for (int id = 0; id < limit; ++id) {
        int net[6] = {0}, rest = id, good = 1;
        for (int e = 0; e < g->m; ++e) if (!(tree & (1<<e))) {
            int val = 1 + rest%(k-1);
            rest /= k-1;
            net[g->u[e]] -= val;
            net[g->w[e]] += val;
        }
        for (int v = g->v-1; v > 0; --v) {
            if (net[v]%k == 0) good = 0;
            net[parent[v]] += net[v];
        }
        total += good;
    }
    return total;
}

static void tp_graph_check(const char *name, tp_graph g) {
    const tp_poly *p = &tp_find(name)->poly;
    int trees = 0, acyclic = 0;
    for (int mask = 0; mask < (1<<g.m); ++mask) {
        int adj[6] = {0}, reach = 1, count = 0;
        for (int e = 0; e < g.m; ++e) {
            int a = g.u[e], b = g.w[e];
            if (mask & (1<<e)) { adj[a] |= 1<<b; ++count; }
            else adj[b] |= 1<<a;
        }
        for (int j = 0; j < g.v; ++j)
            for (int i = 0; i < g.v; ++i)
                if (adj[i] & (1<<j)) adj[i] |= adj[j];
        int cycle = 0;
        for (int i = 0; i < g.v; ++i) cycle |= adj[i] & (1<<i);
        acyclic += !cycle;
        if (count != g.v-1) continue;
        for (int j = 1; j < g.v; ++j)
            for (int e = 0; e < g.m; ++e) if (mask & (1<<e)) {
                int pair = (1<<g.u[e]) | (1<<g.w[e]);
                if (reach & pair) reach |= pair;
            }
        trees += reach == (1<<g.v)-1;
    }
    require(trees == tp_eval(p,1,1) && acyclic == tp_eval(p,2,0), "graphic counts");
    start("graph.%s", name); num(g.v); num(g.m); num(trees); num(acyclic); end();
    int c[8] = {0}, flow[8] = {0}, color[6], h = g.m-g.v+1;
    tp_univariate(p,g.v,0,c);
    tp_univariate(p,h,1,flow);
    for (int k = 0; k <= g.v; ++k)
        require(tp_color(&g,k,0,color) == tp_value(c,g.v,k), "chromatic evaluation");
    for (int k = 1; k <= h+1; ++k)
        require(tp_flows(&g,k) == tp_value(flow,h,k), "flow evaluation");
    start("chromatic.%s", name);
    for (int j = 0; j <= g.v; ++j) num(c[j]);
    end();
    start("flow.%s", name);
    for (int j = 0; j <= h; ++j) num(flow[j]);
    end();
}

static void tp_graphs(void) {
    for (int v = 3; v <= 5; ++v) {
        tp_graph g = {.v = v};
        for (int i = 0; i < v; ++i)
            for (int j = i+1; j < v; ++j) {
                g.u[g.m] = i;
                g.w[g.m++] = j;
            }
        tp_graph_check(v == 3 ? "K3" : v == 4 ? "K4" : "K5",g);
    }
    /* Interleave left and right vertices so every vertex has a lower neighbor. */
    tp_graph_check("K33",(tp_graph){6,9,{0,0,0,1,1,2,2,3,4},{1,3,5,2,4,3,5,4,5}});
    tp_graph_check("figure8",(tp_graph){3,4,{0,0,0,1},{1,1,2,2}});
}

static void tp_codes(void) {
    for (int dual = 0; dual <= 1; ++dual) {
        int histogram[8] = {0};
        const char *key = dual ? "F7dual" : "F7";
        int rank = dual ? 4 : 3;
        const tp_poly *p = &tp_find(key)->poly;
        for (int word = 0; word < 128; ++word) {
            int syndrome = 0, weight = 0, consistent = 1;
            for (int i = 1; i <= 7; ++i) {
                int bit = (word>>(i-1))&1;
                if (bit) { syndrome ^= i; ++weight; }
                int dot = 0;
                for (int b = 1; b <= 4; b *= 2)
                    if (b & i) dot ^= (word>>(b-1))&1;
                if (dot != bit) consistent = 0;
            }
            if (dual ? !syndrome : consistent) ++histogram[weight];
        }
        /* Expand Greene's formula one linear factor at a time. */
        int via[8] = {0};
        for (int i = 0; i <= rank; ++i)
            for (int j = 0; j <= 7-rank; ++j) {
                int tmp[8] = {0};
                tmp[7-rank-j] = p->c[i][j];
                for (int k = 0; k < rank; ++k)
                    for (int z = 7; z >= 1; --z)
                        tmp[z] += (k < i ? 1 : -1)*tmp[z-1];
                for (int z = 0; z <= 7; ++z) via[z] += tmp[z];
            }
        start("weight.%s", key);
        for (int z = 0; z <= 7; ++z) {
            require(via[z] == histogram[z], "Greene identity");
            num(histogram[z]);
        }
        end();
    }
}

/* Corner pairings are specified directly as a matching of 4m ends.
   Trace the oriented component once, then count smoothing components
   independently by merging labels. */
static void tp_knot(const char *key, int m, const int *arc) {
    int entry[16] = {0}, here = 0, w = 0, visits = 0;
    do {
        require(!entry[here] && !entry[here^2], "repeated knot strand");
        entry[here] = 1;
        ++visits;
        here = arc[here^2];
    } while (here);
    require(visits == 2*m, "not a knot");
    for (int i = 0; i < 4*m; i += 4) w += entry[i] == entry[i+1] ? 1 : -1;
    int bracket[65] = {0}, from_graph[65] = {0};
    for (int s = 0; s < 1<<m; ++s) {
        int id[16], power = -3*w, circles = 2*m;
        for (int i = 0; i < 4*m; ++i) id[i] = i < arc[i] ? i : arc[i];
        for (int e = 0; e < m; ++e) {
            int a = (s>>e)&1;
            power += 2*a-1;
            for (int side = 0; side <= 2; side += 2) {
                int u = id[4*e+side], v = id[4*e+(side^(a ? 3 : 1))];
                if (u == v) continue;
                --circles;
                for (int i = 0; i < 4*m; ++i) if (id[i] == v) id[i] = u;
            }
        }
        /* Choose a summand of -A^2-A^-2 for every extra circle. */
        require(circles >= 1, "empty smoothing");
        for (int bits = 0; bits < (1<<(circles-1)); ++bits) {
            int degree = power;
            for (int q = 0; q < circles-1; ++q) degree += (bits>>q)&1 ? 2 : -2;
            require(-32 <= degree && degree <= 32, "state degree");
            bracket[32+degree] += (circles-1+w)%2 ? -1 : 1;
        }
    }
    const tp_entry *t = tp_find(key);
    int r = t->rank[(1<<m)-1];
    for (int i = 0; i <= r; ++i)
        for (int j = 0; j <= m-r; ++j) {
            int degree = 2*r - m - 3*w + 4*(j-i);
            require(-32 <= degree && degree <= 32, "Tait degree");
            from_graph[32+degree] += ((w+i+j)%2 ? -1 : 1)*t->poly.c[i][j];
        }
    int terms = 0;
    for (int i = 0; i <= 64; ++i) {
        require(bracket[i] == from_graph[i] && (!bracket[i] || !(i%4)), "Jones state sum");
        terms += bracket[i] != 0;
    }
    start("jones.%s",key); num(w); num(terms);
    for (int i = 64; i >= 0; i -= 4)
        if (bracket[i]) { num((32-i)/4); num(bracket[i]); }
    end();
}

static void relax_certify(void);

static void tp_certify(void) {
    for (int k = 0; k < tp_size; ++k) {
        tp_entry *t = &tp_data[k];
        t->poly = tp_compute(t->rank, t->n);
        tp_emit(t->name, &t->poly);
    }
    tp_structure();
    tp_graphs();
    relax_certify();
    tp_codes();
    const int trefoil[] = {5,4,9,8,1,0,11,10,3,2,7,6};
    const int figure[] = {9,4,7,12,1,8,13,2,5,0,15,14,3,6,11,10};
    tp_knot("K3",3,trefoil);
    tp_knot("figure8",4,figure);
}
