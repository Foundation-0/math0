#include "core.h"

void verify_gb(const char *name);
void verify_elimination(const char *kind, const char *name);
void verify_plucker(const char *name);

static int named(const char *a, const char *b) { return !strcmp(a,b); }

static Poly **read_row(const char *tag, int size) {
    char **s = next(tag, size);
    Poly **p = alloc(sizeof(*p) * (size_t)size);
    for (int i = 0; i < size; i++) p[i] = poly(s[i]);
    return p;
}

static void inputs(Poly **f, int m) {
    Poly **row = read_row("system", m);
    for (int i = 0; i < m; i++) check(eq(f[i],row[i]), "wrong ideal generators");
}

static void identity(Poly **f, int m, Poly *target, int bound) {
    Poly **g = read_row("cof", m);
    Poly *sum = zero();
    int max_degree = -1;
    for (int i = 0; i < m; i++) {
        int d = degree(g[i]);
        if (d > max_degree) max_degree = d;
        sum = add(sum,mul(f[i],g[i]));
    }
    check(bound < 0 || max_degree == bound, "cofactor degree");
    check(eq(sum,target), "ideal identity");
}

/* A lookup in the functional on the quotient by x_i^k-1. */
static Rat moment(Poly *dual, const int *e) {
    int lo = 0, hi = dual->len;
    while (lo < hi) {
        int mid = lo + (hi-lo)/2;
        Term *t = &dual->t[mid];
        int c = cmp(t->e,e,0);
        if (!c) return t->c;
        if (c > 0) lo = mid+1;
        else hi = mid;
    }
    return rat(0,1);
}

/* Traverse all multipliers of total degree at most 'left'. */
static void test_moments(Poly *dual, int k, Poly **f, int m,
                         int *e, int start, int left) {
    int residue[MAXV];
    for (int i = n; i < m; i++) {
        Rat value = rat(0,1);
        for (int j = 0; j < f[i]->len; j++) {
            Term *t = &f[i]->t[j];
            for (int l = 0; l < n; l++) residue[l] = (e[l] + t->e[l]) % k;
            value = radd(value,rmul(t->c,moment(dual,residue)));
        }
        check(value.num == 0, "dual obstruction");
    }
    if (left) {
        for (int i = start; i < n; i++) {
            e[i]++;
            test_moments(dual,k,f,m,e,i,left-1);
            e[i]--;
        }
    }
}

static void colors(Poly **f, int m) {
    int color[MAXV];
    char **row = next("colors", n);
    for (int i = 0; i < n; i++) color[i] = nat(row[i],2);
    for (int j = 0; j < m; j++) {
        Rat a = rat(0,1), b = rat(0,1);
        for (int i = 0; i < f[j]->len; i++) {
            Term *t = &f[j]->t[i];
            int e = 0;
            for (int l = 0; l < n; l++) e += color[l]*t->e[l];
            switch (e % 3) {
                case 0: a = radd(a,t->c); break;
                case 1: b = radd(b,t->c); break;
                default: a = rsub(a,t->c); b = rsub(b,t->c);
            }
        }
        check(!a.num && !b.num, "color witness");
    }
}

typedef struct { int vertices, k, field, bound, edges; int pair[16][2]; } Graph;

static void edge(Graph *g, int a, int b) {
    check(g->edges < 16, "edge count");
    g->pair[g->edges][0] = a;
    g->pair[g->edges++][1] = b;
}

static void cycle(Graph *g, int size) {
    for (int i = 0; i < size; i++) edge(g,i,(i+1)%size);
}

static Graph graph_data(const char *name) {
    Graph g = {.k=3, .bound=4};
    if (named(name,"k4") || named(name,"k4_f2")) {
        g.vertices = 4;
        if (named(name,"k4_f2")) { g.field = 2; g.bound = 1; }
        for (int i = 0; i < 4; i++)
            for (int j = i+1; j < 4; j++) edge(&g,i,j);
    } else if (named(name,"w5")) {
        g.vertices = 6;
        cycle(&g,5);
        for (int i = 0; i < 5; i++) edge(&g,i,5);
    } else if (named(name,"moser")) {
        g.vertices = 7;
        for (int i = 1; i <= 4; i += 3) {
            edge(&g,0,i+1); edge(&g,0,i+2);
            edge(&g,i,i+1); edge(&g,i,i+2); edge(&g,i+1,i+2);
        }
        edge(&g,1,4);
    } else if (named(name,"c3") || named(name,"c5") || named(name,"c7")) {
        g.vertices = name[1]-'0';
        g.k = 2;
        g.bound = 1;
        cycle(&g,g.vertices);
    } else if (named(name,"c6")) {
        g.vertices = 6;
        g.bound = 0;
        cycle(&g,6);
    } else if (named(name,"k33")) {
        g.vertices = 6;
        g.bound = 0;
        for (int i = 0; i < 3; i++)
            for (int j = 3; j < 6; j++) edge(&g,i,j);
    } else {
        check(named(name,"petersen"),"unknown graph");
        g.vertices = 10;
        g.bound = 0;
        cycle(&g,5);
        for (int i = 0; i < 5; i++) edge(&g,i,i+5);
        for (int i = 0; i < 5; i++) edge(&g,i+5,(i+2)%5+5);
    }
    return g;
}

static void graph(const char *name) {
    Graph g = graph_data(name);
    check(n == g.vertices && prime == g.field, "graph ring");
    Poly *f[MAXV+16];
    int m = n + g.edges;
    for (int i = 0; i < n; i++) f[i] = sub(power(var(i),g.k),one());
    for (int i = 0; i < g.edges; i++) {
        Poly *x = var(g.pair[i][0]), *y = var(g.pair[i][1]);
        f[n+i] = g.k == 2 ? add(x,y) : add(mul(x,add(x,y)),mul(y,y));
    }
    inputs(f,m);
    if (!g.bound) {
        colors(f,m);
        return;
    }
    check(nat(next("degree",1)[0],4) == g.bound, "degree claim");
    identity(f,m,one(),g.bound);
    Poly *dual = poly(next("dual",1)[0]);
    for (int i = 0; i < dual->len; i++)
        for (int j = 0; j < n; j++)
            check(dual->t[i].e[j] < g.k, "dual monomial");
    int e[MAXV] = {0};
    check(req(moment(dual,e),rat(1,1)), "dual normalization");
    test_moments(dual,g.k,f,m,e,0,g.bound-1);
}

static void unit(const char *name) {
    int axis = named(name,"hyperbola_axis");
    check(!prime && n == (axis ? 2 : 3), "system ring");
    Poly *x = var(0), *y = var(1), *f[4];
    int m;
    if (axis) {
        m = 2;
        f[0] = sub(mul(x,y),one());
        f[1] = x;
    } else if (named(name,"circle_isotropic")) {
        m = 3;
        f[0] = sub(add(mul(x,x),mul(y,y)),one());
        f[1] = sub(x,mul(var(2),y));
        f[2] = add(power(var(2),2),one());
    } else if (named(name,"twisted_patch")) {
        m = 3;
        f[0] = sub(mul(x,y),one());
        f[1] = sub(var(2),mul(y,y));
        f[2] = var(2);
    } else if (named(name,"skew_conics")) {
        m = 4;
        f[0] = sub(y,power(x,2));
        f[1] = var(2);
        f[2] = sub(mul(x,y),one());
        f[3] = sub(add(var(2),x),add(y,one()));
    } else {
        check(named(name,"twisted_skew"), "unknown system");
        m = 4;
        f[0] = sub(y,mul(x,x));
        f[1] = sub(var(2),power(x,3));
        f[2] = sub(y,x);
        f[3] = sub(sub(var(2),x),one());
    }
    inputs(f,m);
    identity(f,m,one(),-1);
}

/* Substitute polynomials in t for x,y, retaining only the first m coefficients. */
static int jet_zero(Poly *p, Poly **images, int m) {
    Poly *sum = zero();
    for (int i = 0; i < p->len; i++) {
        Term *t = &p->t[i];
        Poly *term = mul(power(images[0],t->e[0]),power(images[1],t->e[1]));
        sum = add(sum,scale(term,t->c));
    }
    for (int i = 0; i < sum->len; i++)
        if (sum->t[i].e[0] < m) return 0;
    return 1;
}

static void radical(const char *name) {
    check(n == 2 && !prime && (named(name,"radical2") || named(name,"radical3")),
          "radical instance");
    int m = name[7]-'0';
    Poly *f[] = {sub(var(1),power(var(0),2)),power(var(0),m)};
    inputs(f,2);
    char **s = next("power",2);
    Poly *h = add(var(0),var(1));
    check(nat(s[0],3) == m && eq(h,poly(s[1])), "radical claim");
    identity(f,2,power(h,m),-1);
    Poly **images = read_row("jet",2);
    for (int i = 0; i < 2; i++)
        for (int j = 0; j < images[i]->len; j++) {
            int *e = images[i]->t[j].e;
            check(!e[1] && e[0] <= m, "univariate jet");
        }
    for (int i = 0; i < 2; i++) check(jet_zero(f[i],images,m), "jet on ideal");
    check(!jet_zero(power(h,m-1),images,m), "minimal exponent");
}

void verify_record(const char *kind, const char *name) {
    if (named(kind,"graph")) graph(name);
    else if (named(kind,"unit")) unit(name);
    else if (named(kind,"radical")) radical(name);
    else if (named(kind,"identity")) {
        int m = nat(next("size",1)[0],64);
        check(m > 0, "empty system");
        Poly **f = read_row("system",m);
        Poly *h = poly(next("target",1)[0]);
        identity(f,m,h,-1);
    } else if (named(kind,"gb")) verify_gb(name);
    else if (named(kind,"plucker")) verify_plucker(name);
    else if (named(kind,"res") || named(kind,"projective")) verify_elimination(kind,name);
    else check(0,"unknown record type");
}
