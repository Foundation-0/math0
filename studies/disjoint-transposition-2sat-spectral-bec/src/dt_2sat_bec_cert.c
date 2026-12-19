/* Independent C11 verifier for the disjoint-transposition 2-SAT dichotomy
 * and the centered-adjacency spectral BEC obstruction.
 *
 * Zero shared code with the Python oracle: every verdict is recomputed here
 * directly from the integer input bundle (dt_bec_input.txt).  No test data
 * is hardcoded.  Every widening multiplication carries an explicit cast;
 * the trap cross-products and Bareiss pivots use __int128 behind a scoped
 * pedantic pragma.  Build:
 *   cc -std=c11 -pedantic -Wall -Wextra -Werror -O3 src/dt_2sat_bec_cert.c -lm
 * Modes:
 *   dt_2sat_bec_cert <input> <output.json>   verify + emit certificate
 *   dt_2sat_bec_cert --bench <input>         throughput benchmark (real work)
 */

#define _POSIX_C_SOURCE 200809L

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <inttypes.h>
#include <math.h>
#include <time.h>

#if defined(__SIZEOF_INT128__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wpedantic"
typedef __int128 i128;
typedef unsigned __int128 u128;
#pragma GCC diagnostic pop
#else
#error "this verifier requires __int128 support"
#endif

#define MAXV 12
#define MAXCL 64
#define MAXINST 64
#define MAXL 4
#define MAXR 20
#define MAXN 13
#define MAXMUT 128
#define MAXPAY 512

static uint64_t g_checks = 0;

static _Noreturn void die(const char *msg)
{
    fprintf(stderr, "VERIFY_FAIL: %s\n", msg);
    exit(1);
}

static void require(int cond, const char *msg)
{
    if (!cond)
        die(msg);
}

/* ------------------------------------------------------------------ */
/* input bundle                                                        */
/* ------------------------------------------------------------------ */

typedef struct {
    int id, nvars, ncl;
    int64_t cl[MAXCL][2];
} TInst;

typedef struct {
    int id, q, d, nL, nR, expect, mode, pnum;
    uint64_t seed;
    int adjn[MAXL], delen[MAXL];
    int64_t adj[MAXL][MAXR], dele[MAXL][MAXR];
} HCase;

typedef struct {
    int id, nt;
    int64_t rel[8][3];
} WCase;

typedef struct {
    int id, n, b, a;
    int64_t mat[MAXN][MAXN];
    int ne;
    int64_t ev[MAXN][MAXN + 1];
    int smethod, sn, c1, c0, xlo, xhi;
    int64_t sv[MAXN][MAXN + 1];
    int pair_mode;
} MCase;

typedef struct {
    int n, b;
    int64_t v[MAXN];
    int64_t thr_num, thr_den;
} Trap;

typedef struct {
    int id, kind, len;
    int64_t pay[MAXPAY];
} Mut;

static TInst g_inst[MAXINST];
static int g_ninst;
static HCase g_hall[MAXINST];
static int g_nhall;
static WCase g_tw[MAXINST];
static int g_ntw;
static MCase g_mat[MAXINST];
static int g_nmat;
static Trap g_trap;
static Mut g_mut[MAXMUT];
static int g_nmut;

static int64_t read_int(FILE *fp)
{
    int64_t x;
    if (fscanf(fp, "%" SCNd64, &x) != 1)
        die("input parse: expected integer");
    return x;
}

static void read_tag(FILE *fp, const char *want)
{
    char tok[64];
    if (fscanf(fp, "%63s", tok) != 1 || strcmp(tok, want) != 0)
        die("input parse: unexpected section tag");
}

static void load_input(const char *path)
{
    FILE *fp = fopen(path, "r");
    if (!fp)
        die("cannot open input bundle");
    read_tag(fp, "DTBEC");
    require(read_int(fp) == 1, "input version");

    read_tag(fp, "TWOSAT");
    g_ninst = (int)read_int(fp);
    require(g_ninst >= 0 && g_ninst <= MAXINST, "too many 2-SAT instances");
    for (int t = 0; t < g_ninst; t++) {
        read_tag(fp, "I");
        TInst *it = &g_inst[t];
        it->id = (int)read_int(fp);
        it->nvars = (int)read_int(fp);
        it->ncl = (int)read_int(fp);
        require(it->nvars >= 1 && it->nvars <= MAXV, "nvars out of range");
        require(it->ncl >= 0 && it->ncl <= MAXCL, "too many clauses");
        for (int c = 0; c < it->ncl; c++) {
            it->cl[c][0] = read_int(fp);
            it->cl[c][1] = read_int(fp);
            require(it->cl[c][0] != 0 && it->cl[c][1] != 0, "zero literal");
            require(llabs(it->cl[c][0]) <= it->nvars &&
                    llabs(it->cl[c][1]) <= it->nvars, "literal out of range");
        }
    }

    read_tag(fp, "HALL");
    g_nhall = (int)read_int(fp);
    require(g_nhall >= 0 && g_nhall <= MAXINST, "too many Hall cases");
    for (int t = 0; t < g_nhall; t++) {
        read_tag(fp, "H");
        HCase *h = &g_hall[t];
        h->id = (int)read_int(fp);
        h->q = (int)read_int(fp);
        h->d = (int)read_int(fp);
        h->nL = (int)read_int(fp);
        h->nR = (int)read_int(fp);
        h->expect = (int)read_int(fp);
        h->mode = (int)read_int(fp);
        h->pnum = (int)read_int(fp);
        h->seed = (uint64_t)read_int(fp);
        require(h->d >= 0 && h->pnum >= 0, "Hall params out of range");
        require(h->nL >= 1 && h->nL <= MAXL, "nL out of range");
        require(h->nR >= 0 && h->nR <= MAXR, "nR out of range");
        for (int u = 0; u < h->nL; u++) {
            h->adjn[u] = (int)read_int(fp);
            require(h->adjn[u] >= 0 && h->adjn[u] <= MAXR,
                    "adjacency degree out of range");
            for (int k = 0; k < h->adjn[u]; k++) {
                h->adj[u][k] = read_int(fp);
                require(h->adj[u][k] >= 0 && h->adj[u][k] < h->nR,
                        "adjacency vertex out of range");
            }
        }
        if (h->mode == 0) {
            for (int u = 0; u < h->nL; u++) {
                h->delen[u] = (int)read_int(fp);
                require(h->delen[u] >= 0 && h->delen[u] <= MAXR,
                        "deletion count out of range");
                for (int k = 0; k < h->delen[u]; k++)
                    h->dele[u][k] = read_int(fp);
            }
        }
    }

    read_tag(fp, "THREEWAY");
    g_ntw = (int)read_int(fp);
    require(g_ntw >= 0 && g_ntw <= MAXINST, "too many 3-way witnesses");
    for (int t = 0; t < g_ntw; t++) {
        read_tag(fp, "W");
        WCase *w = &g_tw[t];
        w->id = (int)read_int(fp);
        w->nt = (int)read_int(fp);
        require(w->nt >= 1 && w->nt <= 8, "relation size out of range");
        for (int k = 0; k < w->nt; k++)
            for (int i = 0; i < 3; i++) {
                w->rel[k][i] = read_int(fp);
                require(w->rel[k][i] == 0 || w->rel[k][i] == 1,
                        "relation bit out of range");
            }
    }

    read_tag(fp, "MATRIX");
    g_nmat = (int)read_int(fp);
    require(g_nmat >= 0 && g_nmat <= MAXINST, "too many matrices");
    for (int t = 0; t < g_nmat; t++) {
        read_tag(fp, "M");
        MCase *m = &g_mat[t];
        m->id = (int)read_int(fp);
        m->n = (int)read_int(fp);
        m->b = (int)read_int(fp);
        m->a = (int)read_int(fp);
        require(m->n >= 2 && m->n <= MAXN, "n out of range");
        for (int i = 0; i < m->n; i++)
            for (int j = 0; j < m->n; j++)
                m->mat[i][j] = read_int(fp);
        read_tag(fp, "E");
        m->ne = (int)read_int(fp);
        require(m->ne >= 0 && m->ne <= MAXN, "too many eigenvectors");
        for (int k = 0; k < m->ne; k++) {
            for (int i = 0; i < m->n; i++)
                m->ev[k][i] = read_int(fp);
            m->ev[k][m->n] = read_int(fp);
        }
        read_tag(fp, "S");
        m->smethod = (int)read_int(fp);
        m->sn = (int)read_int(fp);
        if (m->smethod == 0) {
            (void)read_int(fp);
        } else if (m->smethod == 1) {
            (void)read_int(fp);
            require(m->sn >= 0 && m->sn <= MAXN, "basis size out of range");
            for (int k = 0; k < m->sn; k++) {
                for (int i = 0; i < m->n; i++)
                    m->sv[k][i] = read_int(fp);
                m->sv[k][m->n] = read_int(fp);
            }
        } else if (m->smethod == 3) {
            m->c1 = (int)read_int(fp);
            m->c0 = (int)read_int(fp);
            m->xlo = (int)read_int(fp);
            m->xhi = (int)read_int(fp);
            require(m->sn >= 0 && m->sn <= MAXN,
                    "minpoly witness count out of range");
            for (int k = 0; k < m->sn; k++)
                for (int i = 0; i < m->n; i++)
                    m->sv[k][i] = read_int(fp);
        } else {
            die("unknown spectral method");
        }
        read_tag(fp, "P");
        m->pair_mode = (int)read_int(fp);
        require(m->pair_mode == 0 || m->pair_mode == 2, "pair mode");
    }

    read_tag(fp, "TRAP");
    g_trap.n = (int)read_int(fp);
    g_trap.b = (int)read_int(fp);
    require(g_trap.n >= 1 && g_trap.n <= MAXN, "trap n out of range");
    for (int i = 0; i < g_trap.n; i++)
        g_trap.v[i] = read_int(fp);
    g_trap.thr_num = read_int(fp);
    g_trap.thr_den = read_int(fp);
    require(g_trap.thr_den > 0, "trap threshold denominator non-positive");

    read_tag(fp, "MUTANTS");
    g_nmut = (int)read_int(fp);
    require(g_nmut >= 0 && g_nmut <= MAXMUT, "too many mutants");
    for (int t = 0; t < g_nmut; t++) {
        read_tag(fp, "U");
        Mut *mu = &g_mut[t];
        mu->id = (int)read_int(fp);
        mu->kind = (int)read_int(fp);
        mu->len = (int)read_int(fp);
        require(mu->len >= 0 && mu->len <= MAXPAY, "mutant payload too long");
        for (int k = 0; k < mu->len; k++)
            mu->pay[k] = read_int(fp);
    }
    read_tag(fp, "END");
    fclose(fp);
}

/* ------------------------------------------------------------------ */
/* 2-SAT                                                               */
/* ------------------------------------------------------------------ */

static int lit_node(int64_t l)
{
    return l > 0 ? (int)(2 * (l - 1)) : (int)(2 * (-l - 1) + 1);
}

typedef struct {
    int nn;
    int adj[2 * MAXV][2 * MAXCL];
    int deg[2 * MAXV];
} ImpGraph;

static void build_imp(const TInst *it, ImpGraph *g)
{
    g->nn = 2 * it->nvars;
    memset(g->deg, 0, sizeof(g->deg));
    for (int c = 0; c < it->ncl; c++) {
        int a = lit_node(-it->cl[c][0]);
        int b = lit_node(it->cl[c][1]);
        int d = lit_node(-it->cl[c][1]);
        int e = lit_node(it->cl[c][0]);
        g->adj[a][g->deg[a]++] = b;
        g->adj[d][g->deg[d]++] = e;
    }
}

static int g_index[2 * MAXV], g_low[2 * MAXV], g_on[2 * MAXV];
static int g_comp[2 * MAXV], g_stack[2 * MAXV];
static int g_counter, g_ncomp, g_sp;

static void tarjan_visit(int v, const ImpGraph *g)
{
    g_index[v] = g_low[v] = g_counter++;
    g_stack[g_sp++] = v;
    g_on[v] = 1;
    for (int i = 0; i < g->deg[v]; i++) {
        int w = g->adj[v][i];
        if (g_index[w] == -1) {
            tarjan_visit(w, g);
            if (g_low[w] < g_low[v])
                g_low[v] = g_low[w];
        } else if (g_on[w] && g_index[w] < g_low[v]) {
            g_low[v] = g_index[w];
        }
    }
    if (g_low[v] == g_index[v]) {
        for (;;) {
            int w = g_stack[--g_sp];
            g_on[w] = 0;
            g_comp[w] = g_ncomp;
            if (w == v)
                break;
        }
        g_ncomp++;
    }
}

static void tarjan(const ImpGraph *g)
{
    for (int i = 0; i < g->nn; i++)
        g_index[i] = -1;
    g_counter = g_ncomp = g_sp = 0;
    for (int i = 0; i < g->nn; i++)
        if (g_index[i] == -1)
            tarjan_visit(i, g);
}

static int bfs_path(const ImpGraph *g, int src, int dst, int *path)
{
    int parent[2 * MAXV];
    int queue[2 * MAXV];
    for (int i = 0; i < g->nn; i++)
        parent[i] = -1;
    parent[src] = src;
    int head = 0, tail = 0;
    queue[tail++] = src;
    while (head < tail) {
        int v = queue[head++];
        if (v == dst)
            break;
        for (int i = 0; i < g->deg[v]; i++) {
            int w = g->adj[v][i];
            if (parent[w] == -1) {
                parent[w] = v;
                queue[tail++] = w;
            }
        }
    }
    if (parent[dst] == -1)
        return 0;
    int len = 0;
    int cur = dst;
    path[len++] = cur;
    while (cur != src) {
        cur = parent[cur];
        path[len++] = cur;
    }
    for (int i = 0; i < len / 2; i++) {
        int tmp = path[i];
        path[i] = path[len - 1 - i];
        path[len - 1 - i] = tmp;
    }
    return len;
}

static int eval_lit(const int *assign, int64_t l)
{
    int val = assign[llabs(l) - 1];
    return l > 0 ? val : !val;
}

static int eval_clause(const int *assign, const int64_t *cl)
{
    g_checks++;
    return eval_lit(assign, cl[0]) || eval_lit(assign, cl[1]);
}

static int verify_sat_cert(const TInst *it, const int *assign)
{
    for (int c = 0; c < it->ncl; c++)
        if (!eval_clause(assign, it->cl[c]))
            return 0;
    return 1;
}

static int path_ok(const ImpGraph *g, const int *path, int len,
                   int src, int dst)
{
    if (len < 2 || path[0] != src || path[len - 1] != dst)
        return 0;
    for (int i = 0; i < len; i++)
        if (path[i] < 0 || path[i] >= g->nn)
            return 0;
    for (int i = 0; i + 1 < len; i++) {
        int found = 0;
        for (int k = 0; k < g->deg[path[i]]; k++)
            if (g->adj[path[i]][k] == path[i + 1])
                found = 1;
        if (!found)
            return 0;
    }
    return 1;
}

static int verify_unsat_cert(const ImpGraph *g, int var,
                             const int *p1, int l1, const int *p2, int l2)
{
    return path_ok(g, p1, l1, 2 * var, 2 * var + 1) &&
           path_ok(g, p2, l2, 2 * var + 1, 2 * var);
}

static int brute_sat(const TInst *it)
{
    int assign[MAXV];
    int total = 1 << it->nvars;
    for (int mask = 0; mask < total; mask++) {
        for (int v = 0; v < it->nvars; v++)
            assign[v] = (mask >> v) & 1;
        int ok = 1;
        for (int c = 0; c < it->ncl; c++)
            if (!eval_clause(assign, it->cl[c])) {
                ok = 0;
                break;
            }
        if (ok)
            return 1;
    }
    return 0;
}

typedef struct {
    int solver_sat, brute_sat, match, cert_ok;
} TRes;

static TRes check_twosat_inst(const TInst *it)
{
    ImpGraph g;
    build_imp(it, &g);
    tarjan(&g);
    TRes r;
    r.brute_sat = brute_sat(it);
    int contra = -1;
    for (int v = 0; v < it->nvars; v++)
        if (g_comp[2 * v] == g_comp[2 * v + 1]) {
            contra = v;
            break;
        }
    if (contra >= 0) {
        r.solver_sat = 0;
        int p1[2 * MAXV], p2[2 * MAXV];
        int l1 = bfs_path(&g, 2 * contra, 2 * contra + 1, p1);
        int l2 = bfs_path(&g, 2 * contra + 1, 2 * contra, p2);
        require(l1 > 0 && l2 > 0, "SCC contradiction without paths");
        r.cert_ok = verify_unsat_cert(&g, contra, p1, l1, p2, l2);
    } else {
        r.solver_sat = 1;
        int assign[MAXV];
        for (int v = 0; v < it->nvars; v++)
            assign[v] = g_comp[2 * v] < g_comp[2 * v + 1];
        r.cert_ok = verify_sat_cert(it, assign);
    }
    r.match = r.solver_sat == r.brute_sat;
    require(r.cert_ok, "2-SAT certificate failed");
    return r;
}

/* ------------------------------------------------------------------ */
/* Hall                                                                */
/* ------------------------------------------------------------------ */

static uint64_t lcg_next(uint64_t *s)
{
    *s = *s * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
    return *s;
}

static int popcount64(uint64_t x)
{
    int c = 0;
    while (x) {
        x &= x - 1;
        c++;
    }
    return c;
}

static void hall_deficit(const HCase *h, int64_t keep[MAXL][MAXR],
                         const int *keepn, int *worst, int *worst_mask)
{
    *worst = 0;
    *worst_mask = -1;
    for (int mask = 1; mask < (1 << h->nL); mask++) {
        g_checks++;
        uint64_t nbr = 0;
        int cnt = 0;
        for (int u = 0; u < h->nL; u++)
            if (mask & (1 << u)) {
                cnt++;
                for (int k = 0; k < keepn[u]; k++)
                    nbr |= (uint64_t)1 << keep[u][k];
            }
        int deficit = cnt - popcount64(nbr);
        if (deficit > *worst) {
            *worst = deficit;
            *worst_mask = mask;
        }
    }
}

static int hall_conditions(const HCase *h, int64_t dele[MAXL][MAXR],
                           const int *delen)
{
    for (int u = 0; u < h->nL; u++) {
        if (h->adjn[u] < h->q)
            return 0;
        if (delen[u] > h->d)
            return 0;
        for (int k = 0; k < delen[u]; k++) {
            int found = 0;
            for (int j = 0; j < h->adjn[u]; j++)
                if (h->adj[u][j] == dele[u][k])
                    found = 1;
            if (!found)
                return 0;
        }
        for (int k = 0; k < h->adjn[u]; k++)
            for (int j = k + 1; j < h->adjn[u]; j++)
                if (h->adj[u][k] == h->adj[u][j])
                    return 0;
    }
    int rdeg[MAXR];
    memset(rdeg, 0, sizeof(rdeg));
    for (int u = 0; u < h->nL; u++)
        for (int k = 0; k < h->adjn[u]; k++)
            rdeg[h->adj[u][k]]++;
    for (int r = 0; r < h->nR; r++)
        if (rdeg[r] > h->d)
            return 0;
    return 1;
}

static void apply_deletion(const HCase *h, int64_t dele[MAXL][MAXR],
                           const int *delen, int64_t keep[MAXL][MAXR],
                           int *keepn)
{
    for (int u = 0; u < h->nL; u++) {
        keepn[u] = 0;
        for (int k = 0; k < h->adjn[u]; k++) {
            int dropped = 0;
            for (int j = 0; j < delen[u]; j++)
                if (dele[u][j] == h->adj[u][k])
                    dropped = 1;
            if (!dropped)
                keep[u][keepn[u]++] = h->adj[u][k];
        }
    }
}

static void gen_pattern(const HCase *h, uint64_t *state,
                        int64_t dele[MAXL][MAXR], int *delen)
{
    for (int u = 0; u < h->nL; u++) {
        int deg = h->adjn[u];
        int k = (int)(lcg_next(state) % (uint64_t)(h->d + 1));
        int chosen[MAXR];
        int nc = 0;
        while (nc < k) {
            int idx = (int)(lcg_next(state) % (uint64_t)deg);
            int dup = 0;
            for (int j = 0; j < nc; j++)
                if (chosen[j] == idx)
                    dup = 1;
            if (!dup)
                chosen[nc++] = idx;
        }
        delen[u] = k;
        for (int j = 0; j < k; j++)
            dele[u][j] = h->adj[u][chosen[j]];
    }
}

/* exhaustive deletion patterns, itertools.combinations order */
typedef struct {
    int64_t opts[1024][MAXR];
    int optn[1024];
    int nopts;
} PatEnum;

static void pat_comb(const int64_t *row, int deg, int k, int start,
                     int depth, int64_t *cur, PatEnum *pe)
{
    if (depth == k) {
        memcpy(pe->opts[pe->nopts], cur, (size_t)k * sizeof(int64_t));
        pe->optn[pe->nopts] = k;
        pe->nopts++;
        return;
    }
    for (int i = start; i < deg; i++) {
        cur[depth] = row[i];
        pat_comb(row, deg, k, i + 1, depth + 1, cur, pe);
    }
}

static void pat_build(const HCase *h, PatEnum *pe)
{
    pe->nopts = 0;
    for (int u = 0; u < h->nL; u++)
        for (int k = 0; k <= h->d; k++) {
            int64_t cur[MAXR];
            pat_comb(h->adj[u], h->adjn[u], k, 0, 0, cur, pe);
        }
}

static void pat_product(const HCase *h, const PatEnum *pe, int depth,
                        int64_t dele[MAXL][MAXR], int *delen,
                        int *worst, int *worst_mask, int *cond_ok,
                        int *npatterns)
{
    if (depth == h->nL) {
        (*npatterns)++;
        if (!hall_conditions(h, dele, delen))
            *cond_ok = 0;
        int64_t keep[MAXL][MAXR];
        int keepn[MAXL];
        apply_deletion(h, dele, delen, keep, keepn);
        int deficit, mask;
        hall_deficit(h, keep, keepn, &deficit, &mask);
        if (deficit > *worst) {
            *worst = deficit;
            *worst_mask = mask;
        }
        return;
    }
    if (depth < 0 || depth >= MAXL)
        die("pattern recursion depth out of range");
    int per_start[MAXL + 1];
    int acc = 0;
    for (int u = 0; u < h->nL; u++) {
        per_start[u] = acc;
        int cnt = 0;
        for (int k = 0; k <= h->d; k++) {
            int c = 1;
            for (int i = 0; i < k; i++)
                c = c * (h->adjn[u] - i) / (i + 1);
            cnt += c;
        }
        acc += cnt;
    }
    per_start[h->nL] = acc;
    for (int o = per_start[depth]; o < per_start[depth + 1]; o++) {
        delen[depth] = pe->optn[o];
        memcpy(dele[depth], pe->opts[o],
               (size_t)pe->optn[o] * sizeof(int64_t));
        pat_product(h, pe, depth + 1, dele, delen, worst, worst_mask,
                    cond_ok, npatterns);
    }
}

typedef struct {
    int budget_ok, hall_ok, deficit, violating_mask, patterns;
} HRes;

static HRes check_hall_case(const HCase *h)
{
    HRes r;
    r.deficit = 0;
    r.violating_mask = -1;
    r.patterns = 0;
    r.budget_ok = 1;
    int64_t dele[MAXL][MAXR];
    int delen[MAXL];
    if (h->mode == 0) {
        memcpy(dele, h->dele, sizeof(dele));
        memcpy(delen, h->delen, sizeof(delen));
        r.patterns = 1;
        if (!hall_conditions(h, dele, delen))
            r.budget_ok = 0;
        int64_t keep[MAXL][MAXR];
        int keepn[MAXL];
        apply_deletion(h, dele, delen, keep, keepn);
        hall_deficit(h, keep, keepn, &r.deficit, &r.violating_mask);
    } else if (h->mode == 2) {
        PatEnum pe;
        memset(dele, 0, sizeof(dele));
        memset(delen, 0, sizeof(delen));
        pat_build(h, &pe);
        pat_product(h, &pe, 0, dele, delen, &r.deficit, &r.violating_mask,
                    &r.budget_ok, &r.patterns);
    } else {
        uint64_t state = h->seed;
        for (int t = 0; t < h->pnum; t++) {
            gen_pattern(h, &state, dele, delen);
            r.patterns++;
            if (!hall_conditions(h, dele, delen))
                r.budget_ok = 0;
            int64_t keep[MAXL][MAXR];
            int keepn[MAXL];
            apply_deletion(h, dele, delen, keep, keepn);
            int deficit, mask;
            hall_deficit(h, keep, keepn, &deficit, &mask);
            if (deficit > r.deficit) {
                r.deficit = deficit;
                r.violating_mask = mask;
            }
        }
    }
    r.hall_ok = r.deficit == 0;
    return r;
}

/* ------------------------------------------------------------------ */
/* 3-way relations                                                     */
/* ------------------------------------------------------------------ */

typedef struct {
    int proj_complete, maj_violation, no_2cnf, units_excluded;
} WRes;

static WRes check_threeway(const WCase *w)
{
    WRes r;
    uint64_t relmask = 0;
    for (int k = 0; k < w->nt; k++) {
        int am = (int)(w->rel[k][0] * 4 + w->rel[k][1] * 2 + w->rel[k][2]);
        relmask |= (uint64_t)1 << am;
    }
    r.proj_complete = 1;
    const int pairs[3][2] = { {0, 1}, {0, 2}, {1, 2} };
    for (int p = 0; p < 3; p++) {
        int seen = 0;
        for (int k = 0; k < w->nt; k++)
            seen |= 1 << (w->rel[k][pairs[p][0]] * 2 +
                          w->rel[k][pairs[p][1]]);
        if (seen != 15)
            r.proj_complete = 0;
    }
    r.units_excluded = 1;
    for (int v = 0; v < 3; v++)
        for (int want = 0; want < 2; want++) {
            int all = 1;
            for (int k = 0; k < w->nt; k++)
                if (w->rel[k][v] != want)
                    all = 0;
            if (all)
                r.units_excluded = 0;
        }
    r.maj_violation = 0;
    for (int a = 0; a < w->nt && !r.maj_violation; a++)
        for (int b = 0; b < w->nt && !r.maj_violation; b++)
            for (int c = 0; c < w->nt && !r.maj_violation; c++) {
                int am = 0;
                for (int i = 0; i < 3; i++) {
                    int bit = (w->rel[a][i] + w->rel[b][i] +
                               w->rel[c][i]) >= 2;
                    am |= bit << (2 - i);
                }
                if (!(relmask & ((uint64_t)1 << am)))
                    r.maj_violation = 1;
            }
    const int lits[6] = {1, -1, 2, -2, 3, -3};
    int64_t clauses[12][2];
    int ncl = 0;
    for (int i = 0; i < 6; i++)
        for (int j = i + 1; j < 6; j++)
            if (lits[i] != -lits[j]) {
                clauses[ncl][0] = lits[i];
                clauses[ncl][1] = lits[j];
                ncl++;
            }
    require(ncl == 12, "binary clause count on 3 vars");
    r.no_2cnf = 1;
    for (int mask = 0; mask < (1 << 12); mask++) {
        int sols = 0;
        for (int am = 0; am < 8; am++) {
            int assign[3];
            for (int v = 0; v < 3; v++)
                assign[v] = (am >> v) & 1;
            int ok = 1;
            for (int c = 0; c < 12; c++)
                if (mask & (1 << c)) {
                    g_checks++;
                    if (!eval_lit(assign, clauses[c][0]) &&
                        !eval_lit(assign, clauses[c][1])) {
                        ok = 0;
                        break;
                    }
                }
            if (ok)
                sols |= 1 << am;
        }
        if ((uint64_t)sols == relmask) {
            r.no_2cnf = 0;
            break;
        }
    }
    return r;
}

/* ------------------------------------------------------------------ */
/* integer matrices                                                    */
/* ------------------------------------------------------------------ */

static void mat_vec(int n, int64_t m[MAXN][MAXN], const int64_t *v,
                    int64_t *out)
{
    for (int i = 0; i < n; i++) {
        int64_t acc = 0;
        for (int j = 0; j < n; j++)
            acc += (int64_t)m[i][j] * (int64_t)v[j];
        out[i] = acc;
    }
}

static void centered(int n, int b, int64_t a[MAXN][MAXN],
                     int64_t m[MAXN][MAXN])
{
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            m[i][j] = (int64_t)n * (int64_t)a[i][j] - (int64_t)b;
}

static int64_t bareiss_det(int n, int64_t rows[MAXN][MAXN])
{
    if (n == 0)
        return 1;
    int64_t a[MAXN][MAXN];
    memcpy(a, rows, sizeof(a));
    int sign = 1;
    int64_t prev = 1;
    for (int k = 0; k < n - 1; k++) {
        if (a[k][k] == 0) {
            int piv = -1;
            for (int i = k + 1; i < n; i++)
                if (a[i][k] != 0) {
                    piv = i;
                    break;
                }
            if (piv < 0)
                return 0;
            for (int j = 0; j < n; j++) {
                int64_t tmp = a[k][j];
                a[k][j] = a[piv][j];
                a[piv][j] = tmp;
            }
            sign = -sign;
        }
        for (int i = k + 1; i < n; i++) {
            for (int j = k + 1; j < n; j++) {
                i128 num = (i128)a[i][j] * (i128)a[k][k] -
                           (i128)a[i][k] * (i128)a[k][j];
                if (num % (i128)prev != 0)
                    die("Bareiss division not exact");
                a[i][j] = (int64_t)(num / (i128)prev);
            }
            a[i][k] = 0;
        }
        prev = a[k][k];
    }
    return (int64_t)sign * a[n - 1][n - 1];
}

static int mask_list(int n, int mode, int *masks)
{
    int cnt = 0;
    if (mode == 0) {
        for (int m = 0; m < (1 << n); m++)
            masks[cnt++] = m;
        return cnt;
    }
    int seen[1 << MAXN];
    memset(seen, 0, sizeof(seen));
    for (int m = 0; m < (1 << n); m++)
        if (popcount64((uint64_t)m) <= 2 && !seen[m]) {
            seen[m] = 1;
            masks[cnt++] = m;
        }
    for (int i = 0; i < n; i++)
        for (int j = i; j < n; j++) {
            int m = 0;
            for (int k = i; k <= j; k++)
                m |= 1 << k;
            if (!seen[m]) {
                seen[m] = 1;
                masks[cnt++] = m;
            }
            int cm = ((1 << n) - 1) ^ m;
            if (!seen[cm]) {
                seen[cm] = 1;
                masks[cnt++] = cm;
            }
        }
    return cnt;
}

typedef struct {
    int regular, rowsum_zero, symmetric, zero_diag, trace_ok, eigen_ok;
    int disc_ok, disc_checks, disc_equalities;
    int64_t trace_actual, trace_expected, disc_max_lhs, disc_max_rhs;
    int64_t disc_max_rhs_frob, disc_lam_sq;
    const char *disc_rhs_mode;
    int two_hit_min, two_hit_max, two_hit_zero_pairs;
    int spec_ok, bec_ok, criterion_holds;
    int64_t spec_det, spec_lam_sq, spec_lower, spec_upper;
    int64_t spec_sign_lo, spec_sign_hi;
    int64_t tau_sq, bec_product;
} MRes;

static MRes check_matrix(MCase *mc)
{
    MRes r;
    int n = mc->n, b = mc->b;
    int64_t (*a)[MAXN] = mc->mat;
    r.symmetric = 1;
    r.zero_diag = 1;
    int binary = 1;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) {
            g_checks++;
            if (a[i][j] != a[j][i])
                r.symmetric = 0;
            if (i == j && a[i][j] != 0)
                r.zero_diag = 0;
            if (a[i][j] != 0 && a[i][j] != 1)
                binary = 0;
        }
    r.regular = binary;
    for (int i = 0; i < n; i++) {
        int64_t s = 0;
        for (int j = 0; j < n; j++)
            s += a[i][j];
        if (s != b)
            r.regular = 0;
    }
    int64_t M[MAXN][MAXN];
    centered(n, b, a, M);
    r.rowsum_zero = 1;
    for (int i = 0; i < n; i++) {
        int64_t s = 0;
        for (int j = 0; j < n; j++)
            s += M[i][j];
        if (s != 0)
            r.rowsum_zero = 0;
    }
    r.trace_actual = 0;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) {
            g_checks++;
            r.trace_actual += (int64_t)M[i][j] * (int64_t)M[j][i];
        }
    r.trace_expected = (int64_t)n * (int64_t)n * (int64_t)b *
                       ((int64_t)n - (int64_t)b);
    r.trace_ok = r.trace_actual == r.trace_expected;
    r.eigen_ok = 1;
    for (int k = 0; k < mc->ne; k++) {
        int64_t out[MAXN];
        mat_vec(n, M, mc->ev[k], out);
        int64_t lam = mc->ev[k][n];
        for (int i = 0; i < n; i++)
            if (out[i] != (int64_t)n * (int64_t)lam * (int64_t)mc->ev[k][i])
                r.eigen_ok = 0;
    }
    r.spec_ok = 1;
    r.spec_det = 0;
    r.spec_lam_sq = -1;
    r.spec_lower = -1;
    r.spec_upper = -1;
    r.spec_sign_lo = 0;
    r.spec_sign_hi = 0;
    if (mc->smethod == 1) {
        if (mc->sn != n)
            r.spec_ok = 0;
        int64_t rows[MAXN][MAXN];
        int64_t lams[MAXN];
        int64_t maxsq = 0;
        for (int k = 0; k < mc->sn; k++) {
            memcpy(rows[k], mc->sv[k], (size_t)n * sizeof(int64_t));
            lams[k] = mc->sv[k][n];
            int64_t out[MAXN];
            mat_vec(n, M, mc->sv[k], out);
            for (int i = 0; i < n; i++)
                if (out[i] != (int64_t)n * (int64_t)lams[k] *
                              (int64_t)mc->sv[k][i])
                    r.spec_ok = 0;
            if ((int64_t)lams[k] * (int64_t)lams[k] > maxsq)
                maxsq = (int64_t)lams[k] * (int64_t)lams[k];
        }
        r.spec_det = bareiss_det(n, rows);
        if (r.spec_det == 0)
            r.spec_ok = 0;
        r.spec_lam_sq = maxsq;
    } else if (mc->smethod == 3) {
        if (mc->sn != n - 1 || mc->c1 <= 0 || mc->c0 <= 0 ||
            !(mc->xlo < mc->xhi && mc->xhi < 0))
            r.spec_ok = 0;
        int64_t M2[MAXN][MAXN];
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) {
                int64_t acc = 0;
                for (int k = 0; k < n; k++)
                    acc += (int64_t)M[i][k] * (int64_t)M[k][j];
                M2[i][j] = acc;
            }
        int64_t coords[MAXN][MAXN];
        for (int k = 0; k < mc->sn; k++) {
            int64_t wsum = 0;
            for (int i = 0; i < n; i++)
                wsum += mc->sv[k][i];
            if (wsum != 0)
                r.spec_ok = 0;
            int64_t m2w[MAXN], mw[MAXN];
            mat_vec(n, M2, mc->sv[k], m2w);
            mat_vec(n, M, mc->sv[k], mw);
            for (int i = 0; i < n; i++)
                if (m2w[i] + (int64_t)n * (int64_t)mc->c1 * mw[i] !=
                    (int64_t)n * (int64_t)n * (int64_t)mc->c0 *
                        (int64_t)mc->sv[k][i])
                    r.spec_ok = 0;
            for (int i = 1; i < n; i++)
                coords[k][i - 1] = mc->sv[k][i];
        }
        r.spec_det = bareiss_det(n - 1, coords);
        if (r.spec_det == 0)
            r.spec_ok = 0;
        int64_t xlo = mc->xlo, xhi = mc->xhi;
        r.spec_sign_lo = (int64_t)xlo * (int64_t)xlo +
                         (int64_t)mc->c1 * (int64_t)xlo - (int64_t)mc->c0;
        r.spec_sign_hi = (int64_t)xhi * (int64_t)xhi +
                         (int64_t)mc->c1 * (int64_t)xhi - (int64_t)mc->c0;
        if (!(r.spec_sign_lo > 0 && r.spec_sign_hi < 0))
            r.spec_ok = 0;
        r.spec_lower = (int64_t)mc->c0 - (int64_t)mc->c1 * (int64_t)xhi;
        r.spec_upper = (int64_t)mc->c0 - (int64_t)mc->c1 * (int64_t)xlo;
    }
    int64_t lam_sq;
    if (r.spec_ok && mc->smethod == 1) {
        lam_sq = r.spec_lam_sq;
        r.disc_rhs_mode = "spectral";
    } else if (r.spec_ok && mc->smethod == 3) {
        lam_sq = r.spec_upper;
        r.disc_rhs_mode = "spectral_upper";
    } else {
        lam_sq = (int64_t)b * ((int64_t)n - (int64_t)b);
        r.disc_rhs_mode = "frobenius";
    }
    r.disc_lam_sq = lam_sq;
    int masks[1 << MAXN];
    int nmasks = mask_list(n, mc->pair_mode, masks);
    require(nmasks <= (1 << MAXN), "mask list overflow");
    static int64_t rs[1 << MAXN][MAXN];
    for (int p = 0; p < nmasks; p++) {
        int t = masks[p];
        for (int i = 0; i < n; i++) {
            int64_t acc = 0;
            for (int j = 0; j < n; j++)
                if (t & (1 << j))
                    acc += a[i][j];
            rs[p][i] = acc;
        }
    }
    r.disc_checks = nmasks * nmasks;
    r.disc_equalities = 0;
    r.disc_max_lhs = 0;
    r.disc_max_rhs = 0;
    r.disc_max_rhs_frob = 0;
    r.disc_ok = lam_sq <= (int64_t)b * ((int64_t)n - (int64_t)b);
    for (int p = 0; p < nmasks; p++) {
        int s = masks[p];
        int sc = popcount64((uint64_t)s);
        for (int q = 0; q < nmasks; q++) {
            g_checks++;
            int t = masks[q];
            int tc = popcount64((uint64_t)t);
            int64_t e = 0;
            for (int i = 0; i < n; i++)
                if (s & (1 << i))
                    e += rs[q][i];
            int64_t D = (int64_t)n * (int64_t)e -
                        (int64_t)b * (int64_t)sc * (int64_t)tc;
            int64_t lhs = (int64_t)D * (int64_t)D;
            int64_t rhs = (int64_t)lam_sq * (int64_t)sc *
                          ((int64_t)n - (int64_t)sc) * (int64_t)tc *
                          ((int64_t)n - (int64_t)tc);
            int64_t rhs_frob = (int64_t)b * ((int64_t)n - (int64_t)b) *
                               (int64_t)sc * ((int64_t)n - (int64_t)sc) *
                               (int64_t)tc * ((int64_t)n - (int64_t)tc);
            if (lhs > rhs || rhs > rhs_frob)
                r.disc_ok = 0;
            if (lhs == rhs && lhs > 0)
                r.disc_equalities++;
            if (lhs > r.disc_max_lhs)
                r.disc_max_lhs = lhs;
            if (rhs > r.disc_max_rhs)
                r.disc_max_rhs = rhs;
            if (rhs_frob > r.disc_max_rhs_frob)
                r.disc_max_rhs_frob = rhs_frob;
        }
    }
    r.two_hit_min = n;
    r.two_hit_max = 0;
    r.two_hit_zero_pairs = 0;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) {
            int cg = 0;
            for (int k = 0; k < n; k++)
                cg += (int)a[i][k] * (int)a[j][k];
            if (cg < r.two_hit_min)
                r.two_hit_min = cg;
            if (cg > r.two_hit_max)
                r.two_hit_max = cg;
            if (cg == 0)
                r.two_hit_zero_pairs++;
        }
    r.bec_product = (int64_t)(mc->a + 1) * (int64_t)(b + 1);
    r.bec_ok = r.bec_product <= (int64_t)n + 1;
    r.tau_sq = (int64_t)(b - 1) * (int64_t)(b - 1);
    r.criterion_holds = lam_sq <= r.tau_sq;
    return r;
}

/* ------------------------------------------------------------------ */
/* binary64 trap                                                       */
/* ------------------------------------------------------------------ */

typedef struct {
    int exact_gt, float_le, misclassified;
    int64_t ray_num, ray_den, thr_num, thr_den;
    uint64_t float_bits;
} TResTrap;

static int64_t gcd64(int64_t a, int64_t b)
{
    while (b) {
        int64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static TResTrap check_trap(void)
{
    MCase *mc = NULL;
    for (int t = 0; t < g_nmat; t++)
        if (g_mat[t].n == g_trap.n && g_mat[t].b == g_trap.b)
            mc = &g_mat[t];
    require(mc != NULL, "trap matrix not found");
    int n = mc->n;
    int64_t M[MAXN][MAXN], M2[MAXN][MAXN];
    centered(n, mc->b, mc->mat, M);
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) {
            int64_t acc = 0;
            for (int k = 0; k < n; k++)
                acc += (int64_t)M[i][k] * (int64_t)M[k][j];
            M2[i][j] = acc;
        }
    int64_t num = 0;
    int64_t vv = 0;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            num += (int64_t)g_trap.v[i] * (int64_t)M2[i][j] *
                   (int64_t)g_trap.v[j];
    for (int i = 0; i < n; i++)
        vv += (int64_t)g_trap.v[i] * (int64_t)g_trap.v[i];
    int64_t den = (int64_t)n * (int64_t)n * (int64_t)vv;
    require(den > 0 && num >= 0 && g_trap.thr_den > 0, "trap quotient bounds");
    int64_t g = gcd64(num, den);
    require(g > 0, "trap gcd non-positive");
    TResTrap r;
    r.ray_num = num / g;
    r.ray_den = den / g;
    r.thr_num = g_trap.thr_num;
    r.thr_den = g_trap.thr_den;
    double fr = (double)num / (double)den;
    double fthr = (double)r.thr_num / (double)r.thr_den;
    require(fr == fthr, "trap threshold is not the binary64 rounding");
    i128 lhs = (i128)num * (i128)r.thr_den;
    i128 rhs = (i128)r.thr_num * (i128)den;
    r.exact_gt = lhs > rhs;
    r.float_le = fr <= fthr;
    r.misclassified = r.exact_gt && r.float_le;
    memcpy(&r.float_bits, &fr, sizeof(r.float_bits));
    require(r.misclassified, "trap no longer misclassifies");
    return r;
}

/* ------------------------------------------------------------------ */
/* mutants                                                             */
/* ------------------------------------------------------------------ */

typedef struct {
    int pos;
    const Mut *m;
} Pay;

static int64_t take(Pay *p)
{
    require(p->pos < p->m->len, "mutant payload exhausted");
    return p->m->pay[p->pos++];
}

static void take_matrix(Pay *p, int *n, int *b, int64_t mat[MAXN][MAXN])
{
    *n = (int)take(p);
    *b = (int)take(p);
    require(*n >= 1 && *n <= MAXN, "mutant matrix n out of range");
    for (int i = 0; i < *n; i++)
        for (int j = 0; j < *n; j++)
            mat[i][j] = take(p);
}

static int kill_mutant(const Mut *m)
{
    Pay p = {0, m};
    g_checks++;
    if (m->kind == 0) {
        int nv = (int)take(&p);
        int nc = (int)take(&p);
        require(nv >= 1 && nv <= MAXV && nc >= 0 && nc <= MAXCL,
                "mutant 0 shape");
        TInst it;
        it.nvars = nv;
        it.ncl = nc;
        for (int c = 0; c < nc; c++) {
            it.cl[c][0] = take(&p);
            it.cl[c][1] = take(&p);
            require(it.cl[c][0] != 0 && it.cl[c][1] != 0 &&
                    llabs(it.cl[c][0]) <= nv && llabs(it.cl[c][1]) <= nv,
                    "mutant 0 literal out of range");
        }
        int assign[MAXV];
        for (int v = 0; v < nv; v++)
            assign[v] = (int)take(&p);
        require(p.pos == m->len, "mutant 0 trailing payload");
        return !verify_sat_cert(&it, assign);
    }
    if (m->kind == 1) {
        int nv = (int)take(&p);
        int nc = (int)take(&p);
        require(nv >= 1 && nv <= MAXV && nc >= 0 && nc <= MAXCL,
                "mutant 1 shape");
        TInst it;
        it.nvars = nv;
        it.ncl = nc;
        for (int c = 0; c < nc; c++) {
            it.cl[c][0] = take(&p);
            it.cl[c][1] = take(&p);
            require(it.cl[c][0] != 0 && it.cl[c][1] != 0 &&
                    llabs(it.cl[c][0]) <= nv && llabs(it.cl[c][1]) <= nv,
                    "mutant 1 literal out of range");
        }
        int var = (int)take(&p);
        int l1 = (int)take(&p);
        require(l1 >= 0 && l1 <= 2 * MAXV && var >= 0 && var < nv,
                "mutant 1 p1 shape");
        int p1[2 * MAXV];
        for (int k = 0; k < l1; k++)
            p1[k] = (int)take(&p);
        int l2 = (int)take(&p);
        require(l2 >= 0 && l2 <= 2 * MAXV, "mutant 1 p2 shape");
        int p2[2 * MAXV];
        for (int k = 0; k < l2; k++)
            p2[k] = (int)take(&p);
        require(p.pos == m->len, "mutant 1 trailing payload");
        ImpGraph g;
        build_imp(&it, &g);
        return !verify_unsat_cert(&g, var, p1, l1, p2, l2);
    }
    if (m->kind == 2) {
        HCase h;
        memset(&h, 0, sizeof(h));
        h.q = (int)take(&p);
        h.d = (int)take(&p);
        h.nL = (int)take(&p);
        h.nR = (int)take(&p);
        require(h.nL >= 1 && h.nL <= MAXL && h.nR >= 0 && h.nR <= MAXR,
                "mutant 2 shape");
        for (int u = 0; u < h.nL; u++) {
            h.adjn[u] = (int)take(&p);
            require(h.adjn[u] >= 0 && h.adjn[u] <= MAXR, "mutant 2 degree");
            for (int k = 0; k < h.adjn[u]; k++) {
                h.adj[u][k] = take(&p);
                require(h.adj[u][k] >= 0 && h.adj[u][k] < h.nR,
                        "mutant 2 adj vertex out of range");
            }
        }
        int64_t dele[MAXL][MAXR];
        int delen[MAXL];
        for (int u = 0; u < h.nL; u++) {
            delen[u] = (int)take(&p);
            require(delen[u] >= 0 && delen[u] <= MAXR,
                    "mutant 2 deletion count");
            for (int k = 0; k < delen[u]; k++)
                dele[u][k] = take(&p);
        }
        require(p.pos == m->len, "mutant 2 trailing payload");
        if (!hall_conditions(&h, dele, delen))
            return 0;
        int64_t keep[MAXL][MAXR];
        int keepn[MAXL];
        apply_deletion(&h, dele, delen, keep, keepn);
        int worst, mask;
        hall_deficit(&h, keep, keepn, &worst, &mask);
        return worst > 0;
    }
    if (m->kind == 3) {
        int n, b;
        int64_t mat[MAXN][MAXN];
        take_matrix(&p, &n, &b, mat);
        for (int i = 0; i < n; i++) {
            int64_t s = 0;
            for (int j = 0; j < n; j++)
                s += mat[i][j];
            if (s != b)
                return 1;
        }
        int64_t M[MAXN][MAXN];
        centered(n, b, mat, M);
        for (int i = 0; i < n; i++) {
            int64_t s = 0;
            for (int j = 0; j < n; j++)
                s += M[i][j];
            if (s != 0)
                return 1;
        }
        return 0;
    }
    if (m->kind == 4) {
        int n, b;
        int64_t mat[MAXN][MAXN];
        take_matrix(&p, &n, &b, mat);
        int s = (int)take(&p);
        int t = (int)take(&p);
        int64_t delta = take(&p);
        int64_t lam_sq = take(&p);
        if (lam_sq < 0 ||
            lam_sq > (int64_t)b * ((int64_t)n - (int64_t)b))
            return 1;
        int64_t e = 0;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                if ((s & (1 << i)) && (t & (1 << j)))
                    e += mat[i][j];
        int sc = popcount64((uint64_t)s);
        int tc = popcount64((uint64_t)t);
        int64_t D = (int64_t)n * (int64_t)e -
                    (int64_t)b * (int64_t)sc * (int64_t)tc;
        int64_t lhs = (int64_t)D * (int64_t)D;
        int64_t rhs = (int64_t)lam_sq * (int64_t)sc *
                      ((int64_t)n - (int64_t)sc) * (int64_t)tc *
                      ((int64_t)n - (int64_t)tc);
        return lhs > rhs + delta;
    }
    if (m->kind == 5) {
        int64_t a = take(&p);
        int64_t b = take(&p);
        int64_t n = take(&p);
        return (int64_t)(a + 1) * (int64_t)(b + 1) > (int64_t)n + 1;
    }
    if (m->kind == 6) {
        int n, b;
        int64_t mat[MAXN][MAXN];
        take_matrix(&p, &n, &b, mat);
        int64_t v[MAXN];
        for (int i = 0; i < n; i++)
            v[i] = take(&p);
        int64_t lam = take(&p);
        int64_t M[MAXN][MAXN];
        centered(n, b, mat, M);
        int64_t out[MAXN];
        mat_vec(n, M, v, out);
        for (int i = 0; i < n; i++)
            if (out[i] != (int64_t)n * (int64_t)lam * (int64_t)v[i])
                return 1;
        return 0;
    }
    if (m->kind == 7) {
        int n, b;
        int64_t mat[MAXN][MAXN];
        take_matrix(&p, &n, &b, mat);
        int64_t claimed = take(&p);
        int64_t M[MAXN][MAXN];
        centered(n, b, mat, M);
        int64_t tr = 0;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                tr += (int64_t)M[i][j] * (int64_t)M[j][i];
        return tr != claimed;
    }
    if (m->kind == 8) {
        int nv = (int)take(&p);
        int nc = (int)take(&p);
        int claimed = (int)take(&p);
        require(nv >= 1 && nv <= MAXV && nc >= 0 && nc <= MAXCL,
                "mutant 8 shape");
        TInst it;
        it.nvars = nv;
        it.ncl = nc;
        for (int c = 0; c < nc; c++) {
            it.cl[c][0] = take(&p);
            it.cl[c][1] = take(&p);
            require(it.cl[c][0] != 0 && it.cl[c][1] != 0 &&
                    llabs(it.cl[c][0]) <= nv && llabs(it.cl[c][1]) <= nv,
                    "mutant 8 literal out of range");
        }
        require(p.pos == m->len, "mutant 8 trailing payload");
        return brute_sat(&it) != claimed;
    }
    die("unknown mutant kind");
    return 0;
}

/* ------------------------------------------------------------------ */
/* full suite + JSON emission                                          */
/* ------------------------------------------------------------------ */

static TRes g_tres[MAXINST];
static HRes g_hres[MAXINST];
static WRes g_wres[MAXINST];
static MRes g_mres[MAXINST];
static int g_mutkill[MAXMUT];
static TResTrap g_trapres;
static int g_twosat_pass, g_hall_pass, g_tw_pass, g_mat_pass, g_mut_killed;
static int g_counterexamples;

static void run_suite(void)
{
    g_twosat_pass = 0;
    g_counterexamples = 0;
    for (int t = 0; t < g_ninst; t++) {
        g_tres[t] = check_twosat_inst(&g_inst[t]);
        if (!g_tres[t].match)
            g_counterexamples++;
        if (g_tres[t].match && g_tres[t].cert_ok)
            g_twosat_pass++;
    }
    require(g_counterexamples == 0, "2-SAT reduction counterexample at n<=12");
    g_hall_pass = 0;
    for (int t = 0; t < g_nhall; t++) {
        g_hres[t] = check_hall_case(&g_hall[t]);
        if (g_hres[t].budget_ok &&
            g_hres[t].hall_ok == (g_hall[t].expect != 0))
            g_hall_pass++;
    }
    g_tw_pass = 0;
    for (int t = 0; t < g_ntw; t++) {
        g_wres[t] = check_threeway(&g_tw[t]);
        if (g_wres[t].maj_violation && g_wres[t].no_2cnf &&
            g_wres[t].units_excluded)
            g_tw_pass++;
    }
    g_mat_pass = 0;
    for (int t = 0; t < g_nmat; t++) {
        g_mres[t] = check_matrix(&g_mat[t]);
        const MRes *r = &g_mres[t];
        if (r->symmetric && r->zero_diag && r->regular && r->rowsum_zero &&
            r->trace_ok && r->eigen_ok && r->disc_ok && r->spec_ok &&
            r->bec_ok)
            g_mat_pass++;
    }
    g_trapres = check_trap();
    g_mut_killed = 0;
    for (int t = 0; t < g_nmut; t++) {
        g_mutkill[t] = kill_mutant(&g_mut[t]);
        require(g_mutkill[t], "mutant survived");
        g_mut_killed++;
    }
    require(g_nmut >= 64, "mutant battery below 64");
    require(g_twosat_pass == g_ninst && g_hall_pass == g_nhall &&
            g_tw_pass == g_ntw && g_mat_pass == g_nmat &&
            g_mut_killed == g_nmut && g_trapres.misclassified,
            "battery incomplete");
}

static void emit_bool(FILE *fp, int b)
{
    fputs(b ? "true" : "false", fp);
}

static void emit_cert(FILE *fp)
{
    fputs("{\"hall\":{\"cases\":[", fp);
    for (int t = 0; t < g_nhall; t++) {
        const HRes *r = &g_hres[t];
        const HCase *h = &g_hall[t];
        if (t)
            fputc(',', fp);
        fprintf(fp, "{\"budget_ok\":");
        emit_bool(fp, r->budget_ok);
        fprintf(fp, ",\"d\":%d,\"deficit\":%d,\"expect_hall\":", h->d,
                r->deficit);
        emit_bool(fp, h->expect != 0);
        fprintf(fp, ",\"hall_ok\":");
        emit_bool(fp, r->hall_ok);
        fprintf(fp, ",\"id\":%d,\"nL\":%d,\"nR\":%d,\"patterns\":%d,"
                    "\"q\":%d,\"violating_mask\":%d}",
                h->id, h->nL, h->nR, r->patterns, h->q, r->violating_mask);
    }
    fprintf(fp, "],\"pass\":%d,\"total\":%d},\"matrix\":{\"cases\":[",
            g_hall_pass, g_nhall);
    for (int t = 0; t < g_nmat; t++) {
        const MRes *r = &g_mres[t];
        const MCase *m = &g_mat[t];
        if (t)
            fputc(',', fp);
        fprintf(fp, "{\"b\":%d,\"bec\":{\"a\":%d,\"boundary_ok\":", m->b,
                m->a);
        emit_bool(fp, r->bec_ok);
        fprintf(fp, ",\"n_plus_1\":%d,\"product\":%" PRId64 "},"
                    "\"criterion\":{\"holds\":", m->n + 1, r->bec_product);
        emit_bool(fp, r->criterion_holds);
        fprintf(fp, ",\"tau_sq\":%" PRId64 "},\"disc_checks\":%d,"
                    "\"disc_equalities\":%d,\"disc_lam_sq\":%" PRId64 ","
                    "\"disc_max_lhs\":%" PRId64 ",\"disc_max_rhs\":%" PRId64
                    ",\"disc_max_rhs_frob\":%" PRId64 ",\"disc_ok\":",
                r->tau_sq, r->disc_checks, r->disc_equalities, r->disc_lam_sq,
                r->disc_max_lhs, r->disc_max_rhs, r->disc_max_rhs_frob);
        emit_bool(fp, r->disc_ok);
        fprintf(fp, ",\"disc_rhs_mode\":\"%s\",\"eigen_count\":%d,"
                    "\"eigen_ok\":", r->disc_rhs_mode, m->ne);
        emit_bool(fp, r->eigen_ok);
        fprintf(fp, ",\"id\":%d,\"n\":%d,\"regular\":", m->id, m->n);
        emit_bool(fp, r->regular);
        fprintf(fp, ",\"rowsum_zero\":");
        emit_bool(fp, r->rowsum_zero);
        fprintf(fp, ",\"spectral\":{");
        if (m->smethod == 1) {
            fprintf(fp, "\"basis_det\":%" PRId64 ",\"lambda_max_sq\":%" PRId64
                        ",\"method\":\"basis\",\"ok\":",
                    r->spec_det, r->spec_lam_sq);
            emit_bool(fp, r->spec_ok);
        } else if (m->smethod == 3) {
            fprintf(fp, "\"basis_det\":%" PRId64 ",\"lambda_max_sq_lower\":"
                        "%" PRId64 ",\"lambda_max_sq_upper\":%" PRId64 ","
                        "\"method\":\"minpoly2\",\"ok\":",
                    r->spec_det, r->spec_lower, r->spec_upper);
            emit_bool(fp, r->spec_ok);
            fprintf(fp, ",\"sign_hi\":%" PRId64 ",\"sign_lo\":%" PRId64,
                    r->spec_sign_hi, r->spec_sign_lo);
        } else {
            fprintf(fp, "\"lambda_max_sq\":-1,\"method\":\"none\",\"ok\":");
            emit_bool(fp, r->spec_ok);
        }
        fprintf(fp, "},\"symmetric\":");
        emit_bool(fp, r->symmetric);
        fprintf(fp, ",\"trace_actual\":%" PRId64 ",\"trace_expected\":"
                    "%" PRId64 ",\"trace_ok\":",
                r->trace_actual, r->trace_expected);
        emit_bool(fp, r->trace_ok);
        fprintf(fp, ",\"two_hit_max\":%d,\"two_hit_min\":%d,"
                    "\"two_hit_zero_pairs\":%d,\"zero_diag\":",
                r->two_hit_max, r->two_hit_min, r->two_hit_zero_pairs);
        emit_bool(fp, r->zero_diag);
        fputc('}', fp);
    }
    fprintf(fp, "],\"pass\":%d,\"total\":%d},\"mutants\":{\"killed\":%d,"
                "\"results\":[", g_mat_pass, g_nmat, g_mut_killed);
    for (int t = 0; t < g_nmut; t++) {
        if (t)
            fputc(',', fp);
        fprintf(fp, "{\"id\":%d,\"killed\":", g_mut[t].id);
        emit_bool(fp, g_mutkill[t]);
        fprintf(fp, ",\"kind\":%d}", g_mut[t].kind);
    }
    fprintf(fp, "],\"total\":%d},\"summary\":{\"all_pass\":true,"
                "\"hall_pass\":%d,\"hall_total\":%d,\"matrix_pass\":%d,"
                "\"matrix_total\":%d,\"mutants_killed\":%d,"
                "\"mutants_total\":%d,\"threeway_pass\":%d,"
                "\"threeway_total\":%d,\"twosat_counterexamples\":%d,"
                "\"twosat_pass\":%d,\"twosat_total\":%d},\"threeway\":"
                "{\"cases\":[",
            g_nmut, g_hall_pass, g_nhall, g_mat_pass, g_nmat, g_mut_killed,
            g_nmut, g_tw_pass, g_ntw, g_counterexamples, g_twosat_pass,
            g_ninst);
    for (int t = 0; t < g_ntw; t++) {
        const WRes *r = &g_wres[t];
        if (t)
            fputc(',', fp);
        fprintf(fp, "{\"id\":%d,\"maj_violation\":", g_tw[t].id);
        emit_bool(fp, r->maj_violation);
        fprintf(fp, ",\"no_2cnf\":");
        emit_bool(fp, r->no_2cnf);
        fprintf(fp, ",\"ntuples\":%d,\"proj_complete\":", g_tw[t].nt);
        emit_bool(fp, r->proj_complete);
        fprintf(fp, ",\"units_excluded\":");
        emit_bool(fp, r->units_excluded);
        fputc('}', fp);
    }
    fprintf(fp, "],\"pass\":%d,\"total\":%d},\"trap\":{\"exact_gt\":",
            g_tw_pass, g_ntw);
    emit_bool(fp, g_trapres.exact_gt);
    fprintf(fp, ",\"float_bits\":%" PRIu64 ",\"float_le\":",
            g_trapres.float_bits);
    emit_bool(fp, g_trapres.float_le);
    fprintf(fp, ",\"misclassified\":");
    emit_bool(fp, g_trapres.misclassified);
    fprintf(fp, ",\"ray_den\":%" PRId64 ",\"ray_num\":%" PRId64 ","
                "\"thr_den\":%" PRId64 ",\"thr_num\":%" PRId64 "},"
                "\"twosat\":{\"cases\":[",
            g_trapres.ray_den, g_trapres.ray_num, g_trapres.thr_den,
            g_trapres.thr_num);
    for (int t = 0; t < g_ninst; t++) {
        const TRes *r = &g_tres[t];
        if (t)
            fputc(',', fp);
        fprintf(fp, "{\"brute_sat\":");
        emit_bool(fp, r->brute_sat);
        fprintf(fp, ",\"cert_ok\":");
        emit_bool(fp, r->cert_ok);
        fprintf(fp, ",\"id\":%d,\"match\":", g_inst[t].id);
        emit_bool(fp, r->match);
        fprintf(fp, ",\"nclauses\":%d,\"nvars\":%d,\"solver_sat\":",
                g_inst[t].ncl, g_inst[t].nvars);
        emit_bool(fp, r->solver_sat);
        fputc('}', fp);
    }
    fprintf(fp, "],\"counterexamples\":%d,\"pass\":%d,\"total\":%d}}\n",
            g_counterexamples, g_twosat_pass, g_ninst);
}

/* ------------------------------------------------------------------ */
/* main                                                                */
/* ------------------------------------------------------------------ */

int main(int argc, char **argv)
{
    if (argc == 3 && strcmp(argv[1], "--bench") == 0) {
        load_input(argv[2]);
        run_suite();
        g_checks = 0;
        struct timespec t0, t1;
        clock_gettime(CLOCK_MONOTONIC, &t0);
        int iters = 0;
        double elapsed = 0;
        while (elapsed < 2.0) {
            run_suite();
            iters++;
            clock_gettime(CLOCK_MONOTONIC, &t1);
            elapsed = (double)(t1.tv_sec - t0.tv_sec) +
                      (double)(t1.tv_nsec - t0.tv_nsec) / 1e9;
        }
        double rate = (double)g_checks / elapsed;
        printf("bench_iters=%d checks=%" PRIu64 " elapsed_s=%.6f "
               "checks_per_s=%.0f\n", iters, g_checks, elapsed, rate);
        if (rate < 20e6)
            die("throughput below 20M checks/s");
        printf("BENCH_PASS=1\n");
        return 0;
    }
    if (argc != 3) {
        fprintf(stderr, "usage: %s <input> <output.json> | "
                        "%s --bench <input>\n", argv[0], argv[0]);
        return 2;
    }
    load_input(argv[1]);
    run_suite();
    FILE *fp = fopen(argv[2], "w");
    if (!fp)
        die("cannot open output file");
    emit_cert(fp);
    fclose(fp);
    printf("C_VERIFY_PASS=1 mutants=%d twosat=%d hall=%d threeway=%d "
           "matrix=%d\n", g_mut_killed, g_twosat_pass, g_hall_pass,
           g_tw_pass, g_mat_pass);
    return 0;
}
