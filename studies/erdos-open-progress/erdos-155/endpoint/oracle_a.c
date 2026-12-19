/* Oracle A for Erdos #155 (C, integer-only, no assert).
   Method: optimal Golomb ruler lengths L_t by iterative deepening, F(N) := max{t : L_t <= N-1},
   endpoint-local feasibility Local(m,h) by (P then Q) depth-first search on difference tables,
   claim evaluation from claims.txt. Output is a canonical text stream compared with oracle B. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define TMAX 11
#define MLOC 4
#define KMAX 23
#define HMAX 64

static int L[TMAX + 2];
static int NMAX;
static int F[200];

/* ---------- Golomb search ---------- */
static int gmarks[TMAX + 2], gcount, glen, gtarget;
static char gdiff[256];
static int gdfs(void) {
    if (gcount == gtarget - 1) return 1; /* marks 0..., plus glen already placed */
    int j = gcount; /* index of next interior mark in sorted order */
    int lo = gmarks[gcount - 1] + 1;
    for (int x = lo; x < glen; x++) {
        if (x < L[j + 1]) continue;                 /* first j+1 marks need length >= L_{j+1} */
        if (glen - x < L[gtarget - j]) break;       /* marks x..glen: gtarget-j marks */
        int ok = 1;
        if (gdiff[glen - x]) ok = 0;
        for (int i = 0; ok && i < gcount; i++) if (gdiff[x - gmarks[i]]) ok = 0;
        if (!ok) continue;
        /* the new differences must also be mutually distinct (they are: x - gmarks[i] distinct, and
           glen - x differs from them unless glen - x == x - gmarks[i]) */
        int clash = 0;
        for (int i = 0; i < gcount; i++) if (x - gmarks[i] == glen - x) clash = 1;
        if (clash) continue;
        gdiff[glen - x] = 1;
        for (int i = 0; i < gcount; i++) gdiff[x - gmarks[i]] = 1;
        gmarks[gcount++] = x;
        if (gdfs()) return 1;
        gcount--;
        gdiff[glen - x] = 0;
        for (int i = 0; i < gcount; i++) gdiff[x - gmarks[i]] = 0;
    }
    return 0;
}
static int ruler_exists(int t, int len) {
    if (t == 1) return len == 0;
    if (t == 2) return len >= 1;
    memset(gdiff, 0, sizeof gdiff);
    gmarks[0] = 0; gcount = 1; glen = len; gtarget = t;
    gdiff[len] = 1;
    return gdfs();
}

/* ---------- Local(m,h) ---------- */
static int lm, lh, lmixed, LP[16], LQ[16], need[HMAX + 2];
static char dP[HMAX + 1], dQ[HMAX + 1];
static int qdfs(int k) {
    if (k == lm + 1) return 1;
    int last = LQ[k - 1], lim = lh;
    for (int y = last; y <= lh; y++) if (need[y] > k) { lim = y; break; }
    for (int x = last + 1; x <= lim; x++) {
        int ok = 1;
        for (int j = 0; j < k; j++) { int d = x - LQ[j]; if (dP[d] || dQ[d]) { ok = 0; break; } }
        if (!ok) continue;
        for (int j = 0; j < k; j++) dQ[x - LQ[j]] = 1;
        LQ[k] = x;
        if (qdfs(k + 1)) return 1;
        for (int j = 0; j < k; j++) dQ[x - LQ[j]] = 0;
    }
    return 0;
}
static int tryQ(void) {
    for (int y = 0; y <= lh; y++) {
        int x = lh - y - 1, a = 0;
        for (int j = 0; j <= lm; j++) if (LP[j] <= x) a++;
        need[y] = lmixed ? (lm + 1 - a) : (y == lh ? lm + 1 : 0);
    }
    if (need[0] > 1) return 0;
    memset(dQ, 0, sizeof dQ); LQ[0] = 0;
    return qdfs(1);
}
static int pdfs(int k) {
    if (k == lm + 1) return tryQ();
    for (int x = LP[k - 1] + 1; x <= lh; x++) {
        int ok = 1;
        for (int j = 0; j < k; j++) if (dP[x - LP[j]]) { ok = 0; break; }
        if (!ok) continue;
        for (int j = 0; j < k; j++) dP[x - LP[j]] = 1;
        LP[k] = x;
        if (pdfs(k + 1)) return 1;
        for (int j = 0; j < k; j++) dP[x - LP[j]] = 0;
    }
    return 0;
}
static int local_feasible(int m, int h, int mixed) {
    if (h > HMAX || m + 1 > 15) return 0;
    lm = m; lh = h; lmixed = mixed;
    memset(dP, 0, sizeof dP); LP[0] = 0;
    return pdfs(1);
}

/* witness checker: direct definition */
static int parse_list(const char *s, int *out, int cap) {
    int n = 0; const char *p = s;
    while (*p && n < cap) {
        char *e; long v = strtol(p, &e, 10);
        if (e == p) return -1;
        out[n++] = (int)v;
        if (*e == ',') p = e + 1; else if (*e == 0) break; else return -1;
    }
    return n;
}
static int is_sidon(const int *a, int n) {
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) for (int k = 0; k < n; k++) for (int l = 0; l < n; l++)
        if (a[i] + a[j] == a[k] + a[l] && !((i == k && j == l) || (i == l && j == k))) return 0;
    return 1;
}
static int local_witness_ok(int m, int h, const int *p, int np, const int *q, int nq) {
    char seen[2 * HMAX + 2];
    if (np < 1 || nq < 1 || h > HMAX) return 0;
    for (int i = 0; i < np; i++) if (p[i] < 0 || p[i] > h) return 0;
    for (int i = 0; i < nq; i++) if (q[i] < 0 || q[i] > h) return 0;
    int has0 = 0; for (int i = 0; i < np; i++) if (p[i] == 0) has0 = 1; if (!has0) return 0;
    has0 = 0; for (int i = 0; i < nq; i++) if (q[i] == 0) has0 = 1; if (!has0) return 0;
    if (!is_sidon(p, np) || !is_sidon(q, nq)) return 0;
    memset(seen, 0, sizeof seen);
    for (int i = 0; i < np; i++) for (int j = 0; j < np; j++) if (p[i] > p[j]) seen[p[i] - p[j]] = 1;
    for (int i = 0; i < nq; i++) for (int j = 0; j < nq; j++) if (q[i] > q[j] && seen[q[i] - q[j]]) return 0;
    for (int i = 0; i <= h + 1; i++) {
        int c = 0;
        for (int j = 0; j < np; j++) if (p[j] <= i - 1) c++;
        for (int j = 0; j < nq; j++) if (q[j] <= h - i) c++;
        if (c < m + 1) return 0;
    }
    return 1;
}

static int inc_ok(int k, int d, int nmin) {
    for (int N = nmin; N + k <= NMAX; N++) if (F[N + k] > F[N] + d) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: oracle_a claims_file\n"); return 2; }
    /* L_t */
    L[1] = 0;
    for (int t = 2; t <= TMAX; t++) {
        int len = L[t - 1] + 1;
        while (!ruler_exists(t, len)) len++;
        L[t] = len;
    }
    printf("SECTION L\n");
    for (int t = 1; t <= TMAX; t++) printf("L t=%d len=%d\n", t, L[t]);
    NMAX = L[TMAX] + 1;
    printf("SECTION F nmax=%d\n", NMAX);
    for (int N = 1; N <= NMAX; N++) {
        int f = 0;
        for (int t = 1; t <= TMAX; t++) if (L[t] <= N - 1) f = t;
        F[N] = f;
        printf("F N=%d val=%d\n", N, f);
    }
    /* reformulation and violations */
    printf("SECTION REFORM\n");
    int reform_all = 1;
    for (int k = 1; k <= KMAX; k++) {
        int cnt = 0, maxN = 0, agree = 1;
        for (int N = 1; N + k <= NMAX; N++) {
            int bad = F[N + k] >= F[N] + 2;
            int s = F[N];
            int pred = (s + 2 <= TMAX) && L[s + 1] >= N && L[s + 2] <= N + k - 1;
            if (bad != pred) agree = 0;
            if (bad) { cnt++; maxN = N; }
        }
        if (!agree) reform_all = 0;
        printf("REFORM k=%d bad=%d maxbadN=%d agree=%d\n", k, cnt, maxN, agree);
    }
    /* local table */
    printf("SECTION LOCAL\n");
    int c[MLOC + 1];
    for (int m = 1; m <= MLOC; m++) {
        int h = 1; while (!local_feasible(m, h, 1)) h++;
        int w = 1; while (!local_feasible(m, w, 0)) w++;
        c[m] = h;
        printf("LOCAL m=%d c=%d w=%d\n", m, h, w);
    }
    /* all feasible patterns for m=1,h=2 (k=3 structure) */
    {
        int cnt = 0;
        for (int pm = 0; pm < 8; pm++) for (int qm = 0; qm < 8; qm++) {
            int p[3], q[3], np = 0, nq = 0;
            for (int b = 0; b < 3; b++) { if (pm >> b & 1) p[np++] = b; if (qm >> b & 1) q[nq++] = b; }
            if (local_witness_ok(1, 2, p, np, q, nq)) {
                cnt++;
                printf("PATTERN m=1 h=2 P=");
                for (int i = 0; i < np; i++) printf("%d%s", p[i], i + 1 < np ? "," : "");
                printf(" Q=");
                for (int i = 0; i < nq; i++) printf("%d%s", q[i], i + 1 < nq ? "," : "");
                printf("\n");
            }
        }
        printf("PATTERNS m=1 h=2 count=%d\n", cnt);
    }
    /* bound M(k) = min{m : c_m >= k}, valid for N >= k */
    printf("SECTION BOUND\n");
    int bound_all = 1;
    for (int k = 1; k <= KMAX; k++) {
        int M = 0; for (int m = MLOC; m >= 1; m--) if (c[m] >= k) M = m;
        int mx = -1, mxsmall = -1;
        for (int N = 1; N + k <= NMAX; N++) {
            int d = F[N + k] - F[N];
            if (N >= k) { if (d > mx) mx = d; } else { if (d > mxsmall) mxsmall = d; }
        }
        int ok = (M > 0) && mx <= M;
        if (!ok) bound_all = 0;
        printf("BOUND k=%d M=%d max_inc_N_ge_k=%d max_inc_N_lt_k=%d ok=%d\n", k, M, mx, mxsmall, ok);
    }
    /* exceptional set E_k(X) <= (k-2)(F(X)+1) */
    int exc_all = 1;
    for (int k = 2; k <= KMAX; k++) {
        for (int X = 1; X + k <= NMAX; X++) {
            int E = 0;
            for (int N = 1; N <= X; N++) if (F[N + k] >= F[N] + 2) E++;
            if (E > (k - 2) * (F[X] + 1)) exc_all = 0;
        }
    }
    printf("EXCEPTIONAL_BOUND ok=%d\n", exc_all);
    /* claims */
    printf("SECTION CLAIMS\n");
    FILE *fp = fopen(argv[1], "r");
    if (!fp) { fprintf(stderr, "cannot open claims\n"); return 2; }
    char line[1024]; int npos = 0, nneg = 0, pospass = 0, negpass = 0, bad_lines = 0;
    while (fgets(line, sizeof line, fp)) {
        if (line[0] == '#' || line[0] == '\n') continue;
        line[strcspn(line, "\r\n")] = 0;
        char id[32], ex[8], ty[32], a1[256], a2[256], a3[256], a4[256];
        a1[0] = a2[0] = a3[0] = a4[0] = 0;
        int nf = sscanf(line, "%31s %7s %31s %255s %255s %255s %255s", id, ex, ty, a1, a2, a3, a4);
        if (nf < 4) { bad_lines++; continue; }
        int val = 0, buf[64], buf2[64];
        if (!strcmp(ty, "SIDON")) { int n = parse_list(a1, buf, 64); val = n > 0 && is_sidon(buf, n); }
        else if (!strcmp(ty, "LVAL")) { int t = atoi(a1), v = atoi(a2); val = t >= 1 && t <= TMAX && L[t] == v; }
        else if (!strcmp(ty, "FVAL")) { int N = atoi(a1), v = atoi(a2); val = N >= 1 && N <= NMAX && F[N] == v; }
        else if (!strcmp(ty, "LOCALFEAS")) { val = local_feasible(atoi(a1), atoi(a2), 1); }
        else if (!strcmp(ty, "LOCALWIT")) {
            int np = parse_list(a3, buf, 64), nq = parse_list(a4, buf2, 64);
            val = np > 0 && nq > 0 && local_witness_ok(atoi(a1), atoi(a2), buf, np, buf2, nq);
        }
        else if (!strcmp(ty, "INC")) { int N = atoi(a1), k = atoi(a2), d = atoi(a3); val = N >= 1 && N + k <= NMAX && F[N + k] - F[N] <= d; }
        else if (!strcmp(ty, "GLOBALINC")) { val = inc_ok(atoi(a1), atoi(a2), atoi(a3)); }
        else if (!strcmp(ty, "RULER")) {
            int len = atoi(a1), n = parse_list(a2, buf, 64), mn = 1 << 30, mx = -1;
            for (int i = 0; i < n; i++) { if (buf[i] < mn) mn = buf[i]; if (buf[i] > mx) mx = buf[i]; }
            val = n > 0 && mn == 0 && mx == len && is_sidon(buf, n);
        }
        else { bad_lines++; continue; }
        int expT = !strcmp(ex, "T");
        int pass = (val == expT);
        if (expT) { npos++; pospass += pass; } else { nneg++; negpass += pass; }
        printf("CLAIM %s type=%s computed=%s expected=%s verdict=%s %s\n", id, ty, val ? "TRUE" : "FALSE",
               expT ? "TRUE" : "FALSE", val ? "ACCEPT" : "REJECT", pass ? "PASS" : "FAIL");
    }
    fclose(fp);
    int allok = reform_all && bound_all && exc_all && pospass == npos && negpass == nneg && bad_lines == 0;
    printf("SUMMARY reform=%d bound=%d exceptional=%d positive=%d/%d negative_controls=%d/%d badlines=%d ALL=%s\n",
           reform_all, bound_all, exc_all, pospass, npos, negpass, nneg, bad_lines, allok ? "PASS" : "FAIL");
    return allok ? 0 : 1;
}
