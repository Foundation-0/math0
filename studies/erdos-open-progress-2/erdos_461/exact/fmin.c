/* Exact minimum F(t) = min_n f(n,t) for Erdős #461 (smooth part over primes p < t).

   Model.  For p < t let K_p be least with p^K_p > t.  In a window of t consecutive
   integers at most one term is divisible by p^K_p, so replacing v_p by min(v_p, K_p)
   does not change which positions share a smooth part.  Hence f(n,t) is the number
   of distinct vectors (min(v_p(n+x), K_p))_{p<t}, x = 1..t, and by the Chinese
   remainder theorem every choice of residues n mod p^K_p is realised by some n.

   Search.  Depth-first over the primes p <= t/2 in increasing order; at each level
   every distinct valuation pattern of p on the window is tried.  Refining a partition
   never decreases its number of classes, so a branch is cut once it has at least as
   many classes as the best complete assignment found.

   Primes t/2 < p < t (called large) are handled exactly at the leaves.  Such p
   meets the window in a residue class S = {c} or {c, c+p}.  The classes can only be
   refined, so they add nothing iff every large p has a class S that is a union of
   current classes: a singleton class, two singleton classes, or one class of size
   two (valuation one at both positions, available since p >= 3 and p^2 > t).
   Otherwise all large primes can be put on the single position ceil(t/2), costing
   exactly one.  No symmetry reduction is used.

   Output: t, F(t), node count, and one optimal residue n mod p^K_p for every p < t.
   Valid for 5 <= t <= 64 (t < 5 has a large prime p = 2 or p = 3 with p^2 <= ...;
   those values are handled by the brute-force program instead). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXT 64
static int t, np, nsmall, primes[32], K[32];
static long pk[32];
static int npat[32];
static unsigned char *pat[32];
static long *patres[32];
static int best;
static long cur[32], bestres[32];
static long long nodes;

static int vcap(long m, int p, int k) { int v = 0; while (v < k && m % p == 0) { m /= p; v++; } return v; }

/* For large prime index i, return a residue c in 1..p that adds no class, or 0. */
static int free_slot(int p, const int *cls, const int *cnt) {
    for (int c = 1; c <= p && c <= t; c++) {
        int a = c - 1;
        if (c + p > t) { if (cnt[cls[a]] == 1) return c; }
        else {
            int b = c + p - 1;
            if (cnt[cls[a]] == 1 && cnt[cls[b]] == 1) return c;
            if (cls[a] == cls[b] && cnt[cls[a]] == 2) return c;
        }
    }
    return 0;
}

static int completion(const int *cls, int ncls) {
    int cnt[MAXT]; memset(cnt, 0, sizeof cnt);
    for (int x = 0; x < t; x++) cnt[cls[x]]++;
    (void)ncls;
    for (int i = nsmall; i < np; i++) if (!free_slot(primes[i], cls, cnt)) return 1;
    return 0;
}

static int bestcls[MAXT];
static void dfs(int i, const int *cls, int ncls) {
    nodes++;
    if (ncls >= best) return;
    if (i == nsmall) {
        int v = ncls + completion(cls, ncls);
        if (v < best) { best = v; memcpy(bestres, cur, sizeof cur); memcpy(bestcls, cls, sizeof(int) * t); }
        return;
    }
    int map[MAXT * 8], ncl[MAXT];
    for (int j = 0; j < npat[i]; j++) {
        unsigned char *v = pat[i] + (long)j * t;
        for (int q = 0; q < ncls * 8; q++) map[q] = -1;
        int c = 0;
        for (int x = 0; x < t; x++) { int key = cls[x] * 8 + v[x]; if (map[key] < 0) map[key] = c++; ncl[x] = map[key]; }
        if (c >= best) continue;
        cur[i] = patres[i][j];
        dfs(i + 1, ncl, c);
    }
}

int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: fmin t\n"); return 2; }
    t = atoi(argv[1]);
    if (t < 5 || t > MAXT) { fprintf(stderr, "t out of range\n"); return 2; }
    np = 0;
    for (int p = 2; p < t; p++) { int ok = 1; for (int d = 2; d * d <= p; d++) if (p % d == 0) ok = 0; if (ok) primes[np++] = p; }
    nsmall = 0;
    for (int i = 0; i < np; i++) if (2 * primes[i] <= t) nsmall++;
    for (int i = 0; i < np; i++) {
        int p = primes[i], k = 0; long q = 1;
        while (q <= t) { q *= p; k++; }
        K[i] = k; pk[i] = q;
    }
    for (int i = 0; i < nsmall; i++) {
        int p = primes[i]; long q = pk[i];
        pat[i] = malloc((size_t)q * t); patres[i] = malloc(sizeof(long) * q); npat[i] = 0;
        /* residue r = n mod p^K; position x holds n + x */
        for (long r = 0; r < q; r++) {
            unsigned char v[MAXT];
            for (int x = 1; x <= t; x++) v[x - 1] = (unsigned char)vcap(r + x, p, K[i]);
            int dup = 0;
            for (int j = 0; j < npat[i] && !dup; j++) if (!memcmp(pat[i] + (long)j * t, v, t)) dup = 1;
            if (!dup) { memcpy(pat[i] + (long)npat[i] * t, v, t); patres[i][npat[i]] = r; npat[i]++; }
        }
    }
    best = t + 1;
    int cls[MAXT]; memset(cls, 0, sizeof cls);
    dfs(0, cls, 1);
    /* residues for the large primes */
    int cnt[MAXT]; memset(cnt, 0, sizeof cnt);
    for (int x = 0; x < t; x++) cnt[bestcls[x]]++;
    int x0 = (t + 1) / 2;
    int allfree = 1;
    for (int i = nsmall; i < np; i++) if (!free_slot(primes[i], bestcls, cnt)) allfree = 0;
    printf("t=%d F=%d nodes=%lld", t, best, nodes);
    for (int i = 0; i < np; i++) {
        long r;
        if (i < nsmall) r = bestres[i];
        else {
            int p = primes[i];
            int c = allfree ? free_slot(p, bestcls, cnt) : x0;
            /* n + c = p (mod p^2): valuation exactly one at c, and at c + p if inside */
            r = ((long)p - c) % pk[i]; if (r < 0) r += pk[i];
        }
        printf(" %d:%ld/%ld", primes[i], r, pk[i]);
    }
    printf("\n");
    return 0;
}
