/* Simulated-annealing / WalkSAT search for an n=8 cyclic single-deletion
 * covering word.  Fast C port of anneal_n8.py.
 *
 * Build: gcc -O3 -march=native -o anneal_n8 anneal_n8.c
 * Usage: ./anneal_n8 p seed0 tries max_steps
 * Prints "FOUND p=.. word=.." on success (re-verified exactly).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>

#define N 8
#define T 128
#define FULL ((uint64_t)0xFFFFFFFFFFFFFFFFULL) /* low 128 bits used via 2 u64 */

static uint64_t delmask_lo[1 << N], delmask_hi[1 << N]; /* target y in [0,128) */
static int sup[128][16], supn[128];

static void precompute(void) {
    for (int x = 0; x < (1 << N); x++) {
        int b[N];
        for (int i = 0; i < N; i++) b[i] = (x >> (N - 1 - i)) & 1;
        uint64_t lo = 0, hi = 0;
        for (int d = 0; d < N; d++) {
            int y = 0;
            for (int i = 0; i < N; i++) { if (i == d) continue; y = (y << 1) | b[i]; }
            if (y < 64) lo |= 1ULL << y; else hi |= 1ULL << (y - 64);
        }
        delmask_lo[x] = lo; delmask_hi[x] = hi;
    }
    for (int y = 0; y < T; y++) {
        int b[N - 1];
        for (int i = 0; i < N - 1; i++) b[i] = (y >> (N - 2 - i)) & 1;
        int seen[1 << N]; memset(seen, 0, sizeof seen);
        int c = 0;
        for (int pos = 0; pos < N; pos++) for (int v = 0; v < 2; v++) {
            int seq[N], k = 0;
            for (int i = 0; i < pos; i++) seq[k++] = b[i];
            seq[k++] = v;
            for (int i = pos; i < N - 1; i++) seq[k++] = b[i];
            int x = 0;
            for (int i = 0; i < N; i++) x = (x << 1) | seq[i];
            if (!seen[x]) { seen[x] = 1; sup[y][c++] = x; }
        }
        supn[y] = c;
    }
}

typedef struct {
    int p;
    unsigned char w[128];
    int wval[128];
    int ccount[T];
    int cov;
    uint64_t rng;
} State;

static uint64_t xnext(State *s) {
    uint64_t x = s->rng;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    s->rng = x; return x;
}
static int rnd(State *s, int n) { return (int)(xnext(s) % (uint64_t)n); }
static double rndd(State *s) { return (double)(xnext(s) >> 11) / (double)(1ULL << 53); }

static int window_at(State *s, int a) {
    int x = 0, p = s->p;
    for (int t = 0; t < N; t++) x = (x << 1) | s->w[(a + t) % p];
    return x;
}

static void add_window(State *s, int a, int delta) {
    int x = s->wval[a];
    uint64_t lo = delmask_lo[x], hi = delmask_hi[x];
    while (lo) { int y = __builtin_ctzll(lo); lo &= lo - 1;
        int old = s->ccount[y]; int nw = old + delta; s->ccount[y] = nw;
        if (old == 0 && nw > 0) s->cov++; else if (old > 0 && nw == 0) s->cov--; }
    while (hi) { int y = 64 + __builtin_ctzll(hi); hi &= hi - 1;
        int old = s->ccount[y]; int nw = old + delta; s->ccount[y] = nw;
        if (old == 0 && nw > 0) s->cov++; else if (old > 0 && nw == 0) s->cov--; }
}

static void recompute_all(State *s) {
    for (int a = 0; a < s->p; a++) s->wval[a] = window_at(s, a);
    memset(s->ccount, 0, sizeof s->ccount); s->cov = 0;
    for (int a = 0; a < s->p; a++) add_window(s, a, +1);
}

static void init_state(State *s, int p, uint64_t seed) {
    s->p = p; s->rng = seed ? seed : 0x9E3779B97F4A7C15ULL;
    for (int i = 0; i < p; i++) s->w[i] = (unsigned char)rnd(s, 2);
    recompute_all(s);
}

static int flip_bit(State *s, int i) {
    int p = s->p, before = s->cov;
    int aff[N];
    for (int k = 0; k < N; k++) aff[k] = (i - k + p) % p;
    for (int k = 0; k < N; k++) add_window(s, aff[k], -1);
    s->w[i] ^= 1;
    for (int k = 0; k < N; k++) s->wval[aff[k]] = window_at(s, aff[k]);
    for (int k = 0; k < N; k++) add_window(s, aff[k], +1);
    return s->cov - before;
}

static void force_window(State *s, int a, int x) {
    int p = s->p;
    int xb[N];
    for (int i = 0; i < N; i++) xb[i] = (x >> (N - 1 - i)) & 1;
    int aff[32], na = 0;
    int seen[128]; memset(seen, 0, sizeof seen);
    for (int t = 0; t < N; t++) {
        int pos = (a + t) % p;
        for (int k = 0; k < N; k++) {
            int a2 = (pos - k + p) % p;
            if (!seen[a2]) { seen[a2] = 1; aff[na++] = a2; }
        }
    }
    for (int k = 0; k < na; k++) add_window(s, aff[k], -1);
    for (int t = 0; t < N; t++) s->w[(a + t) % p] = (unsigned char)xb[t];
    for (int k = 0; k < na; k++) s->wval[aff[k]] = window_at(s, aff[k]);
    for (int k = 0; k < na; k++) add_window(s, aff[k], +1);
}

static int pick_uncovered(State *s, int *out) {
    int c = 0;
    for (int y = 0; y < T; y++) if (s->ccount[y] == 0) out[c++] = y;
    return c;
}

/* returns 1 if found */
static int anneal(int p, uint64_t seed, long max_steps, State *out) {
    State s; init_state(&s, p, seed);
    int cur = s.cov, best = cur;
    unsigned char bestw[128]; memcpy(bestw, s.w, p);
    int unc[T];
    for (long step = 0; step < max_steps; step++) {
        if (cur == T) { memcpy(out, &s, sizeof(State)); return 1; }
        double frac = (double)step / (double)max_steps;
        double temp = 2.5 * (1.0 - frac) + 0.03;
        double r = rndd(&s);
        if (r < 0.80) {
            int i = rnd(&s, p);
            int d = flip_bit(&s, i);
            int nw = cur + d;
            if (nw >= cur || rndd(&s) < exp((double)(nw - cur) / temp)) {
                cur = nw;
            } else {
                flip_bit(&s, i); /* revert */
            }
        } else {
            int nu = pick_uncovered(&s, unc);
            if (nu > 0) {
                int y = unc[rnd(&s, nu)];
                int x = sup[y][rnd(&s, supn[y])];
                int a = rnd(&s, p);
                unsigned char snap[128]; memcpy(snap, s.w, p);
                int oldcur = cur;
                force_window(&s, a, x);
                int nw = s.cov;
                if (nw >= cur || rndd(&s) < exp((double)(nw - cur) / temp)) {
                    cur = nw;
                } else {
                    memcpy(s.w, snap, p); recompute_all(&s); cur = oldcur;
                }
            }
        }
        if (cur > best) { best = cur; memcpy(bestw, s.w, p); }
        if (step % 60000 == 59999 && best < T) {
            memcpy(s.w, bestw, p);
            int npert = p / 4; if (npert < 1) npert = 1;
            for (int k = 0; k < npert; k++) flip_bit(&s, rnd(&s, p));
            recompute_all(&s); cur = s.cov;
        }
    }
    memcpy(s.w, bestw, p); recompute_all(&s);
    memcpy(out, &s, sizeof(State));
    return s.cov == T;
}

static int verify(State *s) {
    uint64_t lo = 0, hi = 0;
    for (int a = 0; a < s->p; a++) {
        int x = window_at(s, a);
        lo |= delmask_lo[x]; hi |= delmask_hi[x];
    }
    return lo == ~0ULL && hi == ~0ULL;
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: %s p seed0 tries max_steps\n", argv[0]); return 2; }
    int p = atoi(argv[1]);
    uint64_t seed0 = strtoull(argv[2], NULL, 10);
    int tries = atoi(argv[3]);
    long max_steps = atol(argv[4]);
    precompute();
    State s;
    for (int t = 0; t < tries; t++) {
        uint64_t seed = seed0 + (uint64_t)t * 0x9E3779B97F4A7C15ULL + 12345;
        int ok = anneal(p, seed, max_steps, &s);
        if (ok && verify(&s)) {
            printf("FOUND p=%d seed=%llu word=", p, (unsigned long long)seed);
            for (int i = 0; i < p; i++) putchar('0' + s.w[i]);
            printf("\n"); fflush(stdout);
            return 0;
        } else {
            printf("p=%d try=%d best_cov=%d\n", p, t, s.cov); fflush(stdout);
        }
    }
    printf("NOT_FOUND p=%d\n", p);
    return 1;
}
