/*
 * qldpc_w6_cert.c
 * Exact zero-float ISO C11 certifier for:
 *   1. Exact distance closure of the non-abelian weight-8 girth-6 code
 *      NA_Z15rt4Z6_180_12_15_w8 (closing the prior [15, 16] bracket to d = 15).
 *   2. Exact weight-6 girth-6 structured qLDPC frontier across abelian (BB/GB)
 *      and non-abelian (2BGA) groups of blocklength n in [144, 288], paired
 *      with a 1,400-draw matched random null ensemble (200 draws per group).
 *   3. Exact Q[i] 12-port dual-plaquette weight-6 stabilizer coupler array
 *      (Schur complement, Cayley scattering, 12-pivot Sylvester passivity)
 *      contrasted against pure-integer IEEE-754 binary64 LU arithmetic across
 *      both a passive high-Q pole sweep and an active-defect false-passive cliff.
 *
 * Build (release):
 *   cc -std=c11 -O3 -Wall -Wextra -Werror -pedantic qldpc_w6_cert.c -o qldpc_w6_cert
 * Build (sanitized):
 *   cc -std=c11 -O2 -g -Wall -Wextra -Werror -pedantic \
 *      -fsanitize=address,undefined -fno-omit-frame-pointer \
 *      qldpc_w6_cert.c -o qldpc_w6_cert_san
 *
 * Constraints: pure ISO C11, zero hardware floating point, zero dynamic allocation,
 * zero compiler extensions (__int128, __builtin_*).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ========================================================================= */
/* 0. Fail-closed guard and portable bit utilities                           */
/* ========================================================================= */

static void fail_closed(const char *msg) {
    fprintf(stderr, "FATAL: %s\n", msg);
    exit(2);
}

static int pop64(uint64_t x) {
    x = x - ((x >> 1) & 0x5555555555555555ULL);
    x = (x & 0x3333333333333333ULL) + ((x >> 2) & 0x3333333333333333ULL);
    x = (x + (x >> 4)) & 0x0F0F0F0F0F0F0F0FULL;
    return (int)((x * 0x0101010101010101ULL) >> 56);
}

static int ctz64(uint64_t x) {
    static const uint8_t debruijn[64] = {
         0,  1, 48,  2, 57, 49, 28,  3, 61, 58, 50, 42, 38, 29, 17,  4,
        62, 55, 59, 36, 53, 51, 43, 22, 45, 39, 33, 30, 24, 18, 12,  5,
        63, 47, 56, 27, 60, 41, 37, 16, 54, 35, 52, 21, 44, 32, 23, 11,
        46, 26, 40, 15, 34, 20, 31, 10, 25, 14, 19,  9, 13,  8,  7,  6
    };
    uint64_t lsb = x & (0ULL - x);
    return (int)debruijn[(lsb * 0x03F79D71B4CB0A89ULL) >> 58];
}

static int clz32(uint32_t x) {
    int n = 0;
    if (x == 0U) return 32;
    if ((x & 0xFFFF0000U) == 0U) { n += 16; x <<= 16; }
    if ((x & 0xFF000000U) == 0U) { n += 8;  x <<= 8;  }
    if ((x & 0xF0000000U) == 0U) { n += 4;  x <<= 4;  }
    if ((x & 0xC0000000U) == 0U) { n += 2;  x <<= 2;  }
    if ((x & 0x80000000U) == 0U) { n += 1; }
    return n;
}

static int clz64(uint64_t x) {
    uint32_t hi = (uint32_t)(x >> 32);
    if (hi != 0U) return clz32(hi);
    return 32 + clz32((uint32_t)(x & 0xFFFFFFFFULL));
}

static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b != 0ULL) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

/* ========================================================================= */
/* 1. Exact GF(2) qLDPC algebra, orbit-broken B&B, and matched random null   */
/* ========================================================================= */

#define MAX_G   144
#define MAX_N   288
#define NW      5
#define SW      3
#define HT_BITS 12
#define HT_SIZE (1 << HT_BITS)

typedef struct { uint64_t w[NW]; } Bits;
typedef struct { uint64_t w[SW]; } Synd;

static void b_zero(Bits *b) {
    for (int i = 0; i < NW; ++i) b->w[i] = 0ULL;
}
static int b_is_zero(const Bits *b) {
    uint64_t a = 0ULL;
    for (int i = 0; i < NW; ++i) a |= b->w[i];
    return a == 0ULL;
}
static int b_get(const Bits *b, int idx) {
    return (int)((b->w[idx >> 6] >> (idx & 63)) & 1ULL);
}
static void b_set(Bits *b, int idx) {
    b->w[idx >> 6] |= (1ULL << (idx & 63));
}
static void b_flip(Bits *b, int idx) {
    b->w[idx >> 6] ^= (1ULL << (idx & 63));
}
static void b_xor_into(Bits *dst, const Bits *src) {
    for (int i = 0; i < NW; ++i) dst->w[i] ^= src->w[i];
}
static void b_or_into(Bits *dst, const Bits *src) {
    for (int i = 0; i < NW; ++i) dst->w[i] |= src->w[i];
}
static int b_wt(const Bits *b) {
    int s = 0;
    for (int i = 0; i < NW; ++i) s += pop64(b->w[i]);
    return s;
}
static int b_and_wt(const Bits *a, const Bits *b) {
    int s = 0;
    for (int i = 0; i < NW; ++i) s += pop64(a->w[i] & b->w[i]);
    return s;
}
static int b_and_not_wt(const Bits *a, const Bits *ban) {
    int s = 0;
    for (int i = 0; i < NW; ++i) s += pop64(a->w[i] & ~ban->w[i]);
    return s;
}
static int b_first_and_not(const Bits *a, const Bits *ban) {
    for (int i = 0; i < NW; ++i) {
        uint64_t x = a->w[i] & ~ban->w[i];
        if (x) return (i << 6) + ctz64(x);
    }
    return -1;
}
static int b_pop_lsb(Bits *b) {
    for (int i = 0; i < NW; ++i) {
        uint64_t x = b->w[i];
        if (x) {
            int bit = ctz64(x);
            b->w[i] = x & (x - 1ULL);
            return (i << 6) + bit;
        }
    }
    return -1;
}
static int b_eq(const Bits *a, const Bits *b) {
    for (int i = 0; i < NW; ++i) if (a->w[i] != b->w[i]) return 0;
    return 1;
}

static void s_zero(Synd *s) {
    for (int i = 0; i < SW; ++i) s->w[i] = 0ULL;
}
static int s_is_zero(const Synd *s) {
    return (s->w[0] | s->w[1] | s->w[2]) == 0ULL;
}
static void s_set(Synd *s, int idx) {
    s->w[idx >> 6] |= (1ULL << (idx & 63));
}
static Synd s_xor(Synd a, Synd b) {
    Synd r;
    r.w[0] = a.w[0] ^ b.w[0];
    r.w[1] = a.w[1] ^ b.w[1];
    r.w[2] = a.w[2] ^ b.w[2];
    return r;
}
static int s_eq(const Synd *a, const Synd *b) {
    return a->w[0] == b->w[0] && a->w[1] == b->w[1] && a->w[2] == b->w[2];
}
static int s_wt(const Synd *s) {
    return pop64(s->w[0]) + pop64(s->w[1]) + pop64(s->w[2]);
}
static uint32_t s_hash(const Synd *s) {
    uint64_t h = s->w[0] * 0x9E3779B97F4A7C15ULL
               ^ s->w[1] * 0xBF58476D1CE4E5B9ULL
               ^ s->w[2] * 0x94D049BB133111EBULL;
    h ^= h >> 30;
    h *= 0xBF58476D1CE4E5B9ULL;
    h ^= h >> 27;
    return (uint32_t)(h & (uint64_t)(HT_SIZE - 1));
}

typedef struct {
    int L;
    int is_abelian;
    uint8_t mul[MAX_G][MAX_G];
    uint8_t inv[MAX_G];
} Group;

static void finalize_group(Group *G) {
    int L = G->L;
    if (L <= 0 || L > MAX_G) fail_closed("invalid group order");
    for (int a = 0; a < L; ++a) {
        int found = 0;
        for (int b = 0; b < L; ++b) {
            if (G->mul[a][b] == 0 && G->mul[b][a] == 0) {
                G->inv[a] = (uint8_t)b;
                found = 1;
                break;
            }
        }
        if (!found) fail_closed("group element missing inverse");
    }
    G->is_abelian = 1;
    for (int a = 0; a < L; ++a) {
        for (int b = 0; b < L; ++b) {
            if (G->mul[a][b] != G->mul[b][a]) G->is_abelian = 0;
        }
    }
    /* Verify associativity exhaustively */
    for (int a = 0; a < L; ++a) {
        for (int b = 0; b < L; ++b) {
            uint8_t ab = G->mul[a][b];
            for (int c = 0; c < L; ++c) {
                if (G->mul[ab][c] != G->mul[a][G->mul[b][c]]) {
                    fail_closed("group multiplication not associative");
                }
            }
        }
    }
}

static void grp_cyclic(Group *G, int L) {
    G->L = L;
    for (int a = 0; a < L; ++a) {
        for (int b = 0; b < L; ++b) G->mul[a][b] = (uint8_t)((a + b) % L);
    }
    finalize_group(G);
}

static void grp_prod2(Group *G, int m, int l) {
    int L = m * l;
    G->L = L;
    for (int a1 = 0; a1 < m; ++a1) {
        for (int b1 = 0; b1 < l; ++b1) {
            int x = a1 * l + b1;
            for (int a2 = 0; a2 < m; ++a2) {
                for (int b2 = 0; b2 < l; ++b2) {
                    int y = a2 * l + b2;
                    G->mul[x][y] = (uint8_t)(((a1 + a2) % m) * l + ((b1 + b2) % l));
                }
            }
        }
    }
    finalize_group(G);
}

static void grp_semidirect(Group *G, int m, int l, int c) {
    int L = m * l;
    int cp[MAX_G];
    cp[0] = 1 % m;
    for (int i = 1; i <= l; ++i) cp[i] = (cp[i - 1] * c) % m;
    if (cp[l] != 1 % m) fail_closed("invalid semidirect action order");
    G->L = L;
    for (int a1 = 0; a1 < m; ++a1) {
        for (int b1 = 0; b1 < l; ++b1) {
            int x = a1 * l + b1;
            for (int a2 = 0; a2 < m; ++a2) {
                for (int b2 = 0; b2 < l; ++b2) {
                    int y = a2 * l + b2;
                    int na = (a1 + cp[b1] * a2) % m;
                    int nb = (b1 + b2) % l;
                    G->mul[x][y] = (uint8_t)(na * l + nb);
                }
            }
        }
    }
    finalize_group(G);
}

typedef struct {
    int rank;
    int n;
    int piv_col[MAX_N];
    Bits rows[MAX_N];
} RREF;

static void compute_rref(const Bits *mat, int m, int n, RREF *out) {
    Bits tmp[MAX_G];
    if (m > MAX_G || n > MAX_N) fail_closed("RREF dimension overflow");
    for (int i = 0; i < m; ++i) tmp[i] = mat[i];
    int r = 0;
    for (int col = 0; col < n && r < m; ++col) {
        int piv = -1;
        for (int i = r; i < m; ++i) {
            if (b_get(&tmp[i], col)) { piv = i; break; }
        }
        if (piv < 0) continue;
        if (piv != r) { Bits sw = tmp[r]; tmp[r] = tmp[piv]; tmp[piv] = sw; }
        for (int i = 0; i < m; ++i) {
            if (i != r && b_get(&tmp[i], col)) b_xor_into(&tmp[i], &tmp[r]);
        }
        out->piv_col[r] = col;
        out->rows[r] = tmp[r];
        r++;
    }
    out->rank = r;
    out->n = n;
}

static int in_rowspace(const RREF *rr, Bits v) {
    for (int i = 0; i < rr->rank; ++i) {
        if (b_get(&v, rr->piv_col[i])) b_xor_into(&v, &rr->rows[i]);
    }
    return b_is_zero(&v);
}

static void build_2bga(const Group *G, const int *sa, int wa, const int *sb, int wb,
                       Bits *hx, Bits *hz) {
    int L = G->L;
    for (int x = 0; x < L; ++x) { b_zero(&hx[x]); b_zero(&hz[x]); }
    for (int x = 0; x < L; ++x) {
        for (int i = 0; i < wa; ++i) {
            int y = (int)G->mul[G->inv[sa[i]]][x];
            b_flip(&hx[x], y);
            b_flip(&hz[y], L + x);
        }
        for (int j = 0; j < wb; ++j) {
            int y = (int)G->mul[x][G->inv[sb[j]]];
            b_flip(&hx[x], L + y);
            b_flip(&hz[y], x);
        }
    }
    /* Verify CSS orthogonality H_X * H_Z^T = 0 */
    for (int i = 0; i < L; ++i) {
        for (int j = 0; j < L; ++j) {
            if ((b_and_wt(&hx[i], &hz[j]) & 1) != 0) {
                fail_closed("CSS orthogonality violation");
            }
        }
    }
}

static int tanner_girth(const Bits *H, int m, int n) {
    int best = 1000;
    int adj_chk[MAX_G][16];
    int deg_chk[MAX_G];
    int adj_bit[MAX_N][16];
    int deg_bit[MAX_N];
    for (int r = 0; r < m; ++r) deg_chk[r] = 0;
    for (int c = 0; c < n; ++c) deg_bit[c] = 0;
    for (int r = 0; r < m; ++r) {
        for (int c = 0; c < n; ++c) {
            if (b_get(&H[r], c)) {
                if (deg_chk[r] >= 16 || deg_bit[c] >= 16) fail_closed("degree overflow");
                adj_chk[r][deg_chk[r]++] = c;
                adj_bit[c][deg_bit[c]++] = r;
            }
        }
    }
    int total = m + n;
    int dist[MAX_G + MAX_N];
    int parent[MAX_G + MAX_N];
    int q[MAX_G + MAX_N];
    for (int start = 0; start < m; ++start) {
        for (int i = 0; i < total; ++i) { dist[i] = -1; parent[i] = -1; }
        int qh = 0, qt = 0;
        dist[start] = 0;
        q[qt++] = start;
        while (qh < qt) {
            int u = q[qh++];
            if (dist[u] * 2 >= best) continue;
            if (u < m) {
                for (int k = 0; k < deg_chk[u]; ++k) {
                    int v = m + adj_chk[u][k];
                    if (dist[v] < 0) {
                        dist[v] = dist[u] + 1;
                        parent[v] = u;
                        q[qt++] = v;
                    } else if (parent[u] != v) {
                        int cyc = dist[u] + dist[v] + 1;
                        if (cyc < best) best = cyc;
                    }
                }
            } else {
                int c = u - m;
                for (int k = 0; k < deg_bit[c]; ++k) {
                    int v = adj_bit[c][k];
                    if (dist[v] < 0) {
                        dist[v] = dist[u] + 1;
                        parent[v] = u;
                        q[qt++] = v;
                    } else if (parent[u] != v) {
                        int cyc = dist[u] + dist[v] + 1;
                        if (cyc < best) best = cyc;
                    }
                }
            }
        }
    }
    return best;
}

typedef struct {
    int n;
    int m_chk;
    int m_stab;
    const Bits *H_chk;
    const Bits *H_stab;
    const RREF *stab_rref;
    Bits valid_mask;
    uint8_t stab_half[MAX_G];
    int col_nstabs[MAX_N];
    uint8_t col_stabs[MAX_N][16];
    Synd col_mask[MAX_N];
    int max_col_wt;
    int ht_head[HT_SIZE];
    int ht_next[MAX_N];
    uint64_t nodes;
    uint64_t node_limit;
    int hit_limit;
    int found;
    Bits witness;
} Solver;

static int apply_bit(const Solver *S, int c, Bits *v, Synd *synd, Bits *ban, uint8_t *stab_ov) {
    b_set(v, c);
    b_set(ban, c);
    *synd = s_xor(*synd, S->col_mask[c]);
    int ns = S->col_nstabs[c];
    for (int i = 0; i < ns; ++i) {
        int sr = (int)S->col_stabs[c][i];
        stab_ov[sr]++;
        if (stab_ov[sr] > S->stab_half[sr]) return 0;
        if (stab_ov[sr] == S->stab_half[sr]) {
            b_or_into(ban, &S->H_stab[sr]);
        }
    }
    return 1;
}

static void dfs(Solver *S, Bits v, int rem, Synd synd, Bits ban, uint8_t stab_ov[MAX_G]) {
    if (S->found || S->hit_limit) return;
    S->nodes++;
    if (S->nodes > S->node_limit) { S->hit_limit = 1; return; }

    for (;;) {
        if (s_is_zero(&synd)) {
            if (rem == 0 && !in_rowspace(S->stab_rref, v)) {
                S->found = 1;
                S->witness = v;
            }
            return;
        }
        if (rem == 0) return;

        int sw = s_wt(&synd);
        if (sw > rem * S->max_col_wt) return;

        if (rem == 1) {
            uint32_t h = s_hash(&synd);
            for (int c = S->ht_head[h]; c >= 0; c = S->ht_next[c]) {
                if (!b_get(&ban, c) && s_eq(&synd, &S->col_mask[c])) {
                    Bits cv = v;
                    b_set(&cv, c);
                    if (!in_rowspace(S->stab_rref, cv)) {
                        S->found = 1;
                        S->witness = cv;
                        return;
                    }
                }
            }
            return;
        }

        int best_r = -1;
        int best_cnt = S->n + 1;
        int forced_c = -1;
        int pack_cnt = 0;
        Bits pack_union;
        b_zero(&pack_union);

        for (int k = 0; k < SW; ++k) {
            uint64_t mask = synd.w[k];
            while (mask) {
                int bit = ctz64(mask);
                mask &= (mask - 1ULL);
                int r = (k << 6) + bit;
                int cnt = b_and_not_wt(&S->H_chk[r], &ban);
                if (cnt == 0) return;
                if (cnt == 1) {
                    forced_c = b_first_and_not(&S->H_chk[r], &ban);
                    best_cnt = 1;
                    best_r = r;
                    break;
                }
                if (cnt < best_cnt) { best_cnt = cnt; best_r = r; }
                int disj = 1;
                for (int w = 0; w < NW; ++w) {
                    if ((S->H_chk[r].w[w] & ~ban.w[w]) & pack_union.w[w]) { disj = 0; break; }
                }
                if (disj) {
                    pack_cnt++;
                    if (pack_cnt > rem) return;
                    for (int w = 0; w < NW; ++w) {
                        pack_union.w[w] |= (S->H_chk[r].w[w] & ~ban.w[w]);
                    }
                }
            }
            if (best_cnt == 1) break;
        }

        if (best_cnt == 1) {
            if (!apply_bit(S, forced_c, &v, &synd, &ban, stab_ov)) return;
            rem--;
            continue;
        }

        if (pack_cnt == rem) {
            int changed = 0;
            for (int w = 0; w < NW; ++w) {
                uint64_t new_ban = (ban.w[w] | ~pack_union.w[w]) & S->valid_mask.w[w];
                if (new_ban != ban.w[w]) { ban.w[w] = new_ban; changed = 1; }
            }
            if (changed) continue;
        }

        if (rem == 2) {
            Bits cands;
            for (int w = 0; w < NW; ++w) cands.w[w] = S->H_chk[best_r].w[w] & ~ban.w[w];
            while (!b_is_zero(&cands)) {
                int c1 = b_pop_lsb(&cands);
                Synd s2 = s_xor(synd, S->col_mask[c1]);
                uint32_t h = s_hash(&s2);
                for (int c2 = S->ht_head[h]; c2 >= 0; c2 = S->ht_next[c2]) {
                    if (c2 != c1 && !b_get(&ban, c2) && s_eq(&s2, &S->col_mask[c2])) {
                        Bits cv = v;
                        b_set(&cv, c1);
                        b_set(&cv, c2);
                        if (!in_rowspace(S->stab_rref, cv)) {
                            S->found = 1;
                            S->witness = cv;
                            return;
                        }
                    }
                }
            }
            return;
        }

        Bits cands;
        for (int w = 0; w < NW; ++w) cands.w[w] = S->H_chk[best_r].w[w] & ~ban.w[w];
        Bits local_ban = ban;
        while (!b_is_zero(&cands)) {
            int c = b_pop_lsb(&cands);
            b_set(&local_ban, c);
            Bits nv = v;
            Synd ns = synd;
            Bits nb = local_ban;
            uint8_t nov[MAX_G];
            memcpy(nov, stab_ov, (size_t)S->m_stab);
            if (apply_bit(S, c, &nv, &ns, &nb, nov)) {
                dfs(S, nv, rem - 1, ns, nb, nov);
                if (S->found || S->hit_limit) return;
            }
        }
        return;
    }
}

static uint64_t lcg_next(uint64_t *st) {
    *st = (*st) * 6364136223846793005ULL + 1442695040888963407ULL;
    return *st;
}

static int isd_ub(const Bits *H_chk, int m, int n, const RREF *stab_rr,
                  int trials, uint64_t seed, Bits *best_w) {
    int best = n + 1;
    uint64_t rng = seed;
    Bits ker[MAX_N];
    for (int tr = 0; tr < trials; ++tr) {
        int perm[MAX_N];
        for (int i = 0; i < n; ++i) perm[i] = i;
        for (int i = n - 1; i > 0; --i) {
            int j = (int)((lcg_next(&rng) >> 16) % (uint64_t)(i + 1));
            int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
        }
        Bits mat[MAX_G];
        for (int r = 0; r < m; ++r) mat[r] = H_chk[r];
        int piv_col[MAX_G];
        int is_piv[MAX_N];
        for (int i = 0; i < n; ++i) is_piv[i] = 0;
        int rk = 0;
        for (int pi = 0; pi < n && rk < m; ++pi) {
            int c = perm[pi];
            int piv = -1;
            for (int r = rk; r < m; ++r) if (b_get(&mat[r], c)) { piv = r; break; }
            if (piv < 0) continue;
            if (piv != rk) { Bits sw = mat[rk]; mat[rk] = mat[piv]; mat[piv] = sw; }
            for (int r = 0; r < m; ++r) if (r != rk && b_get(&mat[r], c)) b_xor_into(&mat[r], &mat[rk]);
            piv_col[rk++] = c;
            is_piv[c] = 1;
        }
        int nker = 0;
        for (int c = 0; c < n; ++c) {
            if (is_piv[c]) continue;
            Bits v; b_zero(&v); b_set(&v, c);
            for (int r = 0; r < rk; ++r) if (b_get(&mat[r], c)) b_set(&v, piv_col[r]);
            int wt = b_wt(&v);
            if (wt < best && !in_rowspace(stab_rr, v)) { best = wt; *best_w = v; }
            if (nker < MAX_N) ker[nker++] = v;
        }
        int lim = nker < 48 ? nker : 48;
        for (int i = 0; i < lim; ++i) {
            for (int j = i + 1; j < lim; ++j) {
                Bits v = ker[i]; b_xor_into(&v, &ker[j]);
                int wt = b_wt(&v);
                if (wt < best && !in_rowspace(stab_rr, v)) { best = wt; *best_w = v; }
            }
        }
    }
    return best;
}

static void verify_aut_perm(const Bits *H, int L, const uint8_t *perm) {
    for (int x = 0; x < L; ++x) {
        Bits img; b_zero(&img);
        for (int y = 0; y < L; ++y) {
            if (b_get(&H[x], y)) b_set(&img, (int)perm[y]);
            if (b_get(&H[x], L + y)) b_set(&img, L + (int)perm[y]);
        }
        if (!b_eq(&img, &H[perm[x]])) fail_closed("orbit generator is not a code automorphism");
    }
}

static void compute_verified_orbits(const Group *G, const int *sa, int wa,
                                    const int *sb, int wb,
                                    const Bits *hx, const Bits *hz,
                                    int *out_n_orbits, int *orbit_id, int *orbit_rep) {
    int L = G->L;
    int inA[MAX_G], inB[MAX_G];
    for (int i = 0; i < L; ++i) { inA[i] = 0; inB[i] = 0; }
    for (int i = 0; i < wa; ++i) inA[sa[i]] ^= 1;
    for (int j = 0; j < wb; ++j) inB[sb[j]] ^= 1;

    int U[MAX_G], nU = 0, V[MAX_G], nV = 0;
    for (int u = 0; u < L; ++u) {
        int ok = 1;
        for (int g = 0; g < L; ++g) {
            int conj = (int)G->mul[G->mul[u][g]][G->inv[u]];
            if (inA[conj] != inA[g]) { ok = 0; break; }
        }
        if (ok) {
            uint8_t perm[MAX_G];
            for (int y = 0; y < L; ++y) perm[y] = G->mul[u][y];
            verify_aut_perm(hx, L, perm);
            verify_aut_perm(hz, L, perm);
            U[nU++] = u;
        }
    }
    for (int v = 0; v < L; ++v) {
        int ok = 1;
        for (int g = 0; g < L; ++g) {
            int conj = (int)G->mul[G->mul[G->inv[v]][g]][v];
            if (inB[conj] != inB[g]) { ok = 0; break; }
        }
        if (ok) {
            uint8_t perm[MAX_G];
            for (int y = 0; y < L; ++y) perm[y] = G->mul[y][v];
            verify_aut_perm(hx, L, perm);
            verify_aut_perm(hz, L, perm);
            V[nV++] = v;
        }
    }

    int comp[MAX_G], crep[MAX_G], nc = 0;
    for (int i = 0; i < L; ++i) comp[i] = -1;
    for (int i = 0; i < L; ++i) {
        if (comp[i] >= 0) continue;
        int q[MAX_G], qh = 0, qt = 0;
        comp[i] = nc; crep[nc] = i; q[qt++] = i;
        while (qh < qt) {
            int x = q[qh++];
            for (int ui = 0; ui < nU; ++ui) {
                int nx = (int)G->mul[U[ui]][x];
                if (comp[nx] < 0) { comp[nx] = nc; q[qt++] = nx; }
            }
            for (int vi = 0; vi < nV; ++vi) {
                int nx = (int)G->mul[x][V[vi]];
                if (comp[nx] < 0) { comp[nx] = nc; q[qt++] = nx; }
            }
        }
        nc++;
    }
    *out_n_orbits = 2 * nc;
    for (int c = 0; c < nc; ++c) {
        orbit_rep[c] = crep[c];
        orbit_rep[nc + c] = L + crep[c];
    }
    for (int x = 0; x < L; ++x) {
        orbit_id[x] = comp[x];
        orbit_id[L + x] = nc + comp[x];
    }
}

static void exact_side_distance(const Bits *H_chk, const Bits *H_stab, const RREF *stab_rr,
                                int L, int n, int n_orbits, const int *orbit_id,
                                const int *orbit_rep, uint64_t node_budget,
                                int *out_d, uint64_t *out_nodes, Bits *out_wit) {
    Bits ub_wit; b_zero(&ub_wit);
    int ub = isd_ub(H_chk, L, n, stab_rr, 16, 0xA1E7E1A2026ULL, &ub_wit);

    Solver S;
    memset(&S, 0, sizeof(S));
    S.n = n; S.m_chk = L; S.m_stab = L;
    S.H_chk = H_chk; S.H_stab = H_stab; S.stab_rref = stab_rr;
    S.node_limit = node_budget;
    b_zero(&S.valid_mask);
    for (int c = 0; c < n; ++c) b_set(&S.valid_mask, c);
    for (int i = 0; i < HT_SIZE; ++i) S.ht_head[i] = -1;
    for (int c = 0; c < n; ++c) {
        int cw = 0;
        for (int r = 0; r < L; ++r) {
            if (b_get(&H_chk[r], c)) { s_set(&S.col_mask[c], r); cw++; }
        }
        if (cw > S.max_col_wt) S.max_col_wt = cw;
        uint32_t h = s_hash(&S.col_mask[c]);
        S.ht_next[c] = S.ht_head[h];
        S.ht_head[h] = c;
        for (int r = 0; r < L; ++r) {
            if (b_get(&H_stab[r], c)) {
                if (S.col_nstabs[c] >= 16) fail_closed("col_stabs overflow");
                S.col_stabs[c][S.col_nstabs[c]++] = (uint8_t)r;
            }
        }
    }
    for (int r = 0; r < L; ++r) S.stab_half[r] = (uint8_t)(b_wt(&H_stab[r]) / 2);

    int lb = 1;
    int exact_d = -1;
    for (int t = 1; t < ub; ++t) {
        Bits pb; b_zero(&pb);
        for (int oi = 0; oi < n_orbits; ++oi) {
            Bits v, ban = pb; b_zero(&v);
            Synd sy; s_zero(&sy);
            uint8_t ov[MAX_G]; memset(ov, 0, (size_t)L);
            if (apply_bit(&S, orbit_rep[oi], &v, &sy, &ban, ov)) {
                dfs(&S, v, t - 1, sy, ban, ov);
            }
            if (S.found || S.hit_limit) break;
            for (int c = 0; c < n; ++c) if (orbit_id[c] == oi) b_set(&pb, c);
        }
        if (S.found) {
            exact_d = t;
            *out_wit = S.witness;
            break;
        }
        if (S.hit_limit) fail_closed("B&B node budget exceeded before exact closure");
        lb = t + 1;
    }
    if (exact_d < 0) {
        if (lb != ub) fail_closed("distance bracket failed to close");
        exact_d = ub;
        *out_wit = ub_wit;
    }
    /* Independent witness verification inside C11 */
    if (b_wt(out_wit) != exact_d) fail_closed("witness weight mismatch");
    for (int r = 0; r < L; ++r) {
        if ((b_and_wt(&H_chk[r], out_wit) & 1) != 0) fail_closed("witness fails check");
    }
    if (in_rowspace(stab_rr, *out_wit)) fail_closed("witness is trivial stabilizer");
    *out_d = exact_d;
    *out_nodes = S.nodes;
}

static void bits_to_hex(const Bits *b, int n, char *buf) {
    int nhex = (n + 3) / 4;
    static const char hex[] = "0123456789abcdef";
    int pos = 0;
    for (int i = nhex - 1; i >= 0; --i) {
        int nib = 0;
        for (int j = 0; j < 4; ++j) {
            int idx = i * 4 + j;
            if (idx < n && b_get(b, idx)) nib |= (1 << j);
        }
        buf[pos++] = hex[nib];
    }
    buf[pos] = '\0';
}

typedef enum { GRP_CYCLIC = 0, GRP_PROD2 = 1, GRP_SEMIDIRECT = 2 } GrpKind;

typedef struct {
    const char *name;
    const char *group_label;
    const char *family;
    const char *objective;
    GrpKind gkind;
    int p1, p2, p3;
    int wa, wb;
    int sa[4];
    int sb[4];
} CodeSpec;

static void init_group_from_spec(Group *G, GrpKind kind, int p1, int p2, int p3) {
    if (kind == GRP_CYCLIC) grp_cyclic(G, p1);
    else if (kind == GRP_PROD2) grp_prod2(G, p1, p2);
    else grp_semidirect(G, p1, p2, p3);
}

/* ========================================================================= */
/* 2. Exact fixed-limb BigInt / Q / Q[i] arithmetic (3072-bit, zero malloc)  */
/* ========================================================================= */

#define BI_LIMBS 96

typedef struct {
    int neg;
    int len;
    uint32_t d[BI_LIMBS];
} BigInt;

static void bi_norm(BigInt *a) {
    while (a->len > 0 && a->d[a->len - 1] == 0U) a->len--;
    if (a->len == 0) a->neg = 0;
}
static BigInt bi_zero(void) {
    BigInt a; memset(&a, 0, sizeof(a)); return a;
}
static BigInt bi_from_i64(int64_t v) {
    BigInt a = bi_zero();
    uint64_t mag;
    if (v < 0) {
        a.neg = 1;
        mag = (uint64_t)(-(v + 1)) + 1ULL;
    } else {
        mag = (uint64_t)v;
    }
    if (mag != 0ULL) {
        a.d[0] = (uint32_t)(mag & 0xFFFFFFFFULL);
        a.d[1] = (uint32_t)(mag >> 32);
        a.len = (a.d[1] != 0U) ? 2 : 1;
    }
    return a;
}
static BigInt bi_from_u64(uint64_t v) {
    BigInt a = bi_zero();
    if (v != 0ULL) {
        a.d[0] = (uint32_t)(v & 0xFFFFFFFFULL);
        a.d[1] = (uint32_t)(v >> 32);
        a.len = (a.d[1] != 0U) ? 2 : 1;
    }
    return a;
}
static int bi_is_zero(const BigInt *a) { return a->len == 0; }

static int bi_bitlen(const BigInt *a) {
    if (a->len == 0) return 0;
    return (a->len - 1) * 32 + (32 - clz32(a->d[a->len - 1]));
}
static int bi_get_bit(const BigInt *a, int idx) {
    int w = idx >> 5;
    if (w >= a->len) return 0;
    return (int)((a->d[w] >> (idx & 31)) & 1U);
}
static void bi_set_bit(BigInt *a, int idx) {
    int w = idx >> 5;
    if (w >= BI_LIMBS) fail_closed("BigInt set_bit overflow");
    while (a->len <= w) a->d[a->len++] = 0U;
    a->d[w] |= (1U << (idx & 31));
}
static int bi_cmp_abs(const BigInt *a, const BigInt *b) {
    if (a->len != b->len) return (a->len > b->len) ? 1 : -1;
    for (int i = a->len - 1; i >= 0; --i) {
        if (a->d[i] != b->d[i]) return (a->d[i] > b->d[i]) ? 1 : -1;
    }
    return 0;
}
static int bi_cmp(const BigInt *a, const BigInt *b) {
    if (a->len == 0 && b->len == 0) return 0;
    if (a->neg != b->neg) return a->neg ? -1 : 1;
    int c = bi_cmp_abs(a, b);
    return a->neg ? -c : c;
}
static BigInt bi_neg(BigInt a) {
    if (a.len > 0) a.neg = !a.neg;
    return a;
}
static BigInt bi_add_abs(const BigInt *a, const BigInt *b) {
    BigInt r = bi_zero();
    int n = (a->len > b->len) ? a->len : b->len;
    uint64_t carry = 0ULL;
    for (int i = 0; i < n; ++i) {
        uint64_t av = (i < a->len) ? (uint64_t)a->d[i] : 0ULL;
        uint64_t bv = (i < b->len) ? (uint64_t)b->d[i] : 0ULL;
        uint64_t s = av + bv + carry;
        r.d[i] = (uint32_t)(s & 0xFFFFFFFFULL);
        carry = s >> 32;
    }
    if (carry) {
        if (n >= BI_LIMBS) fail_closed("BigInt add overflow");
        r.d[n++] = (uint32_t)carry;
    }
    r.len = n;
    bi_norm(&r);
    return r;
}
static BigInt bi_sub_abs(const BigInt *a, const BigInt *b) {
    /* Requires |a| >= |b| */
    BigInt r = bi_zero();
    uint64_t borrow = 0ULL;
    for (int i = 0; i < a->len; ++i) {
        uint64_t av = (uint64_t)a->d[i];
        uint64_t bv = (i < b->len) ? (uint64_t)b->d[i] : 0ULL;
        uint64_t d = av - bv - borrow;
        r.d[i] = (uint32_t)(d & 0xFFFFFFFFULL);
        borrow = (d >> 63) & 1ULL;
    }
    r.len = a->len;
    bi_norm(&r);
    return r;
}
static BigInt bi_add(const BigInt *a, const BigInt *b) {
    if (a->neg == b->neg) {
        BigInt r = bi_add_abs(a, b);
        r.neg = a->neg;
        bi_norm(&r);
        return r;
    }
    int c = bi_cmp_abs(a, b);
    if (c == 0) return bi_zero();
    if (c > 0) {
        BigInt r = bi_sub_abs(a, b);
        r.neg = a->neg;
        bi_norm(&r);
        return r;
    } else {
        BigInt r = bi_sub_abs(b, a);
        r.neg = b->neg;
        bi_norm(&r);
        return r;
    }
}
static BigInt bi_mul(const BigInt *a, const BigInt *b) {
    BigInt r = bi_zero();
    if (a->len == 0 || b->len == 0) return r;
    if (a->len + b->len > BI_LIMBS) fail_closed("BigInt mul overflow");
    for (int i = 0; i < a->len; ++i) {
        uint64_t carry = 0ULL;
        uint64_t ai = (uint64_t)a->d[i];
        for (int j = 0; j < b->len; ++j) {
            uint64_t prod = ai * (uint64_t)b->d[j] + (uint64_t)r.d[i + j] + carry;
            r.d[i + j] = (uint32_t)(prod & 0xFFFFFFFFULL);
            carry = prod >> 32;
        }
        int k = i + b->len;
        while (carry) {
            if (k >= BI_LIMBS) fail_closed("BigInt mul carry overflow");
            uint64_t s = (uint64_t)r.d[k] + carry;
            r.d[k] = (uint32_t)(s & 0xFFFFFFFFULL);
            carry = s >> 32;
            k++;
        }
    }
    r.len = a->len + b->len;
    r.neg = (a->neg != b->neg);
    bi_norm(&r);
    return r;
}
static BigInt bi_shl(const BigInt *a, int shift) {
    if (a->len == 0 || shift == 0) return *a;
    int ws = shift >> 5;
    int bs = shift & 31;
    if (a->len + ws + (bs ? 1 : 0) > BI_LIMBS) fail_closed("BigInt shl overflow");
    BigInt r = bi_zero();
    uint32_t carry = 0U;
    for (int i = 0; i < a->len; ++i) {
        uint32_t v = a->d[i];
        r.d[i + ws] = (bs == 0) ? v : ((v << bs) | carry);
        carry = (bs == 0) ? 0U : (v >> (32 - bs));
    }
    r.len = a->len + ws;
    if (carry) r.d[r.len++] = carry;
    r.neg = a->neg;
    bi_norm(&r);
    return r;
}
static BigInt bi_shr(const BigInt *a, int shift) {
    if (a->len == 0 || shift == 0) return *a;
    int ws = shift >> 5;
    int bs = shift & 31;
    if (ws >= a->len) return bi_zero();
    BigInt r = bi_zero();
    int nlen = a->len - ws;
    for (int i = 0; i < nlen; ++i) {
        uint32_t lo = a->d[i + ws] >> bs;
        uint32_t hi = (bs != 0 && (i + ws + 1) < a->len) ? (a->d[i + ws + 1] << (32 - bs)) : 0U;
        r.d[i] = lo | hi;
    }
    r.len = nlen;
    r.neg = a->neg;
    bi_norm(&r);
    return r;
}
static int bi_ctz(const BigInt *a) {
    for (int i = 0; i < a->len; ++i) {
        if (a->d[i] != 0U) {
            return i * 32 + ctz64((uint64_t)a->d[i]);
        }
    }
    return 0;
}
static void bi_divmod_abs(const BigInt *a, const BigInt *b, BigInt *q_out, BigInt *r_out) {
    if (b->len == 0) fail_closed("BigInt division by zero");
    BigInt q = bi_zero(), rem = bi_zero();
    int nb = bi_bitlen(a);
    for (int i = nb - 1; i >= 0; --i) {
        /* rem = (rem << 1) | bit(a, i) */
        uint32_t carry = (uint32_t)bi_get_bit(a, i);
        for (int w = 0; w < rem.len; ++w) {
            uint32_t nc = rem.d[w] >> 31;
            rem.d[w] = (rem.d[w] << 1) | carry;
            carry = nc;
        }
        if (carry) {
            if (rem.len >= BI_LIMBS) fail_closed("BigInt divmod overflow");
            rem.d[rem.len++] = carry;
        }
        if (bi_cmp_abs(&rem, b) >= 0) {
            rem = bi_sub_abs(&rem, b);
            bi_set_bit(&q, i);
        }
    }
    bi_norm(&q);
    bi_norm(&rem);
    if (q_out) *q_out = q;
    if (r_out) *r_out = rem;
}
static BigInt bi_gcd(BigInt u, BigInt v) {
    u.neg = 0; v.neg = 0;
    if (u.len == 0) return v;
    if (v.len == 0) return u;
    int su = bi_ctz(&u);
    int sv = bi_ctz(&v);
    int k = (su < sv) ? su : sv;
    u = bi_shr(&u, su);
    v = bi_shr(&v, sv);
    for (;;) {
        int c = bi_cmp_abs(&u, &v);
        if (c == 0) return bi_shl(&u, k);
        if (c > 0) { BigInt t = u; u = v; v = t; }
        v = bi_sub_abs(&v, &u);
        v = bi_shr(&v, bi_ctz(&v));
    }
}

static uint32_t bi_divmod_u32(BigInt *a, uint32_t div) {
    uint64_t rem = 0ULL;
    for (int i = a->len - 1; i >= 0; --i) {
        uint64_t cur = (rem << 32) | (uint64_t)a->d[i];
        a->d[i] = (uint32_t)(cur / (uint64_t)div);
        rem = cur % (uint64_t)div;
    }
    bi_norm(a);
    return (uint32_t)rem;
}

static void bi_to_dec(const BigInt *a, char *buf, size_t cap) {
    if (a->len == 0) {
        if (cap < 2) fail_closed("dec buf too small");
        buf[0] = '0'; buf[1] = '\0'; return;
    }
    BigInt tmp = *a;
    tmp.neg = 0;
    uint32_t chunks[256];
    int nc = 0;
    while (tmp.len > 0) {
        if (nc >= 256) fail_closed("dec chunk overflow");
        chunks[nc++] = bi_divmod_u32(&tmp, 1000000000U);
    }
    size_t pos = 0;
    if (a->neg) buf[pos++] = '-';
    pos += (size_t)snprintf(buf + pos, cap - pos, "%u", chunks[nc - 1]);
    for (int i = nc - 2; i >= 0; --i) {
        pos += (size_t)snprintf(buf + pos, cap - pos, "%09u", chunks[i]);
    }
    if (pos >= cap) fail_closed("dec string truncated");
}

typedef struct { BigInt num; BigInt den; } Rat;
typedef struct { Rat re; Rat im; } Qi;

static Rat rat_norm(BigInt n, BigInt d) {
    if (d.len == 0) fail_closed("zero denominator in Q");
    if (d.neg) { n = bi_neg(n); d.neg = 0; }
    if (n.len == 0) {
        Rat r; r.num = bi_zero(); r.den = bi_from_u64(1ULL); return r;
    }
    BigInt g = bi_gcd(n, d);
    Rat r;
    if (!(g.len == 1 && g.d[0] == 1U)) {
        BigInt qn, qd;
        bi_divmod_abs(&n, &g, &qn, NULL);
        bi_divmod_abs(&d, &g, &qd, NULL);
        qn.neg = n.neg; bi_norm(&qn);
        r.num = qn; r.den = qd;
    } else {
        r.num = n; r.den = d;
    }
    return r;
}
static Rat rat_i64(int64_t n, int64_t d) {
    return rat_norm(bi_from_i64(n), bi_from_i64(d));
}
static Rat rat_add(const Rat *a, const Rat *b) {
    if (a->num.len == 0) return *b;
    if (b->num.len == 0) return *a;
    BigInt ad = bi_mul(&a->num, &b->den);
    BigInt bc = bi_mul(&b->num, &a->den);
    BigInt num = bi_add(&ad, &bc);
    BigInt den = bi_mul(&a->den, &b->den);
    return rat_norm(num, den);
}
static Rat rat_sub(const Rat *a, const Rat *b) {
    Rat nb = *b; nb.num = bi_neg(nb.num);
    return rat_add(a, &nb);
}
static Rat rat_mul(const Rat *a, const Rat *b) {
    if (a->num.len == 0 || b->num.len == 0) return rat_i64(0, 1);
    BigInt num = bi_mul(&a->num, &b->num);
    BigInt den = bi_mul(&a->den, &b->den);
    return rat_norm(num, den);
}
static Rat rat_div(const Rat *a, const Rat *b) {
    if (b->num.len == 0) fail_closed("division by zero in Q");
    if (a->num.len == 0) return rat_i64(0, 1);
    BigInt num = bi_mul(&a->num, &b->den);
    BigInt den = bi_mul(&a->den, &b->num);
    return rat_norm(num, den);
}
static int rat_is_zero(const Rat *a) { return bi_is_zero(&a->num); }
static int rat_is_pos(const Rat *a) { return a->num.len > 0 && !a->num.neg; }
static int rat_cmp(const Rat *a, const Rat *b) {
    BigInt lhs = bi_mul(&a->num, &b->den);
    BigInt rhs = bi_mul(&b->num, &a->den);
    return bi_cmp(&lhs, &rhs);
}
static void rat_to_str(const Rat *a, char *buf, size_t cap) {
    char nb[1024], db[1024];
    bi_to_dec(&a->num, nb, sizeof(nb));
    bi_to_dec(&a->den, db, sizeof(db));
    if (a->den.len == 1 && a->den.d[0] == 1U) {
        if ((size_t)snprintf(buf, cap, "%s", nb) >= cap) fail_closed("rat str overflow");
    } else {
        if ((size_t)snprintf(buf, cap, "%s/%s", nb, db) >= cap) fail_closed("rat str overflow");
    }
}

static Qi qi_zero(void) { Qi z; z.re = rat_i64(0, 1); z.im = rat_i64(0, 1); return z; }
static Qi qi_make(Rat re, Rat im) { Qi z; z.re = re; z.im = im; return z; }
static int qi_is_zero(const Qi *a) { return rat_is_zero(&a->re) && rat_is_zero(&a->im); }
static Qi qi_conj(const Qi *a) { Qi r = *a; r.im.num = bi_neg(r.im.num); return r; }
static Qi qi_add(const Qi *a, const Qi *b) {
    Qi r; r.re = rat_add(&a->re, &b->re); r.im = rat_add(&a->im, &b->im); return r;
}
static Qi qi_sub(const Qi *a, const Qi *b) {
    Qi r; r.re = rat_sub(&a->re, &b->re); r.im = rat_sub(&a->im, &b->im); return r;
}
static Qi qi_mul(const Qi *a, const Qi *b) {
    Rat ac = rat_mul(&a->re, &b->re);
    Rat bd = rat_mul(&a->im, &b->im);
    Rat ad = rat_mul(&a->re, &b->im);
    Rat bc = rat_mul(&a->im, &b->re);
    Qi r; r.re = rat_sub(&ac, &bd); r.im = rat_add(&ad, &bc); return r;
}
static Rat qi_norm2(const Qi *a) {
    Rat r2 = rat_mul(&a->re, &a->re);
    Rat i2 = rat_mul(&a->im, &a->im);
    return rat_add(&r2, &i2);
}
static Qi qi_inv(const Qi *a) {
    Rat d = qi_norm2(a);
    if (rat_is_zero(&d)) fail_closed("singular Q[i] element");
    Qi c = qi_conj(a);
    Qi r; r.re = rat_div(&c.re, &d); r.im = rat_div(&c.im, &d); return r;
}
static int qi_eq(const Qi *a, const Qi *b) {
    return rat_cmp(&a->re, &b->re) == 0 && rat_cmp(&a->im, &b->im) == 0;
}

/* ========================================================================= */
/* 3. Pure-integer IEEE-754 binary64 (RNE) soft-float (zero hardware float)  */
/* ========================================================================= */

typedef struct { uint64_t hi; uint64_t lo; } U128;

static U128 u128_mul64(uint64_t a, uint64_t b) {
    uint64_t a0 = a & 0xFFFFFFFFULL, a1 = a >> 32;
    uint64_t b0 = b & 0xFFFFFFFFULL, b1 = b >> 32;
    uint64_t p00 = a0 * b0;
    uint64_t p01 = a0 * b1;
    uint64_t p10 = a1 * b0;
    uint64_t p11 = a1 * b1;
    uint64_t mid = (p00 >> 32) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
    U128 r;
    r.lo = (p00 & 0xFFFFFFFFULL) | (mid << 32);
    r.hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
    return r;
}

static uint64_t f64_pack_rne(uint64_t sign, int exp, uint64_t sig, int round_bit, int sticky) {
    /* sig has 53 bits with bit 52 set (1 << 52 <= sig < 1 << 53), value = sig * 2^(exp - 52) */
    if (exp < -1022) {
        int shift = -1022 - exp;
        if (shift > 54) {
            return sign << 63;
        }
        int rb = 0, st = sticky | round_bit;
        for (int i = 0; i < shift; ++i) {
            if (i < shift - 1) st |= (int)(sig & 1ULL);
            else rb = (int)(sig & 1ULL);
            sig >>= 1;
        }
        if (rb && (st || (sig & 1ULL))) sig++;
        if (sig >= (1ULL << 52)) return (sign << 63) | (1ULL << 52);
        return (sign << 63) | sig;
    }
    if (round_bit && (sticky || (sig & 1ULL))) {
        sig++;
        if (sig == (1ULL << 53)) {
            sig >>= 1;
            exp++;
        }
    }
    if (exp > 1023) return (sign << 63) | (0x7FFULL << 52);
    return (sign << 63) | ((uint64_t)(exp + 1023) << 52) | (sig & ((1ULL << 52) - 1ULL));
}

static void f64_unpack(uint64_t bits, uint64_t *sign, int *exp, uint64_t *sig, int *is_zero) {
    *sign = bits >> 63;
    uint64_t e = (bits >> 52) & 0x7FFULL;
    uint64_t f = bits & ((1ULL << 52) - 1ULL);
    if (e == 0x7FFULL) fail_closed("Inf/NaN in soft-f64");
    if (e == 0ULL) {
        if (f == 0ULL) { *is_zero = 1; *exp = 0; *sig = 0ULL; return; }
        int lz = clz64(f) - 11;
        *is_zero = 0;
        *sig = f << lz;
        *exp = -1022 - lz;
        return;
    }
    *is_zero = 0;
    *exp = (int)e - 1023;
    *sig = (1ULL << 52) | f;
}

static uint64_t f64_neg(uint64_t a) {
    if ((a & 0x7FFFFFFFFFFFFFFFULL) == 0ULL) return 0ULL;
    return a ^ (1ULL << 63);
}
static int f64_abs_lt(uint64_t a, uint64_t b) {
    return (a & 0x7FFFFFFFFFFFFFFFULL) < (b & 0x7FFFFFFFFFFFFFFFULL);
}
static int f64_is_pos(uint64_t a) {
    return (a >> 63) == 0ULL && (a & 0x7FFFFFFFFFFFFFFFULL) != 0ULL;
}
static int f64_is_neg(uint64_t a) {
    return (a >> 63) == 1ULL && (a & 0x7FFFFFFFFFFFFFFFULL) != 0ULL;
}
static int f64_cmp(uint64_t a, uint64_t b) {
    if ((a & 0x7FFFFFFFFFFFFFFFULL) == 0ULL && (b & 0x7FFFFFFFFFFFFFFFULL) == 0ULL) return 0;
    uint64_t sa = a >> 63, sb = b >> 63;
    if (sa != sb) return sa ? -1 : 1;
    uint64_t ma = a & 0x7FFFFFFFFFFFFFFFULL, mb = b & 0x7FFFFFFFFFFFFFFFULL;
    if (ma == mb) return 0;
    return (sa ? (ma > mb ? -1 : 1) : (ma > mb ? 1 : -1));
}

static uint64_t f64_add(uint64_t a, uint64_t b) {
    uint64_t sa, sb, ma, mb;
    int ea, eb, za, zb;
    f64_unpack(a, &sa, &ea, &ma, &za);
    f64_unpack(b, &sb, &eb, &mb, &zb);
    if (za) return zb ? 0ULL : b;
    if (zb) return a;
    if (ea < eb || (ea == eb && ma < mb)) {
        uint64_t ts = sa; sa = sb; sb = ts;
        int te = ea; ea = eb; eb = te;
        uint64_t tm = ma; ma = mb; mb = tm;
    }
    int diff = ea - eb;
    /* Keep 3 guard/round/sticky bits: shift mantissas left by 3 (56 bits) */
    uint64_t xa = ma << 3;
    uint64_t xb;
    if (diff >= 56) {
        xb = 1ULL; /* sticky only */
    } else {
        uint64_t mshift = mb << 3;
        uint64_t lost = (diff == 0) ? 0ULL : (mshift & ((1ULL << diff) - 1ULL));
        xb = (mshift >> diff) | (lost ? 1ULL : 0ULL);
    }
    uint64_t res;
    int exp = ea;
    if (sa == sb) {
        res = xa + xb;
        if (res >= (1ULL << 56)) {
            int st = (int)(res & 1ULL);
            res = (res >> 1) | (uint64_t)st;
            exp++;
        }
    } else {
        if (xa == xb) return 0ULL;
        res = xa - xb;
        while (res < (1ULL << 55)) {
            res <<= 1;
            exp--;
        }
    }
    uint64_t sig = res >> 3;
    int rb = (int)((res >> 2) & 1ULL);
    int st = (res & 3ULL) != 0ULL;
    return f64_pack_rne(sa, exp, sig, rb, st);
}

static uint64_t f64_sub(uint64_t a, uint64_t b) {
    return f64_add(a, f64_neg(b));
}

static uint64_t f64_mul(uint64_t a, uint64_t b) {
    uint64_t sa, sb, ma, mb;
    int ea, eb, za, zb;
    f64_unpack(a, &sa, &ea, &ma, &za);
    f64_unpack(b, &sb, &eb, &mb, &zb);
    if (za || zb) return 0ULL;
    /* ma, mb in [2^52, 2^53), so prod in [2^104, 2^106) */
    U128 p = u128_mul64(ma, mb);
    int exp = ea + eb;
    int shift;
    /* Bit 105 is bit 41 of p.hi; bit 104 is bit 40 of p.hi */
    if (p.hi & (1ULL << 41)) {
        shift = 53;
        exp++;
    } else {
        shift = 52;
    }
    uint64_t sig = (p.hi << (64 - shift)) | (p.lo >> shift);
    int rb = (int)((p.lo >> (shift - 1)) & 1ULL);
    int st = (p.lo & ((1ULL << (shift - 1)) - 1ULL)) != 0ULL;
    return f64_pack_rne(sa ^ sb, exp, sig, rb, st);
}

static uint64_t f64_div(uint64_t a, uint64_t b) {
    uint64_t sa, sb, ma, mb;
    int ea, eb, za, zb;
    f64_unpack(a, &sa, &ea, &ma, &za);
    f64_unpack(b, &sb, &eb, &mb, &zb);
    if (zb) fail_closed("soft-f64 division by zero");
    if (za) return 0ULL;
    int exp = ea - eb;
    if (ma < mb) { ma <<= 1; exp--; }
    /* Now 1 <= ma/mb < 2. Compute 54 quotient bits (bit 53..0) via restoring shift-sub */
    uint64_t q = 0ULL;
    uint64_t rem = ma;
    for (int i = 53; i >= 0; --i) {
        if (rem >= mb) {
            rem -= mb;
            q |= (1ULL << i);
        }
        rem <<= 1;
    }
    uint64_t sig = q >> 1;
    int rb = (int)(q & 1ULL);
    int st = (rem != 0ULL);
    return f64_pack_rne(sa ^ sb, exp, sig, rb, st);
}

static uint64_t rat_to_f64(const Rat *q) {
    if (rat_is_zero(q)) return 0ULL;
    uint64_t sign = q->num.neg ? 1ULL : 0ULL;
    BigInt num = q->num; num.neg = 0;
    BigInt den = q->den;
    int e = bi_bitlen(&num) - bi_bitlen(&den);
    if (e >= 0) {
        BigInt sd = bi_shl(&den, e);
        if (bi_cmp_abs(&num, &sd) < 0) e--;
    } else {
        BigInt sn = bi_shl(&num, -e);
        if (bi_cmp_abs(&sn, &den) < 0) e--;
    }
    if (e > 1023) return (sign << 63) | (0x7FFULL << 52);
    if (e < -1022) {
        BigInt sn = bi_shl(&num, 1074);
        BigInt quo, rem;
        bi_divmod_abs(&sn, &den, &quo, &rem);
        BigInt r2 = bi_shl(&rem, 1);
        int cmp = bi_cmp_abs(&r2, &den);
        uint64_t qv = (uint64_t)quo.d[0] | ((quo.len > 1) ? ((uint64_t)quo.d[1] << 32) : 0ULL);
        if (cmp > 0 || (cmp == 0 && (qv & 1ULL))) qv++;
        if (qv >= (1ULL << 52)) return (sign << 63) | (1ULL << 52);
        return (sign << 63) | qv;
    }
    int shift = 52 - e;
    BigInt snum = (shift >= 0) ? bi_shl(&num, shift) : num;
    BigInt sden = (shift >= 0) ? den : bi_shl(&den, -shift);
    BigInt quo, rem;
    bi_divmod_abs(&snum, &sden, &quo, &rem);
    BigInt r2 = bi_shl(&rem, 1);
    int cmp = bi_cmp_abs(&r2, &sden);
    uint64_t qv = (uint64_t)quo.d[0] | ((quo.len > 1) ? ((uint64_t)quo.d[1] << 32) : 0ULL);
    if (cmp > 0 || (cmp == 0 && (qv & 1ULL))) qv++;
    if (qv == (1ULL << 53)) { qv >>= 1; e++; }
    if (e > 1023) return (sign << 63) | (0x7FFULL << 52);
    return (sign << 63) | ((uint64_t)(e + 1023) << 52) | (qv & ((1ULL << 52) - 1ULL));
}

typedef struct { uint64_t re; uint64_t im; } C64;

static C64 c64_add(C64 a, C64 b) { C64 r = { f64_add(a.re, b.re), f64_add(a.im, b.im) }; return r; }
static C64 c64_sub(C64 a, C64 b) { C64 r = { f64_sub(a.re, b.re), f64_sub(a.im, b.im) }; return r; }
static C64 c64_mul(C64 a, C64 b) {
    C64 r;
    r.re = f64_sub(f64_mul(a.re, b.re), f64_mul(a.im, b.im));
    r.im = f64_add(f64_mul(a.re, b.im), f64_mul(a.im, b.re));
    return r;
}
static C64 c64_conj(C64 a) { C64 r = { a.re, f64_neg(a.im) }; return r; }
static uint64_t c64_norm2(C64 a) { return f64_add(f64_mul(a.re, a.re), f64_mul(a.im, a.im)); }
static C64 c64_div(C64 a, C64 b) {
    if (f64_abs_lt(b.re, b.im)) {
        uint64_t r = f64_div(b.re, b.im);
        uint64_t d = f64_add(b.im, f64_mul(b.re, r));
        C64 o;
        o.re = f64_div(f64_add(f64_mul(a.re, r), a.im), d);
        o.im = f64_div(f64_sub(f64_mul(a.im, r), a.re), d);
        return o;
    } else {
        uint64_t r = f64_div(b.im, b.re);
        uint64_t d = f64_add(b.re, f64_mul(b.im, r));
        C64 o;
        o.re = f64_div(f64_add(a.re, f64_mul(a.im, r)), d);
        o.im = f64_div(f64_sub(a.im, f64_mul(a.re, r)), d);
        return o;
    }
}
static uint64_t c64_mag1(C64 a) {
    return f64_add(a.re & 0x7FFFFFFFFFFFFFFFULL, a.im & 0x7FFFFFFFFFFFFFFFULL);
}

/* ========================================================================= */
/* 4. 12-port dual-plaquette Q[i] coupler array + soft-f64 cliff analyzer    */
/* ========================================================================= */

#define NP 12
#define NI 4

static void qi_mat_inv(int n, Qi A[NP][NP], Qi inv[NP][NP]) {
    Qi M[NP][2 * NP];
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            M[i][j] = A[i][j];
            M[i][n + j] = (i == j) ? qi_make(rat_i64(1, 1), rat_i64(0, 1)) : qi_zero();
        }
    }
    for (int col = 0; col < n; ++col) {
        int piv = -1;
        for (int r = col; r < n; ++r) {
            if (!qi_is_zero(&M[r][col])) { piv = r; break; }
        }
        if (piv < 0) fail_closed("singular Q[i] matrix in inversion");
        if (piv != col) {
            for (int c = 0; c < 2 * n; ++c) {
                Qi t = M[col][c]; M[col][c] = M[piv][c]; M[piv][c] = t;
            }
        }
        Qi ip = qi_inv(&M[col][col]);
        for (int c = 0; c < 2 * n; ++c) M[col][c] = qi_mul(&M[col][c], &ip);
        for (int r = 0; r < n; ++r) {
            if (r == col || qi_is_zero(&M[r][col])) continue;
            Qi f = M[r][col];
            for (int c = 0; c < 2 * n; ++c) {
                if (!qi_is_zero(&M[col][c])) {
                    Qi prod = qi_mul(&f, &M[col][c]);
                    M[r][c] = qi_sub(&M[r][c], &prod);
                }
            }
        }
    }
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) inv[i][j] = M[i][n + j];
    }
}

static int qi_sylvester_pivots(Qi H[NP][NP], Rat pivs[NP]) {
    Qi M[NP][NP];
    for (int i = 0; i < NP; ++i) {
        for (int j = 0; j < NP; ++j) {
            Qi cj = qi_conj(&H[j][i]);
            if (!qi_eq(&H[i][j], &cj)) fail_closed("matrix not Hermitian in Sylvester");
            M[i][j] = H[i][j];
        }
    }
    int all_pos = 1;
    for (int k = 0; k < NP; ++k) {
        if (!rat_is_zero(&M[k][k].im)) fail_closed("non-real Hermitian pivot");
        pivs[k] = M[k][k].re;
        if (!rat_is_pos(&pivs[k])) all_pos = 0;
        if (rat_is_zero(&pivs[k])) return 0;
        Rat one = rat_i64(1, 1);
        Qi inv_dk = qi_make(rat_div(&one, &pivs[k]), rat_i64(0, 1));
        for (int i = k + 1; i < NP; ++i) {
            if (qi_is_zero(&M[i][k])) continue;
            Qi lik = qi_mul(&M[i][k], &inv_dk);
            for (int j = k + 1; j < NP; ++j) {
                if (!qi_is_zero(&M[k][j])) {
                    Qi prod = qi_mul(&lik, &M[k][j]);
                    M[i][j] = qi_sub(&M[i][j], &prod);
                }
            }
        }
    }
    return all_pos;
}

static void c64_solve(int n, int m, C64 A[NP][NP], C64 B[NP][NP], C64 X[NP][NP]) {
    C64 M[NP][NP], R[NP][NP];
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) M[i][j] = A[i][j];
        for (int j = 0; j < m; ++j) R[i][j] = B[i][j];
    }
    for (int col = 0; col < n; ++col) {
        int piv = col;
        uint64_t best = c64_mag1(M[col][col]);
        for (int r = col + 1; r < n; ++r) {
            uint64_t mg = c64_mag1(M[r][col]);
            if (f64_abs_lt(best, mg)) { best = mg; piv = r; }
        }
        if (piv != col) {
            for (int c = 0; c < n; ++c) { C64 t = M[col][c]; M[col][c] = M[piv][c]; M[piv][c] = t; }
            for (int j = 0; j < m; ++j) { C64 t = R[col][j]; R[col][j] = R[piv][j]; R[piv][j] = t; }
        }
        C64 pv = M[col][col];
        for (int r = col + 1; r < n; ++r) {
            C64 fac = c64_div(M[r][col], pv);
            M[r][col].re = 0ULL; M[r][col].im = 0ULL;
            for (int c = col + 1; c < n; ++c) M[r][c] = c64_sub(M[r][c], c64_mul(fac, M[col][c]));
            for (int j = 0; j < m; ++j) R[r][j] = c64_sub(R[r][j], c64_mul(fac, R[col][j]));
        }
    }
    for (int i = n - 1; i >= 0; --i) {
        for (int j = 0; j < m; ++j) {
            C64 s = R[i][j];
            for (int c = i + 1; c < n; ++c) s = c64_sub(s, c64_mul(M[i][c], X[c][j]));
            X[i][j] = c64_div(s, M[i][i]);
        }
    }
}

static int c64_ldl_pivots(C64 H[NP][NP], uint64_t pivs[NP]) {
    C64 M[NP][NP];
    for (int i = 0; i < NP; ++i) for (int j = 0; j < NP; ++j) M[i][j] = H[i][j];
    int all_pos = 1;
    for (int k = 0; k < NP; ++k) {
        uint64_t pk = M[k][k].re;
        pivs[k] = pk;
        if (!f64_is_pos(pk)) all_pos = 0;
        if (!f64_is_pos(pk) && !f64_is_neg(pk)) return 0;
        for (int i = k + 1; i < NP; ++i) {
            C64 lik = { f64_div(M[i][k].re, pk), f64_div(M[i][k].im, pk) };
            for (int j = i; j < NP; ++j) {
                C64 v = c64_sub(M[i][j], c64_mul(lik, c64_conj(M[j][k])));
                M[i][j] = v;
                M[j][i] = c64_conj(v);
            }
        }
    }
    return all_pos;
}

static void build_dual_plaquette_tile(Qi YII_23[2][2],
                                      Qi YPP[NP][NP], Qi YPI[NP][NI],
                                      Qi YIP[NI][NP], Qi YII[NI][NI]) {
    for (int i = 0; i < NP; ++i) for (int j = 0; j < NP; ++j) YPP[i][j] = qi_zero();
    for (int i = 0; i < NP; ++i) for (int j = 0; j < NI; ++j) YPI[i][j] = qi_zero();
    for (int i = 0; i < NI; ++i) for (int j = 0; j < NP; ++j) YIP[i][j] = qi_zero();
    for (int i = 0; i < NI; ++i) for (int j = 0; j < NI; ++j) YII[i][j] = qi_zero();

    for (int p = 0; p < NP; ++p) {
        Rat g = (p < 2) ? rat_i64(1, 2) : ((p < 4) ? rat_i64(3, 8) : rat_i64(1, 4));
        Rat b = ((p & 1) == 0) ? rat_i64(1, 4) : rat_i64(-1, 4);
        YPP[p][p] = qi_make(g, b);
    }
    static const int x_star[6] = {2, 3, 4, 5, 6, 7};
    static const int z_star[6] = {2, 3, 8, 9, 10, 11};
    for (int k = 0; k < 6; ++k) {
        int d = x_star[k];
        YPP[0][d] = YPP[d][0] = qi_make(rat_i64(0, 1), rat_i64(-1, 16));
        int e = z_star[k];
        YPP[1][e] = YPP[e][1] = qi_make(rat_i64(0, 1), rat_i64(-1, 16));
    }
    YPP[2][3] = YPP[3][2] = qi_make(rat_i64(0, 1), rat_i64(-1, 32));

    static const int bus0[7] = {0, 2, 3, 4, 5, 6, 7};
    static const int bus1[7] = {1, 2, 3, 8, 9, 10, 11};
    for (int k = 0; k < 7; ++k) {
        YPI[bus0[k]][0] = qi_make(rat_i64(0, 1), rat_i64(1, 8));
        YPI[bus1[k]][1] = qi_make(rat_i64(0, 1), rat_i64(1, 8));
    }
    YPI[2][2] = qi_make(rat_i64(0, 1), rat_i64(1, 4));
    YPI[3][2] = qi_make(rat_i64(0, 1), rat_i64(-1, 4));
    YPI[0][2] = qi_make(rat_i64(0, 1), rat_i64(1, 16));
    YPI[1][2] = qi_make(rat_i64(0, 1), rat_i64(-1, 16));
    YPI[4][3] = qi_make(rat_i64(0, 1), rat_i64(1, 8));
    YPI[7][3] = qi_make(rat_i64(0, 1), rat_i64(-1, 8));
    YPI[8][3] = qi_make(rat_i64(0, 1), rat_i64(1, 8));
    YPI[11][3] = qi_make(rat_i64(0, 1), rat_i64(-1, 8));

    for (int p = 0; p < NP; ++p) for (int m = 0; m < NI; ++m) YIP[m][p] = YPI[p][m];

    YII[0][0] = qi_make(rat_i64(1, 2), rat_i64(3, 2));
    YII[1][1] = qi_make(rat_i64(1, 2), rat_i64(-3, 2));
    YII[0][1] = YII[1][0] = qi_make(rat_i64(0, 1), rat_i64(1, 8));
    YII[2][2] = YII_23[0][0]; YII[2][3] = YII_23[0][1];
    YII[3][2] = YII_23[1][0]; YII[3][3] = YII_23[1][1];

    /* Verify structural invariants: reciprocity + zero direct X-only/Z-only coupling */
    for (int i = 0; i < NP; ++i) {
        for (int j = 0; j < NP; ++j) if (!qi_eq(&YPP[i][j], &YPP[j][i])) fail_closed("YPP not reciprocal");
    }
    for (int i = 0; i < NI; ++i) {
        for (int j = 0; j < NI; ++j) if (!qi_eq(&YII[i][j], &YII[j][i])) fail_closed("YII not reciprocal");
    }
    for (int i = 4; i <= 7; ++i) {
        for (int j = 8; j <= 11; ++j) if (!qi_is_zero(&YPP[i][j])) fail_closed("direct cross-plaquette coupling nonzero");
    }
}

typedef struct {
    int exact_H_passive;
    int exact_P_passive;
    int cayley_identity_ok;
    Rat min_H_piv;
    Rat min_P_piv;
    Rat s48_sq;
    Rat w1_H;
    Rat w1_P;
    Rat w2_H;
    Rat w2_P;
    int f64_H_passive;
    int f64_P_passive;
    uint64_t f64_min_H_piv;
    uint64_t f64_min_P_piv;
    uint64_t f64_s48_sq;
} CouplerResult;

static Rat eval_quad_int(Qi H[NP][NP], const int v[NP]) {
    Rat acc = rat_i64(0, 1);
    for (int i = 0; i < NP; ++i) {
        if (v[i] == 0) continue;
        for (int j = 0; j < NP; ++j) {
            if (v[j] == 0) continue;
            Rat coeff = rat_i64((int64_t)v[i] * (int64_t)v[j], 1);
            Rat term = rat_mul(&coeff, &H[i][j].re);
            acc = rat_add(&acc, &term);
        }
    }
    return acc;
}

static CouplerResult analyze_tile_case(Qi YII_23[2][2], int check_z_cayley) {
    Qi YPP[NP][NP], YPI[NP][NI], YIP[NI][NP], YII[NI][NI];
    build_dual_plaquette_tile(YII_23, YPP, YPI, YIP, YII);

    /* Exact Q[i] Schur complement: invert YII as 4x4 block */
    Qi YII_pad[NP][NP], YII_inv_pad[NP][NP];
    for (int i = 0; i < NP; ++i) for (int j = 0; j < NP; ++j) YII_pad[i][j] = qi_zero();
    for (int i = 0; i < NI; ++i) for (int j = 0; j < NI; ++j) YII_pad[i][j] = YII[i][j];
    qi_mat_inv(NI, YII_pad, YII_inv_pad);

    Qi T[NI][NP];
    for (int i = 0; i < NI; ++i) {
        for (int j = 0; j < NP; ++j) {
            Qi s = qi_zero();
            for (int k = 0; k < NI; ++k) {
                if (!qi_is_zero(&YII_inv_pad[i][k]) && !qi_is_zero(&YIP[k][j])) {
                    Qi p = qi_mul(&YII_inv_pad[i][k], &YIP[k][j]);
                    s = qi_add(&s, &p);
                }
            }
            T[i][j] = s;
        }
    }
    Qi Yeff[NP][NP], H[NP][NP], IpY[NP][NP], ImY[NP][NP], IpY_inv[NP][NP], S[NP][NP], P[NP][NP];
    for (int i = 0; i < NP; ++i) {
        for (int j = 0; j < NP; ++j) {
            Qi s = qi_zero();
            for (int k = 0; k < NI; ++k) {
                if (!qi_is_zero(&YPI[i][k]) && !qi_is_zero(&T[k][j])) {
                    Qi p = qi_mul(&YPI[i][k], &T[k][j]);
                    s = qi_add(&s, &p);
                }
            }
            Yeff[i][j] = qi_sub(&YPP[i][j], &s);
        }
    }
    for (int i = 0; i < NP; ++i) {
        for (int j = 0; j < NP; ++j) {
            Qi cj = qi_conj(&Yeff[j][i]);
            H[i][j] = qi_add(&Yeff[i][j], &cj);
            Qi id = (i == j) ? qi_make(rat_i64(1, 1), rat_i64(0, 1)) : qi_zero();
            IpY[i][j] = qi_add(&id, &Yeff[i][j]);
            ImY[i][j] = qi_sub(&id, &Yeff[i][j]);
        }
    }
    qi_mat_inv(NP, IpY, IpY_inv);
    for (int i = 0; i < NP; ++i) {
        for (int j = 0; j < NP; ++j) {
            Qi s = qi_zero();
            for (int k = 0; k < NP; ++k) {
                if (!qi_is_zero(&ImY[i][k]) && !qi_is_zero(&IpY_inv[k][j])) {
                    Qi p = qi_mul(&ImY[i][k], &IpY_inv[k][j]);
                    s = qi_add(&s, &p);
                }
            }
            S[i][j] = s;
        }
    }
    int cayley_ok = 1;
    if (check_z_cayley) {
        Qi Z[NP][NP], ZmI[NP][NP], ZpI[NP][NP], ZpI_inv[NP][NP];
        qi_mat_inv(NP, Yeff, Z);
        for (int i = 0; i < NP; ++i) {
            for (int j = 0; j < NP; ++j) {
                Qi id = (i == j) ? qi_make(rat_i64(1, 1), rat_i64(0, 1)) : qi_zero();
                ZmI[i][j] = qi_sub(&Z[i][j], &id);
                ZpI[i][j] = qi_add(&Z[i][j], &id);
            }
        }
        qi_mat_inv(NP, ZpI, ZpI_inv);
        for (int i = 0; i < NP; ++i) {
            for (int j = 0; j < NP; ++j) {
                Qi s = qi_zero();
                for (int k = 0; k < NP; ++k) {
                    Qi p = qi_mul(&ZmI[i][k], &ZpI_inv[k][j]);
                    s = qi_add(&s, &p);
                }
                if (!qi_eq(&s, &S[i][j])) cayley_ok = 0;
            }
        }
        if (!cayley_ok) fail_closed("Cayley (Z-I)(Z+I)^-1 != (I-Y)(I+Y)^-1");
    }

    for (int i = 0; i < NP; ++i) {
        for (int j = 0; j < NP; ++j) {
            Qi s = qi_zero();
            for (int k = 0; k < NP; ++k) {
                Qi c = qi_conj(&S[k][i]);
                Qi p = qi_mul(&c, &S[k][j]);
                s = qi_add(&s, &p);
            }
            Qi id = (i == j) ? qi_make(rat_i64(1, 1), rat_i64(0, 1)) : qi_zero();
            P[i][j] = qi_sub(&id, &s);
        }
    }

    Rat hp[NP], pp[NP];
    CouplerResult res;
    res.exact_H_passive = qi_sylvester_pivots(H, hp);
    res.exact_P_passive = qi_sylvester_pivots(P, pp);
    res.cayley_identity_ok = cayley_ok;
    res.min_H_piv = hp[0];
    res.min_P_piv = pp[0];
    for (int i = 1; i < NP; ++i) {
        if (rat_cmp(&hp[i], &res.min_H_piv) < 0) res.min_H_piv = hp[i];
        if (rat_cmp(&pp[i], &res.min_P_piv) < 0) res.min_P_piv = pp[i];
    }
    res.s48_sq = qi_norm2(&S[4][8]);

    static const int v1[NP] = {0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0};
    static const int v2[NP] = {0, 0, 0, 0, 1, 0, 0, -1, 1, 0, 0, -1};
    res.w1_H = eval_quad_int(H, v1);
    res.w1_P = eval_quad_int(P, v1);
    res.w2_H = eval_quad_int(H, v2);
    res.w2_P = eval_quad_int(P, v2);

    /* Pure-integer IEEE-754 binary64 (RNE) Schur + Cayley + LDL^H */
    C64 ypp64[NP][NP], ypi64[NP][NP], yip64[NP][NP], yii64[NP][NP], sol64[NP][NP];
    memset(ypp64, 0, sizeof(ypp64)); memset(ypi64, 0, sizeof(ypi64));
    memset(yip64, 0, sizeof(yip64)); memset(yii64, 0, sizeof(yii64));
    memset(sol64, 0, sizeof(sol64));
    for (int i = 0; i < NP; ++i) for (int j = 0; j < NP; ++j) {
        ypp64[i][j].re = rat_to_f64(&YPP[i][j].re);
        ypp64[i][j].im = rat_to_f64(&YPP[i][j].im);
    }
    for (int i = 0; i < NP; ++i) for (int j = 0; j < NI; ++j) {
        ypi64[i][j].re = rat_to_f64(&YPI[i][j].re);
        ypi64[i][j].im = rat_to_f64(&YPI[i][j].im);
        yip64[j][i] = ypi64[i][j];
    }
    for (int i = 0; i < NI; ++i) for (int j = 0; j < NI; ++j) {
        yii64[i][j].re = rat_to_f64(&YII[i][j].re);
        yii64[i][j].im = rat_to_f64(&YII[i][j].im);
    }
    c64_solve(NI, NP, yii64, yip64, sol64);

    C64 yeff64[NP][NP], H64[NP][NP], IpYT64[NP][NP], ImYT64[NP][NP], ST64[NP][NP], S64[NP][NP], P64[NP][NP];
    uint64_t one64 = 0x3FF0000000000000ULL;
    for (int i = 0; i < NP; ++i) {
        for (int j = 0; j < NP; ++j) {
            C64 s = {0ULL, 0ULL};
            for (int k = 0; k < NI; ++k) s = c64_add(s, c64_mul(ypi64[i][k], sol64[k][j]));
            yeff64[i][j] = c64_sub(ypp64[i][j], s);
        }
    }
    for (int i = 0; i < NP; ++i) {
        for (int j = 0; j < NP; ++j) {
            H64[i][j] = c64_add(yeff64[i][j], c64_conj(yeff64[j][i]));
            C64 id = { (i == j) ? one64 : 0ULL, 0ULL };
            IpYT64[i][j] = c64_add(id, yeff64[j][i]);
            ImYT64[i][j] = c64_sub(id, yeff64[j][i]);
        }
    }
    c64_solve(NP, NP, IpYT64, ImYT64, ST64);
    for (int i = 0; i < NP; ++i) for (int j = 0; j < NP; ++j) S64[i][j] = ST64[j][i];
    for (int i = 0; i < NP; ++i) {
        for (int j = 0; j < NP; ++j) {
            C64 s = {0ULL, 0ULL};
            for (int k = 0; k < NP; ++k) s = c64_add(s, c64_mul(c64_conj(S64[k][i]), S64[k][j]));
            C64 id = { (i == j) ? one64 : 0ULL, 0ULL };
            P64[i][j] = c64_sub(id, s);
        }
    }
    uint64_t hp64[NP], pp64[NP];
    res.f64_H_passive = c64_ldl_pivots(H64, hp64);
    res.f64_P_passive = c64_ldl_pivots(P64, pp64);
    res.f64_min_H_piv = hp64[0];
    res.f64_min_P_piv = pp64[0];
    for (int i = 1; i < NP; ++i) {
        if (f64_cmp(hp64[i], res.f64_min_H_piv) < 0) res.f64_min_H_piv = hp64[i];
        if (f64_cmp(pp64[i], res.f64_min_P_piv) < 0) res.f64_min_P_piv = pp64[i];
    }
    res.f64_s48_sq = c64_norm2(S64[4][8]);
    return res;
}

/* ========================================================================= */
/* 5. Main certification driver (emits deterministic certificate JSON)       */
/* ========================================================================= */

static void print_int_array(FILE *out, const int *arr, int len) {
    fputc('[', out);
    for (int i = 0; i < len; ++i) {
        if (i) fputs(", ", out);
        fprintf(out, "%d", arr[i]);
    }
    fputc(']', out);
}

int main(int argc, char **argv) {
    FILE *out = stdout;
    if (argc > 2) fail_closed("usage: qldpc_w6_cert [output.json]");
    if (argc == 2) {
        out = fopen(argv[1], "w");
        if (!out) fail_closed("unable to open output file");
    }

    static const CodeSpec codes[8] = {
        {
            "NA_Z15rt4Z6_180_12_15_w8", "Z_15 x|_4 Z_6", "non_abelian_2bga",
            "obj1_exact_closure", GRP_SEMIDIRECT, 15, 6, 4, 4, 4,
            {0, 67, 43, 18}, {0, 68, 64, 20}
        },
        {
            "IBM_GROSS_144_12_12", "Z_12 x Z_6", "abelian_bb",
            "obj2_weight6_baseline", GRP_PROD2, 12, 6, 0, 3, 3,
            {18, 1, 2, 0}, {3, 6, 12, 0}
        },
        {
            "GB_Z105_210_10_16", "Z_105", "abelian_gb",
            "obj2_weight6_frontier", GRP_CYCLIC, 105, 0, 0, 3, 3,
            {0, 1, 5, 0}, {0, 11, 34, 0}
        },
        {
            "NA_Z39rt16Z3_234_8_16", "Z_39 x|_16 Z_3", "non_abelian_2bga",
            "obj2_weight6_comparison", GRP_SEMIDIRECT, 39, 3, 16, 3, 3,
            {0, 4, 8, 0}, {0, 14, 88, 0}
        },
        {
            "GB_Z126_252_12_16", "Z_126", "abelian_gb",
            "obj2_weight6_frontier", GRP_CYCLIC, 126, 0, 0, 3, 3,
            {0, 1, 6, 0}, {0, 25, 74, 0}
        },
        {
            "NA_Z42rt25Z3_252_10_18", "Z_42 x|_25 Z_3", "non_abelian_2bga",
            "obj2_weight6_frontier", GRP_SEMIDIRECT, 42, 3, 25, 3, 3,
            {0, 1, 3, 0}, {0, 6, 93, 0}
        },
        {
            "BRAVYI_288_12_18", "Z_12 x Z_12", "abelian_bb",
            "obj2_weight6_benchmark", GRP_PROD2, 12, 12, 0, 3, 3,
            {36, 2, 7, 0}, {3, 12, 24, 0}
        },
        {
            "BB_Z36xZ4_288_12_18", "Z_36 x Z_4", "abelian_bb",
            "obj2_weight6_frontier", GRP_PROD2, 36, 4, 0, 3, 3,
            {0, 4, 9, 0}, {0, 20, 103, 0}
        }
    };

    fputs("{\n", out);
    fputs("  \"schema\": \"qldpc-weight6-frontier-w2-cert-v1\",\n", out);
    fputs("  \"certified_codes\": [\n", out);

    int target_k[8];
    for (int ci = 0; ci < 8; ++ci) {
        const CodeSpec *cs = &codes[ci];
        Group G;
        init_group_from_spec(&G, cs->gkind, cs->p1, cs->p2, cs->p3);
        int L = G.L, n = 2 * L;
        Bits hx[MAX_G], hz[MAX_G];
        build_2bga(&G, cs->sa, cs->wa, cs->sb, cs->wb, hx, hz);

        int gx = tanner_girth(hx, L, n);
        int gz = tanner_girth(hz, L, n);
        int g = (gx < gz) ? gx : gz;
        RREF rx, rz;
        compute_rref(hx, L, n, &rx);
        compute_rref(hz, L, n, &rz);
        int k = n - rx.rank - rz.rank;
        target_k[ci] = k;

        int n_orbits = 0, orbit_id[MAX_N], orbit_rep[MAX_N];
        compute_verified_orbits(&G, cs->sa, cs->wa, cs->sb, cs->wb, hx, hz,
                                &n_orbits, orbit_id, orbit_rep);

        int dx = 0, dz = 0;
        uint64_t x_nodes = 0, z_nodes = 0;
        Bits x_wit, z_wit;
        exact_side_distance(hz, hx, &rx, L, n, n_orbits, orbit_id, orbit_rep,
                            25000000ULL, &dx, &x_nodes, &x_wit);
        exact_side_distance(hx, hz, &rz, L, n, n_orbits, orbit_id, orbit_rep,
                            25000000ULL, &dz, &z_nodes, &z_wit);
        int d = (dx < dz) ? dx : dz;
        uint64_t fom_num = (uint64_t)k * (uint64_t)d * (uint64_t)d;
        uint64_t fom_den = (uint64_t)n;
        uint64_t gg = gcd64(fom_num, fom_den);
        fom_num /= gg; fom_den /= gg;

        char x_hex[128], z_hex[128];
        bits_to_hex(&x_wit, n, x_hex);
        bits_to_hex(&z_wit, n, z_hex);

        fprintf(out, "    {\n");
        fprintf(out, "      \"name\": \"%s\",\n", cs->name);
        fprintf(out, "      \"objective\": \"%s\",\n", cs->objective);
        fprintf(out, "      \"family\": \"%s\",\n", cs->family);
        fprintf(out, "      \"group\": \"%s\",\n", cs->group_label);
        fprintf(out, "      \"group_kind\": %d,\n", (int)cs->gkind);
        fprintf(out, "      \"group_params\": [%d, %d, %d],\n", cs->p1, cs->p2, cs->p3);
        fprintf(out, "      \"is_abelian\": %s,\n", G.is_abelian ? "true" : "false");
        fprintf(out, "      \"group_order\": %d,\n", L);
        fprintf(out, "      \"sa\": "); print_int_array(out, cs->sa, cs->wa); fputs(",\n", out);
        fprintf(out, "      \"sb\": "); print_int_array(out, cs->sb, cs->wb); fputs(",\n", out);
        fprintf(out, "      \"n\": %d,\n", n);
        fprintf(out, "      \"k\": %d,\n", k);
        fprintf(out, "      \"weight\": %d,\n", cs->wa + cs->wb);
        fprintf(out, "      \"girth_x\": %d,\n", gx);
        fprintf(out, "      \"girth_z\": %d,\n", gz);
        fprintf(out, "      \"girth\": %d,\n", g);
        fprintf(out, "      \"aut_orbits\": %d,\n", n_orbits);
        fprintf(out, "      \"d_x\": %d,\n", dx);
        fprintf(out, "      \"d_z\": %d,\n", dz);
        fprintf(out, "      \"d\": %d,\n", d);
        fprintf(out, "      \"x_nodes\": %llu,\n", (unsigned long long)x_nodes);
        fprintf(out, "      \"z_nodes\": %llu,\n", (unsigned long long)z_nodes);
        fprintf(out, "      \"x_witness_hex\": \"%s\",\n", x_hex);
        fprintf(out, "      \"z_witness_hex\": \"%s\",\n", z_hex);
        fprintf(out, "      \"kd2_over_n\": \"%llu/%llu\",\n",
                (unsigned long long)fom_num, (unsigned long long)fom_den);
        fprintf(out, "      \"certification_status\": \"EXACT_CERTIFIED\"\n");
        fprintf(out, "    }%s\n", (ci + 1 < 8) ? "," : "");
    }
    fputs("  ],\n", out);

    /* Matched random null ensemble: 200 draws per weight-6 group (1,400 draws total) */
    fputs("  \"matched_random_null\": {\n", out);
    fputs("    \"seed_hex\": \"0x51c0de26\",\n", out);
    fputs("    \"draws_per_group\": 200,\n", out);
    fputs("    \"weight\": 6,\n", out);
    fputs("    \"groups\": [\n", out);

    uint64_t null_rng = 0x51C0DE26ULL;
    for (int ci = 1; ci < 8; ++ci) {
        const CodeSpec *cs = &codes[ci];
        Group G;
        init_group_from_spec(&G, cs->gkind, cs->p1, cs->p2, cs->p3);
        int L = G.L, n = 2 * L;
        int girth_ge6 = 0, k_pos = 0, both_ge6_kpos = 0, meets_target_k = 0;
        int max_k_ge6 = 0, beats_gross_ub = 0;
        for (int dr = 0; dr < 200; ++dr) {
            int sa[3], sb[3];
            sa[0] = 0; sb[0] = 0;
            sa[1] = 1 + (int)((lcg_next(&null_rng) >> 16) % (uint64_t)(L - 1));
            do {
                sa[2] = 1 + (int)((lcg_next(&null_rng) >> 16) % (uint64_t)(L - 1));
            } while (sa[2] == sa[1]);
            sb[1] = 1 + (int)((lcg_next(&null_rng) >> 16) % (uint64_t)(L - 1));
            do {
                sb[2] = 1 + (int)((lcg_next(&null_rng) >> 16) % (uint64_t)(L - 1));
            } while (sb[2] == sb[1]);

            Bits hx[MAX_G], hz[MAX_G];
            build_2bga(&G, sa, 3, sb, 3, hx, hz);
            int gx = tanner_girth(hx, L, n);
            int gz = tanner_girth(hz, L, n);
            int g = (gx < gz) ? gx : gz;
            RREF rx, rz;
            compute_rref(hx, L, n, &rx);
            compute_rref(hz, L, n, &rz);
            int k = n - rx.rank - rz.rank;
            if (g >= 6) girth_ge6++;
            if (k > 0) k_pos++;
            if (g >= 6 && k > 0) {
                both_ge6_kpos++;
                if (k > max_k_ge6) max_k_ge6 = k;
                if (k >= target_k[ci]) meets_target_k++;
                Bits dummy; b_zero(&dummy);
                int ubx = isd_ub(hz, L, n, &rx, 4, 0x9999ULL + (uint64_t)(ci * 1000 + dr), &dummy);
                int ubz = isd_ub(hx, L, n, &rz, 4, 0x7777ULL + (uint64_t)(ci * 1000 + dr), &dummy);
                int ub = (ubx < ubz) ? ubx : ubz;
                if ((uint64_t)k * (uint64_t)ub * (uint64_t)ub > 12ULL * (uint64_t)n) {
                    beats_gross_ub++;
                }
            }
        }
        fprintf(out, "      {\n");
        fprintf(out, "        \"code_ref\": \"%s\",\n", cs->name);
        fprintf(out, "        \"group\": \"%s\",\n", cs->group_label);
        fprintf(out, "        \"n\": %d,\n", n);
        fprintf(out, "        \"target_k\": %d,\n", target_k[ci]);
        fprintf(out, "        \"draws\": 200,\n");
        fprintf(out, "        \"girth_ge_6\": %d,\n", girth_ge6);
        fprintf(out, "        \"k_gt_0\": %d,\n", k_pos);
        fprintf(out, "        \"girth_ge_6_and_k_gt_0\": %d,\n", both_ge6_kpos);
        fprintf(out, "        \"girth_ge_6_and_k_ge_target\": %d,\n", meets_target_k);
        fprintf(out, "        \"max_k_girth_ge_6\": %d,\n", max_k_ge6);
        fprintf(out, "        \"beats_gross_isd_ub_count\": %d\n", beats_gross_ub);
        fprintf(out, "      }%s\n", (ci + 1 < 8) ? "," : "");
    }
    fputs("    ]\n", out);
    fputs("  },\n", out);

    /* Objective 3: 12-port dual-plaquette Q[i] coupler array + binary64 cliff atlas */
    fputs("  \"dual_plaquette_coupler_12port\": {\n", out);
    fputs("    \"ports\": 12,\n", out);
    fputs("    \"internal_modes\": 4,\n", out);
    fputs("    \"direct_cross_plaquette_ypp_zero\": true,\n", out);

    char b1[2048], b2[2048], b3[2048], b4[2048], b5[2048], b6[2048], b7[2048];

    /* 3a: Nominal passive tile (delta = 1/4) */
    {
        Qi Y23[2][2];
        Y23[0][0] = qi_make(rat_i64(1, 4), rat_i64(13, 16));
        Y23[0][1] = Y23[1][0] = qi_make(rat_i64(0, 1), rat_i64(15, 16));
        Y23[1][1] = qi_make(rat_i64(1, 4), rat_i64(25, 16));
        CouplerResult r = analyze_tile_case(Y23, 1);
        rat_to_str(&r.min_H_piv, b1, sizeof(b1));
        rat_to_str(&r.min_P_piv, b2, sizeof(b2));
        rat_to_str(&r.s48_sq, b3, sizeof(b3));
        fputs("    \"nominal_passive\": {\n", out);
        fprintf(out, "      \"delta\": \"1/4\",\n");
        fprintf(out, "      \"cayley_z_y_identity_verified\": %s,\n", r.cayley_identity_ok ? "true" : "false");
        fprintf(out, "      \"exact_H_passive\": %s,\n", r.exact_H_passive ? "true" : "false");
        fprintf(out, "      \"exact_P_passive\": %s,\n", r.exact_P_passive ? "true" : "false");
        fprintf(out, "      \"exact_min_H_pivot\": \"%s\",\n", b1);
        fprintf(out, "      \"exact_min_P_pivot\": \"%s\",\n", b2);
        fprintf(out, "      \"exact_s48_sq\": \"%s\",\n", b3);
        fprintf(out, "      \"f64_H_passive\": %s,\n", r.f64_H_passive ? "true" : "false");
        fprintf(out, "      \"f64_P_passive\": %s,\n", r.f64_P_passive ? "true" : "false");
        fprintf(out, "      \"f64_min_H_pivot_hex\": \"0x%016llx\",\n", (unsigned long long)r.f64_min_H_piv);
        fprintf(out, "      \"f64_min_P_pivot_hex\": \"0x%016llx\",\n", (unsigned long long)r.f64_min_P_piv);
        fprintf(out, "      \"f64_s48_sq_hex\": \"0x%016llx\"\n", (unsigned long long)r.f64_s48_sq);
        fputs("    },\n", out);
    }

    /* 3b: Passive high-Q pole detuning sweep (delta = 2^-k) */
    static const int sweep_ks[10] = {4, 12, 20, 28, 36, 44, 50, 52, 54, 56};
    fputs("    \"passive_pole_sweep\": [\n", out);
    for (int si = 0; si < 10; ++si) {
        int k = sweep_ks[si];
        BigInt one = bi_from_u64(1ULL);
        BigInt den = bi_shl(&one, k);
        Rat delta = rat_norm(one, den);
        Rat im22_base = rat_i64(9, 16);
        Qi Y23[2][2];
        Y23[0][0] = qi_make(delta, rat_add(&im22_base, &delta));
        Y23[0][1] = Y23[1][0] = qi_make(rat_i64(0, 1), rat_i64(15, 16));
        Y23[1][1] = qi_make(delta, rat_i64(25, 16));
        CouplerResult r = analyze_tile_case(Y23, 0);
        rat_to_str(&r.min_H_piv, b1, sizeof(b1));
        rat_to_str(&r.min_P_piv, b2, sizeof(b2));
        rat_to_str(&r.s48_sq, b3, sizeof(b3));
        int flip = (r.exact_P_passive && !r.f64_P_passive) || (r.exact_H_passive && !r.f64_H_passive);
        fputs("      {\n", out);
        fprintf(out, "        \"k\": %d,\n", k);
        fprintf(out, "        \"exact_H_passive\": %s,\n", r.exact_H_passive ? "true" : "false");
        fprintf(out, "        \"exact_P_passive\": %s,\n", r.exact_P_passive ? "true" : "false");
        fprintf(out, "        \"exact_min_H_pivot\": \"%s\",\n", b1);
        fprintf(out, "        \"exact_min_P_pivot\": \"%s\",\n", b2);
        fprintf(out, "        \"exact_s48_sq\": \"%s\",\n", b3);
        fprintf(out, "        \"f64_H_passive\": %s,\n", r.f64_H_passive ? "true" : "false");
        fprintf(out, "        \"f64_P_passive\": %s,\n", r.f64_P_passive ? "true" : "false");
        fprintf(out, "        \"f64_min_H_pivot_hex\": \"0x%016llx\",\n", (unsigned long long)r.f64_min_H_piv);
        fprintf(out, "        \"f64_min_P_pivot_hex\": \"0x%016llx\",\n", (unsigned long long)r.f64_min_P_piv);
        fprintf(out, "        \"f64_s48_sq_hex\": \"0x%016llx\",\n", (unsigned long long)r.f64_s48_sq);
        fprintf(out, "        \"f64_false_nonpassive_flip\": %s\n", flip ? "true" : "false");
        fprintf(out, "      }%s\n", (si + 1 < 10) ? "," : "");
    }
    fputs("    ],\n", out);

    /* 3c: Active-defect universal silent false-passive cliff */
    {
        BigInt ba = bi_from_u64(231ULL << 46);
        BigInt bc = bi_from_u64(15ULL << 49);
        BigInt bb = bi_from_u64(4386623013672561ULL);
        BigInt one = bi_from_u64(1ULL);
        Qi Y23[2][2];
        Y23[0][0] = qi_make(rat_norm(ba, one), rat_i64(0, 1));
        Y23[0][1] = Y23[1][0] = qi_make(rat_norm(bc, one), rat_i64(0, 1));
        Y23[1][1] = qi_make(rat_norm(bb, one), rat_i64(0, 1));
        CouplerResult r = analyze_tile_case(Y23, 1);
        rat_to_str(&r.min_H_piv, b1, sizeof(b1));
        rat_to_str(&r.min_P_piv, b2, sizeof(b2));
        rat_to_str(&r.s48_sq, b3, sizeof(b3));
        rat_to_str(&r.w1_H, b4, sizeof(b4));
        rat_to_str(&r.w1_P, b5, sizeof(b5));
        rat_to_str(&r.w2_H, b6, sizeof(b6));
        rat_to_str(&r.w2_P, b7, sizeof(b7));
        int false_passive = (!r.exact_H_passive && !r.exact_P_passive && r.f64_H_passive && r.f64_P_passive);
        if (!false_passive) fail_closed("active-defect cliff failed to reproduce dual-flip");
        fputs("    \"active_defect_false_passive_cliff\": {\n", out);
        fprintf(out, "      \"yii_22_exact_int\": \"%llu\",\n", (unsigned long long)(231ULL << 46));
        fprintf(out, "      \"yii_23_exact_int\": \"%llu\",\n", (unsigned long long)(15ULL << 49));
        fprintf(out, "      \"yii_33_exact_int\": \"%llu\",\n", 4386623013672561ULL);
        fprintf(out, "      \"cayley_z_y_identity_verified\": %s,\n", r.cayley_identity_ok ? "true" : "false");
        fprintf(out, "      \"exact_H_passive\": %s,\n", r.exact_H_passive ? "true" : "false");
        fprintf(out, "      \"exact_P_passive\": %s,\n", r.exact_P_passive ? "true" : "false");
        fprintf(out, "      \"exact_min_H_pivot\": \"%s\",\n", b1);
        fprintf(out, "      \"exact_min_P_pivot\": \"%s\",\n", b2);
        fprintf(out, "      \"exact_s48_sq\": \"%s\",\n", b3);
        fprintf(out, "      \"witness_e2_minus_e3_H\": \"%s\",\n", b4);
        fprintf(out, "      \"witness_e2_minus_e3_P\": \"%s\",\n", b5);
        fprintf(out, "      \"witness_cross_plaquette_H\": \"%s\",\n", b6);
        fprintf(out, "      \"witness_cross_plaquette_P\": \"%s\",\n", b7);
        fprintf(out, "      \"f64_H_passive\": %s,\n", r.f64_H_passive ? "true" : "false");
        fprintf(out, "      \"f64_P_passive\": %s,\n", r.f64_P_passive ? "true" : "false");
        fprintf(out, "      \"f64_min_H_pivot_hex\": \"0x%016llx\",\n", (unsigned long long)r.f64_min_H_piv);
        fprintf(out, "      \"f64_min_P_pivot_hex\": \"0x%016llx\",\n", (unsigned long long)r.f64_min_P_piv);
        fprintf(out, "      \"f64_s48_sq_hex\": \"0x%016llx\",\n", (unsigned long long)r.f64_s48_sq);
        fprintf(out, "      \"f64_silent_false_passive_flip\": true\n");
        fputs("    }\n", out);
    }

    fputs("  }\n", out);
    fputs("}\n", out);
    if (out != stdout) fclose(out);
    return 0;
}
