/*
 * Exact ISO C11 verification & benchmark suite for H(3,4) equitable partitions.
 *
 * Independently verifies (using 64-bit bitmasks and exact integer arithmetic):
 *   1. H(3,4) = K_4 [] K_4 [] K_4 graph invariants (64 vertices, 9-regular, N(u) = 3 K_3).
 *   2. Exact algebraic shell sizes and constant neighbor counts for d in {1, 2, 3} and k = 1.
 *   3. Complete 1-WL + backtracking refutation of the genetic-code multiset (6^3,4^5,3^2,2^9,1^2)
 *      across all three automorphism orbits of two singletons (d = 1, 2, 3).
 *   4. Closed-form fourth-singleton witness for k = 3 across all 186 canonical triples.
 *   5. Explicit sharpness witnesses (d=1: 60, d=2: 48, d=3: 54) and 21-block 4-singleton control.
 *   6. Standard genetic code multiset, singleton distance d_H(AUG, UGG) = 2, lumpability defects
 *      (11 non-equitable blocks, 77 non-constant pairs, 89 total L1 spread), and 48-block
 *      coarsest equitable refinement (2^16, 1^32).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint64_t g_adj[64];
static uint8_t g_nbr[64][9];
static uint8_t g_dist[64][64];

static int popcnt64(uint64_t x) {
    int c = 0;
    while (x != 0ULL) {
        x &= (x - 1ULL);
        c++;
    }
    return c;
}

static int ctz64(uint64_t x) {
    int n = 0;
    while ((x & 1ULL) == 0ULL) {
        x >>= 1;
        n++;
    }
    return n;
}

static int vert_idx(int a, int b, int c) {
    return (a << 4) | (b << 2) | c;
}

static int vc0(int v) { return (v >> 4) & 3; }
static int vc1(int v) { return (v >> 2) & 3; }
static int vc2(int v) { return v & 3; }

static void init_graph(void) {
    for (int u = 0; u < 64; u++) {
        uint64_t mask = 0ULL;
        int deg = 0;
        for (int v = 0; v < 64; v++) {
            int d = (vc0(u) != vc0(v)) + (vc1(u) != vc1(v)) + (vc2(u) != vc2(v));
            g_dist[u][v] = (uint8_t)d;
            if (d == 1) {
                mask |= (1ULL << v);
                g_nbr[u][deg++] = (uint8_t)v;
            }
        }
        g_adj[u] = mask;
    }
}

static int check_graph_invariants(void) {
    int total_directed = 0;
    for (int u = 0; u < 64; u++) {
        if ((g_adj[u] >> u) & 1ULL) return 0;
        if (popcnt64(g_adj[u]) != 9) return 0;
        total_directed += 9;
        for (int v = 0; v < 64; v++) {
            int uv = (int)((g_adj[u] >> v) & 1ULL);
            int vu = (int)((g_adj[v] >> u) & 1ULL);
            if (uv != vu) return 0;
            if (uv && popcnt64(g_adj[u] & g_adj[v]) != 2) return 0;
        }
    }
    return total_directed == 576;
}

/* Partition representation: up to 64 disjoint non-empty bitmasks covering all 64 vertices. */
typedef struct {
    int nblocks;
    uint64_t mask[64];
} Partition;

static void color_refine(const Partition *in, Partition *out) {
    uint8_t color[64];
    int nblocks = in->nblocks;
    for (int b = 0; b < nblocks; b++) {
        uint64_t m = in->mask[b];
        while (m != 0ULL) {
            int v = ctz64(m);
            m &= (m - 1ULL);
            color[v] = (uint8_t)b;
        }
    }

    for (;;) {
        uint8_t sig[64][65];
        for (int v = 0; v < 64; v++) {
            memset(sig[v], 0, (size_t)(nblocks + 1));
            sig[v][0] = color[v];
            for (int i = 0; i < 9; i++) {
                sig[v][1 + color[g_nbr[v][i]]]++;
            }
        }
        uint8_t rep[64];
        uint8_t new_color[64];
        int new_n = 0;
        for (int v = 0; v < 64; v++) {
            int found = -1;
            for (int c = 0; c < new_n; c++) {
                if (memcmp(sig[v], sig[rep[c]], (size_t)(nblocks + 1)) == 0) {
                    found = c;
                    break;
                }
            }
            if (found < 0) {
                found = new_n;
                rep[new_n++] = (uint8_t)v;
            }
            new_color[v] = (uint8_t)found;
        }
        if (new_n == nblocks) {
            break;
        }
        memcpy(color, new_color, 64);
        nblocks = new_n;
    }

    out->nblocks = nblocks;
    memset(out->mask, 0, sizeof(out->mask));
    for (int v = 0; v < 64; v++) {
        out->mask[color[v]] |= (1ULL << v);
    }
}

static int is_equitable_coloring(const uint8_t color[64], int ncolors) {
    int rep[64];
    for (int k = 0; k < ncolors; k++) rep[k] = -1;
    for (int v = 0; v < 64; v++) {
        if (color[v] >= (uint8_t)ncolors) return 0;
        if (rep[color[v]] < 0) rep[color[v]] = v;
    }
    for (int v = 0; v < 64; v++) {
        int r = rep[color[v]];
        if (v == r) continue;
        int dv[64];
        int dr[64];
        memset(dv, 0, (size_t)ncolors * sizeof(int));
        memset(dr, 0, (size_t)ncolors * sizeof(int));
        for (int i = 0; i < 9; i++) {
            dv[color[g_nbr[v][i]]]++;
            dr[color[g_nbr[r][i]]]++;
        }
        for (int k = 0; k < ncolors; k++) {
            if (dv[k] != dr[k]) return 0;
        }
    }
    return 1;
}

static int check_const_deg(uint64_t src, uint64_t dst, int expected_deg) {
    uint64_t m = src;
    while (m != 0ULL) {
        int v = ctz64(m);
        m &= (m - 1ULL);
        if (popcnt64(g_adj[v] & dst) != expected_deg) return 0;
    }
    return 1;
}

static int check_algebraic_shells(void) {
    int v000 = vert_idx(0, 0, 0);
    int v100 = vert_idx(1, 0, 0);
    int v110 = vert_idx(1, 1, 0);
    int v111 = vert_idx(1, 1, 1);

    /* Case d = 1 */
    uint64_t d1_S11 = 0, d1_S12 = 0, d1_S21 = 0, d1_S22 = 0, d1_S23 = 0, d1_S32 = 0, d1_S33 = 0;
    for (int x = 0; x < 64; x++) {
        int a = g_dist[x][v000], b = g_dist[x][v100];
        uint64_t bit = 1ULL << x;
        if (a == 1 && b == 1) d1_S11 |= bit;
        if (a == 1 && b == 2) d1_S12 |= bit;
        if (a == 2 && b == 1) d1_S21 |= bit;
        if (a == 2 && b == 2) d1_S22 |= bit;
        if (a == 2 && b == 3) d1_S23 |= bit;
        if (a == 3 && b == 2) d1_S32 |= bit;
        if (a == 3 && b == 3) d1_S33 |= bit;
    }
    uint64_t d1_forced = d1_S12 | d1_S21 | d1_S22 | d1_S23 | d1_S32 | d1_S33;
    if (popcnt64(d1_S11) != 2 || popcnt64(d1_S12) != 6 || popcnt64(d1_S21) != 6 ||
        popcnt64(d1_S22) != 12 || popcnt64(d1_S23) != 9 || popcnt64(d1_S32) != 9 ||
        popcnt64(d1_S33) != 18 || popcnt64(d1_forced) != 60) return 0;
    if (!check_const_deg(d1_S23, d1_S12, 2)) return 0;
    if (!check_const_deg(d1_S32, d1_S21, 2)) return 0;
    if (!check_const_deg(d1_S22, d1_S12, 1)) return 0;
    if (!check_const_deg(d1_S33, d1_S23, 1)) return 0;

    /* Case d = 2 */
    uint64_t d2_S13 = 0, d2_S31 = 0, d2_S23 = 0, d2_S32 = 0, d2_S22_6 = 0, d2_S33 = 0;
    for (int x = 0; x < 64; x++) {
        int a = g_dist[x][v000], b = g_dist[x][v110];
        uint64_t bit = 1ULL << x;
        if (a == 1 && b == 3) d2_S13 |= bit;
        if (a == 3 && b == 1) d2_S31 |= bit;
        if (a == 2 && b == 3) d2_S23 |= bit;
        if (a == 3 && b == 2) d2_S32 |= bit;
        if (a == 2 && b == 2 && vc2(x) != 0) d2_S22_6 |= bit;
        if (a == 3 && b == 3) d2_S33 |= bit;
    }
    uint64_t d2_forced = d2_S13 | d2_S31 | d2_S23 | d2_S32 | d2_S22_6 | d2_S33;
    if (popcnt64(d2_S13) != 3 || popcnt64(d2_S31) != 3 || popcnt64(d2_S23) != 12 ||
        popcnt64(d2_S32) != 12 || popcnt64(d2_S22_6) != 6 || popcnt64(d2_S33) != 12 ||
        popcnt64(d2_forced) != 48) return 0;
    if (!check_const_deg(d2_S23, d2_S13, 1)) return 0;
    if (!check_const_deg(d2_S32, d2_S31, 1)) return 0;
    if (!check_const_deg(d2_S22_6, d2_S13, 1)) return 0;
    if (!check_const_deg(d2_S33, d2_S23, 2)) return 0;

    /* Case d = 3 */
    uint64_t d3_S12 = 0, d3_S21 = 0, d3_S13 = 0, d3_S31 = 0, d3_S22 = 0, d3_S23 = 0, d3_S32 = 0;
    for (int x = 0; x < 64; x++) {
        int a = g_dist[x][v000], b = g_dist[x][v111];
        uint64_t bit = 1ULL << x;
        if (a == 1 && b == 2) d3_S12 |= bit;
        if (a == 2 && b == 1) d3_S21 |= bit;
        if (a == 1 && b == 3) d3_S13 |= bit;
        if (a == 3 && b == 1) d3_S31 |= bit;
        if (a == 2 && b == 2) d3_S22 |= bit;
        if (a == 2 && b == 3) d3_S23 |= bit;
        if (a == 3 && b == 2) d3_S32 |= bit;
    }
    uint64_t d3_forced = d3_S12 | d3_S21 | d3_S13 | d3_S31 | d3_S22 | d3_S23 | d3_S32;
    if (popcnt64(d3_S12) != 3 || popcnt64(d3_S21) != 3 || popcnt64(d3_S13) != 6 ||
        popcnt64(d3_S31) != 6 || popcnt64(d3_S22) != 12 || popcnt64(d3_S23) != 12 ||
        popcnt64(d3_S32) != 12 || popcnt64(d3_forced) != 54) return 0;
    if (!check_const_deg(d3_S13, d3_S12, 1)) return 0;
    if (!check_const_deg(d3_S31, d3_S21, 1)) return 0;
    if (!check_const_deg(d3_S22, d3_S12, 1)) return 0;
    if (!check_const_deg(d3_S23, d3_S13, 2)) return 0;
    if (!check_const_deg(d3_S32, d3_S31, 2)) return 0;

    /* Case k = 1 */
    uint64_t n1 = 0, n2 = 0;
    for (int x = 0; x < 64; x++) {
        if (g_dist[x][v000] == 1) n1 |= (1ULL << x);
        if (g_dist[x][v000] == 2) n2 |= (1ULL << x);
    }
    if (popcnt64(n1) != 9 || popcnt64(n2) != 27 || popcnt64(n1 | n2) != 36) return 0;
    if (!check_const_deg(n2, n1, 2)) return 0;

    return 1;
}

/* Complete 1-WL + backtracking refuter for target multiset (6^3, 4^5, 3^2, 2^9, 1^2) */
typedef struct {
    int nodes;
    int solutions;
} SearchStats;

static int is_regular_subset(uint64_t mask) {
    int v0 = ctz64(mask);
    int d0 = popcnt64(g_adj[v0] & mask);
    uint64_t rem = mask & (mask - 1ULL);
    while (rem != 0ULL) {
        int v = ctz64(rem);
        rem &= (rem - 1ULL);
        if (popcnt64(g_adj[v] & mask) != d0) return 0;
    }
    return 1;
}

static int mask_in_list(uint64_t m, const uint64_t *arr, int n) {
    for (int i = 0; i < n; i++) {
        if (arr[i] == m) return 1;
    }
    return 0;
}

static int can_partition_target(const Partition *p, const uint64_t *frozen, int nfrozen, int rem[7]) {
    if (p->nblocks > 21) return 0;
    rem[0] = 0; rem[1] = 2; rem[2] = 9; rem[3] = 2; rem[4] = 5; rem[5] = 0; rem[6] = 3;
    int unfrozen_sz[64];
    int nunf = 0;
    for (int i = 0; i < p->nblocks; i++) {
        int sz = popcnt64(p->mask[i]);
        int is_fr = (sz <= 3) || mask_in_list(p->mask[i], frozen, nfrozen);
        if (is_fr) {
            if (sz > 6 || rem[sz] <= 0) return 0;
            rem[sz]--;
        } else {
            unfrozen_sz[nunf++] = sz;
        }
    }
    if (rem[1] != 0) return 0;
    int odd_unf = 0;
    int min_parts = 0;
    int max_parts = 0;
    for (int i = 0; i < nunf; i++) {
        int s = unfrozen_sz[i];
        if (s & 1) odd_unf++;
        min_parts += (s + 5) / 6;
        max_parts += s / 2;
    }
    if (odd_unf > rem[3]) return 0;
    if (((rem[3] - odd_unf) & 1) != 0) return 0;
    int rem_blocks = rem[2] + rem[3] + rem[4] + rem[6];
    if (rem_blocks < min_parts || rem_blocks > max_parts) return 0;
    if (rem_blocks == nunf) {
        int cnt[7] = {0};
        for (int i = 0; i < nunf; i++) {
            if (unfrozen_sz[i] > 6) return 0;
            cnt[unfrozen_sz[i]]++;
        }
        for (int s = 2; s <= 6; s++) {
            if (cnt[s] != rem[s]) return 0;
        }
    }
    return 1;
}

static void dfs_refute(const Partition *p, const uint64_t *frozen, int nfrozen, SearchStats *st);

static void enum_subsets_rec(
    const Partition *p, int blk_idx, const uint64_t *frozen, int nfrozen,
    const int *verts, int nverts, int start, int need, uint64_t cur_mask,
    SearchStats *st
) {
    if (st->solutions > 0) return;
    if (need == 0) {
        if (!is_regular_subset(cur_mask)) return;
        uint64_t blk_mask = p->mask[blk_idx];
        uint64_t comp_mask = blk_mask ^ cur_mask;
        int comp_sz = popcnt64(comp_mask);
        if (comp_sz == 2 || comp_sz == 3) {
            if (!is_regular_subset(comp_mask)) return;
            int c0 = ctz64(comp_mask);
            int d0 = popcnt64(g_adj[c0] & cur_mask);
            uint64_t rem = comp_mask & (comp_mask - 1ULL);
            while (rem != 0ULL) {
                int v = ctz64(rem);
                rem &= (rem - 1ULL);
                if (popcnt64(g_adj[v] & cur_mask) != d0) return;
            }
        }
        Partition next_in;
        next_in.nblocks = 0;
        for (int i = 0; i < p->nblocks; i++) {
            if (i != blk_idx) next_in.mask[next_in.nblocks++] = p->mask[i];
        }
        next_in.mask[next_in.nblocks++] = cur_mask;
        next_in.mask[next_in.nblocks++] = comp_mask;

        Partition next_p;
        color_refine(&next_in, &next_p);
        if (!mask_in_list(cur_mask, next_p.mask, next_p.nblocks)) return;
        for (int i = 0; i < nfrozen; i++) {
            if (!mask_in_list(frozen[i], next_p.mask, next_p.nblocks)) return;
        }
        uint64_t next_frozen[64];
        memcpy(next_frozen, frozen, (size_t)nfrozen * sizeof(uint64_t));
        next_frozen[nfrozen] = cur_mask;
        dfs_refute(&next_p, next_frozen, nfrozen + 1, st);
        return;
    }
    for (int i = start; i <= nverts - need; i++) {
        enum_subsets_rec(
            p, blk_idx, frozen, nfrozen, verts, nverts,
            i + 1, need - 1, cur_mask | (1ULL << verts[i]), st
        );
        if (st->solutions > 0) return;
    }
}

static void dfs_refute(const Partition *p, const uint64_t *frozen, int nfrozen, SearchStats *st) {
    if (st->solutions > 0) return;
    st->nodes++;
    int rem[7];
    if (!can_partition_target(p, frozen, nfrozen, rem)) return;
    if (p->nblocks == 21) {
        int cnt[7] = {0};
        for (int i = 0; i < 21; i++) {
            int sz = popcnt64(p->mask[i]);
            if (sz > 6) return;
            cnt[sz]++;
        }
        if (cnt[6] == 3 && cnt[4] == 5 && cnt[3] == 2 && cnt[2] == 9 && cnt[1] == 2) {
            st->solutions++;
        }
        return;
    }

    int best_idx = -1;
    int best_must = 2;
    int best_sz = 100;
    for (int i = 0; i < p->nblocks; i++) {
        int sz = popcnt64(p->mask[i]);
        if (sz < 4 || mask_in_list(p->mask[i], frozen, nfrozen)) continue;
        int must = (sz > 6 || sz == 5 || rem[sz] == 0) ? 0 : 1;
        if (best_idx < 0 || must < best_must || (must == best_must && sz < best_sz)) {
            best_idx = i;
            best_must = must;
            best_sz = sz;
        }
    }
    if (best_idx < 0) return;

    if (best_must == 1) {
        uint64_t next_frozen[64];
        memcpy(next_frozen, frozen, (size_t)nfrozen * sizeof(uint64_t));
        next_frozen[nfrozen] = p->mask[best_idx];
        dfs_refute(p, next_frozen, nfrozen + 1, st);
        if (st->solutions > 0) return;
    }

    int verts[64];
    int nverts = 0;
    uint64_t bm = p->mask[best_idx];
    while (bm != 0ULL) {
        int v = ctz64(bm);
        bm &= (bm - 1ULL);
        verts[nverts++] = v;
    }
    const int sizes[4] = {2, 3, 4, 6};
    for (int si = 0; si < 4; si++) {
        int s = sizes[si];
        if (rem[s] <= 0 || s >= nverts || nverts - s == 1) continue;
        enum_subsets_rec(
            p, best_idx, frozen, nfrozen, verts, nverts,
            1, s - 1, (1ULL << verts[0]), st
        );
        if (st->solutions > 0) return;
    }
}

static int run_complete_refuter(int *out_nodes_d1, int *out_nodes_d2, int *out_nodes_d3) {
    const int reps[3] = { vert_idx(1, 0, 0), vert_idx(1, 1, 0), vert_idx(1, 1, 1) };
    int *nodes_out[3] = { out_nodes_d1, out_nodes_d2, out_nodes_d3 };
    int v0 = vert_idx(0, 0, 0);
    for (int r = 0; r < 3; r++) {
        Partition init_in;
        init_in.nblocks = 3;
        init_in.mask[0] = 1ULL << v0;
        init_in.mask[1] = 1ULL << reps[r];
        init_in.mask[2] = ~((1ULL << v0) | (1ULL << reps[r]));
        Partition init_p;
        color_refine(&init_in, &init_p);
        SearchStats st = {0, 0};
        uint64_t frozen[64] = {0};
        dfs_refute(&init_p, frozen, 0, &st);
        if (nodes_out[r] != NULL) *nodes_out[r] = st.nodes;
        if (st.solutions != 0) return 0;
    }
    return 1;
}

/* Closed-form fourth-singleton witness for k = 3 */
static int base_maj(int a, int b, int c) {
    if (a == b) return a;
    if (a == c) return a;
    if (b == c) return b;
    return -1;
}

static int fourth_vert(int u, int v, int w) {
    int u0 = vc0(u), u1 = vc1(u), u2 = vc2(u);
    int v0 = vc0(v), v1 = vc1(v), v2 = vc2(v);
    int w0 = vc0(w), w1 = vc1(w), w2 = vc2(w);
    int m0 = base_maj(u0, v0, w0);
    int m1 = base_maj(u1, v1, w1);
    int m2 = base_maj(u2, v2, w2);
    int n3 = (m0 < 0) + (m1 < 0) + (m2 < 0);
    int z_xor = vert_idx(u0 ^ v0 ^ w0, u1 ^ v1 ^ w1, u2 ^ v2 ^ w2);
    if (n3 == 0 || n3 == 3) return z_xor;
    int zB = vert_idx(m0 >= 0 ? m0 : w0, m1 >= 0 ? m1 : w1, m2 >= 0 ? m2 : w2);
    if (zB != w) return zB;
    int zE = vert_idx(m0 >= 0 ? m0 : u0, m1 >= 0 ? m1 : u1, m2 >= 0 ? m2 : u2);
    if (zE != u) return zE;
    int zC = vert_idx(m0 >= 0 ? (u0 ^ v0 ^ w0) : u0,
                      m1 >= 0 ? (u1 ^ v1 ^ w1) : u1,
                      m2 >= 0 ? (u2 ^ v2 ^ w2) : u2);
    if (zC != u) return zC;
    return z_xor;
}

static int check_k3_fourth_singleton(void) {
    const int reps[3] = { vert_idx(1, 0, 0), vert_idx(1, 1, 0), vert_idx(1, 1, 1) };
    int u = vert_idx(0, 0, 0);
    int checked = 0;
    for (int r = 0; r < 3; r++) {
        int v = reps[r];
        for (int w = 0; w < 64; w++) {
            if (w == u || w == v) continue;
            int z = fourth_vert(u, v, w);
            if (z == u || z == v || z == w) return 0;
            int sig_z = g_dist[z][u] * 16 + g_dist[z][v] * 4 + g_dist[z][w];
            int matches = 0;
            for (int y = 0; y < 64; y++) {
                int sig_y = g_dist[y][u] * 16 + g_dist[y][v] * 4 + g_dist[y][w];
                if (sig_y == sig_z) matches++;
            }
            if (matches != 1) return 0;
            checked++;
        }
    }
    return checked == 186;
}

static int count_three_div_verts(const uint8_t color[64], int ncolors, int *out_singletons) {
    int sz[64];
    memset(sz, 0, (size_t)ncolors * sizeof(int));
    for (int v = 0; v < 64; v++) sz[color[v]]++;
    int three_div = 0;
    int sings = 0;
    for (int k = 0; k < ncolors; k++) {
        if (sz[k] == 1) sings++;
        if (sz[k] > 0 && (sz[k] % 3 == 0)) three_div += sz[k];
    }
    if (out_singletons != NULL) *out_singletons = sings;
    return three_div;
}

static int check_witnesses(void) {
    int v000 = vert_idx(0, 0, 0);
    int v100 = vert_idx(1, 0, 0);
    int v110 = vert_idx(1, 1, 0);
    int v111 = vert_idx(1, 1, 1);

    uint8_t c[64];
    int sings = 0;

    /* Witness d=1: 60 three-div vertices */
    for (int x = 0; x < 64; x++) c[x] = (uint8_t)(g_dist[x][v000] * 4 + g_dist[x][v100]);
    if (!is_equitable_coloring(c, 16)) return 0;
    if (count_three_div_verts(c, 16, &sings) != 60 || sings != 2) return 0;

    /* Witness d=2: 48 three-div vertices */
    for (int x = 0; x < 64; x++) {
        if (g_dist[x][v000] == 2 && g_dist[x][v110] == 2) {
            c[x] = (vc2(x) == 0) ? 16 : 17;
        } else {
            c[x] = (uint8_t)(g_dist[x][v000] * 4 + g_dist[x][v110]);
        }
    }
    if (!is_equitable_coloring(c, 18)) return 0;
    if (count_three_div_verts(c, 18, &sings) != 48 || sings != 2) return 0;

    /* Witness d=3: 54 three-div vertices */
    for (int x = 0; x < 64; x++) c[x] = (uint8_t)(g_dist[x][v000] * 4 + g_dist[x][v111]);
    if (!is_equitable_coloring(c, 16)) return 0;
    if (count_three_div_verts(c, 16, &sings) != 54 || sings != 2) return 0;

    /* Witness 21 blocks with 4 singletons (8^2, 4^7, 2^8, 1^4), 0 three-div vertices */
    for (int x = 0; x < 64; x++) {
        int a = vc0(x);
        int ga = (a == 0) ? 0 : (a == 1 ? 1 : 2);
        int b1 = vc1(x), b2 = vc2(x);
        int gb = 0;
        if (b1 == 0 && b2 == 0) gb = 0;
        else if (b1 == 3 && b2 == 3) gb = 1;
        else if ((b1 == 0 && b2 == 3) || (b1 == 3 && b2 == 0)) gb = 2;
        else if ((b1 == 1 && b2 == 1) || (b1 == 2 && b2 == 2)) gb = 3;
        else if ((b1 == 1 && b2 == 2) || (b1 == 2 && b2 == 1)) gb = 4;
        else if (b1 == 0 || b2 == 0) gb = 5;
        else gb = 6;
        c[x] = (uint8_t)(ga * 7 + gb);
    }
    if (!is_equitable_coloring(c, 21)) return 0;
    if (count_three_div_verts(c, 21, &sings) != 0 || sings != 4) return 0;
    int sz[21] = {0};
    for (int x = 0; x < 64; x++) sz[c[x]]++;
    int cnt8 = 0, cnt4 = 0, cnt2 = 0, cnt1 = 0;
    for (int k = 0; k < 21; k++) {
        if (sz[k] == 8) cnt8++;
        else if (sz[k] == 4) cnt4++;
        else if (sz[k] == 2) cnt2++;
        else if (sz[k] == 1) cnt1++;
        else return 0;
    }
    if (cnt8 != 2 || cnt4 != 7 || cnt2 != 8 || cnt1 != 4) return 0;

    return 1;
}

static uint8_t std_genetic_code(int v) {
    int a = vc0(v), b = vc1(v), c = vc2(v);
    if (a == 0 && b == 0) return (c <= 1) ? 0 : 1;
    if (a == 1 && b == 0) return 1;
    if (a == 2 && b == 0) return (c <= 2) ? 2 : 3;
    if (a == 3 && b == 0) return 4;
    if (a == 0 && b == 1) return 5;
    if (a == 1 && b == 1) return 6;
    if (a == 2 && b == 1) return 7;
    if (a == 3 && b == 1) return 8;
    if (a == 0 && b == 2) return (c <= 1) ? 9 : 10;
    if (a == 1 && b == 2) return (c <= 1) ? 11 : 12;
    if (a == 2 && b == 2) return (c <= 1) ? 13 : 14;
    if (a == 3 && b == 2) return (c <= 1) ? 15 : 16;
    if (a == 0 && b == 3) {
        if (c <= 1) return 17;
        return (c == 2) ? 10 : 18;
    }
    if (a == 1 && b == 3) return 19;
    if (a == 2 && b == 3) return (c <= 1) ? 5 : 19;
    return 20;
}

static int check_std_genetic_code(void) {
    uint8_t col[64];
    uint64_t blk[21] = {0};
    for (int v = 0; v < 64; v++) {
        col[v] = std_genetic_code(v);
        blk[col[v]] |= (1ULL << v);
    }
    int mult[7] = {0};
    for (int k = 0; k < 21; k++) {
        int s = popcnt64(blk[k]);
        if (s < 1 || s > 6) return 0;
        mult[s]++;
    }
    if (mult[6] != 3 || mult[4] != 5 || mult[3] != 2 || mult[2] != 9 || mult[1] != 2) return 0;

    int aug = vert_idx(2, 0, 3);
    int ugg = vert_idx(0, 3, 3);
    if (g_dist[aug][ugg] != 2 || popcnt64(blk[col[aug]]) != 1 || popcnt64(blk[col[ugg]]) != 1) return 0;

    int non_eq_blocks = 0;
    int non_const_pairs = 0;
    int total_l1 = 0;
    for (int i = 0; i < 21; i++) {
        int blk_bad = 0;
        for (int j = 0; j < 21; j++) {
            int mn = 9, mx = 0;
            uint64_t m = blk[i];
            while (m != 0ULL) {
                int v = ctz64(m);
                m &= (m - 1ULL);
                int d = popcnt64(g_adj[v] & blk[j]);
                if (d < mn) mn = d;
                if (d > mx) mx = d;
            }
            int spread = mx - mn;
            if (spread > 0) {
                blk_bad = 1;
                non_const_pairs++;
                total_l1 += spread;
            }
        }
        if (blk_bad) non_eq_blocks++;
    }
    if (non_eq_blocks != 11 || non_const_pairs != 77 || total_l1 != 89) return 0;

    /* Coarsest equitable refinement of standard genetic code: 48 blocks (2^16, 1^32) */
    Partition gc_in, gc_out;
    gc_in.nblocks = 21;
    memcpy(gc_in.mask, blk, 21 * sizeof(uint64_t));
    color_refine(&gc_in, &gc_out);
    if (gc_out.nblocks != 48) return 0;
    int c1 = 0, c2 = 0;
    for (int i = 0; i < 48; i++) {
        int s = popcnt64(gc_out.mask[i]);
        if (s == 1) c1++;
        else if (s == 2) c2++;
        else return 0;
    }
    return (c1 == 32 && c2 == 16);
}

static int run_fast_cert_bundle(void) {
    if (!check_graph_invariants()) return 0;
    if (!check_algebraic_shells()) return 0;
    if (!check_k3_fourth_singleton()) return 0;
    if (!check_witnesses()) return 0;
    if (!check_std_genetic_code()) return 0;
    return 1;
}

static uint64_t now_ns(void) {
    struct timespec ts;
    if (timespec_get(&ts, TIME_UTC) == 0) return 0ULL;
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
    int bench_mode = 0;
    int bench_iters = 5000;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--bench") == 0) {
            bench_mode = 1;
        } else if (strcmp(argv[i], "--iters") == 0 && i + 1 < argc) {
            bench_iters = atoi(argv[++i]);
            if (bench_iters < 1) bench_iters = 1;
        }
    }

    init_graph();
    if (!run_fast_cert_bundle()) {
        fprintf(stderr, "FAIL: fast algebraic/witness/genetic-code certificate check failed\n");
        return 1;
    }

    int nd1 = 0, nd2 = 0, nd3 = 0;
    if (!run_complete_refuter(&nd1, &nd2, &nd3)) {
        fprintf(stderr, "FAIL: complete refuter unexpectedly found a solution\n");
        return 1;
    }

    printf("PASS hamming_h34_cert: IMPOSSIBLE (refuter_nodes d1=%d d2=%d d3=%d; shells=60/48/54; k1=36; k3=186/186; std_gc=11/77/89/48)\n",
           nd1, nd2, nd3);

    if (bench_mode) {
        uint64_t t0 = now_ns();
        int ok_count = 0;
        for (int it = 0; it < bench_iters; it++) {
            ok_count += run_fast_cert_bundle();
        }
        uint64_t t1 = now_ns();
        uint64_t dt_ns = (t1 > t0) ? (t1 - t0) : 1ULL;
        uint64_t bundles_per_sec = ((uint64_t)bench_iters * 1000000000ULL) / dt_ns;
        if (ok_count != bench_iters) {
            fprintf(stderr, "FAIL: bench integrity mismatch\n");
            return 1;
        }

        int ref_iters = 50;
        uint64_t r0 = now_ns();
        int ref_ok = 0;
        for (int it = 0; it < ref_iters; it++) {
            int a = 0, b = 0, c = 0;
            ref_ok += run_complete_refuter(&a, &b, &c);
        }
        uint64_t r1 = now_ns();
        uint64_t rdt_ns = (r1 > r0) ? (r1 - r0) : 1ULL;
        uint64_t refutes_per_sec = ((uint64_t)ref_iters * 1000000000ULL) / rdt_ns;
        if (ref_ok != ref_iters) {
            fprintf(stderr, "FAIL: refuter bench integrity mismatch\n");
            return 1;
        }
        printf("BENCH fast_bundle_iters=%d elapsed_ns=%llu bundles_per_sec=%llu\n",
               bench_iters, (unsigned long long)dt_ns, (unsigned long long)bundles_per_sec);
        printf("BENCH full_refuter_iters=%d elapsed_ns=%llu refutes_per_sec=%llu\n",
               ref_iters, (unsigned long long)rdt_ns, (unsigned long long)refutes_per_sec);
    }

    return 0;
}
