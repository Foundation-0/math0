/*
 * Independent strict ISO C11 exact integer/rational verifier for
 * placed-tensor ERH finite cores and the short-interval Chebotarev x Ruzsa braid.
 *
 * Strictly -std=c11 -Wall -Wextra -Werror -pedantic.
 * Portable 64-bit / 128-bit integer arithmetic only; no non-standard extensions or floating-point types.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define PRIME_LIMIT 1000000
#define EXPECTED_PI_LIMIT 78498
#define INF_SENTINEL 1000000000LL
#define NUM_DIRS 20
#define NUM_WINDOWS 7
#define NULL_SEEDS 32

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U128;

static U128 u128_mul64(uint64_t a, uint64_t b) {
    uint64_t a_lo = a & 0xFFFFFFFFULL;
    uint64_t a_hi = a >> 32;
    uint64_t b_lo = b & 0xFFFFFFFFULL;
    uint64_t b_hi = b >> 32;

    uint64_t p0 = a_lo * b_lo;
    uint64_t p1 = a_lo * b_hi;
    uint64_t p2 = a_hi * b_lo;
    uint64_t p3 = a_hi * b_hi;

    uint64_t mid = (p0 >> 32) + (p1 & 0xFFFFFFFFULL) + (p2 & 0xFFFFFFFFULL);
    U128 out;
    out.lo = (p0 & 0xFFFFFFFFULL) | (mid << 32);
    out.hi = p3 + (p1 >> 32) + (p2 >> 32) + (mid >> 32);
    return out;
}

static int u128_gt(U128 a, U128 b) {
    if (a.hi != b.hi) {
        return a.hi > b.hi;
    }
    return a.lo > b.lo;
}

static int u128_lt(U128 a, U128 b) {
    if (a.hi != b.hi) {
        return a.hi < b.hi;
    }
    return a.lo < b.lo;
}

static void fail_exit(const char *msg) {
    fprintf(stderr, "ERH_TENSOR_C11_FAIL: %s\n", msg);
    exit(1);
}

static uint64_t isqrt_u64(uint64_t n) {
    if (n == 0) {
        return 0;
    }
    uint64_t x = n;
    uint64_t y = (x + 1ULL) >> 1;
    while (y < x) {
        x = y;
        y = (x + n / x) >> 1;
    }
    return x;
}

static int64_t gcd_i64(int64_t a, int64_t b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) {
        int64_t t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

static int64_t abs_i64(int64_t x) {
    return x < 0 ? -x : x;
}

static int64_t mod_pos_i64(int64_t a, int64_t m) {
    int64_t r = a % m;
    return r < 0 ? r + m : r;
}

static uint64_t splitmix64_next(uint64_t *state) {
    *state += 0x9E3779B97F4A7C15ULL;
    uint64_t z = *state;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static uint64_t splitmix64_bounded(uint64_t *state, uint64_t bound) {
    uint64_t rem = (0ULL - bound) % bound;
    for (;;) {
        uint64_t z = splitmix64_next(state);
        if (z >= rem) {
            return z % bound;
        }
    }
}

static void verify_splitmix64_rejection(void) {
    /* Deterministic forced-rejection vector: state 0x61C8864680B583EB yields
     * first word 0 < (2^64 mod 3) = 1, forcing one rejection before returning 1
     * with updated state 0x9E3779B97F4A7C15. */
    uint64_t st_chk = 0x61C8864680B583EBULL;
    uint64_t z1 = splitmix64_next(&st_chk);
    if (st_chk != 0ULL || z1 != 0ULL) {
        fail_exit("Forced-rejection SplitMix64 first word mismatch");
    }
    uint64_t st = 0x61C8864680B583EBULL;
    uint64_t val = splitmix64_bounded(&st, 3ULL);
    if (st != 0x9E3779B97F4A7C15ULL || val != 1ULL) {
        fail_exit("SplitMix64 rejection sampling failed");
    }
}

static uint64_t powmod_u64(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1ULL % mod;
    uint64_t b = base % mod;
    while (exp > 0) {
        if (exp & 1ULL) {
            res = (res * b) % mod;
        }
        b = (b * b) % mod;
        exp >>= 1;
    }
    return res;
}

/* ==================== 1. Placed-Tensor Split ==================== */

typedef struct {
    int64_t x;
    int64_t y;
} Pt2;

typedef struct {
    int64_t w;
    int64_t px;
    int64_t py;
} WDir;

static const WDir BALANCED_DIRS[NUM_DIRS] = {
    {1, 65, 0},   {1, -65, 0},  {1, 0, 65},   {1, 0, -65},
    {1, 39, 52},  {1, 39, -52}, {1, -39, 52}, {1, -39, -52},
    {1, 52, 39},  {1, 52, -39}, {1, -52, 39}, {1, -52, -39},
    {1, 25, 60},  {1, 25, -60}, {1, -25, 60}, {1, -25, -60},
    {1, 60, 25},  {1, 60, -25}, {1, -60, 25}, {1, -60, -25}
};

static int64_t support_fn(const Pt2 *pts, size_t n, int64_t px, int64_t py) {
    if (n == 0) {
        fail_exit("empty placed set");
    }
    int64_t best = pts[0].x * px + pts[0].y * py;
    for (size_t i = 1; i < n; ++i) {
        int64_t v = pts[i].x * px + pts[i].y * py;
        if (v > best) {
            best = v;
        }
    }
    return best;
}

static int64_t mean_width_pts(const Pt2 *pts, size_t n) {
    int64_t tot = 0;
    for (int i = 0; i < NUM_DIRS; ++i) {
        tot += BALANCED_DIRS[i].w * support_fn(pts, n, BALANCED_DIRS[i].px, BALANCED_DIRS[i].py);
    }
    return tot;
}

static int64_t split_overlap_pts(
    const Pt2 *u, size_t nu,
    const Pt2 *a, size_t na,
    const Pt2 *b, size_t nb
) {
    int64_t tot = 0;
    for (int i = 0; i < NUM_DIRS; ++i) {
        int64_t hu = support_fn(u, nu, BALANCED_DIRS[i].px, BALANCED_DIRS[i].py);
        int64_t ha = support_fn(a, na, BALANCED_DIRS[i].px, BALANCED_DIRS[i].py);
        int64_t hb = support_fn(b, nb, BALANCED_DIRS[i].px, BALANCED_DIRS[i].py);
        int64_t m = ha < hb ? ha : hb;
        int64_t d = m - hu;
        if (d > 0) {
            tot += BALANCED_DIRS[i].w * d;
        }
    }
    return tot;
}

typedef struct {
    const char *name;
    int64_t w_u, w_ua, w_ub, w_uab;
    int64_t lhs_gap, rhs_ov, id_res;
    int submod_ok;
    int64_t mink_res, trans_res;
} SplitRec;

typedef struct {
    int64_t sum_wx, sum_wy;
    int col_checks, col_failures;
    SplitRec cases[4];
} SplitSection;

static void compute_placed_tensor_split(SplitSection *sec) {
    sec->sum_wx = 0;
    sec->sum_wy = 0;
    for (int i = 0; i < NUM_DIRS; ++i) {
        if (BALANCED_DIRS[i].w < 0 ||
            BALANCED_DIRS[i].px * BALANCED_DIRS[i].px + BALANCED_DIRS[i].py * BALANCED_DIRS[i].py != 4225) {
            fail_exit("balanced direction norm check failed");
        }
        sec->sum_wx += BALANCED_DIRS[i].w * BALANCED_DIRS[i].px;
        sec->sum_wy += BALANCED_DIRS[i].w * BALANCED_DIRS[i].py;
    }
    if (sec->sum_wx != 0 || sec->sum_wy != 0) {
        fail_exit("balanced direction sum check failed");
    }

    static const Pt2 u0[3] = {{0, 0}, {2, 0}, {0, 2}};
    static const Pt2 a0[3] = {{5, 1}, {4, 5}, {1, 4}};
    static const Pt2 b0[3] = {{-1, 5}, {-4, 3}, {3, 4}};

    static const Pt2 u1[4] = {{-1, -1}, {1, -1}, {1, 1}, {-1, 1}};
    static const Pt2 a1[3] = {{4, 0}, {5, 1}, {5, -1}};
    static const Pt2 b1[3] = {{-4, 0}, {-5, 1}, {-5, -1}};

    static const Pt2 u2[3] = {{0, 0}, {1, 2}, {-2, 1}};
    static const Pt2 a2[3] = {{6, -2}, {3, 5}, {-1, -4}};
    static const Pt2 b2[3] = {{-5, 4}, {2, -6}, {4, 3}};

    static const Pt2 u3[2] = {{-2, 0}, {2, 0}};
    static const Pt2 a3[2] = {{0, 0}, {5, 0}};
    static const Pt2 b3[2] = {{-4, 0}, {3, 0}};

    const char *names[4] = {"wall_overlap", "disjoint_cones", "asymmetric_triangle_hull", "collinear_1d_flat"};
    const Pt2 *us[4] = {u0, u1, u2, u3};
    const Pt2 *as[4] = {a0, a1, a2, a3};
    const Pt2 *bs[4] = {b0, b1, b2, b3};
    size_t nus[4] = {3, 4, 3, 2};
    size_t nas[4] = {3, 3, 3, 2};
    size_t nbs[4] = {3, 3, 3, 2};

    for (int c = 0; c < 4; ++c) {
        Pt2 ua[16], ub[16], uab[16], mink[16], tr[16];
        size_t nu = nus[c], na = nas[c], nb = nbs[c];
        memcpy(ua, us[c], nu * sizeof(Pt2));
        memcpy(ua + nu, as[c], na * sizeof(Pt2));
        memcpy(ub, us[c], nu * sizeof(Pt2));
        memcpy(ub + nu, bs[c], nb * sizeof(Pt2));
        memcpy(uab, us[c], nu * sizeof(Pt2));
        memcpy(uab + nu, as[c], na * sizeof(Pt2));
        memcpy(uab + nu + na, bs[c], nb * sizeof(Pt2));

        size_t nm = 0;
        for (size_t i = 0; i < na; ++i) {
            for (size_t j = 0; j < nb; ++j) {
                mink[nm].x = as[c][i].x + bs[c][j].x;
                mink[nm].y = as[c][i].y + bs[c][j].y;
                nm++;
            }
        }
        for (size_t i = 0; i < na; ++i) {
            tr[i].x = as[c][i].x + 7;
            tr[i].y = as[c][i].y - 11;
        }

        SplitRec *r = &sec->cases[c];
        r->name = names[c];
        r->w_u = mean_width_pts(us[c], nu);
        r->w_ua = mean_width_pts(ua, nu + na);
        r->w_ub = mean_width_pts(ub, nu + nb);
        r->w_uab = mean_width_pts(uab, nu + na + nb);
        r->lhs_gap = r->w_ua + r->w_ub - r->w_u - r->w_uab;
        r->rhs_ov = split_overlap_pts(us[c], nu, as[c], na, bs[c], nb);
        r->id_res = r->lhs_gap - r->rhs_ov;
        r->submod_ok = r->lhs_gap >= 0 ? 1 : 0;
        if (r->id_res != 0 || r->lhs_gap < 0) {
            fail_exit("Lem a:split residual non-zero");
        }
        int64_t wa = mean_width_pts(as[c], na);
        int64_t wb = mean_width_pts(bs[c], nb);
        r->mink_res = mean_width_pts(mink, nm) - (wa + wb);
        r->trans_res = mean_width_pts(tr, na) - wa;
        if (r->mink_res != 0 || r->trans_res != 0) {
            fail_exit("Minkowski or translation residual non-zero");
        }
    }

    static const Pt2 col[3] = {{-4, 0}, {0, 0}, {5, 0}};
    sec->col_checks = NUM_DIRS;
    sec->col_failures = 0;
    for (int i = 0; i < NUM_DIRS; ++i) {
        if (support_fn(col, 3, BALANCED_DIRS[i].px, BALANCED_DIRS[i].py) !=
            support_fn(col, 3, BALANCED_DIRS[i].px, 0)) {
            sec->col_failures++;
        }
    }
    if (sec->col_failures != 0) {
        fail_exit("collinear 1D invariance failed");
    }
}

/* ==================== 2. Infimal Convolution ==================== */

static int64_t t_add(int64_t a, int64_t b) {
    if (a >= INF_SENTINEL || b >= INF_SENTINEL) {
        return INF_SENTINEL;
    }
    return a + b;
}

static int64_t t_min(int64_t a, int64_t b) {
    return a < b ? a : b;
}

static void inf_conv_prefix(const int64_t *f, const int64_t *g, int64_t *out, int n) {
    for (int x = 0; x < n; ++x) {
        int64_t best = INF_SENTINEL;
        for (int y = 0; y <= x; ++y) {
            int64_t c = t_add(f[y], g[x - y]);
            if (c < best) best = c;
        }
        out[x] = best;
    }
}

static void inf_conv_cyclic(const int64_t *f, const int64_t *g, int64_t *out, int m) {
    for (int x = 0; x < m; ++x) {
        int64_t best = INF_SENTINEL;
        for (int y = 0; y < m; ++y) {
            int z = (x - y + m) % m;
            int64_t c = t_add(f[y], g[z]);
            if (c < best) best = c;
        }
        out[x] = best;
    }
}

typedef struct {
    int p_comm, p_assoc, p_idl, p_idr, p_mono, p_dist, p_sub_pairs, p_sub_fail;
    int64_t p_fg[16], p_fgh[16];
    int c_comm, c_assoc, c_idl, c_mono, c_dist, c_sub_pairs, c_sub_fail;
    int64_t c_fg[12], c_fgh[12];
} InfConvSection;

static void compute_infimal_convolution(InfConvSection *s) {
    const int n = 16;
    const int64_t f[16] = {5, 2, INF_SENTINEL, 1, 7, 3, 9, INF_SENTINEL, 4, 2, 8, 6, 1, 5, 3, 7};
    const int64_t g[16] = {3, INF_SENTINEL, 4, 1, 2, 6, 3, 5, 1, 9, 2, INF_SENTINEL, 4, 3, 2, 5};
    const int64_t h[16] = {0, 4, 2, 6, 1, 3, INF_SENTINEL, 2, 5, 1, 4, 3, 7, 2, 1, 4};
    int64_t f2[16], g2[16], delta[16], gf[16], gh[16], fgh_r[16], df[16], fd[16], f2g2[16];
    int64_t fminh[16], dist_l[16], hg[16], dist_r[16];

    for (int i = 0; i < n; ++i) {
        f2[i] = f[i] < INF_SENTINEL ? f[i] + 2 : INF_SENTINEL;
        g2[i] = g[i] < INF_SENTINEL ? g[i] + 3 : INF_SENTINEL;
        delta[i] = (i == 0) ? 0 : INF_SENTINEL;
        fminh[i] = t_min(f[i], h[i]);
    }
    inf_conv_prefix(f, g, s->p_fg, n);
    inf_conv_prefix(g, f, gf, n);
    inf_conv_prefix(s->p_fg, h, s->p_fgh, n);
    inf_conv_prefix(g, h, gh, n);
    inf_conv_prefix(f, gh, fgh_r, n);
    inf_conv_prefix(delta, f, df, n);
    inf_conv_prefix(f, delta, fd, n);
    inf_conv_prefix(f2, g2, f2g2, n);
    inf_conv_prefix(fminh, g, dist_l, n);
    inf_conv_prefix(h, g, hg, n);
    for (int i = 0; i < n; ++i) dist_r[i] = t_min(s->p_fg[i], hg[i]);

    s->p_comm = s->p_assoc = s->p_idl = s->p_idr = s->p_mono = s->p_dist = 0;
    for (int i = 0; i < n; ++i) {
        if (s->p_fg[i] != gf[i]) s->p_comm++;
        if (s->p_fgh[i] != fgh_r[i]) s->p_assoc++;
        if (df[i] != f[i]) s->p_idl++;
        if (fd[i] != f[i]) s->p_idr++;
        if (s->p_fg[i] > f2g2[i]) s->p_mono++;
        if (dist_l[i] != dist_r[i]) s->p_dist++;
    }
    s->p_sub_pairs = 0;
    s->p_sub_fail = 0;
    for (int y = 0; y < n; ++y) {
        for (int z = 0; z < n - y; ++z) {
            s->p_sub_pairs++;
            if (s->p_fg[y + z] > t_add(f[y], g[z])) s->p_sub_fail++;
        }
    }

    const int m = 12;
    const int64_t fc[12] = {4, 2, 7, INF_SENTINEL, 1, 5, 3, 8, 2, 6, INF_SENTINEL, 3};
    const int64_t gc[12] = {2, 5, INF_SENTINEL, 3, 4, 1, 6, 2, 5, INF_SENTINEL, 3, 2};
    const int64_t hc[12] = {1, 3, 5, 2, INF_SENTINEL, 4, 2, 6, 3, 1, 4, 5};
    int64_t fc2[12], gc2[12], dc[12], cgf[12], cgh[12], cfgh_r[12], cdf[12], cf2g2[12];
    int64_t cfminh[12], cdist_l[12], chg[12], cdist_r[12];
    for (int i = 0; i < m; ++i) {
        fc2[i] = fc[i] < INF_SENTINEL ? fc[i] + 1 : INF_SENTINEL;
        gc2[i] = gc[i] < INF_SENTINEL ? gc[i] + 2 : INF_SENTINEL;
        dc[i] = (i == 0) ? 0 : INF_SENTINEL;
        cfminh[i] = t_min(fc[i], hc[i]);
    }
    inf_conv_cyclic(fc, gc, s->c_fg, m);
    inf_conv_cyclic(gc, fc, cgf, m);
    inf_conv_cyclic(s->c_fg, hc, s->c_fgh, m);
    inf_conv_cyclic(gc, hc, cgh, m);
    inf_conv_cyclic(fc, cgh, cfgh_r, m);
    inf_conv_cyclic(dc, fc, cdf, m);
    inf_conv_cyclic(fc2, gc2, cf2g2, m);
    inf_conv_cyclic(cfminh, gc, cdist_l, m);
    inf_conv_cyclic(hc, gc, chg, m);
    for (int i = 0; i < m; ++i) cdist_r[i] = t_min(s->c_fg[i], chg[i]);

    s->c_comm = s->c_assoc = s->c_idl = s->c_mono = s->c_dist = 0;
    for (int i = 0; i < m; ++i) {
        if (s->c_fg[i] != cgf[i]) s->c_comm++;
        if (s->c_fgh[i] != cfgh_r[i]) s->c_assoc++;
        if (cdf[i] != fc[i]) s->c_idl++;
        if (s->c_fg[i] > cf2g2[i]) s->c_mono++;
        if (cdist_l[i] != cdist_r[i]) s->c_dist++;
    }
    s->c_sub_pairs = 0;
    s->c_sub_fail = 0;
    for (int y = 0; y < m; ++y) {
        for (int z = 0; z < m; ++z) {
            s->c_sub_pairs++;
            if (s->c_fg[(y + z) % m] > t_add(fc[y], gc[z])) s->c_sub_fail++;
        }
    }

    if (s->p_comm || s->p_assoc || s->p_idl || s->p_idr || s->p_mono || s->p_dist || s->p_sub_fail ||
        s->c_comm || s->c_assoc || s->c_idl || s->c_mono || s->c_dist || s->c_sub_fail) {
        fail_exit("infimal convolution monoid law failed");
    }
}

/* ==================== 3. Algebraic Constants & Finite Groups ==================== */

typedef struct {
    const char *group;
    int order;
    int64_t adm, poles, bfail, vfail, max_num, max_den;
} FMRec;

typedef struct {
    int64_t T, cleared_margin, lo_ppm, hi_ppm;
    int ok;
} MirrorRec;

typedef struct {
    FMRec fm[5];
    int64_t margin_27_1000;
    int sandwich_low_ok, sandwich_high_ok;
    MirrorRec mirror[3];
    int defect_fail, lag4_fail, lag5_fail;
} AlgSection;

static void update_fm_rec(FMRec *r, int64_t mk, int64_t ss, int has_neg) {
    r->adm++;
    if (has_neg) r->poles++;
    if (ss > mk * mk) r->bfail++;
    if (mk == 0 && ss != 0) r->vfail++;
    if (mk > 0 && ss * r->max_den > r->max_num * (mk * mk)) {
        r->max_num = ss;
        r->max_den = mk * mk;
    }
}

static void finalize_fm_rec(FMRec *r) {
    int64_t g = gcd_i64(r->max_num, r->max_den);
    r->max_num /= g;
    r->max_den /= g;
    if (r->bfail != 0 || r->vfail != 0) {
        fail_exit("Foote-Murty finite-group violation");
    }
}

static void compute_algebraic_section(AlgSection *a) {
    const char *gnames[5] = {"C3", "S3", "D4", "A4", "S4"};
    const int gords[5] = {3, 6, 8, 12, 24};
    for (int i = 0; i < 5; ++i) {
        a->fm[i].group = gnames[i];
        a->fm[i].order = gords[i];
        a->fm[i].adm = a->fm[i].poles = a->fm[i].bfail = a->fm[i].vfail = 0;
        a->fm[i].max_num = 0;
        a->fm[i].max_den = 1;
    }

    for (int n0 = -3; n0 <= 3; ++n0) {
        for (int n1 = -3; n1 <= 3; ++n1) {
            for (int n2 = -3; n2 <= 3; ++n2) {
                int64_t ss3 = (int64_t)n0 * n0 + (int64_t)n1 * n1 + (int64_t)n2 * n2;
                int neg3 = (n0 < 0 || n1 < 0 || n2 < 0);
                if (n0 >= 0 && n1 >= 0 && n2 >= 0) {
                    update_fm_rec(&a->fm[0], n0 + n1 + n2, ss3, neg3);
                }
                if (n0 + n2 >= 0 && n1 + n2 >= 0 && n0 + n1 >= 0 && n2 >= 0) {
                    update_fm_rec(&a->fm[1], n0 + n1 + 2 * n2, ss3, neg3);
                }
            }
        }
    }

    for (int n0 = -3; n0 <= 3; ++n0) {
        for (int n1 = -3; n1 <= 3; ++n1) {
            if (n0 + n1 < 0) continue;
            for (int n2 = -3; n2 <= 3; ++n2) {
                for (int n3 = -3; n3 <= 3; ++n3) {
                    if (n2 + n3 < 0) continue;
                    for (int n4 = -3; n4 <= 3; ++n4) {
                        if (n4 >= 0 && n0 + n2 + n4 >= 0 && n1 + n3 + n4 >= 0 &&
                            n0 + n3 + n4 >= 0 && n1 + n2 + n4 >= 0) {
                            int64_t mk = n0 + n1 + n2 + n3 + 2 * n4;
                            int64_t ss = (int64_t)n0*n0 + (int64_t)n1*n1 + (int64_t)n2*n2 + (int64_t)n3*n3 + (int64_t)n4*n4;
                            int neg = (n0 < 0 || n1 < 0 || n2 < 0 || n3 < 0 || n4 < 0);
                            update_fm_rec(&a->fm[2], mk, ss, neg);
                        }
                    }
                }
            }
        }
    }

    for (int n0 = -3; n0 <= 3; ++n0) {
        for (int n1 = -3; n1 <= 3; ++n1) {
            for (int n2 = -3; n2 <= 3; ++n2) {
                for (int n3 = -3; n3 <= 3; ++n3) {
                    if (n3 >= 0 && n0 + n1 + n2 + n3 >= 0 &&
                        n0 + n3 >= 0 && n1 + n3 >= 0 && n2 + n3 >= 0) {
                        int64_t mk = n0 + n1 + n2 + 3 * n3;
                        int64_t ss = (int64_t)n0*n0 + (int64_t)n1*n1 + (int64_t)n2*n2 + (int64_t)n3*n3;
                        int neg = (n0 < 0 || n1 < 0 || n2 < 0 || n3 < 0);
                        update_fm_rec(&a->fm[3], mk, ss, neg);
                    }
                }
            }
        }
    }

    for (int n0 = -3; n0 <= 3; ++n0) {
        for (int n1 = -3; n1 <= 3; ++n1) {
            for (int n2 = -3; n2 <= 3; ++n2) {
                for (int n3 = -3; n3 <= 3; ++n3) {
                    for (int n4 = -3; n4 <= 3; ++n4) {
                        if (n3 + n4 >= 0 &&
                            n0 + n2 + 2 * n3 + n4 >= 0 &&
                            n1 + n2 + n3 + 2 * n4 >= 0 &&
                            n0 + n1 + 2 * n2 + n3 + n4 >= 0 &&
                            n0 + n1 + n3 + n4 >= 0 &&
                            n2 + n3 + n4 >= 0 &&
                            n0 + n2 + n4 >= 0 &&
                            n1 + n2 + n3 >= 0) {
                            int64_t mk = n0 + n1 + 2 * n2 + 3 * n3 + 3 * n4;
                            int64_t ss = (int64_t)n0*n0 + (int64_t)n1*n1 + (int64_t)n2*n2 + (int64_t)n3*n3 + (int64_t)n4*n4;
                            int neg = (n0 < 0 || n1 < 0 || n2 < 0 || n3 < 0 || n4 < 0);
                            update_fm_rec(&a->fm[4], mk, ss, neg);
                        }
                    }
                }
            }
        }
    }

    for (int i = 0; i < 5; ++i) {
        finalize_fm_rec(&a->fm[i]);
    }

    /* Delta cleared-square check */
    int64_t pd = 27, qd = 500;
    int64_t inner = qd * qd - 10 * pd * pd;
    a->margin_27_1000 = inner * inner - 320 * pd * pd * qd * qd;
    if (inner <= 0 || a->margin_27_1000 <= 0) {
        fail_exit("Delta > 27/1000 failed");
    }

    /* Exact U128 rational sandwich for 27128/10^6 < Delta < 27129/10^6 */
    uint64_t sc = 10000000ULL;
    uint64_t s10_hi = 31622777ULL, s5_lo = 22360679ULL;
    uint64_t s10_lo = 31622776ULL, s5_hi = 22360680ULL;
    /* (1/2) * (3*sc/s10_hi - 2*sc/s5_lo) > 27128/10^6
       <=> 10^6 * sc * (3*s5_lo - 2*s10_hi) > 2 * 27128 * s10_hi * s5_lo */
    int low_w = (s10_hi * s10_hi >= 10ULL * sc * sc) && (s5_lo * s5_lo <= 5ULL * sc * sc);
    U128 lhs_lo = u128_mul64(1000000ULL * sc, 3ULL * s5_lo - 2ULL * s10_hi);
    U128 rhs_lo = u128_mul64(2ULL * 27128ULL, s10_hi * s5_lo);
    a->sandwich_low_ok = (low_w && u128_gt(lhs_lo, rhs_lo)) ? 1 : 0;

    int hi_w = (s10_lo * s10_lo <= 10ULL * sc * sc) && (s5_hi * s5_hi >= 5ULL * sc * sc);
    U128 lhs_hi = u128_mul64(1000000ULL * sc, 3ULL * s5_hi - 2ULL * s10_lo);
    U128 rhs_hi = u128_mul64(2ULL * 27129ULL, s10_lo * s5_hi);
    a->sandwich_high_ok = (hi_w && u128_lt(lhs_hi, rhs_hi)) ? 1 : 0;
    if (!a->sandwich_low_ok || !a->sandwich_high_ok) {
        fail_exit("Delta 6dp sandwich failed");
    }

    /* Mirror gain exact rational brackets */
    const uint64_t mspecs[3][7] = {
        {2ULL, 36286ULL, 36287ULL, 14142135ULL, 14142136ULL, 22360679ULL, 22360680ULL},
        {5ULL, 118758ULL, 118759ULL, 14142135ULL, 14142136ULL, 50990195ULL, 50990196ULL},
        {10ULL, 159836ULL, 159837ULL, 14142135ULL, 14142136ULL, 100498756ULL, 100498757ULL}
    };
    for (int i = 0; i < 3; ++i) {
        uint64_t tv = mspecs[i][0];
        uint64_t lo_p = mspecs[i][1], hi_p = mspecs[i][2];
        uint64_t s2l = mspecs[i][3], s2h = mspecs[i][4];
        uint64_t stl = mspecs[i][5], sth = mspecs[i][6];
        uint64_t t2p1 = tv * tv + 1ULL;
        if (s2l * s2l > 2ULL * sc * sc || s2h * s2h < 2ULL * sc * sc ||
            stl * stl > t2p1 * sc * sc || sth * sth < t2p1 * sc * sc) {
            fail_exit("mirror sqrt witness failed");
        }
        /* (1/2)*(s2l/sc - (tv+1)*sc/stl) > lo_p/10^6
           <=> 10^6 * (s2l*stl - (tv+1)*sc*sc) > 2 * lo_p * sc * stl */
        uint64_t num_l = s2l * stl - (tv + 1ULL) * sc * sc;
        U128 ml_lhs = u128_mul64(1000000ULL, num_l);
        U128 ml_rhs = u128_mul64(2ULL * lo_p, sc * stl);

        uint64_t num_h = s2h * sth - (tv + 1ULL) * sc * sc;
        U128 mh_lhs = u128_mul64(1000000ULL, num_h);
        U128 mh_rhs = u128_mul64(2ULL * hi_p, sc * sth);

        int64_t cm = (int64_t)(2ULL * t2p1 - (tv + 1ULL) * (tv + 1ULL));
        if (cm != (int64_t)((tv - 1ULL) * (tv - 1ULL)) || !u128_gt(ml_lhs, ml_rhs) || !u128_lt(mh_lhs, mh_rhs)) {
            fail_exit("mirror gain bracket failed");
        }
        a->mirror[i].T = (int64_t)tv;
        a->mirror[i].cleared_margin = cm;
        a->mirror[i].lo_ppm = (int64_t)lo_p;
        a->mirror[i].hi_ppm = (int64_t)hi_p;
        a->mirror[i].ok = 1;
    }

    /* Ruzsa quadratic defect & k=4,5 Lagrange annihilators */
    a->defect_fail = 0;
    const int64_t qs[3] = {1, 3, 7};
    for (int64_t av = -4; av < 2; ++av) {
        for (int64_t cv = av + 1; cv < 5; ++cv) {
            for (int64_t bv = cv + 1; bv < 8; ++bv) {
                int64_t ev = av + bv - cv;
                for (int qi = 0; qi < 3; ++qi) {
                    int64_t qv = qs[qi];
                    int64_t lhs = qv * (cv * ev) - qv * (av * bv);
                    int64_t rhs = (cv - av) * (bv - cv) * qv;
                    if (lhs != rhs || lhs <= 0) a->defect_fail++;
                }
            }
        }
    }

    static const int64_t lag4[4][4] = {
        {0, 1, 2, 3}, {0, 2, 5, 9}, {-3, -1, 4, 11}, {1, 4, 6, 13}
    };
    const int64_t ns4[3] = {-5, 0, 7};
    const int64_t ds4[2] = {1, 3};
    a->lag4_fail = 0;
    for (int c = 0; c < 4; ++c) {
        int64_t a0 = lag4[c][0], a1 = lag4[c][1], a2 = lag4[c][2], a3 = lag4[c][3];
        int64_t w[4];
        w[0] = -(a2 - a1) * (a3 - a1) * (a3 - a2);
        w[1] = (a2 - a0) * (a3 - a0) * (a3 - a2);
        w[2] = -(a1 - a0) * (a3 - a0) * (a3 - a1);
        w[3] = (a1 - a0) * (a2 - a0) * (a2 - a1);
        for (int ni = 0; ni < 3; ++ni) {
            for (int di = 0; di < 2; ++di) {
                int64_t xs[4];
                for (int i = 0; i < 4; ++i) xs[i] = ns4[ni] + lag4[c][i] * ds4[di];
                for (int deg = 0; deg <= 2; ++deg) {
                    int64_t sum = 0;
                    for (int i = 0; i < 4; ++i) {
                        int64_t pw = 1;
                        for (int k = 0; k < deg; ++k) pw *= xs[i];
                        sum += w[i] * pw;
                    }
                    if (sum != 0) a->lag4_fail++;
                }
            }
        }
        int64_t vand = (a1 - a0) * (a2 - a0) * (a3 - a0) * (a2 - a1) * (a3 - a1) * (a3 - a2);
        int64_t lead = w[0]*a0*a0*a0 + w[1]*a1*a1*a1 + w[2]*a2*a2*a2 + w[3]*a3*a3*a3;
        if (lead != vand) a->lag4_fail++;
    }

    static const int64_t lag5[3][5] = {
        {0, 1, 2, 3, 4}, {-2, 0, 1, 4, 7}, {1, 2, 5, 8, 12}
    };
    const int64_t ns5[2] = {-3, 4};
    const int64_t ds5[2] = {1, 2};
    a->lag5_fail = 0;
    for (int c = 0; c < 3; ++c) {
        int64_t w[5];
        for (int idx = 0; idx < 5; ++idx) {
            int64_t prod = (idx % 2 == 0) ? 1 : -1;
            for (int pi = 0; pi < 5; ++pi) {
                if (pi == idx) continue;
                for (int qi = pi + 1; qi < 5; ++qi) {
                    if (qi == idx) continue;
                    prod *= (lag5[c][qi] - lag5[c][pi]);
                }
            }
            w[idx] = prod;
        }
        for (int ni = 0; ni < 2; ++ni) {
            for (int di = 0; di < 2; ++di) {
                int64_t xs[5];
                for (int i = 0; i < 5; ++i) xs[i] = ns5[ni] + lag5[c][i] * ds5[di];
                for (int deg = 0; deg <= 3; ++deg) {
                    int64_t sum = 0;
                    for (int i = 0; i < 5; ++i) {
                        int64_t pw = 1;
                        for (int k = 0; k < deg; ++k) pw *= xs[i];
                        sum += w[i] * pw;
                    }
                    if (sum != 0) a->lag5_fail++;
                }
            }
        }
    }

    if (a->defect_fail || a->lag4_fail || a->lag5_fail) {
        fail_exit("Ruzsa defect or Lagrange annihilator failed");
    }
}

/* ==================== 4. Chebotarev x Ruzsa Braid ==================== */

static int poly_has_root_fp(int64_t c2, int64_t c1, int64_t c0, int64_t p) {
    for (int64_t x = 0; x < p; ++x) {
        int64_t v = mod_pos_i64((((x + c2) * x + c1) * x) + c0, p);
        if (v == 0) return 1;
    }
    return 0;
}

static int64_t cubic_norm_mod(int64_t u0, int64_t u1, int64_t u2,
                              int64_t c2, int64_t c1, int64_t c0, int64_t p) {
    int64_t a00 = u0, a10 = u1, a20 = u2;
    int64_t a01 = -c0 * u2, a11 = u0 - c1 * u2, a21 = u1 - c2 * u2;
    int64_t a02 = -c0 * u1 + c2 * c0 * u2;
    int64_t a12 = -c1 * u1 + (c2 * c1 - c0) * u2;
    int64_t a22 = u0 - c2 * u1 + (c2 * c2 - c1) * u2;
    int64_t det =
        a00 * (a11 * a22 - a12 * a21) -
        a01 * (a10 * a22 - a12 * a20) +
        a02 * (a10 * a21 - a11 * a20);
    return mod_pos_i64(det, p);
}

static int is_inert_field(int fidx, int p) {
    if (fidx == 0) { /* K7 */
        int r = p % 7;
        return p != 7 && (r == 2 || r == 3 || r == 4 || r == 5);
    }
    if (fidx == 1) { /* K9 */
        int r = p % 9;
        return p != 3 && (r == 2 || r == 4 || r == 5 || r == 7);
    }
    if (fidx == 2) { /* K13 */
        int r = p % 13;
        return p != 13 && (r != 1 && r != 5 && r != 8 && r != 12);
    }
    if (fidx == 3) { /* S3_x3m2 */
        return p >= 5 && (p % 3 == 1) && (powmod_u64(2ULL, (uint64_t)((p - 1) / 3), (uint64_t)p) != 1ULL);
    }
    fail_exit("invalid field index");
    return 0;
}

typedef struct {
    int64_t x, h;
    int64_t pi_all, pi_inert, first_inert;
    int first_irred;
    int64_t cnt_abs_err, cnt_bps, sm_bps;
} WinRec;

typedef struct {
    const char *field;
    const char *group;
    int64_t disc, num_d, den_d;
    int checked_le500, mismatches_le500;
    int64_t max_cnt_bps, max_sm_bps;
    int env_pass;
    WinRec wins[NUM_WINDOWS];
} FieldRec;

typedef struct {
    int64_t inert_p, inert_z, split_p, split_z, split_exp;
} NormCtrlRec;

typedef struct {
    FieldRec fields[4];
    int64_t c3_mean_cnt, c3_min_cnt, c3_max_cnt, c3_mean_sm;
    int64_t s3_mean_cnt, s3_min_cnt, s3_max_cnt, s3_mean_sm;
    int64_t bi_min_cnt, bi_mean_cnt, bi_mean_sm;
    NormCtrlRec ctrls[4];
    int64_t s3_d3_checked, s3_d3_fail;
    int64_t ft_prime, ft_cells, ft_cases, ft_zeros, ft_outside;
} ChebSection;

static int *sieve_primes(int *out_count) {
    uint8_t *is_p = (uint8_t *)malloc((size_t)(PRIME_LIMIT + 1));
    if (!is_p) fail_exit("malloc sieve failed");
    memset(is_p, 1, (size_t)(PRIME_LIMIT + 1));
    is_p[0] = 0;
    is_p[1] = 0;
    int r = (int)isqrt_u64((uint64_t)PRIME_LIMIT);
    for (int i = 2; i <= r; ++i) {
        if (is_p[i]) {
            for (int j = i * i; j <= PRIME_LIMIT; j += i) {
                is_p[j] = 0;
            }
        }
    }
    int cnt = 0;
    for (int i = 2; i <= PRIME_LIMIT; ++i) {
        if (is_p[i]) cnt++;
    }
    int *primes = (int *)malloc((size_t)cnt * sizeof(int));
    if (!primes) fail_exit("malloc primes failed");
    int k = 0;
    for (int i = 2; i <= PRIME_LIMIT; ++i) {
        if (is_p[i]) primes[k++] = i;
    }
    free(is_p);
    *out_count = cnt;
    return primes;
}

static void compute_chebotarev_section(const int *primes, int n_primes, ChebSection *cs) {
    static const int64_t win_xh[NUM_WINDOWS][2] = {
        {10000, 2500}, {50000, 10000}, {100000, 12500},
        {250000, 25000}, {500000, 50000}, {800000, 100000}, {900000, 100000}
    };
    const char *fnames[4] = {"K7", "K9", "K13", "S3_x3m2"};
    const char *gnames[4] = {"C3", "C3", "C3", "S3"};
    const int64_t discs[4] = {49, 81, 169, 108};
    const int64_t num_ds[4] = {2, 2, 2, 1};
    const int64_t den_ds[4] = {3, 3, 3, 3};
    const int64_t coeffs[4][3] = {{1, -2, -1}, {0, -3, 1}, {1, -4, 1}, {0, 0, -2}};
    const int64_t ramps[4] = {7, 3, 13, 6};

    int win_start[NUM_WINDOWS], win_end[NUM_WINDOWS];
    int idx = 0;
    for (int w = 0; w < NUM_WINDOWS; ++w) {
        int64_t x = win_xh[w][0], hi = x + win_xh[w][1];
        while (idx < n_primes && primes[idx] <= x) idx++;
        win_start[w] = idx;
        int j = idx;
        while (j < n_primes && primes[j] <= hi) j++;
        win_end[w] = j;
    }

    for (int f = 0; f < 4; ++f) {
        FieldRec *fr = &cs->fields[f];
        fr->field = fnames[f];
        fr->group = gnames[f];
        fr->disc = discs[f];
        fr->num_d = num_ds[f];
        fr->den_d = den_ds[f];
        fr->checked_le500 = 0;
        fr->mismatches_le500 = 0;

        for (int i = 0; i < n_primes && primes[i] <= 500; ++i) {
            int p = primes[i];
            if (ramps[f] % p == 0) continue;
            fr->checked_le500++;
            int rule_in = is_inert_field(f, p);
            int dir_in = !poly_has_root_fp(coeffs[f][0], coeffs[f][1], coeffs[f][2], p);
            if (rule_in != dir_in) fr->mismatches_le500++;
        }
        if (fr->mismatches_le500 != 0) fail_exit("Frobenius vs F_p irreducibility mismatch");

        fr->max_cnt_bps = 0;
        fr->max_sm_bps = 0;
        for (int w = 0; w < NUM_WINDOWS; ++w) {
            int64_t x = win_xh[w][0], h = win_xh[w][1];
            int64_t c_all = win_end[w] - win_start[w];
            int64_t c_in = 0, w_all = 0, w_in = 0, first_in = 0;
            for (int k = win_start[w]; k < win_end[w]; ++k) {
                int64_t p = primes[k];
                int64_t wt = 6 * (p - x) * (x + h - p);
                w_all += wt;
                if (is_inert_field(f, (int)p)) {
                    c_in++;
                    w_in += wt;
                    if (first_in == 0) first_in = p;
                }
            }
            if (first_in == 0) fail_exit("missing inert prime in window");
            int first_irred = poly_has_root_fp(coeffs[f][0], coeffs[f][1], coeffs[f][2], first_in) ? 0 : 1;
            if (!first_irred) fail_exit("harvested inert prime not irreducible");

            int64_t sq_x = (int64_t)isqrt_u64((uint64_t)x);
            int64_t cnt_diff = abs_i64(fr->den_d * c_in - fr->num_d * c_all);
            int64_t cnt_bps = (10000LL * cnt_diff) / (fr->num_d * sq_x);
            int64_t sm_diff = abs_i64(fr->den_d * w_in - fr->num_d * w_all);
            int64_t sm_bps = (int64_t)((10000ULL * (uint64_t)sm_diff) /
                                       ((uint64_t)fr->num_d * (uint64_t)h * (uint64_t)h * (uint64_t)sq_x));
            if (cnt_bps > fr->max_cnt_bps) fr->max_cnt_bps = cnt_bps;
            if (sm_bps > fr->max_sm_bps) fr->max_sm_bps = sm_bps;

            WinRec *wr = &fr->wins[w];
            wr->x = x;
            wr->h = h;
            wr->pi_all = c_all;
            wr->pi_inert = c_in;
            wr->first_inert = first_in;
            wr->first_irred = first_irred;
            wr->cnt_abs_err = cnt_diff;
            wr->cnt_bps = cnt_bps;
            wr->sm_bps = sm_bps;
        }
        if (fr->max_cnt_bps >= 2500 || fr->max_sm_bps >= 2500) {
            fail_exit("Chebotarev envelope exceeded");
        }
        fr->env_pass = 1;
    }

    /* Matched density nulls & biased null */
    int64_t c3_sum_c = 0, c3_min_c = INF_SENTINEL, c3_max_c = 0, c3_sum_s = 0;
    int64_t s3_sum_c = 0, s3_min_c = INF_SENTINEL, s3_max_c = 0, s3_sum_s = 0;
    int64_t bi_min_c = INF_SENTINEL, bi_sum_c = 0, bi_sum_s = 0;
    const uint64_t BIAS_LIMIT = UINT64_MAX - 15ULL; /* 2^64 - 16 = (2^64 - 1) - 15 */

    for (uint64_t s = 0; s < NULL_SEEDS; ++s) {
        uint64_t tmp_c3 = 0x243F6A8885A308D3ULL + s * 0xD1B54A32D192ED03ULL;
        uint64_t tmp_s3 = 0x13198A2E03707344ULL + s * 0x94D049BB133111EBULL;
        uint64_t tmp_bi = 0xA4093822299F31D0ULL + s * 0xBF58476D1CE4E5B9ULL;
        uint64_t st_c3 = splitmix64_next(&tmp_c3);
        uint64_t st_s3 = splitmix64_next(&tmp_s3);
        uint64_t st_bi = splitmix64_next(&tmp_bi);
        int64_t mc_c3 = 0, ms_c3 = 0, mc_s3 = 0, ms_s3 = 0, mc_bi = 0, ms_bi = 0;

        for (int w = 0; w < NUM_WINDOWS; ++w) {
            int64_t x = win_xh[w][0], h = win_xh[w][1];
            int64_t c_all = win_end[w] - win_start[w];
            int64_t w_all = 0, c_c3 = 0, w_c3 = 0, c_s3 = 0, w_s3 = 0, c_bi = 0, w_bi = 0;
            for (int k = win_start[w]; k < win_end[w]; ++k) {
                int64_t p = primes[k];
                int64_t wt = 6 * (p - x) * (x + h - p);
                w_all += wt;
                uint64_t z;
                do { z = splitmix64_next(&st_c3); } while (z == UINT64_MAX);
                if ((z % 3ULL) != 0ULL) { c_c3++; w_c3 += wt; }
                uint64_t z2;
                do { z2 = splitmix64_next(&st_s3); } while (z2 == UINT64_MAX);
                if ((z2 % 3ULL) == 0ULL) { c_s3++; w_s3 += wt; }
                uint64_t z3;
                do { z3 = splitmix64_next(&st_bi); } while (z3 >= BIAS_LIMIT);
                if ((z3 % 30ULL) < 23ULL) { c_bi++; w_bi += wt; }
            }
            uint64_t sq_x = isqrt_u64((uint64_t)x);
            uint64_t den_h2 = (uint64_t)h * (uint64_t)h * sq_x;
            int64_t bc3c = (int64_t)((10000ULL * (uint64_t)abs_i64(3 * c_c3 - 2 * c_all)) / (2ULL * sq_x));
            int64_t bc3s = (int64_t)((10000ULL * (uint64_t)abs_i64(3 * w_c3 - 2 * w_all)) / (2ULL * den_h2));
            int64_t bs3c = (int64_t)((10000ULL * (uint64_t)abs_i64(3 * c_s3 - c_all)) / sq_x);
            int64_t bs3s = (int64_t)((10000ULL * (uint64_t)abs_i64(3 * w_s3 - w_all)) / den_h2);
            int64_t bbic = (int64_t)((10000ULL * (uint64_t)abs_i64(3 * c_bi - 2 * c_all)) / (2ULL * sq_x));
            int64_t bbis = (int64_t)((10000ULL * (uint64_t)abs_i64(3 * w_bi - 2 * w_all)) / (2ULL * den_h2));
            if (bc3c > mc_c3) mc_c3 = bc3c;
            if (bc3s > ms_c3) ms_c3 = bc3s;
            if (bs3c > mc_s3) mc_s3 = bs3c;
            if (bs3s > ms_s3) ms_s3 = bs3s;
            if (bbic > mc_bi) mc_bi = bbic;
            if (bbis > ms_bi) ms_bi = bbis;
        }
        c3_sum_c += mc_c3; c3_sum_s += ms_c3;
        if (mc_c3 < c3_min_c) c3_min_c = mc_c3;
        if (mc_c3 > c3_max_c) c3_max_c = mc_c3;
        s3_sum_c += mc_s3; s3_sum_s += ms_s3;
        if (mc_s3 < s3_min_c) s3_min_c = mc_s3;
        if (mc_s3 > s3_max_c) s3_max_c = mc_s3;
        bi_sum_c += mc_bi; bi_sum_s += ms_bi;
        if (mc_bi < bi_min_c) bi_min_c = mc_bi;
    }
    if (bi_min_c <= 2500) fail_exit("biased null did not exceed envelope");

    cs->c3_mean_cnt = c3_sum_c / NULL_SEEDS;
    cs->c3_min_cnt = c3_min_c;
    cs->c3_max_cnt = c3_max_c;
    cs->c3_mean_sm = c3_sum_s / NULL_SEEDS;
    cs->s3_mean_cnt = s3_sum_c / NULL_SEEDS;
    cs->s3_min_cnt = s3_min_c;
    cs->s3_max_cnt = s3_max_c;
    cs->s3_mean_sm = s3_sum_s / NULL_SEEDS;
    cs->bi_min_cnt = bi_min_c;
    cs->bi_mean_cnt = bi_sum_c / NULL_SEEDS;
    cs->bi_mean_sm = bi_sum_s / NULL_SEEDS;

    /* Cubic norm inert vs split negative controls */
    const int64_t ctrl_p[4][2] = {{5, 13}, {5, 17}, {7, 5}, {7, 31}};
    for (int f = 0; f < 4; ++f) {
        int64_t pin = ctrl_p[f][0], psp = ctrl_p[f][1];
        int64_t zin = 0, zsp = 0;
        for (int64_t u0 = 0; u0 < pin; ++u0)
            for (int64_t u1 = 0; u1 < pin; ++u1)
                for (int64_t u2 = 0; u2 < pin; ++u2)
                    if (cubic_norm_mod(u0, u1, u2, coeffs[f][0], coeffs[f][1], coeffs[f][2], pin) == 0)
                        zin++;
        for (int64_t u0 = 0; u0 < psp; ++u0)
            for (int64_t u1 = 0; u1 < psp; ++u1)
                for (int64_t u2 = 0; u2 < psp; ++u2)
                    if (cubic_norm_mod(u0, u1, u2, coeffs[f][0], coeffs[f][1], coeffs[f][2], psp) == 0)
                        zsp++;
        int64_t exp_sp = 3 * psp * psp - 3 * psp + 1;
        if (zin != 1 || zsp != exp_sp) fail_exit("cubic norm zero control failed");
        cs->ctrls[f].inert_p = pin;
        cs->ctrls[f].inert_z = zin;
        cs->ctrls[f].split_p = psp;
        cs->ctrls[f].split_z = zsp;
        cs->ctrls[f].split_exp = exp_sp;
    }

    /* S3 p=7 Delta^3 P(v) == 6 P(h) mod 7 */
    static const int64_t hs[6][3] = {
        {1, 0, 0}, {0, 1, 0}, {0, 0, 1}, {1, 2, 3}, {4, 5, 6}, {2, 1, 5}
    };
    cs->s3_d3_checked = 6 * 7 * 7 * 7;
    cs->s3_d3_fail = 0;
    for (int hi = 0; hi < 6; ++hi) {
        int64_t h0 = hs[hi][0], h1 = hs[hi][1], h2 = hs[hi][2];
        int64_t rhs = mod_pos_i64(6 * cubic_norm_mod(h0, h1, h2, 0, 0, -2, 7), 7);
        for (int64_t v0 = 0; v0 < 7; ++v0) {
            for (int64_t v1 = 0; v1 < 7; ++v1) {
                for (int64_t v2 = 0; v2 < 7; ++v2) {
                    int64_t p0 = cubic_norm_mod(v0, v1, v2, 0, 0, -2, 7);
                    int64_t p1 = cubic_norm_mod((v0 + h0) % 7, (v1 + h1) % 7, (v2 + h2) % 7, 0, 0, -2, 7);
                    int64_t p2 = cubic_norm_mod((v0 + 2 * h0) % 7, (v1 + 2 * h1) % 7, (v2 + 2 * h2) % 7, 0, 0, -2, 7);
                    int64_t p3 = cubic_norm_mod((v0 + 3 * h0) % 7, (v1 + 3 * h1) % 7, (v2 + 3 * h2) % 7, 0, 0, -2, 7);
                    int64_t lhs = mod_pos_i64(-p0 + 3 * p1 - 3 * p2 + p3, 7);
                    if (lhs != rhs) cs->s3_d3_fail++;
                }
            }
        }
    }
    if (cs->s3_d3_fail != 0) fail_exit("S3 Delta^3 check failed");

    /* Exhaustive 2,000,000-case four-term.md cell check for K7 inert p=5 */
    const int p = 5, M = 500;
    const int64_t mod_m = 2197 * 5;
    int64_t c_cell[500];
    for (int a = 0; a < M; ++a) {
        int v1 = (a / (4 * p * p)) % p;
        int v2 = (a / (4 * p)) % p;
        int v3 = (a / 4) % p;
        int b1 = (a / (p * p)) % 4;
        int b2 = (a / p) % 4;
        int b3 = a % 4;
        int64_t pv = cubic_norm_mod(v1, v2, v3, 1, -2, -1, p);
        c_cell[a] = b1 + 13 * b2 + 169 * b3 + 2197 * pv;
    }
    int64_t ztot = 0, zout = 0;
    for (int a = 0; a < M; ++a) {
        int64_t c0 = c_cell[a];
        int cell0 = a / 4;
        for (int b = 0; b < M; ++b) {
            int b1 = a + b, b2 = a + 2 * b, b3 = a + 3 * b;
            for (int e1 = 0; e1 <= 1; ++e1) {
                int i1 = (b1 + e1) % M;
                int64_t t1 = 3 * c_cell[i1] - c0;
                for (int e2 = 0; e2 <= 1; ++e2) {
                    int i2 = (b2 + e1 + e2) % M;
                    int64_t t2 = t1 - 3 * c_cell[i2];
                    for (int e3 = 0; e3 <= 1; ++e3) {
                        int i3 = (b3 + e1 + e2 + e3) % M;
                        int64_t d3 = mod_pos_i64(t2 + c_cell[i3], mod_m);
                        if (d3 == 0) {
                            ztot++;
                            if (i1 / 4 != cell0 || i2 / 4 != cell0 || i3 / 4 != cell0) {
                                zout++;
                            }
                        }
                    }
                }
            }
        }
    }
    if (ztot != 1200 || zout != 0) fail_exit("four-term.md K7 p=5 check failed");
    cs->ft_prime = 5;
    cs->ft_cells = 500;
    cs->ft_cases = 2000000;
    cs->ft_zeros = ztot;
    cs->ft_outside = zout;
}

/* ==================== 5. Ruzsa-Weyl U^2 Probe ==================== */

typedef struct {
    const char *label;
    int p, q, alpha_den;
    int64_t group_order, set_size;
    int64_t energy, u24_num, u24_den;
    int64_t ap3_nt, ap4_nt, ap4_cross;
    int64_t null_energy, null_u24_num, null_ap3_nt, null_ap4_nt;
} U2GroupRec;

typedef struct {
    int shrink_ok;
    int64_t cross_total;
    U2GroupRec groups[3];
} U2Section;

static void probe_u2_group(U2GroupRec *gr, const char *label, int p, int q,
                           int64_t c2, int64_t c1, int64_t c0, int alpha_den) {
    int p3 = p * p * p;
    int n_tot = p3 * q;
    int pq = p * q;

    int *ptab = (int *)malloc((size_t)p3 * sizeof(int));
    int (*udec)[3] = (int (*)[3])malloc((size_t)p3 * sizeof(*udec));
    uint8_t *in_a = (uint8_t *)calloc((size_t)n_tot, 1);
    int *a_vi = (int *)malloc((size_t)n_tot * sizeof(int));
    int *a_y = (int *)malloc((size_t)n_tot * sizeof(int));
    int64_t *r_cnt = (int64_t *)calloc((size_t)n_tot, sizeof(int64_t));
    if (!ptab || !udec || !in_a || !a_vi || !a_y || !r_cnt) fail_exit("malloc U2 failed");

    for (int u0 = 0; u0 < p; ++u0) {
        for (int u1 = 0; u1 < p; ++u1) {
            for (int u2 = 0; u2 < p; ++u2) {
                int vi = (u0 * p + u1) * p + u2;
                ptab[vi] = (int)cubic_norm_mod(u0, u1, u2, c2, c1, c0, p);
                udec[vi][0] = u0;
                udec[vi][1] = u1;
                udec[vi][2] = u2;
            }
        }
    }

    int sz = 0;
    for (int vi = 0; vi < p3; ++vi) {
        int pv = ptab[vi];
        for (int y = 0; y < q; ++y) {
            int64_t r = mod_pos_i64((int64_t)y * y * p - (int64_t)pv * q, pq);
            int64_t d0 = r <= pq - r ? r : pq - r;
            if (2 * (int64_t)alpha_den * d0 < pq) {
                in_a[vi * q + y] = 1;
                a_vi[sz] = vi;
                a_y[sz] = y;
                sz++;
            }
        }
    }

    for (int i = 0; i < sz; ++i) {
        int a0 = udec[a_vi[i]][0], a1 = udec[a_vi[i]][1], a2 = udec[a_vi[i]][2];
        int y1 = a_y[i];
        for (int j = 0; j < sz; ++j) {
            int b0 = udec[a_vi[j]][0], b1 = udec[a_vi[j]][1], b2 = udec[a_vi[j]][2];
            int vs = (((a0 + b0) % p) * p + ((a1 + b1) % p)) * p + ((a2 + b2) % p);
            int ys = (y1 + a_y[j]) % q;
            r_cnt[vs * q + ys]++;
        }
    }
    int64_t energy = 0;
    for (int i = 0; i < n_tot; ++i) energy += r_cnt[i] * r_cnt[i];
    int64_t sz64 = sz;
    int64_t n64 = n_tot;
    int64_t u24_num = n64 * energy - sz64 * sz64 * sz64 * sz64;
    int64_t n2 = n64 * n64;
    int64_t u24_den = n2 * n2;
    if (u24_num < 0) fail_exit("negative U2^4");

    int64_t ap3 = 0, ap4 = 0, ap4_c = 0;
    for (int i = 0; i < sz; ++i) {
        int vi0 = a_vi[i], y0 = a_y[i];
        int a0 = udec[vi0][0], a1 = udec[vi0][1], a2 = udec[vi0][2];
        for (int j = 0; j < sz; ++j) {
            int vi1 = a_vi[j], y1 = a_y[j];
            if (vi0 == vi1 && y0 == y1) continue;
            int b0 = udec[vi1][0], b1 = udec[vi1][1], b2 = udec[vi1][2];
            int c0v = (2 * b0 - a0 + p) % p;
            int c1v = (2 * b1 - a1 + p) % p;
            int c2v = (2 * b2 - a2 + p) % p;
            int vi2 = (c0v * p + c1v) * p + c2v;
            int y2 = (2 * y1 - y0 + q) % q;
            if (in_a[vi2 * q + y2]) {
                ap3++;
                int d0v = (3 * b0 - 2 * a0 + 2 * p) % p;
                int d1v = (3 * b1 - 2 * a1 + 2 * p) % p;
                int d2v = (3 * b2 - 2 * a2 + 2 * p) % p;
                int vi3 = (d0v * p + d1v) * p + d2v;
                int y3 = (3 * y1 - 2 * y0 + 2 * q) % q;
                if (in_a[vi3 * q + y3]) {
                    ap4++;
                    if (vi0 != vi1) ap4_c++;
                }
            }
        }
    }

    /* Deterministic matched-size pseudorandom SplitMix64 Fisher-Yates null (with modulo-bias rejection) */
    int *perm = (int *)malloc((size_t)n_tot * sizeof(int));
    uint8_t *in_r = (uint8_t *)calloc((size_t)n_tot, 1);
    int *r_vi = (int *)malloc((size_t)sz * sizeof(int));
    int *r_y = (int *)malloc((size_t)sz * sizeof(int));
    if (!perm || !in_r || !r_vi || !r_y) fail_exit("malloc U2 null failed");
    for (int i = 0; i < n_tot; ++i) perm[i] = i;
    uint64_t tmp_seed = 0x9E3779B97F4A7C15ULL ^ (uint64_t)(p * 10007 + q);
    uint64_t seed = splitmix64_next(&tmp_seed);
    for (int i = n_tot - 1; i > 0; --i) {
        int j = (int)splitmix64_bounded(&seed, (uint64_t)(i + 1));
        int tmp = perm[i];
        perm[i] = perm[j];
        perm[j] = tmp;
    }
    for (int k = 0; k < sz; ++k) {
        int idx = perm[k];
        in_r[idx] = 1;
        r_vi[k] = idx / q;
        r_y[k] = idx % q;
    }

    memset(r_cnt, 0, (size_t)n_tot * sizeof(int64_t));
    for (int i = 0; i < sz; ++i) {
        int a0 = udec[r_vi[i]][0], a1 = udec[r_vi[i]][1], a2 = udec[r_vi[i]][2];
        int y1 = r_y[i];
        for (int j = 0; j < sz; ++j) {
            int b0 = udec[r_vi[j]][0], b1 = udec[r_vi[j]][1], b2 = udec[r_vi[j]][2];
            int vs = (((a0 + b0) % p) * p + ((a1 + b1) % p)) * p + ((a2 + b2) % p);
            int ys = (y1 + r_y[j]) % q;
            r_cnt[vs * q + ys]++;
        }
    }
    int64_t n_energy = 0;
    for (int i = 0; i < n_tot; ++i) n_energy += r_cnt[i] * r_cnt[i];
    int64_t n_u24_num = n64 * n_energy - sz64 * sz64 * sz64 * sz64;

    int64_t n_ap3 = 0, n_ap4 = 0;
    for (int i = 0; i < sz; ++i) {
        int vi0 = r_vi[i], y0 = r_y[i];
        int a0 = udec[vi0][0], a1 = udec[vi0][1], a2 = udec[vi0][2];
        for (int j = 0; j < sz; ++j) {
            int vi1 = r_vi[j], y1 = r_y[j];
            if (vi0 == vi1 && y0 == y1) continue;
            int b0 = udec[vi1][0], b1 = udec[vi1][1], b2 = udec[vi1][2];
            int vi2 = ((((2 * b0 - a0 + p) % p) * p + ((2 * b1 - a1 + p) % p)) * p) + ((2 * b2 - a2 + p) % p);
            int y2 = (2 * y1 - y0 + q) % q;
            if (in_r[vi2 * q + y2]) {
                n_ap3++;
                int vi3 = ((((3 * b0 - 2 * a0 + 2 * p) % p) * p + ((3 * b1 - 2 * a1 + 2 * p) % p)) * p) + ((3 * b2 - 2 * a2 + 2 * p) % p);
                int y3 = (3 * y1 - 2 * y0 + 2 * q) % q;
                if (in_r[vi3 * q + y3]) n_ap4++;
            }
        }
    }

    if (ap4_c != 0 || n_ap4 <= 10 * ap4) fail_exit("U2 4-AP collapse gate failed");

    gr->label = label;
    gr->p = p;
    gr->q = q;
    gr->group_order = n64;
    gr->alpha_den = alpha_den;
    gr->set_size = sz64;
    gr->energy = energy;
    gr->u24_num = u24_num;
    gr->u24_den = u24_den;
    gr->ap3_nt = ap3;
    gr->ap4_nt = ap4;
    gr->ap4_cross = ap4_c;
    gr->null_energy = n_energy;
    gr->null_u24_num = n_u24_num;
    gr->null_ap3_nt = n_ap3;
    gr->null_ap4_nt = n_ap4;

    free(ptab);
    free(udec);
    free(in_a);
    free(a_vi);
    free(a_y);
    free(r_cnt);
    free(perm);
    free(in_r);
    free(r_vi);
    free(r_y);
}

static void compute_u2_section(U2Section *u2) {
    verify_splitmix64_rejection();
    probe_u2_group(&u2->groups[0], "K7_p5_q101", 5, 101, 1, -2, -1, 21);
    probe_u2_group(&u2->groups[1], "K7_p5_q199", 5, 199, 1, -2, -1, 21);
    probe_u2_group(&u2->groups[2], "S3_p7_q101", 7, 101, 0, 0, -2, 29);

    U128 lhs = u128_mul64((uint64_t)u2->groups[1].u24_num, (uint64_t)u2->groups[0].u24_den);
    U128 rhs = u128_mul64((uint64_t)u2->groups[0].u24_num, (uint64_t)u2->groups[1].u24_den);
    u2->shrink_ok = u128_lt(lhs, rhs) ? 1 : 0;
    if (!u2->shrink_ok) fail_exit("U2^4 monotonicity failed");
    u2->cross_total = u2->groups[0].ap4_cross + u2->groups[1].ap4_cross + u2->groups[2].ap4_cross;
}

/* ==================== Canonical JSON Emitter ==================== */

static void print_int_array(const int64_t *arr, int n) {
    printf("[\n");
    for (int i = 0; i < n; ++i) {
        printf("      %" PRId64 "%s\n", arr[i], (i + 1 < n) ? "," : "");
    }
    printf("    ]");
}

static void emit_json(int pi_limit, const SplitSection *sp, const InfConvSection *ic,
                      const AlgSection *al, const ChebSection *ch, const U2Section *u2) {
    printf("{\n");
    printf("  \"metadata\": {\n");
    printf("    \"schema\": \"math0.erh_tensor.certificate.v1\",\n");
    printf("    \"prime_limit\": %d,\n", PRIME_LIMIT);
    printf("    \"pi_limit\": %d,\n", pi_limit);
    printf("    \"arithmetic\": \"exact_int64_rational_zero_float\"\n");
    printf("  },\n");

    printf("  \"placed_tensor_split\": {\n");
    printf("    \"num_directions\": %d,\n", NUM_DIRS);
    printf("    \"direction_radius\": 65,\n");
    printf("    \"balanced_sum_x\": %" PRId64 ",\n", sp->sum_wx);
    printf("    \"balanced_sum_y\": %" PRId64 ",\n", sp->sum_wy);
    printf("    \"collinear_py_invariance_checks\": %d,\n", sp->col_checks);
    printf("    \"collinear_py_invariance_failures\": %d,\n", sp->col_failures);
    printf("    \"cases\": [\n");
    for (int i = 0; i < 4; ++i) {
        const SplitRec *r = &sp->cases[i];
        printf("      {\n");
        printf("        \"name\": \"%s\",\n", r->name);
        printf("        \"w_u\": %" PRId64 ",\n", r->w_u);
        printf("        \"w_ua\": %" PRId64 ",\n", r->w_ua);
        printf("        \"w_ub\": %" PRId64 ",\n", r->w_ub);
        printf("        \"w_uab\": %" PRId64 ",\n", r->w_uab);
        printf("        \"lhs_submod_gap\": %" PRId64 ",\n", r->lhs_gap);
        printf("        \"rhs_split_overlap\": %" PRId64 ",\n", r->rhs_ov);
        printf("        \"identity_residual\": %" PRId64 ",\n", r->id_res);
        printf("        \"submodular_nonneg\": %d,\n", r->submod_ok);
        printf("        \"minkowski_add_residual\": %" PRId64 ",\n", r->mink_res);
        printf("        \"trans_inv_residual\": %" PRId64 "\n", r->trans_res);
        printf("      }%s\n", (i + 1 < 4) ? "," : "");
    }
    printf("    ]\n");
    printf("  },\n");

    printf("  \"infimal_convolution_monoid\": {\n");
    printf("    \"prefix_grid_len\": 16,\n");
    printf("    \"prefix_comm_failures\": %d,\n", ic->p_comm);
    printf("    \"prefix_assoc_failures\": %d,\n", ic->p_assoc);
    printf("    \"prefix_id_left_failures\": %d,\n", ic->p_idl);
    printf("    \"prefix_id_right_failures\": %d,\n", ic->p_idr);
    printf("    \"prefix_mono_failures\": %d,\n", ic->p_mono);
    printf("    \"prefix_distrib_min_failures\": %d,\n", ic->p_dist);
    printf("    \"prefix_subadd_pairs_checked\": %d,\n", ic->p_sub_pairs);
    printf("    \"prefix_subadd_failures\": %d,\n", ic->p_sub_fail);
    printf("    \"prefix_fg\": "); print_int_array(ic->p_fg, 16); printf(",\n");
    printf("    \"prefix_fgh\": "); print_int_array(ic->p_fgh, 16); printf(",\n");
    printf("    \"cyclic_grid_len\": 12,\n");
    printf("    \"cyclic_comm_failures\": %d,\n", ic->c_comm);
    printf("    \"cyclic_assoc_failures\": %d,\n", ic->c_assoc);
    printf("    \"cyclic_id_left_failures\": %d,\n", ic->c_idl);
    printf("    \"cyclic_mono_failures\": %d,\n", ic->c_mono);
    printf("    \"cyclic_distrib_min_failures\": %d,\n", ic->c_dist);
    printf("    \"cyclic_subadd_pairs_checked\": %d,\n", ic->c_sub_pairs);
    printf("    \"cyclic_subadd_failures\": %d,\n", ic->c_sub_fail);
    printf("    \"cyclic_fg\": "); print_int_array(ic->c_fg, 12); printf(",\n");
    printf("    \"cyclic_fgh\": "); print_int_array(ic->c_fgh, 12); printf("\n");
    printf("  },\n");

    printf("  \"algebraic_constants_and_groups\": {\n");
    printf("    \"foote_murty_groups\": [\n");
    for (int i = 0; i < 5; ++i) {
        const FMRec *r = &al->fm[i];
        printf("      {\n");
        printf("        \"group\": \"%s\",\n", r->group);
        printf("        \"order\": %d,\n", r->order);
        printf("        \"admissible_tuples\": %" PRId64 ",\n", r->adm);
        printf("        \"negative_order_pole_tuples\": %" PRId64 ",\n", r->poles);
        printf("        \"bound_violations\": %" PRId64 ",\n", r->bfail);
        printf("        \"vanishing_violations\": %" PRId64 ",\n", r->vfail);
        printf("        \"max_ratio_num\": %" PRId64 ",\n", r->max_num);
        printf("        \"max_ratio_den\": %" PRId64 "\n", r->max_den);
        printf("      }%s\n", (i + 1 < 5) ? "," : "");
    }
    printf("    ],\n");
    printf("    \"delta_excess\": {\n");
    printf("      \"margin_27_1000\": %" PRId64 ",\n", al->margin_27_1000);
    printf("      \"bracket_6dp_low\": 27128,\n");
    printf("      \"bracket_6dp_high\": 27129,\n");
    printf("      \"sandwich_low_ok\": %d,\n", al->sandwich_low_ok);
    printf("      \"sandwich_high_ok\": %d\n", al->sandwich_high_ok);
    printf("    },\n");
    printf("    \"mirror_gain\": [\n");
    for (int i = 0; i < 3; ++i) {
        const MirrorRec *m = &al->mirror[i];
        printf("      {\n");
        printf("        \"T\": %" PRId64 ",\n", m->T);
        printf("        \"cleared_margin\": %" PRId64 ",\n", m->cleared_margin);
        printf("        \"bracket_6dp_low\": %" PRId64 ",\n", m->lo_ppm);
        printf("        \"bracket_6dp_high\": %" PRId64 ",\n", m->hi_ppm);
        printf("        \"bracket_ok\": %d\n", m->ok);
        printf("      }%s\n", (i + 1 < 3) ? "," : "");
    }
    printf("    ],\n");
    printf("    \"ruzsa_algebraic_core\": {\n");
    printf("      \"defect_failures\": %d,\n", al->defect_fail);
    printf("      \"lagrange_k4_failures\": %d,\n", al->lag4_fail);
    printf("      \"lagrange_k5_failures\": %d\n", al->lag5_fail);
    printf("    }\n");
    printf("  },\n");

    printf("  \"chebotarev_ruzsa_braid\": {\n");
    printf("    \"fields\": [\n");
    for (int f = 0; f < 4; ++f) {
        const FieldRec *fr = &ch->fields[f];
        printf("      {\n");
        printf("        \"field\": \"%s\",\n", fr->field);
        printf("        \"galois_group\": \"%s\",\n", fr->group);
        printf("        \"base_discriminant\": %" PRId64 ",\n", fr->disc);
        printf("        \"density_num\": %" PRId64 ",\n", fr->num_d);
        printf("        \"density_den\": %" PRId64 ",\n", fr->den_d);
        printf("        \"fp_irred_checked_le500\": %d,\n", fr->checked_le500);
        printf("        \"fp_irred_mismatches_le500\": %d,\n", fr->mismatches_le500);
        printf("        \"max_count_err_bps_sqrtx\": %" PRId64 ",\n", fr->max_cnt_bps);
        printf("        \"max_smooth_err_bps_sqrtx\": %" PRId64 ",\n", fr->max_sm_bps);
        printf("        \"envelope_pass\": %d,\n", fr->env_pass);
        printf("        \"windows\": [\n");
        for (int w = 0; w < NUM_WINDOWS; ++w) {
            const WinRec *wr = &fr->wins[w];
            printf("          {\n");
            printf("            \"x\": %" PRId64 ",\n", wr->x);
            printf("            \"h\": %" PRId64 ",\n", wr->h);
            printf("            \"pi_all\": %" PRId64 ",\n", wr->pi_all);
            printf("            \"pi_inert\": %" PRId64 ",\n", wr->pi_inert);
            printf("            \"first_inert_prime\": %" PRId64 ",\n", wr->first_inert);
            printf("            \"first_inert_verified_irred\": %d,\n", wr->first_irred);
            printf("            \"count_abs_err_num\": %" PRId64 ",\n", wr->cnt_abs_err);
            printf("            \"count_err_bps_sqrtx\": %" PRId64 ",\n", wr->cnt_bps);
            printf("            \"smooth_err_bps_sqrtx\": %" PRId64 "\n", wr->sm_bps);
            printf("          }%s\n", (w + 1 < NUM_WINDOWS) ? "," : "");
        }
        printf("        ]\n");
        printf("      }%s\n", (f + 1 < 4) ? "," : "");
    }
    printf("    ],\n");
    printf("    \"matched_density_null\": {\n");
    printf("      \"seeds\": %d,\n", NULL_SEEDS);
    printf("      \"c3_delta_2_3_mean_max_count_bps\": %" PRId64 ",\n", ch->c3_mean_cnt);
    printf("      \"c3_delta_2_3_min_max_count_bps\": %" PRId64 ",\n", ch->c3_min_cnt);
    printf("      \"c3_delta_2_3_max_max_count_bps\": %" PRId64 ",\n", ch->c3_max_cnt);
    printf("      \"c3_delta_2_3_mean_max_smooth_bps\": %" PRId64 ",\n", ch->c3_mean_sm);
    printf("      \"s3_delta_1_3_mean_max_count_bps\": %" PRId64 ",\n", ch->s3_mean_cnt);
    printf("      \"s3_delta_1_3_min_max_count_bps\": %" PRId64 ",\n", ch->s3_min_cnt);
    printf("      \"s3_delta_1_3_max_max_count_bps\": %" PRId64 ",\n", ch->s3_max_cnt);
    printf("      \"s3_delta_1_3_mean_max_smooth_bps\": %" PRId64 ",\n", ch->s3_mean_sm);
    printf("      \"biased_23_30_min_max_count_bps\": %" PRId64 ",\n", ch->bi_min_cnt);
    printf("      \"biased_23_30_mean_max_count_bps\": %" PRId64 ",\n", ch->bi_mean_cnt);
    printf("      \"biased_23_30_mean_max_smooth_bps\": %" PRId64 "\n", ch->bi_mean_sm);
    printf("    },\n");
    printf("    \"cubic_norm_inert_vs_split_controls\": [\n");
    for (int f = 0; f < 4; ++f) {
        const NormCtrlRec *nc = &ch->ctrls[f];
        printf("      {\n");
        printf("        \"inert_prime\": %" PRId64 ",\n", nc->inert_p);
        printf("        \"inert_zeros\": %" PRId64 ",\n", nc->inert_z);
        printf("        \"split_prime\": %" PRId64 ",\n", nc->split_p);
        printf("        \"split_zeros\": %" PRId64 ",\n", nc->split_z);
        printf("        \"split_expected_3p2_3p_1\": %" PRId64 "\n", nc->split_exp);
        printf("      }%s\n", (f + 1 < 4) ? "," : "");
    }
    printf("    ],\n");
    printf("    \"s3_p7_delta3_identities_checked\": %" PRId64 ",\n", ch->s3_d3_checked);
    printf("    \"s3_p7_delta3_failures\": %" PRId64 ",\n", ch->s3_d3_fail);
    printf("    \"four_term_k7_p5_exhaustive\": {\n");
    printf("      \"prime\": %" PRId64 ",\n", ch->ft_prime);
    printf("      \"cells\": %" PRId64 ",\n", ch->ft_cells);
    printf("      \"cases_checked\": %" PRId64 ",\n", ch->ft_cases);
    printf("      \"zero_diff_total\": %" PRId64 ",\n", ch->ft_zeros);
    printf("      \"outside_one_cell\": %" PRId64 "\n", ch->ft_outside);
    printf("    }\n");
    printf("  },\n");

    printf("  \"ruzsa_weyl_u2_probe\": {\n");
    printf("    \"u2_monotone_shrink_k7_q101_to_q199\": %d,\n", u2->shrink_ok);
    printf("    \"cross_fiber_4ap_total\": %" PRId64 ",\n", u2->cross_total);
    printf("    \"groups\": [\n");
    for (int i = 0; i < 3; ++i) {
        const U2GroupRec *g = &u2->groups[i];
        printf("      {\n");
        printf("        \"label\": \"%s\",\n", g->label);
        printf("        \"p\": %d,\n", g->p);
        printf("        \"q\": %d,\n", g->q);
        printf("        \"group_order\": %" PRId64 ",\n", g->group_order);
        printf("        \"alpha_den\": %d,\n", g->alpha_den);
        printf("        \"set_size\": %" PRId64 ",\n", g->set_size);
        printf("        \"additive_energy\": %" PRId64 ",\n", g->energy);
        printf("        \"u2_4_num\": %" PRId64 ",\n", g->u24_num);
        printf("        \"u2_4_den\": %" PRId64 ",\n", g->u24_den);
        printf("        \"ap3_nt\": %" PRId64 ",\n", g->ap3_nt);
        printf("        \"ap4_nt\": %" PRId64 ",\n", g->ap4_nt);
        printf("        \"ap4_cross_fiber\": %" PRId64 ",\n", g->ap4_cross);
        printf("        \"null_additive_energy\": %" PRId64 ",\n", g->null_energy);
        printf("        \"null_u2_4_num\": %" PRId64 ",\n", g->null_u24_num);
        printf("        \"null_ap3_nt\": %" PRId64 ",\n", g->null_ap3_nt);
        printf("        \"null_ap4_nt\": %" PRId64 "\n", g->null_ap4_nt);
        printf("      }%s\n", (i + 1 < 3) ? "," : "");
    }
    printf("    ]\n");
    printf("  }\n");
    printf("}\n");
}

int main(int argc, char **argv) {
    int want_json = 0;
    int want_bench = 0;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--json") == 0) {
            want_json = 1;
        } else if (strcmp(argv[i], "--bench") == 0) {
            want_bench = 1;
        } else if (strcmp(argv[i], "--check") == 0) {
            /* default self-check */
        } else {
            fail_exit("unknown argument");
        }
    }

    clock_t t0 = clock();
    int n_primes = 0;
    int *primes = sieve_primes(&n_primes);
    if (n_primes != EXPECTED_PI_LIMIT) {
        fail_exit("pi(10^6) mismatch");
    }

    SplitSection sp;
    InfConvSection ic;
    AlgSection al;
    ChebSection ch;
    U2Section u2;

    compute_placed_tensor_split(&sp);
    compute_infimal_convolution(&ic);
    compute_algebraic_section(&al);
    compute_chebotarev_section(primes, n_primes, &ch);
    compute_u2_section(&u2);
    free(primes);

    clock_t t1 = clock();

    if (want_json) {
        emit_json(n_primes, &sp, &ic, &al, &ch, &u2);
    } else if (want_bench) {
        int64_t ms = (int64_t)(((uint64_t)(t1 - t0) * 1000ULL) / (uint64_t)CLOCKS_PER_SEC);
        printf("ERH_TENSOR_C11_BENCH_PASS=1 ELAPSED_MS=%" PRId64 " PI_1E6=%d\n", ms, n_primes);
    } else {
        printf("ERH_TENSOR_C11_CHECK_PASS=1 PI_1E6=%d CROSS_FIBER_4AP=%" PRId64 "\n",
               n_primes, u2.cross_total);
    }
    return 0;
}
