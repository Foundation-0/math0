/*
 * Self-contained ISO C11 Min-Sum BP + OSD-0 / OSD-CS qLDPC decoder,
 * exact 2BGA CSS parity-check matrix generator, head-to-head Monte Carlo
 * threshold runner, deterministic vector exporter, and quantized-LLR
 * Wilkinson-tube cliff auditor.
 *
 * Zero third-party dependencies (ISO C11 libc + libm).
 * Strictly deterministic via per-(code, p_idx, shot) SplitMix64 seeding.
 */

#define _POSIX_C_SOURCE 200809L

#include <inttypes.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_L 144
#define MAX_N 288
#define MAX_W 8
#define MAX_E (MAX_L * MAX_W)
#define MAX_K 24
#define N_WORDS 5 /* 5 * 64 = 320 >= 288 */
#define M_WORDS 3 /* 3 * 64 = 192 >= 144 */

/* Exact scaled integer LLR scale (2^16 = 65536). */
#define INT_LLR_SHIFT 16
#define INT_LLR_SCALE ((int64_t)1 << INT_LLR_SHIFT)
#define INT_LLR_CAP   ((int64_t)1 << 46)

typedef struct {
    const char *name;
    const char *role;
    const char *group_label;
    int group_kind; /* 0: cyclic, 1: Z_m x Z_l, 2: Z_m rtimes_c Z_l */
    int p1, p2, p3;
    int wa;
    int sa[4];
    int wb;
    int sb[4];
    int n_expected;
    int k_expected;
    int d_expected;
    int w_expected;
    int g_expected;
} CodeDef;

static const CodeDef CODES[] = {
    {
        "NULL_BB_144_12_6", "matched_null", "Z_12 x Z_6",
        1, 12, 6, 0,
        3, {0, 25, 68, 0},
        3, {0, 27, 66, 0},
        144, 12, 6, 6, 6
    },
    {
        "IBM_GROSS_144_12_12", "baseline_n0", "Z_12 x Z_6",
        1, 12, 6, 0,
        3, {18, 1, 2, 0},
        3, {3, 6, 12, 0},
        144, 12, 12, 6, 6
    },
    {
        "BRAVYI_288_12_18", "baseline_n0_same_n", "Z_12 x Z_12",
        1, 12, 12, 0,
        3, {36, 2, 7, 0},
        3, {3, 12, 24, 0},
        288, 12, 18, 6, 6
    },
    {
        "BB_Z36xZ4_288_12_18", "champion_w6_abelian", "Z_36 x Z_4",
        1, 36, 4, 0,
        3, {0, 4, 9, 0},
        3, {0, 20, 103, 0},
        288, 12, 18, 6, 6
    },
    {
        "NA_Z42rt25Z3_252_10_18", "champion_w6_nonabelian", "Z_42 rtimes_25 Z_3",
        2, 42, 3, 25,
        3, {0, 1, 3, 0},
        3, {0, 6, 93, 0},
        252, 10, 18, 6, 6
    },
    {
        "NA_Z15rt4Z6_180_12_15_w8", "champion_w8_nonabelian", "Z_15 rtimes_4 Z_6",
        2, 15, 6, 4,
        4, {0, 67, 43, 18},
        4, {0, 68, 64, 20},
        180, 12, 15, 8, 6
    },
    {
        "BB_192_18_14_w8", "champion_w8_abelian", "Z_16 x Z_6",
        1, 16, 6, 0,
        4, {0, 38, 66, 35},
        4, {0, 21, 31, 13},
        192, 18, 14, 8, 6
    }
};

#define NUM_CODES ((int)(sizeof(CODES) / sizeof(CODES[0])))

typedef struct {
    uint64_t w[N_WORDS];
} BitsN;

typedef struct {
    uint64_t w[M_WORDS];
} BitsM;

static inline void bitsn_zero(BitsN *b) {
    for (int i = 0; i < N_WORDS; ++i) b->w[i] = 0;
}

static inline void bitsn_set(BitsN *b, int idx) {
    b->w[idx >> 6] |= (uint64_t)1 << (idx & 63);
}

static inline void bitsn_flip(BitsN *b, int idx) {
    b->w[idx >> 6] ^= (uint64_t)1 << (idx & 63);
}

static inline int bitsn_get(const BitsN *b, int idx) {
    return (int)((b->w[idx >> 6] >> (idx & 63)) & 1U);
}

static inline void bitsn_xor(BitsN *dst, const BitsN *src) {
    for (int i = 0; i < N_WORDS; ++i) dst->w[i] ^= src->w[i];
}

static inline bool bitsn_equals(const BitsN *a, const BitsN *b) {
    for (int i = 0; i < N_WORDS; ++i) {
        if (a->w[i] != b->w[i]) return false;
    }
    return true;
}

static inline int u64_popcount(uint64_t x) {
    x = x - ((x >> 1) & UINT64_C(0x5555555555555555));
    x = (x & UINT64_C(0x3333333333333333)) + ((x >> 2) & UINT64_C(0x3333333333333333));
    x = (x + (x >> 4)) & UINT64_C(0x0f0f0f0f0f0f0f0f);
    return (int)((x * UINT64_C(0x0101010101010101)) >> 56);
}

static inline int u64_parity(uint64_t x) {
    x ^= x >> 32;
    x ^= x >> 16;
    x ^= x >> 8;
    x ^= x >> 4;
    x ^= x >> 2;
    x ^= x >> 1;
    return (int)(x & 1U);
}

static inline int bitsn_dot(const BitsN *a, const BitsN *b) {
    int p = 0;
    for (int i = 0; i < N_WORDS; ++i) {
        p ^= u64_parity(a->w[i] & b->w[i]);
    }
    return p;
}

static inline void bitsm_zero(BitsM *b) {
    for (int i = 0; i < M_WORDS; ++i) b->w[i] = 0;
}

static inline void bitsm_set(BitsM *b, int idx) {
    b->w[idx >> 6] |= (uint64_t)1 << (idx & 63);
}

static inline int bitsm_get(const BitsM *b, int idx) {
    return (int)((b->w[idx >> 6] >> (idx & 63)) & 1U);
}

static inline void bitsm_xor(BitsM *dst, const BitsM *src) {
    for (int i = 0; i < M_WORDS; ++i) dst->w[i] ^= src->w[i];
}

static inline int bitsm_popcount(const BitsM *a) {
    int c = 0;
    for (int i = 0; i < M_WORDS; ++i) c += u64_popcount(a->w[i]);
    return c;
}

static void bitsn_to_hex(const BitsN *b, int nbits, char *out) {
    int nhex = (nbits + 3) / 4;
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < nhex; ++i) {
        int bit_hi = (nhex - 1 - i) * 4;
        unsigned nib = 0;
        for (int k = 0; k < 4; ++k) {
            int pos = bit_hi + k;
            if (pos < nbits && bitsn_get(b, pos)) nib |= (1U << k);
        }
        out[i] = HEX[nib];
    }
    out[nhex] = '\0';
}

static void bitsm_to_hex(const BitsM *b, int nbits, char *out) {
    int nhex = (nbits + 3) / 4;
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < nhex; ++i) {
        int bit_hi = (nhex - 1 - i) * 4;
        unsigned nib = 0;
        for (int k = 0; k < 4; ++k) {
            int pos = bit_hi + k;
            if (pos < nbits && bitsm_get(b, pos)) nib |= (1U << k);
        }
        out[i] = HEX[nib];
    }
    out[nhex] = '\0';
}

typedef struct {
    int m;
    int n;
    int rank;
    int n_edges;
    BitsN rows[MAX_L];
    BitsM cols[MAX_N];
    int chk_off[MAX_L + 1];
    int chk_edge[MAX_E];
    int var_off[MAX_N + 1];
    int var_edge[MAX_E];
    int edge_chk[MAX_E];
    int edge_var[MAX_E];
} Tanner;

typedef struct {
    CodeDef def;
    int L;
    int n;
    int k;
    Tanner hx;
    Tanner hz;
    BitsN lx[MAX_K];
    BitsN lz[MAX_K];
} CSSCode;

static inline uint64_t splitmix64_next(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline uint64_t shot_seed(uint64_t master, int code_id, int p_idx, uint64_t shot) {
    uint64_t s = master ^ ((uint64_t)(code_id + 1) * 0x517cc1b727220a95ULL)
                        ^ ((uint64_t)(p_idx + 1) * 0x9e3779b97f4a7c15ULL)
                        ^ (shot * 0xbf58476d1ce4e5b9ULL);
    (void)splitmix64_next(&s);
    return s;
}

static inline double u64_to_unit(uint64_t x) {
    return (double)(x >> 11) * (1.0 / 9007199254740992.0);
}

static int build_group(const CodeDef *def, int *L_out,
                       int mul[MAX_L][MAX_L], int inv[MAX_L]) {
    int L = 0;
    if (def->group_kind == 0) {
        L = def->p1;
        if (L <= 0 || L > MAX_L) return -1;
        for (int a = 0; a < L; ++a)
            for (int b = 0; b < L; ++b)
                mul[a][b] = (a + b) % L;
    } else if (def->group_kind == 1) {
        int m = def->p1, l = def->p2;
        L = m * l;
        if (L <= 0 || L > MAX_L) return -1;
        for (int a1 = 0; a1 < m; ++a1) {
            for (int b1 = 0; b1 < l; ++b1) {
                int x = a1 * l + b1;
                for (int a2 = 0; a2 < m; ++a2) {
                    for (int b2 = 0; b2 < l; ++b2) {
                        int y = a2 * l + b2;
                        mul[x][y] = ((a1 + a2) % m) * l + ((b1 + b2) % l);
                    }
                }
            }
        }
    } else if (def->group_kind == 2) {
        int m = def->p1, l = def->p2, c = def->p3;
        L = m * l;
        if (L <= 0 || L > MAX_L) return -1;
        int cp[MAX_L + 1];
        cp[0] = 1 % m;
        for (int i = 1; i <= l; ++i) cp[i] = (cp[i - 1] * c) % m;
        if (cp[l] != 1 % m) return -1;
        for (int a1 = 0; a1 < m; ++a1) {
            for (int b1 = 0; b1 < l; ++b1) {
                int x = a1 * l + b1;
                for (int a2 = 0; a2 < m; ++a2) {
                    for (int b2 = 0; b2 < l; ++b2) {
                        int y = a2 * l + b2;
                        mul[x][y] = ((a1 + cp[b1] * a2) % m) * l + ((b1 + b2) % l);
                    }
                }
            }
        }
    } else {
        return -1;
    }
    for (int a = 0; a < L; ++a) {
        inv[a] = -1;
        for (int b = 0; b < L; ++b) {
            if (mul[a][b] == 0 && mul[b][a] == 0) {
                inv[a] = b;
                break;
            }
        }
        if (inv[a] < 0) return -1;
    }
    *L_out = L;
    return 0;
}

static int gf2_rref(const BitsN *in_rows, int m, int n,
                    int piv_cols[MAX_N], BitsN out_rows[MAX_N]) {
    BitsN mat[MAX_L + MAX_K];
    if (m > MAX_L + MAX_K) return -1;
    for (int i = 0; i < m; ++i) mat[i] = in_rows[i];
    int r = 0;
    for (int col = 0; col < n && r < m; ++col) {
        int piv = -1;
        for (int i = r; i < m; ++i) {
            if (bitsn_get(&mat[i], col)) {
                piv = i;
                break;
            }
        }
        if (piv < 0) continue;
        if (piv != r) {
            BitsN tmp = mat[r];
            mat[r] = mat[piv];
            mat[piv] = tmp;
        }
        for (int i = 0; i < m; ++i) {
            if (i != r && bitsn_get(&mat[i], col)) {
                bitsn_xor(&mat[i], &mat[r]);
            }
        }
        piv_cols[r] = col;
        r++;
    }
    for (int i = 0; i < r; ++i) out_rows[i] = mat[i];
    return r;
}

static bool in_rowspace(int r, const int piv_cols[MAX_N],
                        const BitsN piv_rows[MAX_N], BitsN v) {
    for (int i = 0; i < r; ++i) {
        if (bitsn_get(&v, piv_cols[i])) {
            bitsn_xor(&v, &piv_rows[i]);
        }
    }
    for (int w = 0; w < N_WORDS; ++w) {
        if (v.w[w] != 0) return false;
    }
    return true;
}

static int gf2_nullspace(const BitsN *rows, int m, int n, BitsN basis[MAX_N]) {
    int piv_cols[MAX_N];
    BitsN piv_rows[MAX_N];
    int r = gf2_rref(rows, m, n, piv_cols, piv_rows);
    bool is_piv[MAX_N];
    memset(is_piv, 0, sizeof(is_piv));
    for (int i = 0; i < r; ++i) is_piv[piv_cols[i]] = true;
    int nb = 0;
    for (int free_col = 0; free_col < n; ++free_col) {
        if (is_piv[free_col]) continue;
        BitsN v;
        bitsn_zero(&v);
        bitsn_set(&v, free_col);
        for (int i = 0; i < r; ++i) {
            if (bitsn_get(&piv_rows[i], free_col)) {
                bitsn_set(&v, piv_cols[i]);
            }
        }
        basis[nb++] = v;
    }
    return nb;
}

static void build_tanner(Tanner *T, int m, int n, const BitsN *rows) {
    T->m = m;
    T->n = n;
    int piv_cols[MAX_N];
    BitsN piv_rows[MAX_N];
    T->rank = gf2_rref(rows, m, n, piv_cols, piv_rows);
    for (int i = 0; i < m; ++i) T->rows[i] = rows[i];
    for (int j = 0; j < n; ++j) bitsm_zero(&T->cols[j]);

    int vdeg[MAX_N];
    memset(vdeg, 0, sizeof(vdeg));
    int e = 0;
    for (int i = 0; i < m; ++i) {
        T->chk_off[i] = e;
        for (int j = 0; j < n; ++j) {
            if (bitsn_get(&rows[i], j)) {
                bitsm_set(&T->cols[j], i);
                T->edge_chk[e] = i;
                T->edge_var[e] = j;
                T->chk_edge[e] = e;
                vdeg[j]++;
                e++;
            }
        }
    }
    T->chk_off[m] = e;
    T->n_edges = e;

    int pos[MAX_N];
    int off = 0;
    for (int j = 0; j < n; ++j) {
        T->var_off[j] = off;
        pos[j] = off;
        off += vdeg[j];
    }
    T->var_off[n] = off;
    for (int eid = 0; eid < e; ++eid) {
        int j = T->edge_var[eid];
        T->var_edge[pos[j]++] = eid;
    }
}

static int build_css_code(const CodeDef *def, CSSCode *code) {
    code->def = *def;
    int mul[MAX_L][MAX_L];
    int inv[MAX_L];
    int L = 0;
    if (build_group(def, &L, mul, inv) != 0) return -1;
    int n = 2 * L;
    code->L = L;
    code->n = n;
    if (n != def->n_expected) return -2;

    BitsN hx_rows[MAX_L], hz_rows[MAX_L];
    for (int i = 0; i < L; ++i) {
        bitsn_zero(&hx_rows[i]);
        bitsn_zero(&hz_rows[i]);
    }
    for (int x = 0; x < L; ++x) {
        for (int ia = 0; ia < def->wa; ++ia) {
            int a = def->sa[ia];
            int y = mul[inv[a]][x];
            bitsn_flip(&hx_rows[x], y);
            bitsn_flip(&hz_rows[y], L + x);
        }
        for (int ib = 0; ib < def->wb; ++ib) {
            int b = def->sb[ib];
            int y = mul[x][inv[b]];
            bitsn_flip(&hx_rows[x], L + y);
            bitsn_flip(&hz_rows[y], x);
        }
    }

    for (int i = 0; i < L; ++i) {
        for (int j = 0; j < L; ++j) {
            if (bitsn_dot(&hx_rows[i], &hz_rows[j]) != 0) return -3;
        }
    }

    build_tanner(&code->hx, L, n, hx_rows);
    build_tanner(&code->hz, L, n, hz_rows);

    int k = n - code->hx.rank - code->hz.rank;
    if (k != def->k_expected || k > MAX_K) return -4;
    code->k = k;

    BitsN ker_z[MAX_N], ker_x[MAX_N];
    int nz = gf2_nullspace(hz_rows, L, n, ker_z);
    int nx = gf2_nullspace(hx_rows, L, n, ker_x);

    BitsN cur_mat[MAX_L + MAX_K];
    int cur_pc[MAX_N];
    BitsN cur_pr[MAX_N];

    for (int i = 0; i < L; ++i) cur_mat[i] = hx_rows[i];
    int cur_m = L;
    int cur_r = gf2_rref(cur_mat, cur_m, n, cur_pc, cur_pr);
    int kx = 0;
    for (int i = 0; i < nz; ++i) {
        if (!in_rowspace(cur_r, cur_pc, cur_pr, ker_z[i])) {
            code->lx[kx++] = ker_z[i];
            cur_mat[cur_m++] = ker_z[i];
            cur_r = gf2_rref(cur_mat, cur_m, n, cur_pc, cur_pr);
        }
    }

    for (int i = 0; i < L; ++i) cur_mat[i] = hz_rows[i];
    cur_m = L;
    cur_r = gf2_rref(cur_mat, cur_m, n, cur_pc, cur_pr);
    int kz = 0;
    for (int i = 0; i < nx; ++i) {
        if (!in_rowspace(cur_r, cur_pc, cur_pr, ker_x[i])) {
            code->lz[kz++] = ker_x[i];
            cur_mat[cur_m++] = ker_x[i];
            cur_r = gf2_rref(cur_mat, cur_m, n, cur_pc, cur_pr);
        }
    }
    if (kx != k || kz != k) return -5;

    uint32_t M[MAX_K];
    for (int i = 0; i < k; ++i) {
        uint32_t row = 0;
        for (int j = 0; j < k; ++j) {
            if (bitsn_dot(&code->lz[i], &code->lx[j])) row |= (1U << j);
        }
        M[i] = row;
    }
    for (int col = 0; col < k; ++col) {
        int piv = -1;
        for (int r = col; r < k; ++r) {
            if ((M[r] >> col) & 1U) {
                piv = r;
                break;
            }
        }
        if (piv < 0) return -6;
        if (piv != col) {
            uint32_t tm = M[col]; M[col] = M[piv]; M[piv] = tm;
            BitsN tl = code->lz[col]; code->lz[col] = code->lz[piv]; code->lz[piv] = tl;
        }
        for (int r = 0; r < k; ++r) {
            if (r != col && ((M[r] >> col) & 1U)) {
                M[r] ^= M[col];
                bitsn_xor(&code->lz[r], &code->lz[col]);
            }
        }
    }

    for (int i = 0; i < k; ++i) {
        for (int r = 0; r < L; ++r) {
            if (bitsn_dot(&code->lx[i], &hz_rows[r]) != 0) return -7;
            if (bitsn_dot(&code->lz[i], &hx_rows[r]) != 0) return -8;
        }
        for (int j = 0; j < k; ++j) {
            int d = bitsn_dot(&code->lx[i], &code->lz[j]);
            if (d != (i == j ? 1 : 0)) return -9;
        }
    }
    return 0;
}

static inline void compute_syndrome(const Tanner *T, const BitsN *e, BitsM *s) {
    bitsm_zero(s);
    for (int i = 0; i < T->m; ++i) {
        if (bitsn_dot(&T->rows[i], e)) bitsm_set(s, i);
    }
}

static inline bool syndrome_equals(const BitsM *a, const BitsM *b) {
    for (int i = 0; i < M_WORDS; ++i) {
        if (a->w[i] != b->w[i]) return false;
    }
    return true;
}

static inline bool syndrome_is_zero(const BitsM *s) {
    for (int i = 0; i < M_WORDS; ++i) {
        if (s->w[i] != 0) return false;
    }
    return true;
}

typedef enum {
    ARITH_INT64_EXACT = 0,
    ARITH_FP32        = 1,
    ARITH_FP16        = 2,
    ARITH_Q8          = 3,
    ARITH_Q6          = 4,
    ARITH_Q4          = 5
} ArithMode;

static const char *arith_name(ArithMode mode) {
    switch (mode) {
        case ARITH_INT64_EXACT: return "int64_exact";
        case ARITH_FP32:        return "fp32";
        case ARITH_FP16:        return "fp16";
        case ARITH_Q8:          return "q8_s4_3";
        case ARITH_Q6:          return "q6_s3_2";
        case ARITH_Q4:          return "q4_s3_0";
        default:                return "unknown";
    }
}

static float round_fp16(float xf) {
    union { float f; uint32_t u; } v;
    v.f = xf;
    uint32_t sign = (v.u >> 31) & 1U;
    int32_t exp = (int32_t)((v.u >> 23) & 0xFFU) - 127;
    uint32_t mant = v.u & 0x7FFFFFU;

    if (exp == 128) return xf;
    if (exp > 15) return sign ? -65504.0f : 65504.0f;
    uint16_t h = 0;
    if (exp < -14) {
        int shift = (-14 - exp) + 13;
        if (shift > 24) {
            h = (uint16_t)(sign << 15);
        } else {
            uint32_t full = 0x800000U | mant;
            uint32_t half = (shift > 0) ? (1U << (shift - 1)) : 0U;
            uint32_t mask = (shift >= 32) ? 0xFFFFFFFFU : ((1U << shift) - 1U);
            uint32_t rem = full & mask;
            uint32_t q = full >> shift;
            if (rem > half || (rem == half && (q & 1U))) q++;
            h = (uint16_t)((sign << 15) | q);
        }
    } else {
        uint32_t h_exp = (uint32_t)(exp + 15);
        uint32_t q = mant >> 13;
        uint32_t rem = mant & 0x1FFFU;
        if (rem > 0x1000U || (rem == 0x1000U && (q & 1U))) {
            q++;
            if (q == 0x400U) {
                q = 0;
                h_exp++;
                if (h_exp >= 31U) return sign ? -65504.0f : 65504.0f;
            }
        }
        h = (uint16_t)((sign << 15) | (h_exp << 10) | q);
    }

    uint32_t hs = (h >> 15) & 1U;
    uint32_t he = (h >> 10) & 0x1FU;
    uint32_t hm = h & 0x3FFU;
    float out = 0.0f;
    if (he == 0) out = ldexpf((float)hm, -24);
    else         out = ldexpf((float)(1024U + hm), (int)he - 25);
    return hs ? -out : out;
}

static inline int64_t clamp_i64(int64_t x, int64_t lo, int64_t hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

static inline int64_t quantize_fixed_i64(int64_t x, int bits, int frac_bits) {
    int shift = INT_LLR_SHIFT - frac_bits;
    int64_t half = (int64_t)1 << (shift - 1);
    int64_t ax = x < 0 ? -x : x;
    int64_t q = ax >> shift;
    int64_t rem = ax & (((int64_t)1 << shift) - 1);
    if (rem > half || (rem == half && (q & 1))) q++;
    int64_t max_q = ((int64_t)1 << (bits - 1)) - 1;
    if (q > max_q) q = max_q;
    int64_t signed_q = (x < 0) ? -q : q;
    return signed_q << shift;
}

static inline int64_t apply_fixed_step(int64_t x, ArithMode mode) {
    if (mode == ARITH_Q8) return quantize_fixed_i64(x, 8, 3);
    if (mode == ARITH_Q6) return quantize_fixed_i64(x, 6, 2);
    if (mode == ARITH_Q4) return quantize_fixed_i64(x, 4, 0);
    return clamp_i64(x, -INT_LLR_CAP, INT_LLR_CAP);
}

static inline int64_t fixed_max_abs(ArithMode mode) {
    if (mode == ARITH_Q8) return (int64_t)127 << (INT_LLR_SHIFT - 3);
    if (mode == ARITH_Q6) return (int64_t)31 << (INT_LLR_SHIFT - 2);
    if (mode == ARITH_Q4) return (int64_t)7 << INT_LLR_SHIFT;
    return INT_LLR_CAP;
}

static inline int64_t fixed_step_i64(ArithMode mode) {
    if (mode == ARITH_Q8) return (int64_t)1 << (INT_LLR_SHIFT - 3);
    if (mode == ARITH_Q6) return (int64_t)1 << (INT_LLR_SHIFT - 2);
    if (mode == ARITH_Q4) return (int64_t)1 << INT_LLR_SHIFT;
    return 1;
}

static bool run_minsum_bp(const Tanner *T, const BitsM *s,
                          double llr0_real, int max_iter,
                          ArithMode mode,
                          BitsN *e_out,
                          double post_llr_out[MAX_N],
                          int64_t post_llr_i64_out[MAX_N],
                          int *iters_out) {
    const int m = T->m;
    const int n = T->n;
    const int E = T->n_edges;

    if (syndrome_is_zero(s)) {
        bitsn_zero(e_out);
        int64_t llr0_i = apply_fixed_step(llround(llr0_real * (double)INT_LLR_SCALE), mode);
        for (int j = 0; j < n; ++j) {
            post_llr_i64_out[j] = llr0_i;
            post_llr_out[j] = (mode == ARITH_FP16) ? (double)round_fp16((float)llr0_real)
                             : (mode == ARITH_FP32) ? (double)(float)llr0_real
                             : (double)llr0_i;
        }
        *iters_out = 0;
        return true;
    }

    if (mode == ARITH_FP32 || mode == ARITH_FP16) {
        float m_v2c[MAX_E];
        float m_c2v[MAX_E];
        float llr0 = (mode == ARITH_FP16) ? round_fp16((float)llr0_real) : (float)llr0_real;
        const float alpha = 0.625f;
        for (int e = 0; e < E; ++e) m_v2c[e] = llr0;

        float post[MAX_N];
        for (int it = 1; it <= max_iter; ++it) {
            for (int c = 0; c < m; ++c) {
                int start = T->chk_off[c];
                int end = T->chk_off[c + 1];
                int prod_sign = bitsm_get(s, c) ? -1 : 1;
                float min1 = 1e30f, min2 = 1e30f;
                int min1_idx = -1;
                for (int p = start; p < end; ++p) {
                    int eid = T->chk_edge[p];
                    float v = m_v2c[eid];
                    if (v < 0.0f) prod_sign = -prod_sign;
                    float av = fabsf(v);
                    if (av < min1) {
                        min2 = min1;
                        min1 = av;
                        min1_idx = eid;
                    } else if (av < min2) {
                        min2 = av;
                    }
                }
                for (int p = start; p < end; ++p) {
                    int eid = T->chk_edge[p];
                    float v = m_v2c[eid];
                    int sgn = (v < 0.0f) ? -prod_sign : prod_sign;
                    float mag = (eid == min1_idx) ? min2 : min1;
                    float scaled = alpha * mag;
                    if (mode == ARITH_FP16) scaled = round_fp16(scaled);
                    m_c2v[eid] = (sgn < 0) ? -scaled : scaled;
                }
            }
            bitsn_zero(e_out);
            for (int v = 0; v < n; ++v) {
                int start = T->var_off[v];
                int end = T->var_off[v + 1];
                float sum = llr0;
                for (int p = start; p < end; ++p) {
                    sum = sum + m_c2v[T->var_edge[p]];
                    if (mode == ARITH_FP16) sum = round_fp16(sum);
                }
                post[v] = sum;
                if (sum < 0.0f) bitsn_set(e_out, v);
                for (int p = start; p < end; ++p) {
                    int eid = T->var_edge[p];
                    float msg = sum - m_c2v[eid];
                    if (mode == ARITH_FP16) msg = round_fp16(msg);
                    m_v2c[eid] = msg;
                }
            }
            BitsM syn_chk;
            compute_syndrome(T, e_out, &syn_chk);
            if (syndrome_equals(&syn_chk, s)) {
                for (int v = 0; v < n; ++v) {
                    post_llr_out[v] = (double)post[v];
                    post_llr_i64_out[v] = llround((double)post[v] * (double)INT_LLR_SCALE);
                }
                *iters_out = it;
                return true;
            }
        }
        for (int v = 0; v < n; ++v) {
            post_llr_out[v] = (double)post[v];
            post_llr_i64_out[v] = llround((double)post[v] * (double)INT_LLR_SCALE);
        }
        *iters_out = max_iter;
        return false;
    }

    int64_t m_v2c[MAX_E];
    int64_t m_c2v[MAX_E];
    int64_t llr0 = apply_fixed_step(llround(llr0_real * (double)INT_LLR_SCALE), mode);
    for (int e = 0; e < E; ++e) m_v2c[e] = llr0;

    int64_t post[MAX_N];
    for (int it = 1; it <= max_iter; ++it) {
        for (int c = 0; c < m; ++c) {
            int start = T->chk_off[c];
            int end = T->chk_off[c + 1];
            int prod_sign = bitsm_get(s, c) ? -1 : 1;
            int64_t min1 = INT64_MAX, min2 = INT64_MAX;
            int min1_idx = -1;
            for (int p = start; p < end; ++p) {
                int eid = T->chk_edge[p];
                int64_t v = m_v2c[eid];
                if (v < 0) prod_sign = -prod_sign;
                int64_t av = (v < 0) ? -v : v;
                if (av < min1) {
                    min2 = min1;
                    min1 = av;
                    min1_idx = eid;
                } else if (av < min2) {
                    min2 = av;
                }
            }
            for (int p = start; p < end; ++p) {
                int eid = T->chk_edge[p];
                int64_t v = m_v2c[eid];
                int sgn = (v < 0) ? -prod_sign : prod_sign;
                int64_t mag = (eid == min1_idx) ? min2 : min1;
                int64_t num = mag * 5;
                int64_t q = num >> 3;
                int64_t rem = num & 7;
                if (rem > 4 || (rem == 4 && (q & 1))) q++;
                int64_t msg = (sgn < 0) ? -q : q;
                m_c2v[eid] = apply_fixed_step(msg, mode);
            }
        }
        bitsn_zero(e_out);
        for (int v = 0; v < n; ++v) {
            int start = T->var_off[v];
            int end = T->var_off[v + 1];
            int64_t sum = llr0;
            for (int p = start; p < end; ++p) {
                sum = apply_fixed_step(sum + m_c2v[T->var_edge[p]], mode);
            }
            post[v] = sum;
            if (sum < 0) bitsn_set(e_out, v);
            for (int p = start; p < end; ++p) {
                int eid = T->var_edge[p];
                int64_t msg = apply_fixed_step(sum - m_c2v[eid], mode);
                m_v2c[eid] = msg;
            }
        }
        BitsM syn_chk;
        compute_syndrome(T, e_out, &syn_chk);
        if (syndrome_equals(&syn_chk, s)) {
            for (int v = 0; v < n; ++v) {
                post_llr_i64_out[v] = post[v];
                post_llr_out[v] = (double)post[v];
            }
            *iters_out = it;
            return true;
        }
    }
    for (int v = 0; v < n; ++v) {
        post_llr_i64_out[v] = post[v];
        post_llr_out[v] = (double)post[v];
    }
    *iters_out = max_iter;
    return false;
}

typedef struct {
    double key;
    int64_t key_i64;
    int idx;
} SortPair;

static void sort_columns_asc_double(int n, const double llr[MAX_N], int order[MAX_N]) {
    SortPair arr[MAX_N];
    for (int i = 0; i < n; ++i) {
        arr[i].key = llr[i];
        arr[i].key_i64 = 0;
        arr[i].idx = i;
    }
    for (int i = 1; i < n; ++i) {
        SortPair tmp = arr[i];
        int j = i - 1;
        while (j >= 0 && (arr[j].key > tmp.key ||
                          (arr[j].key == tmp.key && arr[j].idx > tmp.idx))) {
            arr[j + 1] = arr[j];
            j--;
        }
        arr[j + 1] = tmp;
    }
    for (int i = 0; i < n; ++i) order[i] = arr[i].idx;
}

static void sort_columns_asc_i64(int n, const int64_t llr[MAX_N], int order[MAX_N]) {
    SortPair arr[MAX_N];
    for (int i = 0; i < n; ++i) {
        arr[i].key = 0.0;
        arr[i].key_i64 = llr[i];
        arr[i].idx = i;
    }
    for (int i = 1; i < n; ++i) {
        SortPair tmp = arr[i];
        int j = i - 1;
        while (j >= 0 && (arr[j].key_i64 > tmp.key_i64 ||
                          (arr[j].key_i64 == tmp.key_i64 && arr[j].idx > tmp.idx))) {
            arr[j + 1] = arr[j];
            j--;
        }
        arr[j + 1] = tmp;
    }
    for (int i = 0; i < n; ++i) order[i] = arr[i].idx;
}

static int run_osd_with_order(const Tanner *T, const BitsM *s,
                              const int order[MAX_N],
                              int cs_lambda,
                              BitsN *e_osd0_out,
                              BitsN *e_osdcs_out,
                              BitsN *piv_set_out) {
    const int m = T->m;
    const int n = T->n;
    BitsN mat[MAX_L];
    for (int i = 0; i < m; ++i) mat[i] = T->rows[i];
    BitsM rhs = *s;

    int piv_cols[MAX_L];
    int nonpiv_cols[MAX_N];
    int r = 0;
    int nt = 0;

    if (piv_set_out) bitsn_zero(piv_set_out);

    for (int pos = 0; pos < n; ++pos) {
        int col = order[pos];
        int piv = -1;
        for (int i = r; i < m; ++i) {
            if (bitsn_get(&mat[i], col)) {
                piv = i;
                break;
            }
        }
        if (piv < 0) {
            nonpiv_cols[nt++] = col;
            continue;
        }
        if (piv != r) {
            BitsN tmp = mat[r];
            mat[r] = mat[piv];
            mat[piv] = tmp;
            int b1 = bitsm_get(&rhs, r);
            int b2 = bitsm_get(&rhs, piv);
            if (b1 != b2) {
                rhs.w[r >> 6] ^= (uint64_t)1 << (r & 63);
                rhs.w[piv >> 6] ^= (uint64_t)1 << (piv & 63);
            }
        }
        int rhs_r = bitsm_get(&rhs, r);
        for (int i = 0; i < m; ++i) {
            if (i != r && bitsn_get(&mat[i], col)) {
                bitsn_xor(&mat[i], &mat[r]);
                if (rhs_r) rhs.w[i >> 6] ^= (uint64_t)1 << (i & 63);
            }
        }
        piv_cols[r] = col;
        if (piv_set_out) bitsn_set(piv_set_out, col);
        r++;
    }

    for (int i = r; i < m; ++i) {
        if (bitsm_get(&rhs, i) != 0) return -1;
    }

    bitsn_zero(e_osd0_out);
    for (int i = 0; i < r; ++i) {
        if (bitsm_get(&rhs, i)) bitsn_set(e_osd0_out, piv_cols[i]);
    }

    if (!e_osdcs_out || cs_lambda <= 0) {
        if (e_osdcs_out) *e_osdcs_out = *e_osd0_out;
        return 0;
    }

    BitsM Acol[MAX_N];
    for (int j = 0; j < nt; ++j) {
        bitsm_zero(&Acol[j]);
        int col = nonpiv_cols[j];
        for (int i = 0; i < r; ++i) {
            if (bitsn_get(&mat[i], col)) bitsm_set(&Acol[j], i);
        }
    }

    int best_w = bitsm_popcount(&rhs);
    int best_t1 = -1;
    int best_t2 = -1;

    for (int j = 0; j < nt; ++j) {
        BitsM cand = rhs;
        bitsm_xor(&cand, &Acol[j]);
        int w = bitsm_popcount(&cand) + 1;
        if (w < best_w) {
            best_w = w;
            best_t1 = j;
            best_t2 = -1;
        }
    }

    int lim = (cs_lambda < nt) ? cs_lambda : nt;
    for (int j1 = 0; j1 < lim; ++j1) {
        BitsM base = rhs;
        bitsm_xor(&base, &Acol[j1]);
        for (int j2 = j1 + 1; j2 < lim; ++j2) {
            BitsM cand = base;
            bitsm_xor(&cand, &Acol[j2]);
            int w = bitsm_popcount(&cand) + 2;
            if (w < best_w) {
                best_w = w;
                best_t1 = j1;
                best_t2 = j2;
            }
        }
    }

    BitsM final_s = rhs;
    bitsn_zero(e_osdcs_out);
    if (best_t1 >= 0) {
        bitsm_xor(&final_s, &Acol[best_t1]);
        bitsn_set(e_osdcs_out, nonpiv_cols[best_t1]);
    }
    if (best_t2 >= 0) {
        bitsm_xor(&final_s, &Acol[best_t2]);
        bitsn_set(e_osdcs_out, nonpiv_cols[best_t2]);
    }
    for (int i = 0; i < r; ++i) {
        if (bitsm_get(&final_s, i)) bitsn_set(e_osdcs_out, piv_cols[i]);
    }
    return 0;
}

/* Wilkinson-tube margin-guarded sort: uses quantized values whenever
 * strictly outside the Wilkinson tube (unsaturated and |q_i - q_j| > step),
 * falling back to exact int64 ONLY for in-tube or saturated comparisons.
 * Tracks exact count of in-tube fallbacks vs provably tube-safe comparisons.
 */
static void sort_columns_wilkinson_guard(int n,
                                         const int64_t q_llr[MAX_N],
                                         const int64_t exact_llr[MAX_N],
                                         int64_t tube_width,
                                         int64_t sat_lim,
                                         int order[MAX_N],
                                         uint64_t *safe_cmps_out,
                                         uint64_t *tube_cmps_out) {
    for (int i = 0; i < n; ++i) order[i] = i;
    uint64_t safe_c = 0, tube_c = 0;
    for (int i = 1; i < n; ++i) {
        int cur = order[i];
        int j = i - 1;
        while (j >= 0) {
            int prev = order[j];
            int64_t qp = q_llr[prev];
            int64_t qc = q_llr[cur];
            bool prev_sat = (qp >= sat_lim || qp <= -sat_lim);
            bool cur_sat = (qc >= sat_lim || qc <= -sat_lim);
            int64_t diff = qp - qc;
            int64_t adiff = diff < 0 ? -diff : diff;
            bool swap = false;
            if (!prev_sat && !cur_sat && adiff > tube_width) {
                safe_c++;
                swap = (qp > qc);
            } else {
                tube_c++;
                int64_t ep = exact_llr[prev];
                int64_t ec = exact_llr[cur];
                swap = (ep > ec) || (ep == ec && prev > cur);
            }
            if (!swap) break;
            order[j + 1] = prev;
            j--;
        }
        order[j + 1] = cur;
    }
    *safe_cmps_out += safe_c;
    *tube_cmps_out += tube_c;
}

static inline bool has_logical_error(int k, const BitsN logicals[MAX_K],
                                     const BitsN *e_true, const BitsN *e_hat) {
    BitsN res = *e_true;
    bitsn_xor(&res, e_hat);
    for (int i = 0; i < k; ++i) {
        if (bitsn_dot(&logicals[i], &res)) return true;
    }
    return false;
}

static void sample_depolarizing(uint64_t *rng, int n, double p,
                                BitsN *e_x, BitsN *e_z) {
    bitsn_zero(e_x);
    bitsn_zero(e_z);
    double p3 = p / 3.0;
    double p23 = 2.0 * p3;
    for (int j = 0; j < n; ++j) {
        double u = u64_to_unit(splitmix64_next(rng));
        if (u < p) {
            if (u < p3) bitsn_set(e_x, j);
            else if (u < p23) bitsn_set(e_z, j);
            else { bitsn_set(e_x, j); bitsn_set(e_z, j); }
        }
    }
}

static void sample_indep_xz(uint64_t *rng, int n, double p,
                            BitsN *e_x, BitsN *e_z) {
    bitsn_zero(e_x);
    bitsn_zero(e_z);
    for (int j = 0; j < n; ++j) {
        if (u64_to_unit(splitmix64_next(rng)) < p) bitsn_set(e_x, j);
        if (u64_to_unit(splitmix64_next(rng)) < p) bitsn_set(e_z, j);
    }
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

int main(int argc, char **argv) {
    int shots_per_p = 2000;
    int max_iter = 60;
    int cs_lambda = 40;
    int channel = 0; /* 0 = indep_xz, 1 = depol */
    int extended_grid = 0;
    int only_code = -1;
    uint64_t master_seed = 0x20261214CAFEBABEULL;
    const char *mode_str = "mc"; /* mc | llr_audit | vectors */

    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--shots") == 0 && i + 1 < argc) {
            shots_per_p = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--max-iter") == 0 && i + 1 < argc) {
            max_iter = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--cs-lambda") == 0 && i + 1 < argc) {
            cs_lambda = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--channel") == 0 && i + 1 < argc) {
            channel = (strcmp(argv[++i], "depol") == 0) ? 1 : 0;
        } else if (strcmp(argv[i], "--extended") == 0) {
            extended_grid = 1;
        } else if (strcmp(argv[i], "--code") == 0 && i + 1 < argc) {
            only_code = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--mode") == 0 && i + 1 < argc) {
            mode_str = argv[++i];
        }
    }

    static const double P_PRIMARY[] = {0.005, 0.01, 0.015, 0.02, 0.03, 0.04, 0.05, 0.06, 0.07};
    static const double P_EXTENDED[] = {
        0.005, 0.01, 0.015, 0.02, 0.03, 0.04, 0.05, 0.06, 0.07,
        0.08, 0.09, 0.10, 0.11, 0.12
    };
    const double *P_GRID = extended_grid ? P_EXTENDED : P_PRIMARY;
    const int NP = extended_grid ? 14 : 9;

    CSSCode codes[NUM_CODES];
    for (int c = 0; c < NUM_CODES; ++c) {
        int rc = build_css_code(&CODES[c], &codes[c]);
        if (rc != 0) {
            fprintf(stderr, "FATAL: build_css_code(%s) failed rc=%d\n", CODES[c].name, rc);
            return 2;
        }
    }

    if (strcmp(mode_str, "mc") == 0) {
        printf("code,role,n,k,d,w,channel,p,shots,x_bp_conv,z_bp_conv,x_osd0_err,x_osdcs_err,z_osd0_err,z_osdcs_err,frame_osd0_err,frame_osdcs_err,us_per_shot\n");
        for (int ci = 0; ci < NUM_CODES; ++ci) {
            if (only_code >= 0 && ci != only_code) continue;
            const CSSCode *C = &codes[ci];
            for (int pi = 0; pi < NP; ++pi) {
                double p = P_GRID[pi];
                double p_ch = channel ? (2.0 * p / 3.0) : p;
                double llr0 = log((1.0 - p_ch) / p_ch);
                int x_bp_conv = 0, z_bp_conv = 0;
                int x_osd0_err = 0, x_osdcs_err = 0;
                int z_osd0_err = 0, z_osdcs_err = 0;
                int frame_osd0_err = 0, frame_osdcs_err = 0;
                double t0 = now_sec();
                for (int sh = 0; sh < shots_per_p; ++sh) {
                    uint64_t rng = shot_seed(master_seed, ci, pi, (uint64_t)sh);
                    BitsN ex, ez;
                    if (channel) sample_depolarizing(&rng, C->n, p, &ex, &ez);
                    else         sample_indep_xz(&rng, C->n, p, &ex, &ez);

                    BitsM sz;
                    compute_syndrome(&C->hz, &ex, &sz);
                    BitsN ex_bp, ex_0, ex_cs;
                    double post_x[MAX_N];
                    int64_t post_xi[MAX_N];
                    int it_x = 0;
                    bool conv_x = run_minsum_bp(&C->hz, &sz, llr0, max_iter,
                                                ARITH_INT64_EXACT, &ex_bp,
                                                post_x, post_xi, &it_x);
                    if (conv_x) {
                        x_bp_conv++;
                        ex_0 = ex_bp;
                        ex_cs = ex_bp;
                    } else {
                        int ord[MAX_N];
                        sort_columns_asc_i64(C->n, post_xi, ord);
                        if (run_osd_with_order(&C->hz, &sz, ord, cs_lambda, &ex_0, &ex_cs, NULL) != 0) {
                            fprintf(stderr, "OSD X inconsistency!\n");
                            return 3;
                        }
                    }

                    BitsM sx;
                    compute_syndrome(&C->hx, &ez, &sx);
                    BitsN ez_bp, ez_0, ez_cs;
                    double post_z[MAX_N];
                    int64_t post_zi[MAX_N];
                    int it_z = 0;
                    bool conv_z = run_minsum_bp(&C->hx, &sx, llr0, max_iter,
                                                ARITH_INT64_EXACT, &ez_bp,
                                                post_z, post_zi, &it_z);
                    if (conv_z) {
                        z_bp_conv++;
                        ez_0 = ez_bp;
                        ez_cs = ez_bp;
                    } else {
                        int ord[MAX_N];
                        sort_columns_asc_i64(C->n, post_zi, ord);
                        if (run_osd_with_order(&C->hx, &sx, ord, cs_lambda, &ez_0, &ez_cs, NULL) != 0) {
                            fprintf(stderr, "OSD Z inconsistency!\n");
                            return 3;
                        }
                    }

                    bool lx0 = has_logical_error(C->k, C->lz, &ex, &ex_0);
                    bool lxcs = has_logical_error(C->k, C->lz, &ex, &ex_cs);
                    bool lz0 = has_logical_error(C->k, C->lx, &ez, &ez_0);
                    bool lzcs = has_logical_error(C->k, C->lx, &ez, &ez_cs);
                    if (lx0) x_osd0_err++;
                    if (lxcs) x_osdcs_err++;
                    if (lz0) z_osd0_err++;
                    if (lzcs) z_osdcs_err++;
                    if (lx0 || lz0) frame_osd0_err++;
                    if (lxcs || lzcs) frame_osdcs_err++;
                }
                double dt = now_sec() - t0;
                double us = (dt * 1e6) / (double)shots_per_p;
                printf("%s,%s,%d,%d,%d,%d,%s,%.3f,%d,%d,%d,%d,%d,%d,%d,%d,%d,%.2f\n",
                       C->def.name, C->def.role, C->n, C->k, C->def.d_expected, C->def.w_expected,
                       channel ? "depol" : "indep_xz",
                       p, shots_per_p, x_bp_conv, z_bp_conv,
                       x_osd0_err, x_osdcs_err, z_osd0_err, z_osdcs_err,
                       frame_osd0_err, frame_osdcs_err, us);
                fflush(stdout);
            }
        }
    } else if (strcmp(mode_str, "llr_audit") == 0) {
        printf("code,p,arith,shots,osd_calls_ref,osd_calls_alt,order_flips,pivset_flips,"
               "osd0_ref_err,osd0_alt_err,osd0_n01_worse,osd0_n10_better,osd0_vec_div,"
               "osdcs_ref_err,osdcs_alt_err,osdcs_n01_worse,osdcs_n10_better,"
               "pure_pivset_flips,pure_osd0_n01,pure_osd0_n10,pure_osdcs_n01,pure_osdcs_n10,"
               "outside_tube_inversions,guard_pivset_flips,guard_osd0_n01,guard_osd0_n10,"
               "guard_safe_cmps,guard_tube_cmps\n");
        static const double P_AUDIT[] = {0.02, 0.04, 0.05, 0.06};
        const int NPA = 4;
        for (int ci = 0; ci < NUM_CODES; ++ci) {
            if (only_code >= 0 && ci != only_code) continue;
            const CSSCode *C = &codes[ci];
            for (int pi = 0; pi < NPA; ++pi) {
                double p = P_AUDIT[pi];
                double llr0 = log((1.0 - p) / p);
                for (int am = 1; am <= 5; ++am) {
                    ArithMode mode = (ArithMode)am;
                    int osd_ref = 0, osd_alt = 0, order_flips = 0, pivset_flips = 0;
                    int r0_err = 0, a0_err = 0, n01_0 = 0, n10_0 = 0, vec_div = 0;
                    int rcs_err = 0, acs_err = 0, n01_cs = 0, n10_cs = 0;
                    int pure_piv_flips = 0, pure_n01 = 0, pure_n10 = 0;
                    int pure_cs_n01 = 0, pure_cs_n10 = 0;
                    uint64_t outside_tube_inv = 0;
                    int guard_piv_flips = 0, guard_n01 = 0, guard_n10 = 0;
                    uint64_t guard_safe_cmps = 0, guard_tube_cmps = 0;

                    for (int sh = 0; sh < shots_per_p; ++sh) {
                        uint64_t rng = shot_seed(master_seed ^ 0xA1E7E1AULL, ci, pi, (uint64_t)sh);
                        BitsN ex, ez;
                        sample_indep_xz(&rng, C->n, p, &ex, &ez);
                        BitsM sz;
                        compute_syndrome(&C->hz, &ex, &sz);

                        BitsN r_bp, r_0, r_cs, r_piv;
                        double r_post[MAX_N];
                        int64_t r_posti[MAX_N];
                        int r_ord[MAX_N];
                        int r_it = 0;
                        bool r_conv = run_minsum_bp(&C->hz, &sz, llr0, max_iter,
                                                    ARITH_INT64_EXACT, &r_bp,
                                                    r_post, r_posti, &r_it);
                        if (r_conv) {
                            r_0 = r_bp;
                            r_cs = r_bp;
                        } else {
                            osd_ref++;
                            sort_columns_asc_i64(C->n, r_posti, r_ord);
                            run_osd_with_order(&C->hz, &sz, r_ord, cs_lambda, &r_0, &r_cs, &r_piv);
                        }

                        BitsN a_bp, a_0, a_cs, a_piv;
                        double a_post[MAX_N];
                        int64_t a_posti[MAX_N];
                        int a_ord[MAX_N];
                        int a_it = 0;
                        bool a_conv = run_minsum_bp(&C->hz, &sz, llr0, max_iter,
                                                    mode, &a_bp,
                                                    a_post, a_posti, &a_it);
                        if (a_conv) {
                            a_0 = a_bp;
                            a_cs = a_bp;
                        } else {
                            osd_alt++;
                            if (mode == ARITH_FP32 || mode == ARITH_FP16) {
                                sort_columns_asc_double(C->n, a_post, a_ord);
                            } else {
                                sort_columns_asc_i64(C->n, a_posti, a_ord);
                            }
                            run_osd_with_order(&C->hz, &sz, a_ord, cs_lambda, &a_0, &a_cs, &a_piv);
                        }

                        if (!r_conv && !a_conv) {
                            if (memcmp(r_ord, a_ord, (size_t)C->n * sizeof(int)) != 0) order_flips++;
                            if (!bitsn_equals(&r_piv, &a_piv)) pivset_flips++;
                        }
                        if (!bitsn_equals(&r_0, &a_0)) vec_div++;

                        bool r0 = has_logical_error(C->k, C->lz, &ex, &r_0);
                        bool a0 = has_logical_error(C->k, C->lz, &ex, &a_0);
                        bool rcs = has_logical_error(C->k, C->lz, &ex, &r_cs);
                        bool acs = has_logical_error(C->k, C->lz, &ex, &a_cs);
                        if (r0) r0_err++;
                        if (a0) a0_err++;
                        if (!r0 && a0) n01_0++;
                        if (r0 && !a0) n10_0++;
                        if (rcs) rcs_err++;
                        if (acs) acs_err++;
                        if (!rcs && acs) n01_cs++;
                        if (rcs && !acs) n10_cs++;

                        /* Pure OSD-input quantization + Wilkinson-tube bound check + guard */
                        if (!r_conv) {
                            int p_ord[MAX_N];
                            int64_t q_i64[MAX_N];
                            double q_dbl[MAX_N];
                            if (mode == ARITH_FP32 || mode == ARITH_FP16) {
                                for (int v = 0; v < C->n; ++v) {
                                    double rv = (double)r_posti[v] / (double)INT_LLR_SCALE;
                                    q_dbl[v] = (mode == ARITH_FP16) ? (double)round_fp16((float)rv)
                                                                    : (double)(float)rv;
                                    q_i64[v] = llround(q_dbl[v] * (double)INT_LLR_SCALE);
                                }
                                sort_columns_asc_double(C->n, q_dbl, p_ord);
                            } else {
                                for (int v = 0; v < C->n; ++v) {
                                    q_i64[v] = apply_fixed_step(r_posti[v], mode);
                                }
                                sort_columns_asc_i64(C->n, q_i64, p_ord);
                            }

                            /* Verify Wilkinson-tube theorem empirically on unsaturated interior pairs */
                            if (mode == ARITH_Q8 || mode == ARITH_Q6 || mode == ARITH_Q4) {
                                int64_t step = fixed_step_i64(mode);
                                int64_t sat = fixed_max_abs(mode);
                                for (int i = 0; i < C->n; ++i) {
                                    if (r_posti[i] > sat || r_posti[i] < -sat) continue;
                                    for (int j = i + 1; j < C->n; ++j) {
                                        if (r_posti[j] > sat || r_posti[j] < -sat) continue;
                                        int64_t ediff = r_posti[i] - r_posti[j];
                                        if (ediff > step && q_i64[i] <= q_i64[j]) outside_tube_inv++;
                                        if (ediff < -step && q_i64[i] >= q_i64[j]) outside_tube_inv++;
                                    }
                                }
                                int g_ord[MAX_N];
                                sort_columns_wilkinson_guard(C->n, q_i64, r_posti, step, sat,
                                                             g_ord, &guard_safe_cmps, &guard_tube_cmps);
                                BitsN g_0, g_piv;
                                run_osd_with_order(&C->hz, &sz, g_ord, 0, &g_0, NULL, &g_piv);
                                if (!bitsn_equals(&r_piv, &g_piv)) guard_piv_flips++;
                                bool g0 = has_logical_error(C->k, C->lz, &ex, &g_0);
                                if (!r0 && g0) guard_n01++;
                                if (r0 && !g0) guard_n10++;
                            } else {
                                /* FP32/FP16 guard: use max per-element |delta| tube */
                                int64_t max_err = 0;
                                for (int v = 0; v < C->n; ++v) {
                                    int64_t d = q_i64[v] - r_posti[v];
                                    if (d < 0) d = -d;
                                    if (d > max_err) max_err = d;
                                }
                                int64_t tw = 2 * max_err;
                                int g_ord[MAX_N];
                                sort_columns_wilkinson_guard(C->n, q_i64, r_posti, tw, INT_LLR_CAP,
                                                             g_ord, &guard_safe_cmps, &guard_tube_cmps);
                                BitsN g_0, g_piv;
                                run_osd_with_order(&C->hz, &sz, g_ord, 0, &g_0, NULL, &g_piv);
                                if (!bitsn_equals(&r_piv, &g_piv)) guard_piv_flips++;
                                bool g0 = has_logical_error(C->k, C->lz, &ex, &g_0);
                                if (!r0 && g0) guard_n01++;
                                if (r0 && !g0) guard_n10++;
                            }

                            BitsN p_0, p_cs, p_piv;
                            run_osd_with_order(&C->hz, &sz, p_ord, cs_lambda, &p_0, &p_cs, &p_piv);
                            if (!bitsn_equals(&r_piv, &p_piv)) pure_piv_flips++;
                            bool p0 = has_logical_error(C->k, C->lz, &ex, &p_0);
                            bool pcs = has_logical_error(C->k, C->lz, &ex, &p_cs);
                            if (!r0 && p0) pure_n01++;
                            if (r0 && !p0) pure_n10++;
                            if (!rcs && pcs) pure_cs_n01++;
                            if (rcs && !pcs) pure_cs_n10++;
                        }
                    }
                    printf("%s,%.3f,%s,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%" PRIu64 ",%d,%d,%d,%" PRIu64 ",%" PRIu64 "\n",
                           C->def.name, p, arith_name(mode), shots_per_p,
                           osd_ref, osd_alt, order_flips, pivset_flips,
                           r0_err, a0_err, n01_0, n10_0, vec_div,
                           rcs_err, acs_err, n01_cs, n10_cs,
                           pure_piv_flips, pure_n01, pure_n10, pure_cs_n01, pure_cs_n10,
                           outside_tube_inv, guard_piv_flips, guard_n01, guard_n10,
                           guard_safe_cmps, guard_tube_cmps);
                    fflush(stdout);
                }
            }
        }
    } else if (strcmp(mode_str, "vectors") == 0) {
        /* Emit deterministic JSON vectors (both BP-converged and OSD-fallback
         * shots across all 7 codes) for 0-shared-code pure-Python verification!
         */
        printf("{\n  \"schema\": \"qldpc-bposd-vectors-v1\",\n");
        printf("  \"int_llr_shift\": %d,\n", INT_LLR_SHIFT);
        printf("  \"max_iter\": %d,\n", max_iter);
        printf("  \"cs_lambda\": %d,\n", cs_lambda);
        printf("  \"vectors\": [\n");
        bool first = true;
        double p = 0.055;
        double llr0 = log((1.0 - p) / p);
        int64_t llr0_i64 = llround(llr0 * (double)INT_LLR_SCALE);
        for (int ci = 0; ci < NUM_CODES; ++ci) {
            const CSSCode *C = &codes[ci];
            int got_bp = 0, got_osd = 0;
            for (int sh = 0; sh < 500 && (got_bp < 2 || got_osd < 3); ++sh) {
                uint64_t rng = shot_seed(master_seed ^ 0xDEADBEEF01ULL, ci, 5, (uint64_t)sh);
                BitsN ex, ez;
                sample_indep_xz(&rng, C->n, p, &ex, &ez);
                BitsM sz;
                compute_syndrome(&C->hz, &ex, &sz);
                if (syndrome_is_zero(&sz)) continue;

                BitsN ex_bp, ex_0, ex_cs, piv_set;
                double post_x[MAX_N];
                int64_t post_xi[MAX_N];
                int it_x = 0;
                bool conv_x = run_minsum_bp(&C->hz, &sz, llr0, max_iter,
                                            ARITH_INT64_EXACT, &ex_bp,
                                            post_x, post_xi, &it_x);
                if (conv_x && got_bp >= 2) continue;
                if (!conv_x && got_osd >= 3) continue;
                bitsn_zero(&piv_set);
                if (conv_x) {
                    got_bp++;
                    ex_0 = ex_bp;
                    ex_cs = ex_bp;
                } else {
                    got_osd++;
                    int ord[MAX_N];
                    sort_columns_asc_i64(C->n, post_xi, ord);
                    if (run_osd_with_order(&C->hz, &sz, ord, cs_lambda, &ex_0, &ex_cs, &piv_set) != 0) {
                        return 4;
                    }
                }
                bool lx0 = has_logical_error(C->k, C->lz, &ex, &ex_0);
                bool lxcs = has_logical_error(C->k, C->lz, &ex, &ex_cs);

                char h_ex[128], h_sz[128], h_e0[128], h_ecs[128], h_piv[128];
                bitsn_to_hex(&ex, C->n, h_ex);
                bitsm_to_hex(&sz, C->L, h_sz);
                bitsn_to_hex(&ex_0, C->n, h_e0);
                bitsn_to_hex(&ex_cs, C->n, h_ecs);
                bitsn_to_hex(&piv_set, C->n, h_piv);

                if (!first) printf(",\n");
                first = false;
                printf("    {\"code\": \"%s\", \"shot\": %d, \"llr0_i64\": %" PRId64 ", "
                       "\"bp_conv\": %s, \"bp_iters\": %d, "
                       "\"e_x_hex\": \"%s\", \"s_z_hex\": \"%s\", "
                       "\"e_hat_osd0_hex\": \"%s\", \"e_hat_osdcs_hex\": \"%s\", "
                       "\"piv_set_hex\": \"%s\", "
                       "\"log_err_osd0\": %s, \"log_err_osdcs\": %s, "
                       "\"post_llr_i64\": [",
                       C->def.name, sh, llr0_i64,
                       conv_x ? "true" : "false", it_x,
                       h_ex, h_sz, h_e0, h_ecs, h_piv,
                       lx0 ? "true" : "false", lxcs ? "true" : "false");
                for (int v = 0; v < C->n; ++v) {
                    printf("%s%" PRId64, (v == 0 ? "" : ","), post_xi[v]);
                }
                printf("]}");
            }
        }
        printf("\n  ]\n}\n");
    }
    return 0;
}
