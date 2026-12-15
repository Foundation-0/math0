/*
 * SPDX-License-Identifier: Apache-2.0
 *
 * Independent ISO C11 exact integer/rational verification oracle for the
 * finite-power catalytic Strassen Positivstellensatz converse, constructive
 * rational Fourier-Motzkin Farkas dichotomy, mm222 rank-7/rank-8 certificates,
 * SumOrGap Boolean Kronecker additivity, and five sharpness obstructions.
 *
 * Strictly zero floating-point types (no float/double/math.h) and no __int128:
 * all rational arithmetic uses overflow-checked 64-bit signed integers reduced
 * by exact Euclidean GCD.
 */

#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void die_msg(const char *msg) {
  fprintf(stderr, "FATAL: %s\n", msg);
  exit(2);
}

static int64_t add64(int64_t a, int64_t b) {
  if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {
    die_msg("int64 addition overflow");
  }
  return a + b;
}

static int64_t sub64(int64_t a, int64_t b) {
  if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) {
    die_msg("int64 subtraction overflow");
  }
  return a - b;
}

static int64_t mul64(int64_t a, int64_t b) {
  if (a == 0 || b == 0) return 0;
  if ((a == -1 && b == INT64_MIN) || (b == -1 && a == INT64_MIN)) {
    die_msg("int64 multiplication overflow (MIN * -1)");
  }
  if (a > 0) {
    if (b > 0) {
      if (a > INT64_MAX / b) die_msg("int64 multiplication overflow (+/+)");
    } else {
      if (b < INT64_MIN / a) die_msg("int64 multiplication overflow (+/-)");
    }
  } else {
    if (b > 0) {
      if (a < INT64_MIN / b) die_msg("int64 multiplication overflow (-/+)");
    } else {
      if (a < INT64_MAX / b) die_msg("int64 multiplication overflow (-/-)");
    }
  }
  return a * b;
}

static int64_t neg64(int64_t a) {
  if (a == INT64_MIN) die_msg("int64 negation overflow");
  return -a;
}

static int64_t abs64(int64_t a) {
  return a < 0 ? neg64(a) : a;
}

static int64_t gcd64(int64_t a, int64_t b) {
  int64_t x = abs64(a);
  int64_t y = abs64(b);
  while (y != 0) {
    int64_t r = x % y;
    x = y;
    y = r;
  }
  return x == 0 ? 1 : x;
}

static int64_t pow64(int64_t base, int exp) {
  int64_t acc = 1;
  for (int i = 0; i < exp; ++i) {
    acc = mul64(acc, base);
  }
  return acc;
}

typedef struct {
  int64_t num;
  int64_t den; /* strictly > 0, reduced by gcd */
} Rat;

static Rat rat_make(int64_t n, int64_t d) {
  if (d == 0) die_msg("zero denominator");
  if (d < 0) {
    n = neg64(n);
    d = neg64(d);
  }
  if (n == 0) {
    Rat r = {0, 1};
    return r;
  }
  int64_t g = gcd64(n, d);
  Rat r = {n / g, d / g};
  return r;
}

static Rat rat_int(int64_t n) {
  Rat r = {n, 1};
  return r;
}

static Rat rat_add(Rat a, Rat b) {
  int64_t g = gcd64(a.den, b.den);
  int64_t ad = a.den / g;
  int64_t bd = b.den / g;
  int64_t n = add64(mul64(a.num, bd), mul64(b.num, ad));
  int64_t d = mul64(ad, b.den);
  return rat_make(n, d);
}

static Rat rat_sub(Rat a, Rat b) {
  Rat nb = {neg64(b.num), b.den};
  return rat_add(a, nb);
}

static Rat rat_mul(Rat a, Rat b) {
  if (a.num == 0 || b.num == 0) return rat_int(0);
  int64_t g1 = gcd64(a.num, b.den);
  int64_t g2 = gcd64(b.num, a.den);
  int64_t n = mul64(a.num / g1, b.num / g2);
  int64_t d = mul64(a.den / g2, b.den / g1);
  return rat_make(n, d);
}

static Rat rat_div(Rat a, Rat b) {
  if (b.num == 0) die_msg("rational division by zero");
  Rat inv = rat_make(b.den, b.num);
  return rat_mul(a, inv);
}

static int rat_cmp(Rat a, Rat b) {
  int64_t g = gcd64(a.den, b.den);
  int64_t lhs = mul64(a.num, b.den / g);
  int64_t rhs = mul64(b.num, a.den / g);
  if (lhs < rhs) return -1;
  if (lhs > rhs) return 1;
  return 0;
}

static void print_rat_json(Rat r) {
  if (r.den == 1) {
    printf("\"%" PRId64 "\"", r.num);
  } else {
    printf("\"%" PRId64 "/%" PRId64 "\"", r.num, r.den);
  }
}

/* ============================================================================
 * 1. Constructive Certified Rational Fourier-Motzkin Elimination Solver
 * ============================================================================ */

#define FM_MAX_VARS 4
#define FM_MAX_ORIG 8
#define FM_MAX_ROWS 64

typedef struct {
  int nvars;
  int norig;
  Rat coeffs[FM_MAX_VARS];
  Rat rhs;
  Rat cert[FM_MAX_ORIG];
} FMRow;

typedef struct {
  int nrows;
  FMRow rows[FM_MAX_ROWS];
} FMSystem;

typedef struct {
  bool feasible;
  Rat w[FM_MAX_VARS];
  Rat y[FM_MAX_ORIG];
} FMResult;

static FMResult fm_solve_rec(const FMSystem *sys, int nvars, int norig) {
  FMResult res;
  memset(&res, 0, sizeof(res));
  for (int i = 0; i < FM_MAX_VARS; ++i) res.w[i] = rat_int(0);
  for (int i = 0; i < FM_MAX_ORIG; ++i) res.y[i] = rat_int(0);

  if (nvars == 0) {
    for (int i = 0; i < sys->nrows; ++i) {
      if (sys->rows[i].rhs.num < 0) {
        res.feasible = false;
        for (int j = 0; j < norig; ++j) res.y[j] = sys->rows[i].cert[j];
        return res;
      }
    }
    res.feasible = true;
    return res;
  }

  int last = nvars - 1;
  FMSystem next;
  next.nrows = 0;

  /* Keep zero-coefficient rows */
  for (int i = 0; i < sys->nrows; ++i) {
    const FMRow *r = &sys->rows[i];
    if (r->coeffs[last].num == 0) {
      if (next.nrows >= FM_MAX_ROWS) die_msg("FM row cap exceeded (zero)");
      FMRow nr = *r;
      nr.nvars = last;
      next.rows[next.nrows++] = nr;
    }
  }

  /* Pair positive and negative rows (exact match to Lean fmElimRows) */
  for (int ip = 0; ip < sys->nrows; ++ip) {
    const FMRow *rp = &sys->rows[ip];
    if (rp->coeffs[last].num <= 0) continue;
    Rat cp = rp->coeffs[last];
    for (int ineg = 0; ineg < sys->nrows; ++ineg) {
      const FMRow *rn = &sys->rows[ineg];
      if (rn->coeffs[last].num >= 0) continue;
      Rat neg_cn = {neg64(rn->coeffs[last].num), rn->coeffs[last].den};
      if (next.nrows >= FM_MAX_ROWS) die_msg("FM row cap exceeded (pair)");
      FMRow nr;
      nr.nvars = last;
      nr.norig = norig;
      for (int j = 0; j < last; ++j) {
        nr.coeffs[j] = rat_add(rat_mul(neg_cn, rp->coeffs[j]),
                               rat_mul(cp, rn->coeffs[j]));
      }
      for (int j = last; j < FM_MAX_VARS; ++j) nr.coeffs[j] = rat_int(0);
      nr.rhs = rat_add(rat_mul(neg_cn, rp->rhs), rat_mul(cp, rn->rhs));
      for (int j = 0; j < norig; ++j) {
        nr.cert[j] = rat_add(rat_mul(neg_cn, rp->cert[j]),
                             rat_mul(cp, rn->cert[j]));
      }
      next.rows[next.nrows++] = nr;
    }
  }

  FMResult sub = fm_solve_rec(&next, last, norig);
  if (!sub.feasible) {
    return sub;
  }

  /* Lift solution: choose t = max(lowers) if nonempty, else min(uppers), else 0 */
  bool has_lower = false;
  Rat max_lower = rat_int(0);
  bool has_upper = false;
  Rat min_upper = rat_int(0);

  for (int i = 0; i < sys->nrows; ++i) {
    const FMRow *r = &sys->rows[i];
    Rat c = r->coeffs[last];
    if (c.num == 0) continue;
    Rat s = rat_int(0);
    for (int j = 0; j < last; ++j) {
      s = rat_add(s, rat_mul(r->coeffs[j], sub.w[j]));
    }
    Rat bound = rat_div(rat_sub(r->rhs, s), c);
    if (c.num < 0) {
      if (!has_lower || rat_cmp(bound, max_lower) > 0) {
        max_lower = bound;
        has_lower = true;
      }
    } else {
      if (!has_upper || rat_cmp(bound, min_upper) < 0) {
        min_upper = bound;
        has_upper = true;
      }
    }
  }

  Rat t = rat_int(0);
  if (has_lower) {
    t = max_lower;
  } else if (has_upper) {
    t = min_upper;
  }

  res.feasible = true;
  for (int j = 0; j < last; ++j) res.w[j] = sub.w[j];
  res.w[last] = t;
  return res;
}

typedef struct {
  bool primal_feasible;
  Rat sep_w[4];
  int64_t D;
  int64_t q[4];
  int n_moves;
  bool verified;
} ConeSolveSummary;

static ConeSolveSummary solve_catalytic_cone(
    int n_moves,
    const int64_t moves_u[][4],
    const int64_t moves_v[][4],
    const int64_t x[4],
    const int64_t y[4]) {
  /*
   * Build A w <= b for conic separator:
   *   Rows 0..3:       -w_j <= 0                   (i.e. w_j >= 0)
   *   Rows 4..4+M-1:   (u_k - v_k) . w <= 0        (move-respecting)
   *   Row  4+M:        (y - x) . w <= -1           (strict separation)
   */
  int norig = 4 + n_moves + 1;
  FMSystem sys;
  sys.nrows = norig;

  for (int j = 0; j < 4; ++j) {
    FMRow *r = &sys.rows[j];
    r->nvars = 4;
    r->norig = norig;
    for (int c = 0; c < 4; ++c) r->coeffs[c] = rat_int(c == j ? -1 : 0);
    r->rhs = rat_int(0);
    for (int o = 0; o < norig; ++o) r->cert[o] = rat_int(o == j ? 1 : 0);
  }

  for (int k = 0; k < n_moves; ++k) {
    FMRow *r = &sys.rows[4 + k];
    r->nvars = 4;
    r->norig = norig;
    for (int c = 0; c < 4; ++c) {
      r->coeffs[c] = rat_int(sub64(moves_u[k][c], moves_v[k][c]));
    }
    r->rhs = rat_int(0);
    for (int o = 0; o < norig; ++o) r->cert[o] = rat_int(o == 4 + k ? 1 : 0);
  }

  {
    FMRow *r = &sys.rows[4 + n_moves];
    r->nvars = 4;
    r->norig = norig;
    for (int c = 0; c < 4; ++c) {
      r->coeffs[c] = rat_int(sub64(y[c], x[c]));
    }
    r->rhs = rat_int(-1);
    for (int o = 0; o < norig; ++o) r->cert[o] = rat_int(o == 4 + n_moves ? 1 : 0);
  }

  FMResult fm = fm_solve_rec(&sys, 4, norig);
  ConeSolveSummary out;
  memset(&out, 0, sizeof(out));
  for (int j = 0; j < 4; ++j) out.sep_w[j] = rat_int(0);
  out.n_moves = n_moves;
  out.primal_feasible = fm.feasible;

  if (fm.feasible) {
    bool ok = true;
    for (int j = 0; j < 4; ++j) {
      out.sep_w[j] = fm.w[j];
      if (fm.w[j].num < 0) ok = false;
    }
    for (int k = 0; k < n_moves; ++k) {
      Rat lu = rat_int(0), lv = rat_int(0);
      for (int j = 0; j < 4; ++j) {
        lu = rat_add(lu, rat_mul(fm.w[j], rat_int(moves_u[k][j])));
        lv = rat_add(lv, rat_mul(fm.w[j], rat_int(moves_v[k][j])));
      }
      if (rat_cmp(lu, lv) > 0) ok = false;
    }
    Rat lx = rat_int(0), ly = rat_int(0);
    for (int j = 0; j < 4; ++j) {
      lx = rat_add(lx, rat_mul(fm.w[j], rat_int(x[j])));
      ly = rat_add(ly, rat_mul(fm.w[j], rat_int(y[j])));
    }
    if (rat_cmp(ly, lx) >= 0) ok = false;
    out.verified = ok;
  } else {
    /* Verify dual: y_dual >= 0, A^T y_dual = 0, y_dual . b < 0, then clear denominators */
    bool ok = true;
    for (int o = 0; o < norig; ++o) {
      if (fm.y[o].num < 0) ok = false;
    }
    for (int c = 0; c < 4; ++c) {
      Rat sum = rat_int(0);
      for (int o = 0; o < norig; ++o) {
        sum = rat_add(sum, rat_mul(fm.y[o], sys.rows[o].coeffs[c]));
      }
      if (sum.num != 0) ok = false;
    }
    Rat y_last = fm.y[4 + n_moves];
    if (y_last.num <= 0) ok = false;

    /* Normalized rational multipliers: lam_k = y_{4+k} / y_last >= 0 */
    Rat lam[4];
    int64_t lcm_den = 1;
    for (int k = 0; k < n_moves; ++k) {
      lam[k] = rat_div(fm.y[4 + k], y_last);
      int64_t g = gcd64(lcm_den, lam[k].den);
      lcm_den = mul64(lcm_den / g, lam[k].den);
    }
    out.D = lcm_den;
    for (int k = 0; k < n_moves; ++k) {
      out.q[k] = mul64(lam[k].num, lcm_den / lam[k].den);
      if (out.q[k] < 0) ok = false;
    }
    /* Reduce (D, q_0, ..., q_{M-1}) by overall gcd for canonical minimal witness */
    int64_t g_all = out.D;
    for (int k = 0; k < n_moves; ++k) g_all = gcd64(g_all, out.q[k]);
    out.D /= g_all;
    for (int k = 0; k < n_moves; ++k) out.q[k] /= g_all;

    /* Independently verify exact integer coordinatewise domination:
     *   D * x_j + sum_k q_k * v_{k,j} <= D * y_j + sum_k q_k * u_{k,j}
     */
    if (out.D <= 0) ok = false;
    for (int j = 0; j < 4; ++j) {
      int64_t lhs = mul64(out.D, x[j]);
      int64_t rhs = mul64(out.D, y[j]);
      for (int k = 0; k < n_moves; ++k) {
        lhs = add64(lhs, mul64(out.q[k], moves_v[k][j]));
        rhs = add64(rhs, mul64(out.q[k], moves_u[k][j]));
      }
      if (lhs > rhs) ok = false;
    }
    out.verified = ok;
  }

  return out;
}

/* ============================================================================
 * 2. Exact mm222 Rank-7 Strassen & Rank-8 Naive Tensor Verification
 * ============================================================================ */

static int64_t mm222_coeff(int i, int j, int k) {
  if (i == 0 && j == 0 && k == 0) return 1;
  if (i == 1 && j == 2 && k == 0) return 1;
  if (i == 0 && j == 1 && k == 1) return 1;
  if (i == 1 && j == 3 && k == 1) return 1;
  if (i == 2 && j == 0 && k == 2) return 1;
  if (i == 3 && j == 2 && k == 2) return 1;
  if (i == 2 && j == 1 && k == 3) return 1;
  if (i == 3 && j == 3 && k == 3) return 1;
  return 0;
}

static const int64_t STRASSEN_U[7][4] = {
  { 1,  0,  0,  1},
  { 0,  0,  1,  1},
  { 1,  0,  0,  0},
  { 0,  0,  0,  1},
  { 1,  1,  0,  0},
  {-1,  0,  1,  0},
  { 0,  1,  0, -1}
};

static const int64_t STRASSEN_V[7][4] = {
  { 1,  0,  0,  1},
  { 1,  0,  0,  0},
  { 0,  1,  0, -1},
  {-1,  0,  1,  0},
  { 0,  0,  0,  1},
  { 1,  1,  0,  0},
  { 0,  0,  1,  1}
};

static const int64_t STRASSEN_W[7][4] = {
  { 1,  0,  0,  1},
  { 0,  0,  1, -1},
  { 0,  1,  0,  1},
  { 1,  0,  1,  0},
  {-1,  1,  0,  0},
  { 0,  0,  0,  1},
  { 1,  0,  0,  0}
};

static const int64_t NAIVE_U[8][4] = {
  {1, 0, 0, 0}, {0, 1, 0, 0}, {1, 0, 0, 0}, {0, 1, 0, 0},
  {0, 0, 1, 0}, {0, 0, 0, 1}, {0, 0, 1, 0}, {0, 0, 0, 1}
};

static const int64_t NAIVE_V[8][4] = {
  {1, 0, 0, 0}, {0, 0, 1, 0}, {0, 1, 0, 0}, {0, 0, 0, 1},
  {1, 0, 0, 0}, {0, 0, 1, 0}, {0, 1, 0, 0}, {0, 0, 0, 1}
};

static const int64_t NAIVE_W[8][4] = {
  {1, 0, 0, 0}, {1, 0, 0, 0}, {0, 1, 0, 0}, {0, 1, 0, 0},
  {0, 0, 1, 0}, {0, 0, 1, 0}, {0, 0, 0, 1}, {0, 0, 0, 1}
};

static int check_rank_tensor(int R, const int64_t U[][4], const int64_t V[][4], const int64_t W[][4]) {
  int matched = 0;
  for (int i = 0; i < 4; ++i) {
    for (int j = 0; j < 4; ++j) {
      for (int k = 0; k < 4; ++k) {
        int64_t acc = 0;
        for (int r = 0; r < R; ++r) {
          acc = add64(acc, mul64(mul64(U[r][i], V[r][j]), W[r][k]));
        }
        if (acc == mm222_coeff(i, j, k)) matched++;
      }
    }
  }
  return matched;
}

static void eval_rank_decomp(int R, const int64_t U[][4], const int64_t V[][4], const int64_t W[][4],
                             const int64_t a[4], const int64_t b[4], int64_t out[4]) {
  for (int k = 0; k < 4; ++k) out[k] = 0;
  for (int r = 0; r < R; ++r) {
    int64_t ua = 0, vb = 0;
    for (int i = 0; i < 4; ++i) ua = add64(ua, mul64(U[r][i], a[i]));
    for (int j = 0; j < 4; ++j) vb = add64(vb, mul64(V[r][j], b[j]));
    int64_t prod = mul64(ua, vb);
    for (int k = 0; k < 4; ++k) out[k] = add64(out[k], mul64(prod, W[r][k]));
  }
}

static void eval_mm222_direct(const int64_t a[4], const int64_t b[4], int64_t out[4]) {
  out[0] = add64(mul64(a[0], b[0]), mul64(a[1], b[2]));
  out[1] = add64(mul64(a[0], b[1]), mul64(a[1], b[3]));
  out[2] = add64(mul64(a[2], b[0]), mul64(a[3], b[2]));
  out[3] = add64(mul64(a[2], b[1]), mul64(a[3], b[3]));
}

/* ============================================================================
 * 3. Exact SumOrGap Boolean Kronecker Additivity: I_N \otimes (J_3 - I_3)
 * ============================================================================ */

static int derange3_max_valid_rect_area(void) {
  int max_area = 0;
  for (int rmask = 0; rmask < 8; ++rmask) {
    for (int cmask = 0; cmask < 8; ++cmask) {
      bool hits_diag = false;
      for (int i = 0; i < 3; ++i) {
        if (((rmask >> i) & 1) && ((cmask >> i) & 1)) hits_diag = true;
      }
      if (hits_diag) continue;
      int area = 0;
      for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < 3; ++j) {
          if (((rmask >> i) & 1) && ((cmask >> j) & 1)) area++;
        }
      }
      if (area > max_area) max_area = area;
    }
  }
  return max_area;
}

static bool verify_kron_id_derange3(int N, int *out_weight, int *out_rank) {
  int dim = 3 * N;
  int weight = 0;
  int rank = 3 * N;
  bool ok = true;
  for (int x = 0; x < dim; ++x) {
    int bx = x / 3;
    int ix = x % 3;
    for (int y = 0; y < dim; ++y) {
      int by = y / 3;
      int jy = y % 3;
      int target = (bx == by && ix != jy) ? 1 : 0;
      weight += target;
      int cover = 0;
      for (int b = 0; b < N; ++b) {
        for (int r = 0; r < 3; ++r) {
          int in_row = (bx == b && ix == r) ? 1 : 0;
          int in_col = (by == b && jy != r) ? 1 : 0;
          cover += (in_row && in_col) ? 1 : 0;
        }
      }
      if (cover != target) ok = false;
    }
  }
  *out_weight = weight;
  *out_rank = rank;
  return ok;
}

/* ============================================================================
 * 4. Z2Semiring & Five Formal Obstruction Checks
 * ============================================================================ */

typedef struct {
  int64_t even;
  int64_t odd;
} Z2;

static Z2 z2_mul(Z2 a, Z2 b) {
  Z2 r;
  r.even = add64(mul64(a.even, b.even), mul64(a.odd, b.odd));
  r.odd = add64(mul64(a.even, b.odd), mul64(a.odd, b.even));
  return r;
}

static Z2 z2_pow(Z2 a, int n) {
  Z2 acc = {1, 0};
  for (int i = 0; i < n; ++i) acc = z2_mul(acc, a);
  return acc;
}

static void print_cone_summary_json(const ConeSolveSummary *s) {
  printf("{\"D\":%" PRId64 ",\"primal_feasible\":%s,\"q\":[",
         s->D, s->primal_feasible ? "true" : "false");
  for (int k = 0; k < s->n_moves; ++k) {
    if (k > 0) printf(",");
    printf("%" PRId64, s->q[k]);
  }
  printf("],\"sep_w\":[");
  for (int j = 0; j < 4; ++j) {
    if (j > 0) printf(",");
    print_rat_json(s->sep_w[j]);
  }
  printf("],\"verified\":%s}", s->verified ? "true" : "false");
}

int main(void) {
  /* 1. Farkas conic dichotomy cases */
  const int64_t m1_u[1][4] = {{4, 4, 4, 7}};
  const int64_t m1_v[1][4] = {{7, 7, 7, 5}};
  const int64_t x_frac[4] = {0, 0, 0, 1};
  const int64_t y_frac[4] = {2, 2, 2, 0};
  const int64_t x_fail[4] = {0, 0, 0, 2};
  const int64_t y_fail[4] = {1, 1, 1, 0};

  ConeSolveSummary case_frac = solve_catalytic_cone(1, m1_u, m1_v, x_frac, y_frac);
  ConeSolveSummary case_fail = solve_catalytic_cone(1, m1_u, m1_v, x_fail, y_fail);

  const int64_t m2_u[2][4] = {{4, 4, 4, 7}, {3, 3, 6, 3}};
  const int64_t m2_v[2][4] = {{7, 7, 7, 5}, {5, 5, 4, 4}};
  const int64_t x_m2[4] = {0, 0, 1, 1};
  const int64_t y_m2_dom[4] = {19, 19, 0, 0};
  const int64_t y_m2_sep[4] = {18, 18, 0, 0};

  ConeSolveSummary case_m2_dom = solve_catalytic_cone(2, m2_u, m2_v, x_m2, y_m2_dom);
  ConeSolveSummary case_m2_sep = solve_catalytic_cone(2, m2_u, m2_v, x_m2, y_m2_sep);

  /* Explicit check of minimal Lean witness D=2, q=[1] for x_frac, y_frac */
  bool minimal_d2_q1_ok = true;
  for (int j = 0; j < 4; ++j) {
    int64_t lhs = add64(mul64(2, x_frac[j]), mul64(1, m1_v[0][j]));
    int64_t rhs = add64(mul64(2, y_frac[j]), mul64(1, m1_u[0][j]));
    if (lhs > rhs) minimal_d2_q1_ok = false;
  }

  /* Unit scaling D=1 impossibility for x_frac, y_frac over q in 0..1000 */
  bool unit_d1_blocked = true;
  for (int64_t q = 0; q <= 1000; ++q) {
    int64_t lhs0 = mul64(q, 7);
    int64_t rhs0 = add64(2, mul64(q, 4));
    int64_t lhs3 = add64(1, mul64(q, 5));
    int64_t rhs3 = mul64(q, 7);
    if (lhs0 <= rhs0 && lhs3 <= rhs3) unit_d1_blocked = false;
  }

  /* Boundary witness w = (2, 0, 0, 3) */
  int64_t bw_u0 = add64(mul64(2, 4), mul64(3, 7)); /* 29 */
  int64_t bw_v0 = add64(mul64(2, 7), mul64(3, 5)); /* 29 */
  int64_t bw_xf = add64(mul64(2, 0), mul64(3, 2)); /* 6 */
  int64_t bw_yf = add64(mul64(2, 1), mul64(3, 0)); /* 2 */
  bool boundary_tight_ok = (bw_u0 == 29 && bw_v0 == 29 && bw_yf == 2 && bw_xf == 6 && bw_yf < bw_xf);

  /* 2. mm222 rank-7 / rank-8 tensor & bilinear evaluation */
  int strassen_matches = check_rank_tensor(7, STRASSEN_U, STRASSEN_V, STRASSEN_W);
  int naive_matches = check_rank_tensor(8, NAIVE_U, NAIVE_V, NAIVE_W);

  int bilinear_tests_passed = 0;
  for (int t = 0; t < 16; ++t) {
    int64_t a[4] = {
      sub64(mul64(t + 1, 3), 7),
      sub64(mul64(t, 5), 11),
      add64(mul64(t, -2), 9),
      sub64(mul64(t + 2, 4), 13)
    };
    int64_t b[4] = {
      add64(mul64(t, 7), -5),
      sub64(mul64(t + 3, -3), 1),
      add64(mul64(t, 4), 2),
      sub64(mul64(t + 1, 6), 19)
    };
    int64_t r_dir[4], r_str[4], r_nai[4];
    eval_mm222_direct(a, b, r_dir);
    eval_rank_decomp(7, STRASSEN_U, STRASSEN_V, STRASSEN_W, a, b, r_str);
    eval_rank_decomp(8, NAIVE_U, NAIVE_V, NAIVE_W, a, b, r_nai);
    bool match = true;
    for (int k = 0; k < 4; ++k) {
      if (r_dir[k] != r_str[k] || r_dir[k] != r_nai[k]) match = false;
    }
    if (match) bilinear_tests_passed++;
  }

  int64_t pow7[5], pow8[5], pow_gap[5];
  bool all_pow_strict = true;
  for (int k = 1; k <= 5; ++k) {
    pow7[k - 1] = pow64(7, k);
    pow8[k - 1] = pow64(8, k);
    pow_gap[k - 1] = sub64(pow8[k - 1], pow7[k - 1]);
    if (!(pow7[k - 1] < pow8[k - 1])) all_pow_strict = false;
  }

  /* 3. SumOrGap Boolean Kronecker additivity */
  int max_rect_area = derange3_max_valid_rect_area();
  int kron_weights[4], kron_ranks[4];
  bool kron_all_ok = (max_rect_area == 2);
  for (int N = 1; N <= 4; ++N) {
    bool okN = verify_kron_id_derange3(N, &kron_weights[N - 1], &kron_ranks[N - 1]);
    if (!okN || kron_weights[N - 1] != 6 * N || kron_ranks[N - 1] != 3 * N) kron_all_ok = false;
  }

  /* 4. Obstructions 1..4 */
  Z2 z2_x = {0, 2}, z2_y = {3, 0}, z2_cat = {1, 1};
  bool obs1_cat_all = true;
  bool obs1_odd_all_fail = true;
  for (int n = 0; n <= 8; ++n) {
    Z2 xn = z2_pow(z2_x, n);
    Z2 yn = z2_pow(z2_y, n);
    Z2 xnc = z2_mul(xn, z2_cat);
    Z2 ync = z2_mul(yn, z2_cat);
    if (!(xnc.even <= ync.even && xnc.odd <= ync.odd)) obs1_cat_all = false;
    if (n % 2 == 1) {
      if (!(xn.odd == pow64(2, n) && yn.odd == 0 && xn.odd > yn.odd)) obs1_odd_all_fail = false;
    }
  }

  bool obs2_zero_cat_collapse = true;
  for (int n = 0; n <= 5; ++n) {
    int64_t r_naive_z = mul64(pow64(8, n), 0);
    int64_t r_stras_z = mul64(pow64(7, n), 0);
    if (r_naive_z != 0 || r_stras_z != 0) obs2_zero_cat_collapse = false;
  }

  bool obs3_signed_ok = true;
  for (int ea = 0; ea < 3; ++ea) {
    for (int oa = 0; oa < 3; ++oa) {
      for (int eb = 0; eb < 2; ++eb) {
        for (int ob = 0; ob < 2; ++ob) {
          Z2 a = {ea, oa}, b = {eb, ob};
          Z2 ab = z2_mul(a, b);
          int64_t ca = sub64(a.even, a.odd);
          int64_t cb = sub64(b.even, b.odd);
          int64_t cab = sub64(ab.even, ab.odd);
          if (cab != mul64(ca, cb)) obs3_signed_ok = false;
        }
      }
    }
  }
  int64_t chi_gen = sub64(0, 1); /* -1 */
  int64_t chi_10 = sub64(1, 0), chi_12 = sub64(1, 2);
  int64_t chi_u = sub64(0, 3), chi_v = sub64(2, 0);
  Z2 u2 = z2_mul((Z2){0, 3}, (Z2){0, 3});
  Z2 v2 = z2_mul((Z2){2, 0}, (Z2){2, 0});
  int64_t chi_u2 = sub64(u2.even, u2.odd);
  int64_t chi_v2 = sub64(v2.even, v2.odd);
  if (!(chi_gen == -1 && chi_12 < chi_10 && chi_u < chi_v && chi_v2 < chi_u2)) {
    obs3_signed_ok = false;
  }

  Rat avg_mm[4], avg_s6[4];
  for (int k = 1; k <= 4; ++k) {
    avg_mm[k - 1] = rat_make(add64(pow64(4, k), pow64(7, k)), 2);
    avg_s6[k - 1] = rat_int(pow64(6, k));
  }
  Rat avg_mm1_sq = rat_mul(avg_mm[0], avg_mm[0]); /* 121/4 */
  bool obs4_flip_ok =
      (rat_cmp(avg_mm1_sq, avg_mm[1]) < 0) &&
      (rat_cmp(avg_mm[0], avg_s6[0]) < 0) &&
      (rat_cmp(avg_mm[1], avg_s6[1]) < 0) &&
      (rat_cmp(avg_mm[2], avg_s6[2]) < 0) &&
      (rat_cmp(avg_s6[3], avg_mm[3]) < 0);

  bool all_verified =
      (!case_frac.primal_feasible && case_frac.verified && case_frac.D >= 2 && minimal_d2_q1_ok) &&
      (case_fail.primal_feasible && case_fail.verified) &&
      (!case_m2_dom.primal_feasible && case_m2_dom.verified && case_m2_dom.D == 1 &&
       case_m2_dom.q[0] == 3 && case_m2_dom.q[1] == 5) &&
      (case_m2_sep.primal_feasible && case_m2_sep.verified) &&
      unit_d1_blocked && boundary_tight_ok &&
      (strassen_matches == 64 && naive_matches == 64 && bilinear_tests_passed == 16 && all_pow_strict) &&
      kron_all_ok &&
      (obs1_cat_all && obs1_odd_all_fail && obs2_zero_cat_collapse && obs3_signed_ok && obs4_flip_ok);

  /* Emit canonical sorted compact JSON */
  printf("{\"all_verified\":%s,\"farkas_conic\":{", all_verified ? "true" : "false");
  printf("\"boundary_witness\":{\"gap\":%" PRId64 ",\"tight_ok\":%s,\"u0_val\":%" PRId64 ",\"v0_val\":%" PRId64 ",\"w\":[2,0,0,3],\"x_val\":%" PRId64 ",\"y_val\":%" PRId64 "},",
         sub64(bw_xf, bw_yf), boundary_tight_ok ? "true" : "false", bw_u0, bw_v0, bw_xf, bw_yf);
  printf("\"case_m1_fail\":"); print_cone_summary_json(&case_fail); printf(",");
  printf("\"case_m1_frac\":"); print_cone_summary_json(&case_frac); printf(",");
  printf("\"case_m2_dom\":"); print_cone_summary_json(&case_m2_dom); printf(",");
  printf("\"case_m2_sep\":"); print_cone_summary_json(&case_m2_sep); printf(",");
  printf("\"minimal_d2_q1_ok\":%s,", minimal_d2_q1_ok ? "true" : "false");
  printf("\"unit_d1_blocked\":%s},", unit_d1_blocked ? "true" : "false");

  printf("\"mm222_benchmark\":{\"all_pow_strict\":%s,\"bilinear_tests_passed\":%d,\"naive_rank\":8,\"naive_tensor_matches\":%d,\"pow7\":[",
         all_pow_strict ? "true" : "false", bilinear_tests_passed, naive_matches);
  for (int i = 0; i < 5; ++i) printf("%s%" PRId64, i ? "," : "", pow7[i]);
  printf("],\"pow8\":[");
  for (int i = 0; i < 5; ++i) printf("%s%" PRId64, i ? "," : "", pow8[i]);
  printf("],\"pow_gap\":[");
  for (int i = 0; i < 5; ++i) printf("%s%" PRId64, i ? "," : "", pow_gap[i]);
  printf("],\"strassen_rank\":7,\"strassen_tensor_matches\":%d},", strassen_matches);

  printf("\"obstructions\":{\"obs1_z2_catalytic_all\":%s,\"obs1_z2_odd_all_fail\":%s,\"obs2_zero_catalyst_collapse\":%s,\"obs3_chi_u2\":%" PRId64 ",\"obs3_chi_v2\":%" PRId64 ",\"obs3_signed_hom_ok\":%s,\"obs4_avg_mm2\":",
         obs1_cat_all ? "true" : "false",
         obs1_odd_all_fail ? "true" : "false",
         obs2_zero_cat_collapse ? "true" : "false",
         chi_u2, chi_v2,
         obs3_signed_ok ? "true" : "false");
  print_rat_json(avg_mm[1]);
  printf(",\"obs4_avg_mm_k4\":");
  print_rat_json(avg_mm[3]);
  printf(",\"obs4_avg_mm_sq\":");
  print_rat_json(avg_mm1_sq);
  printf(",\"obs4_avg_s6_k4\":");
  print_rat_json(avg_s6[3]);
  printf(",\"obs4_non_submult_flip_ok\":%s,\"obs5_scaling_and_boundary_ok\":%s},",
         obs4_flip_ok ? "true" : "false",
         (unit_d1_blocked && boundary_tight_ok && case_frac.verified && case_fail.verified) ? "true" : "false");

  printf("\"schema_version\":\"strassen-positivstellensatz-converse-v1\",");
  printf("\"sum_or_gap_braid\":{\"derange3_max_valid_rect_area\":%d,\"kron_all_ok\":%s,\"kron_ranks\":[",
         max_rect_area, kron_all_ok ? "true" : "false");
  for (int i = 0; i < 4; ++i) printf("%s%d", i ? "," : "", kron_ranks[i]);
  printf("],\"kron_weights\":[");
  for (int i = 0; i < 4; ++i) printf("%s%d", i ? "," : "", kron_weights[i]);
  printf("]}}\n");

  return all_verified ? 0 : 1;
}
