# Sharp Phase Transition, Uniqueness, and Forced-Clique m-Point Cutoff for Obtuse Spherical SDPs

This document proves three exact results for obtuse spherical codes of size `N = d + k` in `R^d` (`d >= 2`, `1 <= k <= d`, pairwise inner products in `[-1, 0]`).

The core algebraic proofs on finite rational tables, cleared tail polynomials, conditional rigidity structures, and clique-cutoff recurrences are formalized in pure-`Init` Lean `v4.36.0` (`193` authored theorems, `196` named entries in `VerifyAxioms.lean`, `1,153` environment constants audited recursively in `CheckSignatures.lean`, with `1,146` fresh-replay-eligible constants) and checked in `verify_f0a_oracle.py`.

## 1. Setup and Exact Definitions

Let `d >= 2` and `1 <= k <= d` be integers. Set `N = d + k`, `r = d/k`, `h = k/d = 1/r`, `s = r - 1 = (d - k)/k`, `a = -1/r = -h`, and `b = (k - 1)(r + 1)`. The Welch frame-potential floor is `W = N^2 / d`.

For any obtuse spherical code `C` of size `N` on `S^{d-1}`, the frame potential satisfies `FP(C) = sum_{u,v in C} <u, v>^2 >= W`, with equality if and only if `C` is a tight frame (`sum_{u in C} u u^T = (N/d) I_d`). An attaining orthogonal decomposition into `k` regular simplices whose dimensions partition `d` exists if and only if `k | d`. Writing `d = q k + rho` with `0 <= rho < k`, the balanced partition into `rho` blocks of dimension `q + 1` and `k - rho` blocks of dimension `q` minimizes the block potential with exact gap

```text
Delta_LP(d, k) = rho (k - rho) / (d q (q + 1)).
```

### 1.1 Fixed-N Pair Linear Program `F_2(d, k)`

The Delsarte pair linear program minimizes `N (1 + int_{[-1, 0]} t^2 dnu(t))` over nonnegative Borel measures `nu` on `[-1, 0]` with total mass `int dnu = N - 1` and Schoenberg constraints `1 + int P_j^{(d)}(t) dnu(t) >= 0` for all `j >= 1`. Here `P_j^{(D)}` is the normalized Gegenbauer polynomial on `S^{D-1}` (`P_j^{(D)}(1) = 1`), defined by the Chebyshev recurrence for `D = 2` and for `D >= 3` by

```text
(n + D - 2) P_{n+1}^{(D)}(t) = (2n + D - 2) t P_n^{(D)}(t) - n P_{n-1}^{(D)}(t).
```

Closed forms for low degrees are `P_0^{(D)}(t) = 1`, `P_1^{(D)}(t) = t`, `P_2^{(D)}(t) = (D t^2 - 1)/(D - 1)`, and `P_3^{(D)}(t) = ((D + 2) t^3 - 3 t)/(D - 1)`.

### 1.2 Fixed-N 3-Point Cohn-Woo SDP `F_3(d, k)`

Following Bachoc and Vallentin (2008) and Cohn and Woo (2012, Theorem 6), define the Gram-rank support set `K_3^{(d)}` of triples `(u, v, w) in ([-1, 0] union {1})^3` whose `3 x 3` Gram matrix `G(u, v, w)` is positive semidefinite of rank at most `d`. For `d >= 3`, this condition is

```text
det G(u, v, w) = 1 + 2 u v w - u^2 - v^2 - w^2 >= 0.
```

For `d = 2`, three unit vectors in `R^2` require Gram rank at most `2`, so `K_3^{(2)}` imposes `det G = 0`, equivalently `(w - u v)^2 = (1 - u^2)(1 - v^2)`. This planar condition excludes rank-3 atoms such as `(0, 0, 0)` where `det G = 1`.

A feasible fixed-`N` triple measure `T` is a symmetric nonnegative Borel measure on `K_3^{(d)}` of total mass `N^2` whose 1-coordinate marginal `nu_1(dt) = (1/N) int T(dt, du, dv)` satisfies `nu_1({1}) = 1` and `supp(nu_1) subset [-1, 0] union {1}`, together with two further requirements satisfied by every actual `N`-point code's triple distribution `(1/N) sum_{x,y,z in C} delta_{(<x,y>,<x,z>,<y,z>)}`:

1. **Repeated-point collision identities:** `T(1, 1, 1) = 1` and permutation-symmetric slice consistency `T(1, dt, ds) = delta_{t=s} nu_1(dt)`. Equivalently, on `{u = 1}`, `T` is supported on the diagonal `t = s` with marginal `nu_1`, and symmetrically on `{v = 1}` and `{w = 1}`. On `K_3^{(d)}` with degree-0 PSD, `T(1, 1, 1) = 1` already implies slice consistency via the zero-norm test function `1_{{1}} - 1/N`. Retaining slice consistency explicitly keeps the Gram-free degree-3 obstruction valid without assuming Gram support.
2. **Rooted harmonic positivity:** For `d >= 3`, every rooted harmonic kernel `S_j^{(d)}(T)` on `S^{d-2}` (projected dimension `D = d - 1`, `j >= 0`) is positive semidefinite. For `d = 2`, the stabilizer is `O(1) = {-1, 1}` on `S^0`, which has only the trivial representation (`j = 0`, kernel `S_0^{(2)}(u, v, t) = 1`) and the sign representation (`j = 1`, kernel `S_1^{(2)}(u, v, t) = t - u v`), with no `j >= 2` constraints.

The infimum of `N int t^2 dnu_1(t)` over all feasible triple measures `T` is `F_3(d, k)`. Both extra conditions are necessary. Without repeated-point collision constraints, the i.i.d. 3-draw mixture of `p = (d - k)/(d + k)` uniform basis and `2k/(d + k)` cross-polytope (scaled by `N^2`) achieves `W` for every `d >= 3, 1 <= k <= d`, with diagonal collision mass `T(1, 1, 1) = 1 + k(d - k)/(2 d^2) > 1` strictly for every `1 <= k < d` (`10/9` at `(3, 2)` and `(3, 1)`, whereas `k = d` gives `p = 0` and `T(1, 1, 1) = 1`, recovering the cross-polytope).

Without planar `det G = 0` at `d = 2, N = 3`, mass `1` on `(1, 1, 1)`, `2` on each permutation of `(1, 0, 0)`, and `2` on `(0, 0, 0)` achieves objective `3 < W = 9/2`.

## 2. Theorem 1: Universal Pair-LP Welch Attainment

**Theorem 1.** For every `d >= 2` and `1 <= k <= d`, `F_2(d, k) = W = (d + k)^2 / d`. Over all orthogonal decompositions of `R^d` into `k` positive-dimension regular-simplex blocks, the exact integrality gap is `Delta_LP(d, k) = rho (k - rho) / (d q (q + 1))`, which is strictly positive if and only if `k` does not divide `d`.

**Proof.** For any feasible pair measure `nu`, the degree-2 Schoenberg constraint gives the Welch lower bound:

```text
0 <= 1 + int P_2^{(d)}(t) dnu(t) = (d (1 + int t^2 dnu(t)) - N) / (d - 1),
```

so `N (1 + int t^2 dnu(t)) >= N^2 / d = W`. To match `W`, set `theta = (k - 1)/(d - 1)` and define the convex mixture

```text
nu* = (1 - theta) nu_simplex + theta nu_cross,
```

where `nu_simplex = d delta_{-1/d}` is the off-diagonal pair measure of a regular `d`-simplex and `nu_cross = delta_{-1} + (2d - 2) delta_0` is the off-diagonal pair measure of the cross-polytope.

1. **Weights and support:** Since `1 <= k <= d` and `d >= 2`, both `theta` and `1 - theta` lie in `[0, 1]`, and every atom of `nu*` lies in `{-1, -1/d, 0} subset [-1, 0]` (`theta_mem_unit`, `mixPair_obtuse`).
2. **Total mass:** `nu*([-1, 0]) = (1 - theta) d + theta (2d - 1) = d + k - 1 = N - 1` (`mixPair_mass`).
3. **Schoenberg positivity:** Both `nu_simplex` and `nu_cross` arise from spherical codes on `S^{d-1}`, so both satisfy `1 + int P_j^{(d)} dnu >= 0` for all `j >= 1`. Any nonnegative linear functional satisfied by both constituents is inherited by the convex combination (`convex_inheritance`, `mixPair_inherits`).
4. **Welch attainment:** Since `int t^2 dnu_simplex = 1/d` and `int t^2 dnu_cross = 1`, we obtain `1 + int t^2 dnu* = (d + k)/d`, giving `N (1 + int t^2 dnu*) = N^2 / d = W` (`mixPair_second_moment`, `mixPair_attains_welch`). At `(3, 2)`, `theta = 1/2` recovers `(1/2) delta_{-1} + (3/2) delta_{-1/3} + 2 delta_0` (`mixPair_three_two`), closing section 7 of `Foundation-0/math0` PR #353.
5. **Block-partition optimality:** By the discrete convexity tangent bound `(n - q)(n - q - 1) >= 0` for all integers `n >= 1`, every partition of `d` into `k` positive block dimensions has potential at least `W + Delta_LP(d, k)` (`balanced_is_optimal`), attained by the balanced partition (`balanced_is_attained`), and `Delta_LP(d, k) > 0` if and only if `k` does not divide `d` (`deltaLP_formula`, `deltaLP_pos_iff_not_dvd`). QED.

## 3. Theorem 2: Sharp 3-Point SDP Phase Transition and Uniqueness

**Theorem 2.** Let `d >= 2` and `1 <= k <= d`.

1. **Phase transition:** `F_3(d, k) = W` if and only if `2k <= d` or `k = d`.
2. **Uniqueness:** Whenever `F_3(d, k) = W`, the attaining triple measure `T*` is unique. Its symmetric orbit masses on `{1, a, 0}^3` (with `a = -1/r` and `b = (k - 1)(r + 1)`) are

```text
T*(1,1,1) = 1,          T*(1,a,a) = r,         T*(1,0,0) = b,
T*(a,a,a) = r (r - 1),  T*(a,0,0) = r b,       T*(0,0,0) = b (b - 1 - r),
```

with all other triple types carrying weight `0`. Total ordered mass equals `1 + 3r + 3b + r(r - 1) + 3rb + b(b - 1 - r) = (1 + r + b)^2 = N^2`. When `k = d` (`r = 1`), `T*(a, a, a) = 0` gives the cross-polytope. When `k = 1` (`b = 0`), `T*` gives the regular `d`-simplex.
3. **Obstruction for `d/2 < k < d`:** In this regime (`1 < r < 2`, `0 < s < 1`, `1/2 < h < 1`), any Welch-attaining 3-point measure satisfying the repeated-point collision identities must assign positive mass `r(r - 1) > 0` to `(-h, -h, -h)`, causing two independent violations:
   - **Gram-support violation:** `det G(-h, -h, -h) = (1 - 2h)(1 + h)^2 < 0` (at `(3, 2)`, `-25/27`).
   - **Rooted degree-3 harmonic violation (no Gram-support assumption):** Even without restricting triples to `K_3^{(d)}`, repeated-point consistency forces the rooted degree-3 diagonal entry on the `a`-shell to be strictly negative for `D = d - 1 >= 2`:

```text
M_3(1, 1) = 1 + s P_3^{(D)}(-1/s) = (D + 2)(s - 1)(s + 1) / (s^2 (D - 1)) < 0.
```

### 3.1 Proof of Rigidity and Uniqueness

Subtracting the repeated-point atoms `(1, 1, 1)` (mass `1`) and `(1, t, t), (t, 1, t), (t, t, 1)` (mass `dnu(t)` each, where `nu = nu_1 - delta_1` has total mass `N - 1`) leaves the symmetric distinct-triple measure `T_dist` on `[-1, 0]^3` with 1-marginal `(N - 2) nu`. Write off-diagonal inner products as `-a, -b, -c in [-1, 0]` with magnitudes `a, b, c >= 0`, and set `M_p = int a^p dnu(a)`.

At Welch attainment (`M_2 = h`), degree-1 positivity `M_1 <= 1` follows directly from rooted positivity via `0 <= int u v dT + int (t - u v) dT = int t dT = N (1 - M_1)`. Moreover, `int (t^2 - 1/d) dT = N int (t^2 - 1/d) dnu_1 = 0`. For `d >= 3`, the rooted degree-2 addition identity (`addition_identity`, `addition_identity_normalized`, `addition_coefficients_pos`) splits `t^2 - 1/d` into three strictly positive multiples of the `j = 0, 1, 2` rooted PSD forms:

```text
t^2 - 1/d = (d/(d - 1)) (u^2 - 1/d)(v^2 - 1/d)
            + 2 u v (t - u v)
            + ((t - u v)^2 - (1 - u^2)(1 - v^2)/(d - 1)).
```

For `d = 2` on `K_3^{(2)}` (`det G = 0`), the third term vanishes identically (`addition_identity_plane`), leaving two strictly positive multiples of the `O(1)` `j = 0, 1` rooted PSD forms. In both cases, `int (t^2 - 1/d) dT = 0` forces both the `j = 0` form on `f_0(u) = u^2 - 1/d` and the `j = 1` form `int u v (t - u v) dT` to vanish. Expanding against the five repeated-point and distinct-triple strata yields the exact moment identities packaged in `WelchThreePoint`:

- **Path identity:** By degree-0 Cauchy-Schwarz, `int (u^2 - 1/d) g(v) dT = 0` for `g(v) = -v 1_{v < 1}`. Splitting into `(1, -a, -a)`, `(-a, -a, 1)`, and `T_dist` gives `(1 - 1/d) M_1 + (M_3 - (1/d) M_1) + int a^2 b dT_dist - ((N - 2)/d) M_1 = 0`, hence `int a b^2 dT_dist = h M_1 - M_3`.
- **Triangle identity:** Expanding `int (u^2 - 1/d)(v^2 - 1/d) dT = 0` gives `int u^2 v^2 dT = (1 + h)^2`. Splitting the five strata yields `1 + 2h + M_4 + int a^2 b^2 dT_dist = 1 + 2h + h^2`, so `M_4 + int a^2 b^2 dT_dist = h^2`. Substituting into `0 = int u v (t - u v) dT = M_2 - M_4 - int a^2 b^2 dT_dist - int a b c dT_dist` gives `int a b c dT_dist = h - h^2 = h (1 - h)`.

Now form two nonnegative defect integrals:
- **Clique defect:** `D_clq = int a (b - c)^2 dT_dist >= 0`.
- **Level defect:** `D_lvl = int a (a - h)^2 dnu >= 0`.

Expanding both defects using symmetry (`int a b^2 = int a c^2`) and substituting the path, triangle, and `M_2 = h` identities yields the master rigidity identity (`WelchThreePoint.master_identity`):

```text
(1/2) D_clq + D_lvl + h (1 + h) (1 - M_1) = 0.
```

Because `h > 0`, `D_clq >= 0`, `D_lvl >= 0`, and `1 - M_1 >= 0`, all three terms vanish identically (`all_defects_vanish`): `D_clq = 0`, `D_lvl = 0`, and `M_1 = 1`.

1. **Pair support:** `D_lvl = 0` forces `nu([0, 1] \ {0, h}) = 0` almost everywhere (`pair_support` on finite rational tables), concentrating `nu` on `{0, h}` with `pairMass(h) = 1/h = r` and `pairMass(0) = N - 1 - r = b` (`pairMass_h`, `pairMass_zero`).
2. **Clique equivalence and triple support:** `D_clq = 0` forces `a = 0` or `b = c` almost everywhere under `T_dist` (`clique_equivalence`). Combined with symmetry and marginal support `{0, h}`, `T_dist` concentrates on the five finite rational support points `(h, h, h)`, `(h, 0, 0)`, `(0, h, 0)`, `(0, 0, h)`, and `(0, 0, 0)` (`triple_support`), so `tripleMass(h, h, 0) = 0` (`tripleMass_hh0`).
3. **Unique weights:** Finite rational representability now follows from support collapse. The triangle identity forces `tripleMass(h, h, h) = (1 - h)/h^2 = r(r - 1)` (`tripleMass_hhh`), and marginal balance uniquely determines `tripleMass(h, 0, 0) = r b` and `tripleMass(0, 0, 0) = b (b - 1 - r)` (`table_unique`, `SixTypeTable.unique`).

### 3.2 Proof of the Obstruction for `d/2 < k < d`

When `d/2 < k < d`, we have `1/2 < h < 1` (`1 < r < 2`, `0 < s < 1`). By Section 3.1, any attaining triple measure satisfies `tripleMass(h, h, h) = r(r - 1) > 0` (`tripleMass_hhh_pos`).

- **Gram violation:** `det G(-h, -h, -h) = (1 - 2h)(1 + h)^2 < 0` (`gram3_clique_neg`, `not_gramFeasible`). At `(3, 2)`, `h = 2/3` gives `-25/27` (`gram3_three_two`).
- **Degree-3 harmonic violation:** Evaluating the rooted degree-3 form on the `h`-shell indicator gives `r M_3(1, 1)` without assuming Gram support (`rootedDiagonal_eq`). Because `0 < s < 1` and `D = d - 1 >= 2`, `M_3(1, 1) = (D + 2)(s - 1)(s + 1)/(s^2 (D - 1)) < 0` (`degree_three_diagonal_neg`, `rooted_degree_three_neg`, `no_three_point_attainment`).

By weak-* compactness of the feasible set on `K_3^{(d)}` (Section 5, Analytic Bridge 1), absence of an attaining measure implies strict separation `F_3(d, k) > W`.

### 3.3 Proof of All-Degree Feasibility for `2k <= d` and `k = d`

Assume first `2k <= d` (`r >= 2`, `s >= 1`). The fractional table `T*` has nonnegative weights (`weights_nonneg`, `weights_nonneg_one`), total mass `N^2` (`tripleTable_mass`), exact marginals (`tripleTable_marginal`), repeated-point collision identities (`T*(1, 1, 1) = 1`, `T*(1, a, a) = r`, `T*(1, 0, 0) = b`), Gram-feasible support (`tripleTable_gram`), and Welch objective `W` (`tripleTable_attains_welch`).

At degree `j = 0`, including the root row produces the exact rank-1 quadratic form `(v_0 + r v_1 + b v_2)^2 >= 0` (`degree_zero_rank_one`, `shellForm_zero`). For `d >= 3`, `j >= 1`, and test functions killing the root (`phi(1) = 0`), the rooted kernel reduces to the `2 x 2` quadratic form `shellForm` (`shellForm_eq_table`) with normalized entries:

```text
M_11(D, j, r)   = 1 + (r - 1) P_j^{(D)}(-1/(r - 1)),
M_22(D, j, r, b) = 1 + r P_j^{(D)}(-1/r) + (b - r - 1) P_j^{(D)}(0),
M_12^2(D, j, r, b) = r b (P_j^{(D)}(0))^2.
```

- **Low degrees `j = 1, 2, 3`:** `M_1 = 0` (`degree_one_vanishes`), `M_2 >= 0` as a rank-one matrix with zero determinant (`shellDet = 0`, `degree_two_psd`, collapsing to the zero `1 x 1` `a`-shell when `k = 1`), and `M_3` is diagonal and PSD if and only if `r >= 2` (`degree_three_entries`, `degree_three_psd_iff`).
- **Higher degrees `j >= 4` via Laplace envelopes `B_4, B_6, B_8`:** Define exact rational moment envelopes `B_4, B_6, B_8` from the sphere-moment recurrence `sphereMoment D m` (`B4_eq_moments`, `B6_eq_moments`, `B6_le_B4`, `B4_le_one`). Under Analytic Bridge 2 (`|P_j^{(D)}(x)| <= B_4, B_6, B_8` for `j >= 4, 6, 8`), every `d >= 3, 2k <= d` case closes algebraically (`rooted_forms_nonneg`, `tripleTable_rooted_psd`):
  1. **Generic `k = 2, d >= 6` (`r = 3 + x`, `x >= 0`):** Clearing denominators yields univariate polynomials `case1A` (`6` terms, constant `105`), `case1B` (`6` terms, constant `336`), and `case1C` (`11` terms, constant `11,952`), all with positive coefficients (`case1_certificate`, `case1_constants`, `case1_nonneg`).
  2. **Generic `k >= 3, d >= 2k + 1` (`k = 3 + y`, `d = 2k + 1 + x`, `x, y >= 0`):** Clearing positive powers of `k` yields bivariate polynomials `k^4 A = case2A` (`26` terms, constant `2,856`), `k^4 B = case2B` (`27` terms, constant `13,050`), and `k^8 C = case2C` (`87` terms, constant `9,611,280`), all with zero negative coefficients (`homogenized_A/B/C`, `case2_certificate`, `case2_constants`, `case2_nonneg`, `tail_generic`).
  3. **Exceptional `(5, 2)` (`D = 4`, `r = 5/2`, `b = 7/2`):** `B_4` fails (`five_two_B4_fails`), so degrees `j = 4, 5` are verified directly (`det M_4 = 448/3375`, `det M_5 = 28672/30375`, `five_two_M4`, `five_two_M5`), and `j >= 6` closes via `B_6` (`det_lb = 51916/421875 > 0`, `five_two_B6_bound`, `five_two_tail`, `five_two_three_point_attains`).
  4. **Boundary `d = 2k` (`r = 2`):** Because `tailA D 2 = 0` (`boundary_A_zero`), parity `P_j(-1) = (-1)^j` gives `M_11 = 2` (even `j`) and `M_11 = M_12 = 0` (odd `j`), closing `k >= 3` via `B_4` (`boundary_tail`) and `(4, 2)` via exact `j = 4..7` plus `B_8` for `j >= 8` (`four_two_low`, `four_two_tail`).
  5. **Regular simplex `k = 1` (`b = 0`):** The `0`-shell vanishes (`shellForm_no_zero_shell`). At `d = 2`, the regular triangle lies on `K_3^{(2)}` (`det G(-1/2, -1/2, -1/2) = 0`) with vanishing integrated `O(1)` sign form (`triangle_entries`). For `d >= 3`, `d = 3` uses period-3 Chebyshev values (`chebyshev_period`, `simplex_three`), `d = 4` uses `j = 4..7` plus `B_8` (`simplex_four`), and `d >= 5` closes via `B_4` (`simplex_tail`).
- **Cross-polytope endpoint `k = d` (`r = 1`):** Here `T*(a, a, a) = 0` and `T*` is the triple distribution of the actual cross-polytope `{+-e_1, ..., +-e_d}` on `S^{d-1}`, which is feasible for every `d >= 2` (including `d = 2`, where `T*(0, 0, 0) = 0` keeps support inside `K_3^{(2)}`), and is verified separately in `verify_f0a_oracle.py` across `d = 2..60`. QED.

## 4. Theorem 3: Exact Forced-Clique Obstruction Cutoff `m_cut = floor(d/k) + 2`

**Theorem 3.** Let `1 <= k <= d`, `r = d/k`, and `m >= 3`. Suppose `H` is the `(t - 2)`-rooted `l = 0` moment data of a Welch-attaining `m`-point measure (`CliqueHierarchy`), where `E(t)` denotes the per-point mass of ordered all-`(-h)` `t`-cliques (`E(1) = 1`), clique equivalence from the 3-point marginal forces non-clique vertices to be orthogonal to the root, and each `(t - 2)`-rooted `l = 0` kernel splits as a sum of two PSD forms (`RootedLZero`).

Then for every `2 <= t <= m`, the forced clique masses obey the exact falling-factorial law (`CliqueHierarchy.recurrence`, `CliqueHierarchy.clique_mass`):

```text
E(t) = (r - (t - 2)) E(t - 1),     E(n + 1) = prod_{j=0}^{n-1} (r - j).
```

Consequently, for every non-divisible pair `k` not dividing `d` with `q = floor(d/k)`:
1. **Gram obstruction at `m_cut = q + 2`:** Forced clique mass `E(q + 2) = r(r - 1)...(r - q) > 0` sits on an equiangular `(q + 2)`-clique whose Gram determinant is strictly negative (`universal_cutoff`, `hierarchy_cutoff`):

```text
det G(q + 2, -1/r) = (1 - (q + 1)/r) (1 + 1/r)^{q + 1} < 0.
```

Unpivoted Gaussian elimination (`elimDet`) matches this exact matrix determinant under the nonzero-pivot hypotheses verified in `elimDet_cliqueGram` and `cutoff_det_is_elimDet`, and negativity is independently witnessed by `1^T G 1 = m (1 - (m - 1)/r)` (`cliqueGram_ones_form`).
2. **Pure measure-nonnegativity failure at `m_cut + 1 = q + 3`:** Even without Gram-support assumptions, the forced `(q + 3)`-clique mass is strictly negative: `E(q + 3) = E(q + 2)(r - q - 1) < 0` (`universal_cutoff`, `hierarchy_cutoff`).
3. **Exactness of the forced-clique cutoff:** Below `m_cut` (`1 <= t <= q + 1`), forced clique masses satisfy `E(t) > 0` and clique Gram determinants satisfy `det G_t >= 0` (`no_obstruction_below_cutoff`), so the forced-clique obstruction does not trigger below `m_cut`. Constructing full feasible `m`-point SDP measures below `m_cut` for general `m >= 4` (beyond `m = 2, 3`) remains open. When `k | d` (`r = q`), the falling-factorial sequence is nonnegative for all `t` (`0` for `t >= q + 2`, `no_cutoff_of_integer`), giving `E(t) >= 0` for `1 <= t <= m` on any fixed `CliqueHierarchy`.

**Proof.** Base initialization: `E(1) = 1`, and at `t = 2` pair rigidity (`WelchThreePoint.pairMass_h`) gives `E(2) = r = (r - 0) E(1)` directly without needing rooted vertices. For `3 <= t <= m`, fix `t - 2 >= 1` roots forming a `(-h)`-clique and test the `(t - 2)`-rooted `l = 0` form with `f_1(y) = <x_1, y>^2 - 1/d` and `f_2(z)` equal to the clique-completion indicator. Welch attainment gives `B(1; f_1, f_1) = 0`. Splitting `B(1) = B(I) + B(1 - I)` with both parts PSD forces `B(I; f_1, f_1) = 0`, and `2 x 2` Cauchy-Schwarz forces `B(I; f_1, f_2) = 0` (`RootedLZero.cauchy_schwarz`, `RootedLZero.ind_orthogonal`).

Evaluating `B(I; f_1, f_2) = 0` over the partition of all `N = d + k` points into `x_1`, the other `t - 2` clique vertices, the `t`-clique extensions (mass `E(t)`), and the remaining orthogonal points (`rest(t)`) gives

```text
(1 - 1/d) E(t - 1) + (h^2 - 1/d) ((t - 2) E(t - 1) + E(t)) - (1/d) rest(t) = 0.
```

Substituting `rest(t) = (d + k) E(t - 1) - E(t - 1) - (t - 2) E(t - 1) - E(t)` and clearing `h^2 = k^2/d^2` yields `E(t) = (d/k - (t - 2)) E(t - 1)`. Induction from `E(1) = 1` produces the falling factorial. For `k` not dividing `d`, `q < r < q + 1` (`floor_bounds`) implies `E(q + 2) > 0`, `det G(q + 2, -1/r) < 0`, and `E(q + 3) < 0`.

Concrete verified highlight cases (`cutoff_three_two`, `cutoff_five_two`, `cutoff_seven_two`):
- `(3, 2)` (`r = 3/2`, `m_cut = 3`): `E(3) = 3/4`, `det G = -25/27`, `E(4) = -3/8`.
- `(5, 2)` (`r = 5/2`, `m_cut = 4`): `F_3 = W = 49/5` (`five_two_three_point_attains`), yet at `m = 4`, `E(4) = 15/8`, `det G = -343/625`, and `E(5) = -15/16`.
- `(7, 2)` (`r = 7/2`, `m_cut = 5`): `E(5) = 105/16`, `det G = -6561/16807`, `E(6) = -105/32`. QED.

## 5. Explicit Separation of Machine-Checked Proofs and External Inputs

The algebraic proofs of Theorems 1 through 3 under the finite-support rational Lean hypotheses (cleared polynomial certificates, recurrences, and determinants, with the Borel-measure-to-finite-rational bridge given externally in Section 3.1) are machine-checked in `lean/SphericalSDPPhase/` (`2,972` LOC across four proof modules plus `4` LOC in `SphericalSDPPhase.lean`, `209` LOC in `VerifyAxioms.lean`, and `CheckSignatures.lean`).

`VerifyAxioms.lean` audits `196` named entries (`193` authored theorems plus `3` structure witnesses `forcedWelch`, `forcedTable`, `forcedHierarchy`). `CheckSignatures.lean` checks structural `eqExprExact` signatures (exact AST, binder names modulo macro scopes, binder infos, and `levelParams`) on `35` headline theorems and `10` prerequisite definitions.

It also audits recursive kernel axioms across all `1,153` environment constants (`1,146` fresh-replay-eligible constants replayed by `leanchecker --fresh`, plus `7` compiler-generated `_unsafe_rec` helpers). Five external inputs enter explicitly and are never asserted as Lean axioms:

1. **Weak-* compactness (`F_3 > W` infimum gap):** Theorem 2 rules out any attaining measure for `d/2 < k < d`. Concluding a strictly positive infimum gap `F_3(d, k) > W` relies on weak-* compactness of the feasible measure set on `K_3^{(d)}`.
2. **Laplace integral bounds (`LaplaceEnvelopes`):** For `D >= 3`, `x in [-1, 1]`, and `j >= 4, 6, 8`, the inequalities `|P_j^{(D)}(x)| <= B_4, B_6, B_8` follow from the classical Laplace integral `P_j^{(D)}(x) = E[(x + i sqrt(1 - x^2) Z)^j]`. All algebraic properties of `B_4, B_6, B_8` are proved in Lean, and the inequalities are additionally checked in exact rational arithmetic over `5,670` `B_4` points and `462` `B_8 <= B_6 <= B_4` points in `verify_f0a_oracle.py`.
3. **Pair-LP external inputs:** In `PairLP.lean`, `mixPair_inherits` takes Schoenberg nonnegativity of the regular simplex and cross-polytope as hypotheses, and `balanced_is_optimal` optimizes over positive block partitions (extending to arbitrary obtuse codes uses the geometric orthogonal-component reduction).
4. **Borel-measure to finite-rational bridge:** In `RigidityAndCutoff.lean`, `WelchThreePoint` and `CliqueHierarchy` encode the post-transfer finite rational layer (`t <= m` on fixed `CliqueHierarchy`), while the Borel-measure transfer (rooted degree-1 positivity, almost-everywhere support collapse from `D_lvl = D_clq = 0`, and resulting finite rational support) is proved in Section 3.1. The inhabitants `forcedWelch`, `forcedTable`, and `forcedHierarchy` witness algebraic consistency (`forcedHierarchy` uses trivial zero forms and does not assert `E(t) >= 0` past `m_cut`).
5. **Full `m`-point feasibility below `m_cut`:** Theorem 3 establishes the exact cutoff for the forced-clique obstruction (`CliqueHierarchy`). Constructing complete feasible `m`-point SDP measures below `m_cut` for general `m >= 4` remains outside this formalization.

## 6. Prior-Art Positioning

This work builds on the harmonic 3-point SDP frameworks of Bachoc and Vallentin (*J. AMS* 2008, `arXiv:math/0608426`) and Cohn and Woo (*J. AMS* 2012, `arXiv:1103.0485`), and resolves the Delsarte pair-LP open question in `Foundation-0/math0`. Full-text audits of both foundational papers confirm zero overlap on obtuse fixed-`N` Welch gaps, fractional `r`-simplex triple measures, or the `r = 2` phase transition.

Two recent works with related terminology study different problems. Bilyk, Ferizovic, Glazyrin, Matzke, and Park (*Proc. AMS* 2024, DOI `10.1090/proc/16868`) optimize intrinsic 3-point potential energies rather than 3-point SDP relaxations of the 2-point Welch frame potential. Young (2026, DOI `10.5281/zenodo.21126359`) studies the acute-angle rectified frame potential for `N = 2d + 1` rather than obtuse sets with `N = d + k <= 2d`.
