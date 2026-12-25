# Sharp Iterated Expansion, Stratified Subspace Descent, and Unilateral Case-4 Möbius Expansion

Four Lean 4.36.0 modules (56 public theorems, 6,263 lines) built over [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) (commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, Apache-2.0) and its additive–multiplicative / hyperplane-Jacobian extensions (`AffineExpansion`, `PolynomialExpansion`, `FrontierNegativeControls`, `GenericManyTermAbc`, `GenericFermatCatalan`). Together they tighten iterated shifted-product exponents to the exact triangular decay, stratify the bounded-size relation locus in many-term $abc$ down to an unconditional slope-$2$ bound on the Browkin–Brzeziński curve, classify full $\mathrm{PGL}_2$ Case-4 cross-ratio rigidity together with three obstructions to single-place metric slope clustering, and break the unilateral Case-4 Möbius expansion wall across three unconditional, parameter-uniform regimes.

## Summary of Results

| Module | Public theorems | Core statements |
|---|---:|---|
| `SharpIteratedExpansion.lean` | 9 | Geometric-mean three-set affine expansion; sharp triangular $h$-fold exponent $h - \frac{h(h-1)}{2(n+1)}$; max-budget $h=3$ negative control; arbitrary-degree rational and full $\mathrm{PGL}_2(F)$ bivariate expansion |
| `StratifiedSubspaceDescent.lean` | 15 | Single explicit integer polynomial $Q_{m,E}$ cutting out `HasRelationOfSize E`; recursive dimension stratification $0 \le r \le m-1$ through `Vojta.LogJacobiansLE`; unconditional slope $2$ on $(x_2/x_3)^2 = 4(x_1/x_3)$ over every number field $K$; generic Northcott finiteness for diagonal surfaces ($N = 5, 6, 8$) and primitive mixed powers including $(4,5,6,7)$ |
| `MobiusCrossRatioRigidity.lean` | 11 | Cardinality-preserving normal form $\varphi_u(x) = (x+u)/(x+1)$ ($u \notin \{0,1\}$); 4-point cross-ratio rigidity and 3-point linear pole recovery; involution $\varphi_u(u/a) = u/\varphi_u(a)$ and ghost-branch slope invariance; uniform two-step Case-4 expansion; three formalised single-place obstructions |
| `UnilateralMobiusCase4.lean` | 21 | Reversed-Cartesian incidence injection and exact Vieta curve multiplicity $\le 2$; uniform-$u$ unilateral $5/4$ and uniform-$h$ $3/2 - 2^{-h}$ in every linearly ordered field; topology-free VC-dimension-$3$ complex and all-number-field $13/12 - o(1)$; direct 3-chart hyperelliptic `IsGeneralType` + uniform Bombieri–Lang bounded-rank quadratic expansion, sharp multiplicative energy, and exact $u = -1$ double-fiber control |

---

## 1. Geometric-Mean Affine Expansion and Triangular $h$-Fold Decay (`SharpIteratedExpansion.lean`)

Replacing the uniform ambient cardinality $\max(|A|,|B|,|C|) \le N$ in the three-set affine expansion engine by the geometric-mean volume $(|A|\cdot|B|\cdot|C|)^{1/3}$ preserves the exact tower threshold $\mathrm{tower}_9(700(n+1) + [F:\mathbb{Q}])$ with zero bloat (`shifted_three_sets_volume`). Applying this bound inductively to $A^m \cdot A$ and $(A+t)^m \cdot (A+t)$ sharpens the large-set iterated shifted-product exponent from $h - (h-1)^2/(n+1)$ to the exact triangular sum

$$\max\bigl(|A^h|,\; |(A+t)^h|\bigr) \;\ge\; |A|^{\,h - \frac{h(h-1)}{2(n+1)}} \qquad (h \ge 2)$$

(`iterated_shifted_products_sharp_large`), which is strictly stronger for every $h \ge 3$ (`iterated_shifted_products_sharp_strict_improvement`). A formalised negative control (`max_budget_two_sequence_obstruction`) is stated to prove that the max-budgeted two-sequence game cannot even attain $3 - 3/(n+1)$ at $h = 3$, certifying that the geometric-mean volume upgrade is load-bearing rather than cosmetic. Clearing denominators lifts coefficient-uniform bivariate expansion from polynomials to arbitrary-degree rational functions $P_1(y)/Q_1(y)\cdot a + P_2(y)/Q_2(y)$ and to every non-degenerate $\mathrm{PGL}_2(F)$ Möbius family across all four coefficient regimes (`rational_bivariate_expansion`, `full_pgl2_bivariate_expansion`).

## 2. Stratified Subspace Descent and Unconditional Browkin–Brzeziński Slope $2$ (`StratifiedSubspaceDescent.lean`)

Every nonzero hyperplane solution $\sum_{i=0}^m x_i = 0$ over a number field $K$ either avoids all bounded-size polynomial relations—landing on the generic top stratum with simultaneous $1 + 1/(B-1)$ slopes on both radical and discriminant—or satisfies a single explicit nonzero integer polynomial $Q_{m,E}(\mathrm{independentRatios}\,x) = 0$ (`exceptional_locus_single_hypersurface`). Recursing on coordinate bases stratifies the exceptional locus across dimensions $0 \le r \le m-1$ (`stratified_hyperplane_descent`): each intermediate stratum $1 \le r \le m-2$ carries $r$ algebraically free coordinates, keeps all remaining ratios inside `smallPolyRoots`, and furnishes an explicit $r$-frame of stratum-tangent vectors obeying `Vojta.LogJacobiansLE`, whilst the $r=0$ stratum is explicitly finite in projective space.

On the Browkin–Brzeziński curve stratum $(x_2/x_3)^2 = 4(x_1/x_3)$, parametrising by $t = x_2/(2x_3)$ turns any bounded-size one-variable relation into a direct height bound, eliminating all relation exclusions over every number field $K$ (`browkin_brzezinski_stratum_unconditional`):

$$\Bigl(1 - \frac{1}{B}\Bigr)\frac{\log H(x)}{[K:\mathbb{Q}]} \;\le\; 2\,N_{S_x} + 2\log(\mathrm{rootDiscr}\,K) + 4E(K,B) + 6\log 2.$$

The Lean development proves only this upper bound. The matching lower bound $2\log\mathrm{rad}(x) - 2\log 2$ on the Browkin–Brzeziński family is **not formalised** (no such theorem exists in the Lean files); it is only sampled numerically for small $k$ in `oracle.py`, so exactness of slope $2$ on this stratum is oracle-checked, not formalised. Combining the generic height inequality with projective Northcott finiteness further establishes finiteness of $K$-rational solutions outside $Q = 0$ for every diagonal hypersurface $\sum c_i z_i^N = 0$ with $N > m + 1$—covering the degrees $N \in \{5, 6, 8\}$ omitted by the upstream four-term theorem (`generic_fermat_surface_568_finite`)—and for primitive integer solutions of mixed-exponent Fermat–Catalan equations with $\sum 1/p_i < 1$, including $c_0 z_0^4 + c_1 z_1^5 + c_2 z_2^6 + c_3 z_3^7 = 0$ (`generic_mixed_4567_int_finite`).

## 3. Case-4 $\mathrm{PGL}_2$ Cross-Ratio Rigidity and Three Single-Place Obstructions (`MobiusCrossRatioRigidity.lean`)

Scaling input and output reduces every Case-4 Möbius map $(\alpha x + \beta)/(\gamma x + \delta)$ ($\alpha,\beta,\gamma,\delta \ne 0$, $\alpha\delta - \beta\gamma \ne 0$) to the one-parameter normal form $\varphi_u(x) = (x+u)/(x+1)$ ($u \notin \{0,1\}$) whilst preserving all $h$-fold product cardinalities $|A^h|$ and $|Y^h|$ (`mobius_case4_normal_form`). On the incidence hyperbola $d(z+c) = b(z+uc)$, four-point cross-ratio rigidity $\mathrm{CR}(z_0,z_1;z_2,z_3) = \mathrm{CR}(b_0,b_1;b_2,b_3)$ and three-point linear pole recovery $\mathrm{CR}(b_0,b_1;b_2,d) = (z_0-z_2)/(z_1-z_2)$ determine the curve uniquely without the quadratic ghost root (`mobius_three_point_unique_curve`). Inserting the pole shift $Z = (A \setminus \{-\delta/\gamma\}) + \delta/\gamma$ gives uniform two-step expansion with the sharp $h - h(h-1)/(2(n+1))$ exponent (`full_pgl2_two_step_sharp_large`).

Three formalised obstruction certificates isolate why single-place metric slope clustering cannot settle unilateral Case-4 expansion $\max(|A\cdot A|, |\varphi_u(A)\cdot\varphi_u(A)|)$ directly:

1. **Two-branch entropy hiding** (`case4_two_branch_entropy_obstruction`, `mobius_slope_involution_invariance`): the involution $\varphi_u(u/a) = u/\varphi_u(a)$ leaves the first-order curve slope algebraically invariant under the ghost-branch swap $c \mapsto z^2/(uc)$, whilst a $2\times 2$ product law satisfies `HidesEntropy s W E 2` with zero-error two-valued prediction.
2. **Monomial-annulus flattening** (`case4_monomial_annulus_flattening`): for $u = 2^{3k}$ on the annulus $a \in [2^k, 2^{2k}]$, $\varphi_u(a)$ agrees with the monomial $u/a$ within relative error $2/2^k$ and derivative flattening $5/2^k$.
3. **Exponential-spacing quantile rigidity** (`case4_exponential_quantile_rigidity`): on $B_N = \{2^i\}$, the strict archimedean ball $|2^j - x| < 2^{j-1}$ isolates $2^j$, blocking radius contraction below $|b|/2$.

## 4. Breaking the Unilateral Case-4 Möbius Wall (`UnilateralMobiusCase4.lean`)

`UnilateralMobiusCase4.lean` imports `MobiusCrossRatioRigidity` (and, through it, `SharpIteratedExpansion` and the vendored sibling modules) in addition to `lsernau/abc-lean` (`Theorems.UniformBombieriLang`, `Theorems.Bridge.FermatForms`), and bypasses single-place slope clustering through three independent, uniform-in-$u$ pillars built over a common reversed-Cartesian incidence engine:

- **Reversed-Cartesian incidence & Vieta multiplicity $\le 2$ (any field $K$):** Curves $C_{s,t} : y(ux+s) = t(x+s)$ over points $(x,y) \in X \times B$ and parameters $(s,t) \in (X\cdot C) \times (B\cdot \varphi_u(C))$ admit the exact injection $(x,y,c) \mapsto ((x,y),(xc, y\varphi_u(c)))$ (`case4_reversed_incidence_injective`). Any two distinct nonzero points on $C_{s,t}$ force a quadratic in $s$ whose distinct roots obey $s_1 s_2 = u x_1 x_2$, capping curves through any pair of distinct points at $2$ (`case4_two_curves_vieta_and_card_le_two`). The ghost-branch involution becomes a harmless factor of $2$.
- **Pillar 1 — Every linearly ordered field $K$ (`case4_ordered_unilateral_five_fourths`, `case4_ordered_unilateral_hfold_bootstrap`):** The zero-calculus difference identity $y_2 - y_1 = \frac{t s(1-u)(x_2-x_1)}{(ux_1+s)(ux_2+s)}$ yields branch monotonicity on each side of the pole, giving $\le 2(m_1+m_2-1)$ occupied grid cells per curve and an exact three-set grid inequality. For every $u \in K \setminus \{0,1\}$, every finite $A \subset K$ with trimmed subset $A' = A \setminus \{0,-1,-u\}$, $Y' = \varphi_u(A')$, $n = |A'| \ge 1$, and every $h \ge 2$:
  $$\frac{1}{24} n^{5/2} \le |A'\cdot A'|\,|Y'\cdot Y'|,\qquad \frac{1}{5} n^{5/4} \le \max(|A'\cdot A'|,\,|Y'\cdot Y'|),$$
  $$\frac{1}{400} n^{3 - 2^{-(h-1)}} \le |(A')^h|\,|(Y')^h|,\qquad \frac{1}{20} n^{\frac{3}{2} - 2^{-h}} \le \max(|(A')^h|,\,|(Y')^h|).$$
  The constants $1/5$, $1/20$, $1/400$ are absolute—uniform in $K$, $u$, $A'$, and $h$ (including real number fields and non-Archimedean ordered fields).
- **Pillar 2 — Complex and all-number-field topology-free $13/12 - o(1)$ (`case4_complex_unilateral_thirteen_twelfths`, `case4_numberField_unilateral_thirteen_twelfths`):** Pulling back a real linear cut $\ell_\lambda(y) \le \tau$ along $y = t(x+s)/(ux+s)$ after clearing the positive denominator $|ux+s|^2$ produces an exact affine halfspace $a \cdot (\operatorname{Re} x, \operatorname{Im} x, |x|^2) + b \le 0$ in $\mathbb{R}^3$ (`complex_mobius_cut_is_halfspace_r3`). An elementary $\mathbb{R}^3$ linear-dependence argument bounds dual VC-dimension by $3$ (`affine_halfspace_r3_vc_dim_le_three`); Sauer–Shelah ($\Phi_3(r) \le 1 + r^3$), finite averaging, and recursive nearest-pair insertion yield a low-variation ordering (`cut_ordering_variation_le`) with zero planar topology. Substituting into the abstract grid engine yields, for every $u \in \mathbb{C} \setminus \{0,1\}$ (and by infinite-place embedding `K →+* ℂ`, every number field $K$—real or totally imaginary—independent of $[K:\mathbb{Q}]$) and every $n = |A'| \ge 1$:
  $$\frac{1}{30}\frac{n^{13/6}}{\sqrt{\log(2n)}} \le |A'\cdot A'|\,|Y'\cdot Y'|,\qquad \frac{1}{6}\frac{n^{13/12}}{(\log(2n))^{1/4}} \le \max(|A'\cdot A'|,\,|Y'\cdot Y'|).$$
- **Pillar 3 — All-number-field bounded-rank full quadratic expansion and sharp energy (`hyperelliptic_isGeneralType_of_separable`, `uniform_hyperelliptic_point_count`, `case4_bounded_rank_quadratic_expansion`, `case4_bounded_rank_multiplicative_energy`, `case4_minus_one_double_exceptional_fiber`):** Following the three-chart regular-differential method of `Theorems.Bridge.FermatForms` on $\omega = dx/y$ and $x\omega = x\,dx/y$, we prove `FunctionField.IsGeneralType k (k(x, y))` directly for every separable degree-$5$ or degree-$6$ hyperelliptic curve $y^2 = f(x)$ over an algebraically closed field of characteristic zero (handling both algebraic and transcendental $x$), plugging directly into `Theorems.bombieri_lang_uniform_count` to bound $K$-rational points uniformly by $\mathrm{ack}(9, \max(6,[K:\mathbb{Q}])+1)$. Over finitely generated subgroups $\Gamma_1, \Gamma_2 \le K^\times$ of ranks $r_1, r_2$, generic fibers $t \notin \{0,1,u,u^2\}$ reduce via $(a,b) = (\gamma_1 x^3, \gamma_2 y^2)$ to separable sextics whilst $t \in \{1, u^2\}$ (for $u \ne -1$) reduce via $(\gamma_1 x^5, \gamma_2 y^2)$ to separable quintics. Every finite $A' \subseteq \Gamma_1 \setminus \{-1,-u\}$, $B' \subseteq \Gamma_2 \setminus \{-1,-u\}$ satisfies
  $$|A'|\,|B'| \le e\min(|A'|,|B'|) + C\,|\varphi_u(A')\cdot \varphi_u(B')|,\qquad E_\times(\varphi_u(A')) \le (C + e)|A'|^2,$$
  with $C = 5^{r_1} 2^{r_2}\,\mathrm{ack}(9, \max(6,[K:\mathbb{Q}])+1)$ and $e = 1 + \mathbf{1}_{u=-1}$—no involution exclusion required. The negative control $A_N = \{\pm 2^i, \pm 2^{-i} : 1 \le i \le N\} \subset \mathbb{Q}^\times \setminus \{\pm 1\}$ attains exact cardinality $4N$ on both exceptional fibers $t = 1$ ($b = -a$) and $t = -1$ ($ab = -1$), certifying that $e = 2$ at $u = -1$ is sharp.

### Honest Scope Boundary

Unrestricted unilateral Case-4 expansion $\max(|A\cdot A|, |\varphi_u(A)\cdot\varphi_u(A)|) \ge c\,|A|^{2-\varepsilon}$ for arbitrary finite sets $A \subset \mathbb{C}$ (or arbitrary finite sets in a number field without subgroup-rank control) remains open. The theorems here close the unconditional uniform-$u$ unilateral wall up to $5/4$ (and $h$-fold $3/2 - 2^{-h}$) in every linearly ordered field, $13/12 - o(1)$ in $\mathbb{C}$ and every number field, and full exponent $2$ with sharp multiplicative energy on bounded-rank subgroups over every number field.

---

## Verification and Reproduction

**Status of the Lean claims.** The Lean toolchain was not available in the environment where this study's
dependency wiring was last edited, so no compile, `leanchecker` or axiom-audit result in this directory has
been re-run since the wiring was added. The compile / kernel-replay / axiom statements below are the
author's original claims for the four modules and should be treated as *unreproduced* until the commands
below have been run and `axioms_audit.txt` has been generated from real output. A grep of the sources finds no
`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` (a text search, not a kernel check).

- **Pinned dependencies** (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`):
  - Lean `leanprover/lean4:v4.36.0`; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (tag v4.36.0).
  - [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` (package name `Arithmetic`): provides `Lib.Elimination.*`, `Theorems.UniformBombieriLang`, `Theorems.Bridge.FermatForms`, `Theorems.Bridge.Northcott`, `New.*`, `Definitions.*`.
  - The nine sibling modules `AffineRefinement`, `AffineExpansion`, `ShiftedProducts`, `IteratedShiftedProducts`, `PolynomialExpansion`, `GenericHyperplaneJacobian`, `GenericManyTermAbc`, `GenericFermatCatalan`, `FrontierNegativeControls` are **not in abc-lean**. They live in the open PR #202 (branch `feat/generic-many-term-abc-and-expansion`, commit `89edf01ae1e777518403e4fde7a6a530e4ecec5e`, Foundation-0/math0) and are vendored verbatim, with its LICENSE and NOTICE, in `vendored/generic-many-term-abc-and-expansion/` (hashes in `SHA256SUMS`). When #202 is merged, the vendored copy should be replaced by a path dependency on `studies/generic-many-term-abc-and-expansion`. Their own Lean verification is that PR's responsibility.
  - `lake-manifest.json` was derived by hand from `studies/abc-erdos-closures/lake-manifest.json` (same Mathlib and abc-lean revisions, so identical transitive pins) and has not been regenerated by `lake`; run `lake update` / `lake build` to confirm.
- **Replay** (from this directory; builds abc-lean first, which is slow):
  ```bash
  lake build -KwarningAsError=true SharpExpansionSubspaceDescent   # or: lake env lean -DwarningAsError=true <file>.lean
  for m in SharpIteratedExpansion StratifiedSubspaceDescent MobiusCrossRatioRigidity UnilateralMobiusCase4; do
    lake env leanchecker -v "$m"
  done
  # each module ends with `#print axioms ...` lines; collect them (expected: only propext, Classical.choice, Quot.sound)
  for m in SharpIteratedExpansion StratifiedSubspaceDescent MobiusCrossRatioRigidity UnilateralMobiusCase4; do
    lake env lean "$m.lean"
  done | tee axioms_audit.txt
  sha256sum -c SHA256SUMS
  ```
  `axioms_audit.txt` is intentionally **not committed**: it must come from a real run.
- **Claimed results (unreproduced):** 56 public theorems; every module compiles with `-DwarningAsError=true`; `leanchecker -v` replay; all axiom lists `⊆ [propext, Classical.choice, Quot.sound]`.
- **Exact-rational Python oracle (`oracle.py`)** — reproduced independently by the reviewer: 702 exact-$\mathbb{Q}$ and exact-$\mathbb{Q}(i)$ checks (0 floats, 0 bare `assert`s), identical across three interpreter modes:
  ```bash
  python3 -I -B oracle.py
  python3 -I -O -B oracle.py
  python3 -I -B -W error oracle.py
  # ORACLE_PASS module1=328 module2=84 module3=192 module4=98 total=702
  ```

## License and Attribution

Apache-2.0 (`LICENSE`, `NOTICE`). Built on [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) (Apache-2.0, Copyright 2026 Anthropic, PBC, rewriting the public release of Alpöge et al.), Lean 4, and Mathlib. The vendored sibling modules come from Foundation-0/math0 PR #202 (Apache-2.0; see `vendored/generic-many-term-abc-and-expansion/NOTICE`).
