# Hilbert-Book Cone Realisation of Inverse Pick Kernels, Sharp Star Minima, and Signed Inertia

**Status.** 22 Lean modules (204 theorems) and an exact-arithmetic Python cross-check. The Python script runs in CI. **The Lean modules are not built in CI** (a manual `workflow_dispatch` job exists but has not been run), and no build log or axiom-audit output is stored in this repository; the Lean statements below (compiles under Lean 4.36.0, only the three standard axioms) are the authors' local results, reproducible with `check_all.py`. **Scope of "CAT(0)":** the Lean class `CatZeroCone` is a custom axiomatisation (law-of-cosines inner product, scaling, a binary operation `∔` with two inequalities). It states neither the CAT(0) comparison inequality nor geodesicity. The lower barriers apply to every genuine complete CAT(0) cone, since such a cone satisfies these axioms, but `Book Q κ` and the upper-bound witnesses are shown only to satisfy `CatZeroCone`. That `CatZeroCone` coincides with CAT(0) cones is cited from the literature, not formalised here.

Classical Hilbert-space geometry forces every Gram matrix to be positive semidefinite, which breaks down both on CAT(0) branching stars (whose pairwise-opposite unit arms carry Lorentzian signature $(n-1, 1, 0)$) and on inverse Blaschke Pick kernels (whose defect $1 - |B(u)|^{-2}$ generates strictly negative inertia). Rather than trying to glue indefinite Krein sheets directly—which fails the triangle inequality, variational coercivity, and first-order normal bounds—we construct a complete cone $\mathrm{Book}(Q, \kappa)$ satisfying the `CatZeroCone` axioms (a CAT(0)-style axiomatisation, see the scope note above) by gluing positive-definite Hilbert sheets along a closed convex seam cone $Q \subseteq H$, so that indefinite Lorentzian signature and rank-$r$ Pick negative inertia emerge across sheets from curvature superadditivity alone.

## Main Results (Lean 4.36.0; local build, not recorded in CI)

All proofs are self-contained over Mathlib `v4.36.0` (22 Lean modules under `lean/`, 204 audited theorems, zero `sorry`, zero custom axioms, zero `native_decide`; `check_all.py` audits `#print axioms` for each theorem it enumerates and requires only `[propext, Classical.choice, Quot.sound]`). `check_all.py` enumerates non-`private` theorems only; the one `private theorem` in `CatZeroCone.lean` is covered only through the public theorems that depend on it. The Mathlib pin in `lakefile.toml` is a bare commit with a comment `tag v4.36.0` that has not been independently checked here.

1. **Dual-Cone Minimax Cross-Sheet Pairing (`lean/BookPath.lean`, `lean/BookSupport.lean`, `lean/Book.lean`):**
   For any finite-dimensional real Hilbert space $H$, any closed convex cone $Q \subseteq H$ (polyhedral or non-polyhedral, including second-order and PSD cones), and any finite sheet index $\kappa$, `Book Q κ` is a complete `CatZeroCone` (`HilbertBook.Book.cone`; an instance of the axiom class, not a proof that it is CAT(0)) whose cross-sheet inner product is governed by the exact support minimax law
   $$P_Q(x, y) \;=\; \min_{\substack{\|t\| = \|y\| \\ \langle t, q\rangle \ge \langle y, q\rangle\;\forall q \in Q}} \langle x, t\rangle.$$
   The gluing is structurally necessary: `Fold.product_opposite` and `Fold.same_split` (`lean/FoldStar.lean`) prove that pure Cartesian products `WithLp 2 (X × Y)` enforce equal component norms on opposite arms and cannot realise $r \ge 2$ stars.

2. **Exact Sharp Geometric Minima for Dimensions $1$ Through $7$ (`lean/HilbertBookMaster.lean`, `lean/TiltedSharp.lean`):**
   Over all complete `CatZeroCone` spaces (this includes every complete CAT(0) cone, so the lower bounds hold there; the upper-bound witnesses are only shown to be `CatZeroCone` spaces) $(X, \∔)$ carrying $n$ pairwise-opposite unit arms ($u_i \∔ u_j = 0$) and an isometrically embedded flat orthant $Y : \mathbb{R}_{\ge 0}^r \to X$ with linear arm pairings (allowing signed correlations) and strictly negative Schur form on $\mathbb{R}^r \setminus \{0\}$ (`feasibleDim r n`), the exact minimum arm counts for $r = 1, \dots, 7$ are:
   $$n_{\min}(1) = 11,\quad n_{\min}(2) = 14,\quad n_{\min}(3) = 16,\quad n_{\min}(4) = 19,\quad n_{\min}(5) = 20,\quad n_{\min}(6) = 22,\quad n_{\min}(7) = 24$$
   (`sharp_eleven`, `sharp_fourteen`, `sharp_three`, `sharp_four`, `sharp_five`, `sharp_six`, `sharp_seven`).
   At $r = 2, n = 14$, the Pythagorean $(3, 4, 5)$ correlation rows realise the exact isotropic Schur complement $S(x, y) = -\frac{1}{25} x^\top y$ without square roots (`lean/Fourteen.lean`, `lean/BookMinimum.lean`).

3. **Universal Signed Lower Barriers and Sub-$3r$ Upper Ceiling (`lean/SignedBarrier.lean`, `lean/TiltedSharp.lean`):**
   Simultaneous columnwise shearing removes the at-most-one positive correlation per axis allowed by $u_i \∔ u_j = 0$, yielding two strict lower barriers (`feasible_lower_bounds`) against a tilted symmetric orbit (`tilted_feasible`, `feasible_three_r`) and a rational $(5, 12, 13)$ three-block construction (`feasible_sub_three`):
   $$2 + 8\sqrt{r} \;<\; n_{\min}(r) \;\le\; \max\!\big(3r,\; \lfloor r + 4\sqrt{r} + 6\rfloor + 1\big) \qquad (r \ge 2),$$
   $$2r + \frac{2r}{r - 2\sqrt{r} - 1} \;<\; n_{\min}(r) \qquad (r \ge 12),$$
   $$n_{\min}(r) \;\le\; 8\lfloor r / 3\rfloor + 3(r \bmod 3) + 5 \;\le\; \frac{8}{3} r + \frac{17}{3} \;<\; 3r \qquad (r \ge 19).$$
   The intermediate bound $\frac{8}{3}r + 5$ holds only when $3 \mid r$: the middle quantity equals $\frac{8}{3}r + 5 + \frac{r \bmod 3}{3}$ (for example $56 > 55.67$ at $r = 19$, $59 > 58.33$ at $r = 20$). The bounds $\le \frac{8}{3}r + \frac{17}{3}$ and $< 3r$ for $r \ge 19$ are valid.
   In particular, $2 \le \liminf_{r\to\infty} n_{\min}(r)/r \le \limsup_{r\to\infty} n_{\min}(r)/r \le 8/3$, tightening the initial axis-only bound $8r + 3$ (`general_feasible`) by a factor of three.

4. **Simultaneous Four-Way Inertia, Rank, Winding, and Curvature Conservation on One Cone (`lean/PickDet.lean`, `lean/StarInertia.lean`, `lean/PickPhase.lean`, `lean/PickInertiaWinding.lean`, `lean/FoldDefect.lean`, `lean/HilbertBookMaster.lean`):**
   For any positive real distances $d_1, \dots, d_r > 0$ (arbitrary multiplicities allowed), any $r$ distinct regular samples $u_1, \dots, u_r > \max_k d_k$, and any positive ray weights $\ell_i = \log p_i$ (prime labels or arbitrary positive dilations `logArm`), the exact cleared Cauchy–Blaschke–Vandermonde determinant
   $$\det F \;=\; \frac{\prod_j \sqrt{2 d_j}\prod_{i<j}(-d_i - d_j)\prod_{i<j}(u_j - u_i)}{\prod_{i,j}(u_i - d_j)} \;\ne\; 0$$
   and coordinate-free Grassmann–Sylvester inertia transfer prove simultaneously on the same complete `Book` cone (`prime_log_fourteen`, `prime_log_general`):
   $$\operatorname{ind}_-\!\big(G_{\mathrm{bord}}(\log p)\big) - 1 \;=\; \operatorname{ind}_-\!\big(K_{1/B}\big) \;=\; \operatorname{rank}(F) \;=\; -\frac{1}{2\pi}\lim_{T\to\infty}\big(\Phi(ds, T) - \Phi(ds, -T)\big) \;=\; r,$$
   alongside exact ordered-fold defect conservation (`Fold.conservation`), even/odd unit-star defect saturation ($2\Delta_{\mathrm{int}} = 168$ at $n = 14$ and $(8r + 2)^2$ for every enumeration of the $8r+3$ arms), and vanishing defects with nonnegative signed Gram energy on the entire flat test sheet (`TestLaw`).

## Scope Boundaries and Verified Controls

- `feasibleDim` requires linear arm pairings on an isometric flat orthant; arbitrary nonlinear superadditive pairings lie outside the lower barrier.
- Primality supplies positive arm lengths $\log p_i > 0$; `weighted_index` is diagonal Sylvester congruence and uses no prime-distribution estimates.
- The winding identity governs finite Blaschke products (`invProd ds`); no analytic Rouché comparison with $\zeta(s)$ is claimed.
- `verify_hilbert_book.py` is an exact-arithmetic **cross-check**, not an independent proof of the sharp minima, which rest on the kernel-checked Lean development. It runs 143 checks (`fractions.Fraction`, zero bare `assert` statements): integer threshold inequalities `(n-3)^2 <= 64r < (n-2)^2` and `(n-r-6)^2 > 16r` for `r = 3..7` (these restate the arithmetic used in the Lean proofs and cover the lower side only through that arithmetic); explicit exact tilted witnesses at `n = n_min` for `r = 3, 4, 5, 6, 7` (negative definite Schur forms, with the same family one arm short rejected for `r = 5, 6, 7`); the sub-$3r$ block construction built exactly over $\mathbb{Q}(\sqrt r)$ and shown to have a negative definite Schur form for $r = 19, 20, 22, 23$ (with $r = 7, 10$ rejected as negative controls, since the construction is only claimed for $r \ge 19$); and the following negative controls: reciprocal Blaschke cancellation $\Theta_{1/2}\Theta_2 = 1 \implies K = 0$, an irrational isotropic $14$-arm counterexample falsifying unrestricted uniqueness outside the exchanged-pair ansatz (`Fourteen.py_unique`), Regime-I vs. Regime-II separation at $r = 16$ ($n = 35, 36$ ruled out), product-antipodal failure, and Sylvester/LDL pivot regression checks.

## Module Map & Reproduction

- `lean/CatZeroCone.lean` — self-contained axiomatisation (`CatZeroCone`, `IsOpposite`) of properties of complete CAT(0) cones, following Bridson–Haefliger 1999, Berg–Nikolaev 2008, and Reshetnyak 1968; it does not state the CAT(0) comparison inequality (see its docstring).
- `lean/DazeCounting.lean` — phase derivative and symmetric full-turn winding lemmas for elementary Blaschke factors.
- `lean/BookPath.lean`, `BookMetric.lean`, `BookSupport.lean`, `Book.lean`, `BookStar.lean`, `BookMaster.lean`, `BookMinimum.lean` — Hilbert-Book gluing functor, dual-cone minimax support law, and star–orthant realisation.
- `lean/StarBorder.lean`, `StarPick.lean`, `Fourteen.lean`, `SignedBarrier.lean`, `Apex.lean` — star Schur complements, signed columnwise shearing barriers, and $r = 1, 2$ witnesses.
- `lean/PickDet.lean`, `PickPhase.lean`, `StarInertia.lean`, `PickInertiaWinding.lean`, `FoldDefect.lean`, `FoldStar.lean` — Cauchy–Blaschke–Vandermonde determinant, coordinate-free inertia, phase winding, and ordered-fold curvature conservation.
- `lean/HilbertBookMaster.lean`, `lean/TiltedSharp.lean` — unified entrypoints, seven exact sharp minima ($r = 1, \dots, 7$), and the sub-$3r$ three-block ceiling.
- `verify_hilbert_book.py`, `check_all.py` — exact-arithmetic cross-check, and full `lean -DwarningAsError=true` + `leanchecker -v` + axiom-audit verifier.

```bash
# 1. Exact-arithmetic cross-check across all three strict Python modes
python3 -I -B verify_hilbert_book.py
python3 -I -O -B verify_hilbert_book.py
python3 -I -B -W error verify_hilbert_book.py

# 2. Full Lean 4.36.0 rebuild + leanchecker -v + global axiom audit
# (Build Mathlib via `lake build` first, or point --mathlib-root to an existing v4.36.0 Mathlib tree)
python3 -I -B check_all.py
```

## CI

`.github/workflows/hilbert-book-signed-inertia-ci.yml` runs `verify_hilbert_book.py` in the three modes (`-I -B`, `-I -O -B`, `-I -B -W error`) on Python 3.11, 3.12 and 3.13, requiring byte-identical output, and checks `SHA256SUMS`. A second job that builds Mathlib and runs `check_all.py` is available by manual dispatch only; it has not been run. No `lake-manifest.json` is committed (it would have to be generated by `lake update`, which needs network access to Mathlib).
