# Unified Exact-$\mathbb{Q}/\mathbb{Q}[i]$ Schur–Cayley Certifier and Pure-`Init` Lean 4.36.0 Library

Block elimination under congruence is the same algebraic machine whether you are reducing an indefinite Hermitian Hessian, eliminating interior nodes of a resistor network, pushing forward a spherical Gram spectrum, or certifying passivity of a superconducting multiport. Rather than maintaining separate in-house checkers for each domain, this package puts the exact $\mathbb{Q}/\mathbb{Q}[i]$ certifier (`schur_cayley_certifier.py`, zero floats, zero bare `assert`s, Python stdlib only) alongside 31 universal Pure-`Init` Lean `4.36.0` theorems (`UnifiedSchurCayley.lean`, zero Mathlib, `leanchecker --fresh RC=0`) in one place.

## What Is Unification-Verified Here

1. **Hermitian Bunch–Kaufman Congruence & Haynsworth–Sylvester Inertia (`C1`):**
   - Exact $P M P^* = L D L^*$ over $\mathbb{Q}$ and $\mathbb{Q}[i]$ with $1\times 1$ real pivots and $2\times 2$ hyperbolic pivots $\begin{pmatrix}0 & z \\ \bar{z} & 0\end{pmatrix}$ ($\operatorname{In} = (1,1,0)$), verifying $P M P^* - L D L^* \equiv 0$ entrywise and emitting a rational/$\mathbb{Q}[i]$ negative-curvature witness $v$ ($v^* M v < 0$) whenever $n_- > 0$.
   - Exact Schur complement $M / D = A - B D^{-1} B^*$ and Haynsworth additivity $\operatorname{In}(M) = \operatorname{In}(D) + \operatorname{In}(M / D)$.
   - Formalized in `schur_2x2_congruence_identity`, `schur_2x2_spd_of_pos_pivots`, `schur_2x2_negative_witness`, `hyperbolic_2x2_pivot_indefinite`, `schur_3x3_block_elimination_identity`, `schur_3x3_spd_of_pos_pivots`, `schur_qi_2x2_hermitian_identity`, `schur_qi_2x2_spd_of_pos_pivots`, `schur_qi_hyperbolic_pivot_indefinite`, and `sylvester_scaling_preserves_sign`.

2. **Thomson–Schur Dirichlet-to-Neumann Map (`C2`):**
   - Grounded Laplacian elimination $\Lambda_2 = L_{BB} - L_{BI} L_{II}^{-1} L_{IB}$ with exact Thomson minimum-dissipation excess $V^\top L V - V_B^\top \Lambda_2 V_B = (V_I - V_I^*)^\top L_{II}(V_I - V_I^*) \ge 0$, Rayleigh conductance monotonicity, and $Y$–$\Delta$ star-mesh exactness.
   - Formalized in `thomson_star_dtn_identity`, `thomson_star_minimum_dissipation`, `thomson_star_equality_iff_harmonic`, `thomson_dtn_shift_invariant`, `thomson_dtn_series_contraction`, and `thomson_rayleigh_series_monotone`.

3. **Thomson–Schur Generating Function & Bordered Cayley–Menger Volume (`Caelis`):**
   - Exact Faddeev–LeVerrier recurrence for $\det(I_d + \lambda S) = \sum_{p=0}^d e_p(S)\lambda^p$ and adjugate resolvent $B_m(S) = e_m I_d - S B_{m-1}$ satisfying $\det(I_d + \lambda S)\,u^\top(I_d + \lambda S)^{-1} u = \sum_{m=0}^{d-1} \lambda^m u^\top B_m(S) u$, plus bordered Gram conditional volume $\det G(u_1, \dots, u_k, w) = \det G(u_1, \dots, u_k)\cdot (w^\top w - b^\top G_k^{-1} b)$.
   - Formalized in `caelis_bordered_gram_2d_schur`, `caelis_bordered_gram_2d_nonneg`, `caelis_bordered_gram_3d_schur`, `caelis_bordered_gram_3d_nonneg`, and `caelis_faddeev_leverrier_2x2_resolvent`.

4. **$\mathbb{Q}[i]$ Cayley Scattering & `0-π` Qubit Mode Decoupling (`P538`):**
   - Exact $\mathbb{Q}[i]$ scattering map $S = (\tilde{Z} - I)(\tilde{Z} + I)^{-1}$ (and admittance dual $S = (I - \tilde{Y})(I + \tilde{Y})^{-1}$) for unequal port impedances $Z_0 = \operatorname{diag}(r_1^2, \dots, r_n^2)$, certifying lossless unitarity $S^\dagger S = I$, reciprocity $S = S^\top$, and the exact dissipative passivity congruence $I - S^\dagger S = 2(I + \tilde{Y}^\dagger)^{-1}(\tilde{Y} + \tilde{Y}^\dagger)(I + \tilde{Y})^{-1}$.
   - Exact `0-π` reduced-flux map $M = \begin{pmatrix}0&1&1\\1&0&1\\1&1&0\end{pmatrix}$ ($\det M = 2$) diagonalizing symmetric $\mathsf{C}, \mathsf{L}^\star$ and deriving the exact linear fabrication-asymmetry leakage law $(M^\top \mathsf{C} M)_{\theta\zeta} = 2 C \varepsilon_C$ (`1/5` at $C = 10, \varepsilon_C = 1/100$) and $(M^\top \mathsf{L}^\star M)_{\varphi\zeta} = \frac{-2\varepsilon_L}{L(1 - \varepsilon_L^2)}$ (`-40/9999` at $L = 5, \varepsilon_L = 1/100$).
   - Formalized in `p538_cayley_scalar_passivity_identity`, `p538_cayley_scalar_lossless_iff`, `p538_cayley_scalar_passive_iff`, `p538_cayley_2x2_lossless_unitary_reciprocal`, `p538_zero_pi_det_M_eq_two`, `p538_zero_pi_capacitance_leakage_identity`, `p538_zero_pi_schur_theta_eff_identity`, and `p538_zero_pi_inductance_leakage_identity`.

5. **Exact Rational Interval Krawczyk–Schur & Delsarte / $\mathbb{F}_q$ Checkers + Spectral Inertia Guards:**
   - Outward-rounded rational interval arithmetic (`IntervalQ`, exact `math.isqrt` bounds) used to independently re-certify all 127 equilibria in `Foundation-0/point-charges` (including $n=8 \to 51 > 49$), exact binomial Krawtchouk–Delsarte checker (`18/18` `Foundation-0/gfq-codes` `main`, `1,519/1,519` PR `#19`), and exact $\mathbb{F}_q$ generator/parity-check/projective-distance checker (`15/15` `Foundation-0/math0#4`).
   - Formalized in `spectral_inertia_trace_guard_counterexample` ($H = -I_3 \implies 0 \cdot 3 < (-3)^2$) and `ropt_regime2_crossover_sharpness` ($b u \le r t \land t(u+t) < b S \implies r t^2 + b u^2 < b r S$).

## Scope and Axiom Accounting

- **Lean `4.36.0` (Pure `Init`, zero Mathlib):** All 31 declarations compile with zero warnings, zero `sorry`, zero custom axioms, and zero `Lean.ofReduceBool`, passing `leanchecker --fresh` (`RC=0`). By `#print axioms` (`VerifyAxioms.lean`), 2 theorems depend on `[]`, 2 depend on `[propext, Quot.sound]`, and 27 depend on standard Lean axioms `[propext, Classical.choice, Quot.sound]` via Pure-`Init` `grind`.
- **Novelty (`N0` / `N1`):** Haynsworth inertia additivity, Thomson's minimum-dissipation principle, Faddeev–LeVerrier, Cayley scattering, and `0-π` circuit quantization are classical (`N0`); the contribution here is their unified zero-float $\mathbb{Q}/\mathbb{Q}[i]$ implementation, exact `0-π` fabrication-leakage Schur closure, and Pure-`Init` Lean `4.36.0` formalization (`N1`).

## Replay

```bash
python3 -I -B schur_cayley_certifier.py --self-test
python3 -I -O -B test_schur_cayley_certifier.py
python3 -I -B -W error test_schur_cayley_certifier.py
lake build UnifiedSchurCayley
lake env lean VerifyAxioms.lean
LEAN_PATH=.lake/build/lib/lean leanchecker --fresh UnifiedSchurCayley
```
