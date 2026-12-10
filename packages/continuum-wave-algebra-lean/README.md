# ContinuumWaveAlgebra (`Pure-Init` Lean 4.36.0)

Pulsed mathematical transformations applied to statistical continuums obey sharp algebraic laws that do not depend on floating-point approximations or asymptotic heuristics, because their contraction thresholds, ordering asymmetries, chiral sign inversions, and fixed-point collapses are already fixed at the level of exact rational and integer algebra. This package formalizes four of those laws in Pure-`Init` Lean `4.36.0` — zero Mathlib, zero `sorry`, zero `native_decide`, and literally `[]` axioms across all **388** public theorems (zero `propext`, zero `Classical.choice`, zero `Quot.sound`), replayed independently by `leanchecker --fresh` and cross-checked by a stdlib-only exact-$\mathbb{Q}$ Python oracle (`fractions.Fraction`, zero floats, zero bare `assert`s).

## Verified theorem suites

1. **Wishart Möbius pulsed-wave contraction and the $a_c = 1$ transcritical bifurcation (`ContinuumWaveAlgebra/WishartMobiusWave.lean`, 39 public theorems):**
   Models the exact rational spectral pulse $f_a(\lambda) = \frac{\lambda}{\lambda + a}$ on positive eigenvalues $\lambda > 0, a > 0$ using unquotiented rationals `RatZ`.
   - **Strict condition-number contraction (`kappa_step_exact_formula`, `kappa_strict_contraction`, `kappa_iter_strict_decreasing`):** For all $0 < \lambda_{\min} < \lambda_{\max}$ and $a > 0$,
     $$\kappa_1 = \frac{f_a(\lambda_{\max})}{f_a(\lambda_{\min})} = \kappa_0 \cdot \frac{\lambda_{\min} + a}{\lambda_{\max} + a}, \qquad 1 < \kappa_1 < \kappa_0,$$
     paired with the cleared-denominator integer equivalence $\lambda_{\max}(\lambda_{\min}+a) < \lambda_{\max}(\lambda_{\max}+a) \iff \lambda_{\min} < \lambda_{\max}$ (`int_kappa_contraction_iff`).
   - **Transcritical bifurcation at $a_c = 1$ (`transcritical_bifurcation_summary`):**
     - Subcritical ($0 < a < 1$): unique positive fixed point $\lambda^* = 1 - a$ (`subcritical_fixedPt`, `subcritical_fixedPt_unique`), exact signed-error contraction $f_a(\lambda) - (1-a) = \frac{a}{\lambda+a}(\lambda - (1-a))$ (`subcritical_error_identity`), and inductively invariant monotone basins $\lambda < f_a(\lambda) < 1-a$ below $\lambda^*$ and $1-a < f_a(\lambda) < \lambda$ above (`subcritical_basin_below`, `subcritical_basin_above`).
     - Critical ($a = 1$): no positive fixed point (`critical_no_pos_fixedPt`), exact $t$-pulse closed form $f_1^{(t)}(\lambda) = \frac{\lambda}{1 + t\lambda}$ proved by induction on $t : \mathbb{N}$ (`critical_iter_closed_form`), and algebraic ceiling $f_1^{(t)}(\lambda) < 1/t$ (`critical_iter_algebraic_bound`).
     - Supercritical ($a > 1$): strict one-step decay $0 < f_a(\lambda) < \lambda/a$ (`supercritical_strict_decay`) and geometric extinction $0 < f_a^{(t)}(\lambda) < \lambda/a^t$ for all $t \ge 1$ (`supercritical_iter_geometric_decay`).
   - **Exact witnesses at $a = 3/20$ ($\lambda^* = 17/20$):** Starting from $\kappa_0 = 1000$, $(\lambda_{\max}, \lambda_{\min}) = (1000, 1)$ collapses through $\kappa_1 = 23000/20003 \to \kappa_2 = 469000/460009$ (`witness_a3_20_kappa1000_high`), while $(1, 1/1000)$ collapses through $\kappa_1 = 3020/23 \to \kappa_2 = 9460/469$ (`witness_a3_20_kappa1000_unit`).

2. **Symmetric Strang-splitting commutator cancellation (`ContinuumWaveAlgebra/StrangWaveSplitting.lean`, 30 public theorems):**
   Builds a constructive zero-axiom non-commutative polynomial normalizer (`nc_ring_eq`) over any associative unital $\mathbb{Z}$-algebra `AssocIntAlg M` with a central pulse-step parameter $\varepsilon$, instantiated explicitly for both $2\times 2$ (`Mat2`) and $3\times 3$ (`Mat3`) matrices.
   - **Lie–Trotter asymmetry (`lieTrotter_asymmetry`):** $(I + \varepsilon A)(I + \varepsilon B) - (I + \varepsilon B)(I + \varepsilon A) = \varepsilon^2 [A, B]$.
   - **Linearized Strang expansion (`strangLin4_exact_expansion`, `strangLin4_vs_B_outer`, `strangLin4_equal_sq_pure_cubic`):** $(2I + \varepsilon A)(I + \varepsilon B)(2I + \varepsilon A) = 4I + 4\varepsilon(A+B) + \varepsilon^2(A^2 + 2AB + 2BA) + \varepsilon^3 ABA$ eliminates $[A, B]$ at $O(\varepsilon^2)$; its $A$-outer vs $B$-outer difference is $\varepsilon^2(A^2 - B^2) + \varepsilon^3(ABA - BAB)$, which becomes purely cubic whenever $A^2 = B^2$.
   - **Second- and third-order exponential Strang (`strangE2_matches_joint_order2`, `strangE2_vs_B_outer_order3`, `strangE3_cubic_bch_defect`, `strangE3_cubic_vs_B_outer`, `double_comm_sum_eq_nested_comm`):** For all matrices $A, B$ without assuming $A^2 = B^2$, both match the joint flow through $O(\varepsilon^2)$ identically; the exact cubic Baker–Campbell–Hausdorff defect is $-\frac{1}{24}[A,[A,B]] + \frac{1}{12}[B,[B,A]]$ against $E_3(\varepsilon(A+B))$, and $\frac{1}{8}(-[A,[A,B]] + [B,[B,A]]) = \frac{1}{8}[[A,B], A+B]$ between $A$-outer and $B$-outer brackets (proved in exact cleared-denominator integer form, scale $13824$).
   - **Obstruction witnesses:** $2\times 2$ Cayley rotation $5Q_5$ vs $\operatorname{diag}(10,1)$ ($[5Q_5, D]_{01} = 36$), Walsh–Hadamard $H_2$ vs $\operatorname{diag}(3,1)$ ($[H_2, D]_{01} = -2$, $[H_2,[H_2,D]]_{00} = 4$), and $3\times 3$ Cayley $7Q_7$ vs $\operatorname{diag}(5,2,1)$ ($[7Q_7, D]_{01} = -6$, $[7Q_7,[7Q_7,D]]_{00} = -24$).

3. **Chiral $SO(3)$ vs improper $O(3)\setminus SO(3)$ wave invariance and sign-flip obstruction (`ContinuumWaveAlgebra/ChiralCayleyWave.lean`, 30 public theorems):**
   Uses universal $3\times 3$ determinant multiplicativity (`Mat3.tripleDet_mulVec`, `Mat3.det_mul` in `MatrixAlgebra.lean`) to separate metric invariants from orientation.
   - **Scaled-orthogonal dichotomy (`scaledOrth_det_dichotomy`):** Every $M \in \mathrm{Mat}_3(\mathbb{Z})$ with $M^\top M = s^2 I_3$ satisfies $\det M = +s^3$ ($SO(3)$) or $\det M = -s^3$ ($O(3)\setminus SO(3)$).
   - **Shared metric invariants (`gram_invariance`, `sqDist_invariance`, `cayleyMengerDet_eq_eight_volSq`, `cayleyMenger_invariance`):** Both proper and improper orthogonal waves preserve inner products, pairwise squared distances, Gram matrices, and the $5\times 5$ Cayley–Menger determinant $\mathrm{CM}(x_0,x_1,x_2,x_3) = 8(\det[x_1-x_0, x_2-x_0, x_3-x_0])^2$.
   - **Chiral obstruction & pulse parity (`so3_chiral_preserved_rat`, `improper_o3_chiral_flipped_rat`, `improper_o3_breaks_chirality`, `so3_pow_det`, `improper_pow_parity`):** Proper $SO(3)$ waves preserve $\det[Qx_1,Qx_2,Qx_3] = +\det[x_1,x_2,x_3]$ for every pulse $t \in \mathbb{N}$, whereas improper $O(3)\setminus SO(3)$ waves strictly invert orientation on every non-degenerate frame and every odd pulse $2k+1$.
   - **Universal parametric families & concrete witness:** Proved universally for every 3D Euler–Rodrigues / Cayley matrix $M(a,b,c,d)$ (`cayleyMat3_proper`) and every 3D Householder reflection $H(u,v,w)$ (`householderMat3_improper`), witnessed concretely by $Q_7 = \frac{1}{7}M(1,1,2,1)$ vs $R_9 = \frac{1}{9}H(1,2,2)$ on $(1,0,0), (0,2,1), (1,-1,3)$ ($\det = +7, \mathrm{CM} = 392$): identical Gram and Cayley–Menger invariants, $+7$ under $Q_7$ vs $-7$ under $R_9$.

4. **Alternating orthoprojector $\Pi_{W^\perp}$ and radial normalization vs oblique scaling (`ContinuumWaveAlgebra/OrthogonalRadialWave.lean`, 41 public theorems):**
   - **Universal inner-product projector laws (`ScaledOrthProj`):** Complement idempotence $P_\perp^2 = P_\perp$, symmetry, mutual orthogonality $\langle P_\perp x, Py\rangle = 0$, exact Pythagorean energy split $\|P_\perp x\|^2 + \|Px\|^2 = \|x\|^2$, non-expansive contraction $\|P_\perp x\|^2 \le \|x\|^2$, scalar commutation $P_\perp(cx) = c P_\perp x$, and ray invariance $\cos^2(P_\perp(c P_\perp x), P_\perp x) = 1$.
   - **1-pulse alternating fixed point (`alternating_orth_radial_one_pulse_fixed_point`):** Whenever $P_\perp$ is idempotent and commutes with scalar rescaling while radial normalization $R$ rescales every vector and is idempotent on its image, $(R \circ P_\perp)^{t+1}(x) = (R \circ P_\perp)(x)$ for every $t \in \mathbb{N}$.
   - **Oblique-scaling commutator & multi-pulse trajectory (`perpMat_diag_comm_formula`, `oblique_diag_breaks_commutativity`, `witness_oblique_scaling_multi_pulse_trajectory`, `witness_oblique_not_projectively_idempotent`):** For any 3D rank-1 complement $P_{u^\perp} = I_3 - \frac{uu^\top}{\|u\|^2}$ and diagonal $D = \operatorname{diag}(d_0,d_1,d_2)$, $[\|u\|^2 P_{u^\perp}, D]_{ij} = u_i u_j (d_i - d_j)$. For $u = (1,2,2)$ ($\|u\|^2 = 9$), $x = (-1,4,1)$ lands on the exact unit-sphere fixed point $z_1 = (-2/3, 2/3, -1/3) \in S^2 \cap W^\perp$ in one pulse (energy split $9 + 9 = 18$), whereas oblique $D = \operatorname{diag}(4,1,1)$ leaks $x_0 = (-2,2,-1)$ out of $W^\perp$ ($u \cdot Dx_0 = -6$) and drives a strictly non-collinear trajectory $x_0 \to (-22/3, 10/3, 1/3) \to (-242/9, 74/9, 47/9)$ across three pairwise distinct rays.

## Scope and boundaries

What the Lean `4.36.0` kernel and `leanchecker --fresh` certify: all **388** public theorems across `ZeroAxiomArith.lean` (169), `MatrixAlgebra.lean` (79), `WishartMobiusWave.lean` (39), `StrangWaveSplitting.lean` (30), `ChiralCayleyWave.lean` (30), and `OrthogonalRadialWave.lean` (41), each depending on literally `[]` axioms. What remains outside the formal boundary: floating-point rounding drift, continuous-time ODE error tails beyond the algebraic polynomial degrees verified here, and empirical dataset or neural-network wave dynamics. Status: formally verified by the Lean kernel; not peer reviewed.

## Replaying the verification

```sh
cd packages/continuum-wave-algebra-lean
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh ContinuumWaveAlgebra
python3 -I -B verify_continuum_wave_algebra.py --json
python3 -I -B test_continuum_wave_algebra.py -v
```

## License

Apache-2.0 (see [LICENSE](LICENSE)).
