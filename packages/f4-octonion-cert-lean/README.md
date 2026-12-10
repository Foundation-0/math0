<!-- SPDX-License-Identifier: Apache-2.0 -->
# Octonion Composition Algebra, Albert Jordanators & $W(F_4)$ Invariants (Pure-`Init` Lean `4.36.0`)

A zero-import Lean `4.36.0` certificate (`168/168` public theorems reporting literal `[]` empty axioms; zero Mathlib, zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero `sorry`) paired with an exact-$\mathbb{Q}$ Python algebra, Molien Hilbert-series, intrinsic-Hessian, and orbit-kernel verifier.

## Lean Certificate (`F4OctonionCert.lean`, `168/168 []`)

- **Constructive integer ring & reflective polynomial normalizer (`cert_sound`, `rcert_sound`):** Eliminates `Classical.choice`, `propext`, and `Quot.sound` dependencies completely while proving quaternion associativity (`quat_assoc`), left/right octonion alternativity (`oct_left_alt`, `oct_right_alt`), octonion composition norm (`oct_norm_mul`), nonassociativity (`oct_nonassoc_witness`), the left-nested Jacobi defect (`oct_jacobi_defect`: `-12 e_7`), right-nucleus scalarity (`oct_right_nucleus_scalar`), and left-multiplication commutant rigidity (`oct_left_endo_scalar`, $\mathrm{End}_{\mathbb{O}_L}(\mathbb{O}) = \mathbb{R} I_8$).
- **Jordan algebra separation ($J_3(\mathbb{O})$ vs. $J_4(\mathbb{O})$):** Proves universally that every $3 \times 3$ Hermitian diagonal matrix `diag3 a b c` commutes in the Jordanator with any $3 \times 3$ Hermitian octonion matrix (`j3_diag_offdiag_jordan_zero`), while exhibiting the $4 \times 4$ Hermitian witness (`j4_witness_hermitian`) whose integer-scaled Jordanator equals $-2 e_6$ at $(2,4)$ and $+2 e_6$ at $(4,2)$ (corresponding to $\mp \frac{1}{2} e_6$ under the $\frac{1}{2}(AB + BA)$ product) and vanishes elsewhere (`j4_jordanator_24`, `j4_jordanator_42`, `j4_jordanator_other_zero`, `j4_not_jordan`).
- **Cartan & traceless Albert invariants:** Certifies invariance and orbit separation for `J6` under $W(F_4)$ (`J6_b4_invariant`, `J6_r4_2`, `J6_separates_orbits`), $B_4$ quartic separation (`b4_p4_invariant_and_separates`), isotropic degree-$2$/degree-$4$ suppression (`b4_quadratic_isotropic`, `b4_quartic_reduction`, `f4_general_quartic_isotropic`), and the degree-$3$ vs. antipodal-even split on the traceless $J_3(\mathbb{O})_0$ diagonal plane (`s3_j3o0_det3_invariant_odd_separates`, `s3_j3o0_even_deg2_deg4_isotropic`, `f4_linear_antipodal_vanishes`, `f4_cubic_antipodal_vanishes`, `f4_quintic_antipodal_vanishes`).

## Exact-$\mathbb{Q}$ Python Companion (`f4_octonion_verify.py` & `test_f4_octonion_verify.py`)

- Computes exact group closures and Molien Hilbert series for the four section actions ($W(F_4)$ order $1152$, $W(B_4)$ order $384$, $S_3$ order $6$, and $S_3 \times \mathbb{Z}_2$ order $12$), verifying exact commuting-endomorphism ranks ($12/16$ and $63/64$), $30$ dense rational $J_3(\mathbb{O})$ pairs, unit-sphere Hessian eigenvalues of $J_6$ at short/long roots ($\mp 2$) and generic rank $3$ at $(1,2,3,5)$, exact rational kernel transitions across degrees $1\dots 6$, and $6/6$ fail-closed negative controls (zero floating-point operations).

## Scope Boundaries

- `j3_diag_offdiag_jordan_zero` certifies diagonal $\times$ arbitrary Hermitian pairs in Lean, supplemented by $30$ deterministic dense rational pairs in Python; it is not a formal proof of the full Albert classification theorem.
- `F4OctonionCert.lean` uses $13$ scoped `set_option maxRecDepth` / `maxHeartbeats ... in` bounds for reflective polynomial reductions; zero global `set_option` declarations or external imports are used.

## Verification

```bash
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh F4OctonionCert
lake env leanchecker --fresh VerifyAxioms

PYTHONDONTWRITEBYTECODE=1 python3 -I -B f4_octonion_verify.py --check --live-lean
PYTHONDONTWRITEBYTECODE=1 python3 -I -B test_f4_octonion_verify.py
```
