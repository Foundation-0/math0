# Unitary Orbit Rank, Linear Recurrence Gaps, Intensional Combinator Gates, and 3D Chirality

This study packages a standalone Lean 4.37.1 proof file (38 public theorems, zero external imports) and an exact Python standard library verifier. Together they verify unitary orbit rank limits, linear recurrence history-operator and error bounds, `{S, F}` combinator gate conservation rules, and 3D mirror distance invariance and signed-volume reversal.

## Contents

- `QgkGdnSkiCore.lean`: 38 public theorems, Lean 4.37.1 `Init` prelude only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

- Unitary orbit rank core (11 theorems): proves `N^2 - sum m_j^2` (pure `2N - 2`, simple `N(N - 1)`, ratio `N / 2`), `SU(4)` `12 -> 0` resonance collapse (`su4_resonance_12_to_0_and_flat_3`), the two-draw Gram rule `r * K^2 = 2 * K` (`qgk_thm_f5_uniform_active_spectrum`), and `(4^eta - 1) % 2^eta = 2^eta - 1` remainders (`vgg_nondivisor_omissions`).

- Linear recurrence gap core (8 theorems): proves the geometric zero-mode (`history_geometric_zero_mode`), the `r = 2` sum-of-squares bound `||B_2^T z||^2 >= ||z||^2` alongside `2^4 = 16` growth (`history_hyperbolicity_sos_r2`), finite-horizon telescoping (`gdn_defect_telescoping`), 2D delta-rule value attainment, and two-path endpoint dominance.

- `{S, F}` combinator gate core (13 theorems): proves by structural induction that disabling `X2 = S * F` splitting keeps zero unprotected `S` leaves (`sfStep_noX2_preserves_zero`) so no `X2` tree reaches `S`, checks executable `X2`-only reduction examples to `S` (10 copies) and `F` (13 copies), shows confluence failure without head gating, and proves `{F}`-only size decrease.

- 3D mirror chirality core (6 theorems): proves squared-distance mirror invariance (`distSq3_mirror_invariant`), volume sign reversal (`orientVol_mirror_negates`), edge polarization (`gram_polarization_3d`), Lagrange Gram-determinant `(det3 u v w)^2 = gramDet3 u v w`, the asymmetric tetrahedron witness, and Pauli `Im(Tr((2 A(u))(2 A(v))(2 A(w)))) = 2 * det3 u v w`.

- `check_axioms.lean`: runs `#print axioms` on all 38 public theorems in `QgkGdnSkiCore`.

- `verify_qgk_gdn_ski.py`: 979 lines, exact integer, `fractions.Fraction`, and `Q(i)` verifier using only the Python standard library (zero floats, zero bare `assert`s). Checks `SU(2^eta)` ranks (`eta = 1` to `4`), 75 support patterns, `16 x 16` Gram determinant `1/4096`, `32 x 32` spin nullity, `9 x 9` Spin-1 swap rules, 297,430 `X2` trees, and 12-point 3D chirality.

- `SHA256SUMS.txt`: SHA-256 checksums for the four verified files in this directory.

## Scope Limits

This study verifies exact integer, rational, Gaussian-rational, and finite-tree algebraic cores. It does not formalize continuous Fréchet derivatives of matrix exponentials over real manifolds or infinite-chain operator limits.

The Lean orbit dimensions and resonance-loss formulas are arithmetic definitions, not geometric orbit-dimension theorems; the Python verifier uses finite exact matrix examples. No theorem reconstructs a configuration from distances and an orientation sign. The executable positive reduction examples are not linked by a proved soundness lemma to the relational SFSteps; enumerated copy minima are relative to the implemented strategy, not arbitrary reductions. The decoder-score comparison is a two-label illustrative calculation, and the derivative-at-zero entry is from the given formula, not an independently tested derivative.

## Verification

Compiled and checked in this directory with Lean 4.37.1 and `leanchecker` (zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o QgkGdnSkiCore.olean QgkGdnSkiCore.lean
LEAN_PATH=. leanchecker --fresh QgkGdnSkiCore
LEAN_PATH=. lean -DwarningAsError=true check_axioms.lean
```

All 38 public theorems passed `#print axioms`: 6 depend on no axioms, 2 depend only on `propext`, 7 depend only on `propext` and `Classical.choice`, and 23 depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Python verifier checked across three isolated modes (byte-identical 5,135-byte JSON output, empty stderr):

```bash
python3 -I -B verify_qgk_gdn_ski.py
python3 -I -O -B verify_qgk_gdn_ski.py
python3 -I -B -W error verify_qgk_gdn_ski.py
```

Output SHA-256 across all three modes: `e587e8c84ce33f7b0246679f5eb2bb41645a70f877d99aa0095b0352e92840c3`.
