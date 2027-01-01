# DSS exponent arithmetic, glide parity and coefficient inequalities

Zero-import Lean 4.37.1 formalization of integer/rational exponent systems, sign parity, and coefficient inequalities motivated by DSS scaling. No PDE, field, weighted function space, operator, profile or analytic coercivity estimate is defined or proved. Derivations of the coefficients from Navier-Stokes, MHD, Boussinesq, Hall-MHD and modified SQG, and the weighted-space reductions, remain modelling assumptions.

## Contents

- `DssGlideTransfer.lean`: 1712 lines, 193 public theorems, zero imports (prelude only), zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Encodes rational exponents as integer fraction pairs (`Frac`) with equivalence and ordering proofs (`Frac.equiv_refl`, `Frac.equiv_symm`, `Frac.equiv_trans`, `Frac.lt_trans`).

  - Proves glide parity and determinant identities (`det_parityOp`, `det_conjParity`) alongside MHD/Hall balance and obstruction theorems (`hall_five_differences`, `hall_grouped_balance_excess`, `hall_critical_lorentz_deficit`, `inviscid_hall_gap`, `inviscid_hall_obstruction`).

  - Proves coefficient sign inequalities and polynomial window bounds over integer fraction data (`twoKappa_split`, `dilation_density_factor`, `msqg_interior_eq_neg_one`, `bracket_gap_identity`, `bouss_lambda_shape`, `poly_window_gap`, `poly_window_nonempty_iff`, `drift_edge_below_positive_hardy`, `four_d_classical_window_degenerate`, `msqg_kernel_13_over_4`).

- `smooth_weight_sqg_4dns_hallmhd.py`: 1229 lines, standalone Python standard library exploratory checks with zero bare `assert` statements. The `spec_*` outputs are floating-point radial FEM approximations, not proof. The seven false-comparison controls only confirm the failure path raises on deliberately false comparisons; they are not perturbation/mutation tests and do not establish verifier sensitivity.

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Verification

Compiled and checked with Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh` in an isolated directory (zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o DssGlideTransfer.olean DssGlideTransfer.lean
LEAN_PATH=. leanchecker --fresh DssGlideTransfer
```

All 193 public theorems passed `#print axioms`: 26 depend on no axioms, and 167 depend only on `Classical.choice`, `Quot.sound`, and `propext`.

Python verifier run across all three isolated modes (byte-identical stdout, empty stderr):

```bash
python3 -I -B smooth_weight_sqg_4dns_hallmhd.py
python3 -I -O -B smooth_weight_sqg_4dns_hallmhd.py
python3 -I -B -W error smooth_weight_sqg_4dns_hallmhd.py
```

Output SHA-256 across all three modes: `f06a5b101e19c8ee846a5623f7d7f0808e4a782a3bc66dedf676aa5db9875431`.
