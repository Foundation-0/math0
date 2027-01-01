# Lucas and Fibonacci SNF Torsion

Pure-`Init` Lean 4.37.1 formalization of exact Fibonacci, Lucas, and 2x2 transfer-matrix Smith normal form (SNF) reductions for odd and even indices, including Cassini identities, determinant laws, and explicit unimodular factors.

## Contents

- `Scalar.lean`: 984 lines, 89 public theorems, `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Proves `Mat2` ring, determinant, scalar, and adjugate identities (`det_mul`, `mul_id`, `id_mul`, `mul_assoc`, `mul_adj`, `adj_mul`).

  - Proves closed-form powers and determinants of the transfer matrix (`transferPow_closed`, `transferPow_det`, `pres_det`).

  - Proves explicit odd-index unimodular inverses and diagonal SNF reduction (`odd_right_inv`, `odd_left_inv`, `pres_snf_odd`), alongside base even-index reductions (`v0_inv_right`, `uEven_inv`, `mEven_reduce`, `basis_neg1`, `vbase_det`).

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Verification

Compiled and checked with Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh` in an isolated directory (zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o Scalar.olean Scalar.lean
LEAN_PATH=. leanchecker --fresh Scalar
```

All 89 public theorems passed `#print axioms`: 18 depend on no axioms, and 71 depend only on `Classical.choice`, `Quot.sound`, and `propext`.
