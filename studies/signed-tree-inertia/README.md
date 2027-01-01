# Signed-square elimination chains and diagonal index examples

Pure-`Init` Lean 4.37.1 formalization of signed-square decompositions for rational quadratic forms and finite-rank dimension/coercivity criteria, paired with a deterministic Python verifier.

## Contents

- `SignedTreeInertia.lean`: 1635 lines, 136 public theorems, `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`. Uses `set_option maxHeartbeats 2000000` for rational-arithmetic normalization proofs.

  - Models scalar elimination via congruence shears (`complete_square`, `congruence_shear_scalar`) and signed elimination chains carrying nonzero scalar or 2x2 pivots. The legacy names `ETree`, `qTree` and `branchTree` refer to chains: `grow` has exactly one child.

  - Proves chain-form width, pivot nonvanishing, and quadratic evaluation equivalence (`linForm_width`, `weights_nonzero`, `sumSq_eq_evalForms`, `qTree_eq_evalForms`).

  - Proves index and coercivity bounds only for the fixed diagonal example `diagQ = 2x² + 3y² - 4z²` (`diag_coercive_kernel`, `diag_positive_index_le_two`, `diag_negative_index_le_one`, `diag_perturbed_neg_index_le_one`).

- The sign-counter theorem `inertia_covers` asserts `nPos + nNeg = n` for the defined pivots. No independence theorem for the linear forms or general equality of the counters with the inertia of `qTree` is proved.

- `Audit.lean`: reproducible axiom audit of all public theorems.

- `verify_signed_tree_inertia.py`: 416 lines, standalone Python standard library verifier with zero bare `assert` statements and deterministic output. It checks its own finite matrix-elimination implementation, not the Lean definitions.

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Verification

Compiled and checked with Lean 4.37.1 and `leanchecker --fresh` (isolated directory, zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o SignedTreeInertia.olean SignedTreeInertia.lean
LEAN_PATH=. leanchecker --fresh SignedTreeInertia
LEAN_PATH=. lean -DwarningAsError=true Audit.lean
```

All 136 public theorems passed `#print axioms` using only standard Lean axioms (`Classical.choice`, `Quot.sound`, `propext`).

Python verifier run across all three isolated modes (byte-identical stdout, empty stderr):

```bash
python3 -I -B verify_signed_tree_inertia.py
python3 -I -O -B verify_signed_tree_inertia.py
python3 -I -B -W error verify_signed_tree_inertia.py
```

Output SHA-256 across all three modes: `e1ec407b048e57de`.
