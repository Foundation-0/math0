# Signed Tree Inertia

Pure-`Init` Lean 4.37.1 formalization of Schur-complement inertia counts and finite-rank coercivity defects for rational quadratic forms, paired with a deterministic Python verifier.

## Contents

- `SignedTreeInertia.lean`: 1632 lines, 136 public theorems, `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`. Uses `set_option maxHeartbeats 2000000` for rational-arithmetic normalization proofs.

  - Models scalar elimination via congruence shears (`complete_square`, `congruence_shear_scalar`) and signed elimination trees carrying nonzero scalar or 2x2 pivots.

  - Proves tree-form width, pivot nonvanishing, and quadratic evaluation equivalence (`linForm_width`, `weights_nonzero`, `sumSq_eq_evalForms`, `qTree_eq_evalForms`).

  - Proves finite-rank inertia and coercivity bounds on concrete signed trees (`diag_coercive_kernel`, `diag_positive_index_le_two`, `diag_negative_index_le_one`, `diag_perturbed_neg_index_le_one`).

- `verify_signed_tree_inertia.py`: 416 lines, standalone Python standard library verifier with zero bare `assert` statements and deterministic output.

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Verification

Compiled and checked with Lean 4.37.1 and `leanchecker --fresh` (isolated directory, zero errors, zero warnings):

```bash
lean --root=. -o SignedTreeInertia.olean SignedTreeInertia.lean
LEAN_PATH=. leanchecker --fresh SignedTreeInertia
```

All 136 public theorems passed `#print axioms` using only standard Lean axioms (`Classical.choice`, `Quot.sound`, `propext`).

Python verifier run across all three isolated modes (byte-identical stdout, empty stderr):

```bash
python3 -I -B verify_signed_tree_inertia.py
python3 -I -O -B verify_signed_tree_inertia.py
python3 -I -B -W error verify_signed_tree_inertia.py
```

Output SHA-256 across all three modes: `e1ec407b048e57de`.
