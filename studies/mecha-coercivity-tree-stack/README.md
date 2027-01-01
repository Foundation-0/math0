# Finite skew-form identities and one-level tree-stack scheduling

Pure-`Init` Lean 4.37.1 formalization of finite blockwise skew-form identities and one-level adjacent-exchange scheduling bounds, paired with a deterministic Python verifier.

## Contents

- `MechACoercivityTreeStack.lean`: 1660 lines, 153 public theorems, `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Applies the fact that a skew form vanishes on the diagonal to finite `Int` forms and blocks, yielding the stated conditional invariance of coercivity gaps, and Young-payment strict bounds (`skew_orthogonality`, `coercive_gap_exact`, `skew_of_zones`, `young_split`, `young_payment_bound`).

  - Proves rooted-tree peak/path equality under `PortsZero` (every retained port weight zero), one-level child-order exchange relative to the supplied list, and path/materialization bounds (`treeSize_pos`, `peak_eq_maxPath`, `chain543_peak`, `chain543_path_agrees`, `materialization_bound`).

- `orderChildren_optimal` is a legacy name: the sorted list is a permutation and does not raise the input peak. It does not compare with all permutations or optimize a tree recursively; `Tree.peak` uses stored child order and `node_child_order` reorders one level.

- `supportProduct_zero` records the product of two defined disjoint indicators, not a physical force or exterior-weight statement.

- `Audit.lean`: reproducible axiom audit of all public theorems.

- `verify_mechA_tree_stack.py`: 347 lines, standalone Python standard library verifier with zero bare `assert` statements and deterministic output. Its finite arithmetic and scheduling checks do not verify Lean proofs.

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Verification

Compiled and checked with Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh` in an isolated directory (zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o MechACoercivityTreeStack.olean MechACoercivityTreeStack.lean
LEAN_PATH=. leanchecker --fresh MechACoercivityTreeStack
LEAN_PATH=. lean -DwarningAsError=true Audit.lean
```

All 153 public theorems passed `#print axioms`: 37 depend on no axioms, and 116 depend only on `Classical.choice`, `Quot.sound`, and `propext`.

Python verifier run across all three isolated modes (byte-identical stdout, empty stderr):

```bash
python3 -I -B verify_mechA_tree_stack.py
python3 -I -O -B verify_mechA_tree_stack.py
python3 -I -B -W error verify_mechA_tree_stack.py
```

Output SHA-256 across all three modes: `b9816fe35e90253961dbcd8732f367ba4866119c030ea16e1764d47df5c61f66`.
