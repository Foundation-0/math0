# Mechanism A Coercivity and Tree-Stack Peak

Pure-`Init` Lean 4.37.1 formalization of zone-local skew coercivity invariance and optimal post-order elimination peak bounds for rooted trees, paired with a deterministic Python verifier.

## Contents

- `MechACoercivityTreeStack.lean`: 1658 lines, 153 public theorems, `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Proves finite `Int` skew orthogonality, zone-local invariance of coercivity gaps, and Young-payment strict bounds (`skew_orthogonality`, `coercive_gap_exact`, `skew_of_zones`, `young_split`, `young_payment_bound`).

  - Proves rooted-tree post-order peak equivalence, optimal child-order exchange, and path-sum materialization bounds (`treeSize_pos`, `peak_eq_maxPath`, `chain543_peak`, `chain543_path_agrees`, `materialization_bound`).

- `verify_mechA_tree_stack.py`: 347 lines, standalone Python standard library verifier with zero bare `assert` statements and deterministic output.

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Verification

Compiled and checked with Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh` in an isolated directory (zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o MechACoercivityTreeStack.olean MechACoercivityTreeStack.lean
LEAN_PATH=. leanchecker --fresh MechACoercivityTreeStack
```

All 153 public theorems passed `#print axioms`: 37 depend on no axioms, and 116 depend only on `Classical.choice`, `Quot.sound`, and `propext`.

Python verifier run across all three isolated modes (byte-identical stdout, empty stderr):

```bash
python3 -I -B verify_mechA_tree_stack.py
python3 -I -O -B verify_mechA_tree_stack.py
python3 -I -B -W error verify_mechA_tree_stack.py
```

Output SHA-256 across all three modes: `b9816fe35e90253961dbcd8732f367ba4866119c030ea16e1764d47df5c61f66`.
