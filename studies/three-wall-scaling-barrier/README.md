# Three-Wall Scaling Barrier

Pure-`Init` Lean 4.37.1 formalization of exact scaling exponents, disjoint-support commutator elimination, and the smooth-weight Hardy threshold for modified SQG models, paired with a deterministic Python verifier.

## Contents

- `ThreeWallScalingBarrier.lean`: 690 lines, 65 public theorems, `import Init` only, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Encodes exact rational pairs (`RatPair`) for `dilExp(d, alpha) = 1 - d / (4 * alpha)`, energy exponent `E(d, alpha) = (d + 2) / (2 * alpha) - 2`, and essential spectral threshold `1 + (4 / 5) * w`.

  - Proves sign characterizations (`dil_neg_iff`, `dil_zero_iff`, `dil_pos_iff`), disjoint-support commutator cancellation (`cross_zero_of_disjoint`, `overlap_commutator_one`), and smooth-weight Hardy comparisons (`smooth_gap_nonneg`, `singular_strictly_below_smooth`).

  - Proves modified SQG exponent identities (`modSqg_scalar_square_power`, `modSqg_gradient_exponent`).

- `verify_three_wall_pde.py`: 280 lines, standalone Python standard library verifier with zero bare `assert` statements and deterministic output.

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Verification

Compiled and checked with Lean 4.37.1 and `leanchecker --fresh` (isolated directory, zero errors, zero warnings):

```bash
lean --root=. -o ThreeWallScalingBarrier.olean ThreeWallScalingBarrier.lean
LEAN_PATH=. leanchecker --fresh ThreeWallScalingBarrier
```

All 65 public theorems passed `#print axioms`: 34 depend on no axioms, and 31 depend only on `Classical.choice`, `Quot.sound`, and `propext`.

Python verifier run across all three isolated modes (byte-identical stdout, empty stderr):

```bash
python3 -I -B verify_three_wall_pde.py
python3 -I -O -B verify_three_wall_pde.py
python3 -I -B -W error verify_three_wall_pde.py
```

Output SHA-256 across all three modes: `873ee4c25813c9a4`.
