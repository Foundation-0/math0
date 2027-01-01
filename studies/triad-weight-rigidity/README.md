# Triad Weight Rigidity

Zero-import Lean 4.37.1 formalization of the width-3 cyclic product field, the chirality wall for quadratic energy conservation, diagonal weight rigidity, and the mod-6 invariant dimension formula, paired with a deterministic Python verifier.

## Contents

- `TriadWeightRigidity.lean`: 1375 lines, 76 public theorems, zero imports (prelude only), zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Proves the cyclic `(a, b)` chirality wall and nondegenerate rigidity (`chirality_wall_iff`, `n4_nondegenerate_pairs_rigid`, `n5_nondegenerate_pairs_rigid`).

  - Proves diagonal weight telescoping and rigidity (`weighted_energy_telescopes`, `constant_weight_conserves`, `weight_rigidity_iff`).

  - Proves the mod-6 dimension formula, period-3 linear integrals, and coset charge quadratic integrals (`dimQ2_mod6`, `dimQ2_certified_lengths`, `period3_linear_integral`, `coset_flux_zero`, `charge_square_integral`, `charge_cross_integral`).

- `verify_triad_rigidity.py`: 410 lines, standalone Python standard library verifier with zero bare `assert` statements and deterministic output.

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Verification

Compiled and checked with Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh` in an isolated directory (zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o TriadWeightRigidity.olean TriadWeightRigidity.lean
LEAN_PATH=. leanchecker --fresh TriadWeightRigidity
```

All 76 public theorems passed `#print axioms`: 8 depend on no axioms, and 68 depend only on `Classical.choice`, `Quot.sound`, and `propext`.

Python verifier run across all three isolated modes (byte-identical stdout, empty stderr):

```bash
python3 -I -B verify_triad_rigidity.py
python3 -I -O -B verify_triad_rigidity.py
python3 -I -B -W error verify_triad_rigidity.py
```

Output SHA-256 across all three modes: `d4404b976c48c39d786949adb92d43150994dee1aed94c3ad865525d66b2e2f2`.
