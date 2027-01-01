# Algebraic Orders for Residue-Number Arithmetic

Zero-import Lean 4.37.1 formalization of split algebraic order isomorphisms for residue-number arithmetic (Gaussian, Eisenstein, Lipschitz quaternion, Hurwitz maximal order, and split quaternion `Cl(2,0)`), paired with a deterministic Python engine.

## Contents

- `AlgebraicOrderRns.lean`: 1750 lines, 144 public theorems, zero imports (prelude only), zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Proves Gaussian and Eisenstein split-channel ring homomorphisms and two-sided inverses modulo primes (`GaussInt.norm_mul`, `GaussSplit.toSplit_mul`, `GaussSplit.fromSplit_toSplit`, `GaussSplit.toSplit_fromSplit`, `EisSplit.toSplit_mul`, `EisSplit.fromSplit_toSplit`).

  - Proves Lipschitz quaternion, Hurwitz maximal order, and split quaternion `Cl(2,0)` identities and `M_2` Wedderburn matrix models (`quatToMat2_one`, `hurwitz_norm_exact`, `Cl20.anticomm`, `cl20_det_eq_norm`, `cl20_iso`).

  - Proves blocked matrix-multiplication cost identities including the 8x `Cl(0,6)` to `M_8` reduction (`rank4_blocked_cost`, `quat_blocked_cost`, `hurwitz_blocked_cost`, `cl20_blocked_cost`, `cl06_dim_eq_m8`, `cl06_blocked_cost`, `cl06_speedup_8x`).

- `algebraic_orders_rns_engine.py`: 2737 lines, standalone Python standard library script with zero bare `assert` statements and deterministic output.

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Verification

Compiled and checked with Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh` in an isolated directory (zero errors, zero warnings):

```bash
lean -DwarningAsError=true --root=. -o AlgebraicOrderRns.olean AlgebraicOrderRns.lean
LEAN_PATH=. leanchecker --fresh AlgebraicOrderRns
```

All 144 public theorems passed `#print axioms`: 17 depend on no axioms, and 127 depend only on `Classical.choice`, `Quot.sound`, and `propext`.

Python engine run across all three isolated modes (byte-identical stdout, empty stderr):

```bash
python3 -I -B algebraic_orders_rns_engine.py
python3 -I -O -B algebraic_orders_rns_engine.py
python3 -I -B -W error algebraic_orders_rns_engine.py
```

Output SHA-256 across all three modes: `4384e44d11ea3bf3`.
