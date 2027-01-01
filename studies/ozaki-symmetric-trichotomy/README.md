# Ozaki Symmetric Trichotomy

Zero-import Lean 4.37.1 formalization comparing three slice-splitting schedules for exact symmetric `AA^T` inner products at `n = 152642` and `beta = 17`, paired with a deterministic Python verifier.

## Contents

- `OzakiSymmetricTrichotomy.lean`: 533 lines, 65 public theorems, zero imports (prelude only), zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Bounds single-slice products under `2^52`, concatenated cross pairs (`2n` entries) under `2^53`, and sum-first pairing above `2^53` (`oneSlice_lt_loose`, `sumFirst_eq_four`, `stage_pow_bracket`, `beta16_sumFirst_fits`).

  - Proves integer residue and CRT budget identities (`kulisch_bit_budget`, `aligned_under_131`, `bezout_of_coprime`, `crt_three`) alongside signed rounding-boundary checks.

- `verify_ozaki_trichotomy.py`: 225 lines, standalone Python standard library verifier with zero bare `assert` statements and deterministic output.

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Verification

Compiled and checked with Lean 4.37.1 and `leanchecker --fresh` (isolated directory, zero errors, one default exponent-threshold warning at line 485 because `4196 > 256`):

```bash
lean --root=. -o OzakiSymmetricTrichotomy.olean OzakiSymmetricTrichotomy.lean
LEAN_PATH=. leanchecker --fresh OzakiSymmetricTrichotomy
```

All 65 public theorems passed `#print axioms`: 37 depend on no axioms, and 28 depend only on `Classical.choice`, `Quot.sound`, and `propext`.

Python verifier run across all three isolated modes (byte-identical stdout, empty stderr):

```bash
python3 -I -B verify_ozaki_trichotomy.py
python3 -I -O -B verify_ozaki_trichotomy.py
python3 -I -B -W error verify_ozaki_trichotomy.py
```

Output SHA-256 across all three modes: `88bf461e3a8c1b0f`.
