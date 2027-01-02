# Js50916 exact algebra study
This study proves 47 public theorems in Lean 4.37.1 and checks them with exact Python arithmetic.
It gives researchers a small record of five algebraic results and the code needed to replay the checks.

## What is proved

1. Modular matrices give Ekedahl relations, nonzero torsion, and noncommuting shears for every natural number `p >= 2`.

2. The sequence `p(d) = 3 * 2^(2*d-1) * d * d!` has an exact factorization and is composite for every `d >= 1`.

3. The Lagrangian counts begin `3, 15, 135, 2295`, are odd, and are divisible by three after the initial term. The polarization product is `8`, while the squared discriminant order is `64`.

4. Brown-Peterson degree sums satisfy the proved identity and strict upper bound. A separate witness separates the printed truncation exponent `3` from the power chain height `4`.

5. Hubner shape coefficient estimates are reduced to rational denominator positivity, substitution, monotonicity, symmetry, envelope, and collapse bounds.

## Files

- `Js50916Core.lean` contains the proofs using only the Lean Init prelude.
- `check_axioms.lean` prints the axioms used by each public theorem.
- `verify_js50916_ekedahl_hubner.py` repeats the arithmetic with integers and rational numbers. It uses no float values and no bare assertions.
- `lean-toolchain` selects Lean 4.37.1.
- `SHA256SUMS.txt` records the file hashes.

## Validation

The Lean compile, independent olean check, and uncached axiom audit passed. The audit reported zero policy violations, zero cache underreports, and zero kernel closure extras.

The Python checker passed 14,464 checks in all three requested modes. Their standard output was byte-identical with SHA256 `61122983072c95e8369eaab19d353494e7318720d85e868703d95582c34a4592`.

Run the arithmetic checker from any directory:

```bash
python3 -I -B verify_js50916_ekedahl_hubner.py
python3 -I -O -B verify_js50916_ekedahl_hubner.py
python3 -I -B -W error verify_js50916_ekedahl_hubner.py
```

Run the axiom report after placing `Js50916Core.olean` on `LEAN_PATH`:

```bash
LEAN_PATH=/tmp lean check_axioms.lean
```
