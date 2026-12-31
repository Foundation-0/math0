# Binary Matroidal KST Certificate for Vec_2[K_{3,5}] over F_2

This study certifies that the set A_m = {(x, y, x^3 + x y^2 + y^3) : x, y in F_{2^m}}, viewed inside F_2^{3m}, contains no copy of K_{3,5} when gcd(m, 6) = 1.

The result holds in two senses: with distinct vertex labels, and with F_2-linearly independent vertex labels (the faithful, or matroidal, sense Vec_2[K_{3,5}]). The size is |A_m| = 2^{2m} = 2^{2n/3} with n = 3m. This tightens the Peng-Tesoro-Timmons bound from t = 7 to t = 5.

Two independent checkers ship with the study. The first is a zero-float Python verifier using only the standard library. The second is a pure-Init Lean 4.37.1 formalization of 30 theorems proved by kernel `decide`, with no `sorry`, `axiom`, or `native_decide`.

## What is kernel-proved in Lean versus checked in Python

Kernel-proved in Lean (lean/BinaryMatroidalKst.lean, `import Init` only):

- The factorization t^5 + t^4 + 1 = (t^2 + t + 1)(t^3 + t + 1) over F_2, with irreducibility of both factors.

- The Frobenius obstruction for every m with gcd(m, 6) = 1: neither t^2 + t + 1 nor t^3 + t + 1 has a root in F_{2^m}, so no direction is degenerate. This is proved for all m by induction on the Frobenius orbit sequences.

- The characteristic-2 derivative identity and the line-splitting identity that drive the degeneracy criterion a^5 + a^4 b + b^5 = 0.

- Finite-field witnesses for m = 2, 3, 4, 5 by kernel `decide`: degenerate-direction counts, the bound of at most 4 common solutions at m = 2, faithful K_{3,4} witnesses at m = 3 and m = 5, the faithful K_{3,9} counter-witness at m = 4, and tamper negative controls.

Checked in Python (verify_matroidal_kst_f2.py, zero floats, zero bare asserts):

- Exhaustive per-field analysis for m = 2 to 7: degenerate directions, maximum common solutions, and maximum faithful t.

- The Bezout step at m = 5 and m = 7: with zero degenerate directions every derivative conic is smooth, so two distinct shifts share at most 4 solutions, confirmed by witness and by sampling.

- An alternative-form search (cubic, norm, Kasami, quartic, Gold) at m = 2 and m = 3.

The general K_{3,5}-freeness for all gcd(m, 6) = 1 combines the kernel-proved Frobenius obstruction (no degenerate directions) with the Bezout bound (smooth conics meet in at most 4 points). The Bezout step is exhaustively confirmed at m = 2 in Lean and at m = 5, 7 in Python.

## Sharpness boundaries and falsifications

- K_{3,4} does occur at m = 5 and m = 7 (faithful max t = 4), so the bound is tight there. The construction is K_{3,5}-free but not K_{3,4}-free.

- m = 4 fails. Because gcd(4, 6) = 2, a faithful K_{3,9} exists (faithful max t = 9), so the gcd(m, 6) = 1 hypothesis is necessary.

- m = 3 separates the two notions. The distinct-label maximum is 8 (a distinct K_{3,5} occurs), yet the faithful matroidal maximum is 4 (no faithful Vec_2[K_{3,5}]).

## Summary table (from the Python verifier)

| m | gcd(m,6) | degenerate dirs | max common | max faithful t | matroidal free | distinct free |
|---|----------|-----------------|------------|----------------|----------------|---------------|
| 2 | 2 | 6 | 4 | 4 | yes | yes |
| 3 | 3 | 21 | 8 | 4 | yes | no |
| 4 | 2 | 30 | 16 | 9 | no | no |
| 5 | 1 | 0 | 4 | 4 | yes | yes |
| 6 | 6 | 315 | 64 | 13 | no | no |
| 7 | 1 | 0 | 4 | 4 | yes | yes |

## Reproduce

Requires Python 3 (standard library only) and Lean 4.37.1 (lake, lean, leanchecker).

```bash
cd studies/binary-matroidal-kst-k35

# Python exact verifier in three isolated modes (byte-identical output)
python3 -I -B verify_matroidal_kst_f2.py
python3 -I -O -B verify_matroidal_kst_f2.py
python3 -I -B -W error verify_matroidal_kst_f2.py

# Supplementary negative controls
python3 -I -B supplementary_checks.py

# Lean kernel build, axiom audit, and fresh replay
cd lean
lake build
lake env lean Axioms.lean
leanchecker --fresh BinaryMatroidalKst
```

SHA256SUMS lists the SHA-256 of every staged file. Verify with `sha256sum -c SHA256SUMS`.
