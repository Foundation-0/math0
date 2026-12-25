# Positive-part difference sets: small cases and a Lean proof

For a finite set S of integer points, D_+(S) is the set of vectors (x - y)_+ for x, y in S, where each coordinate keeps only its positive part. h(n) is the smallest |D_+(S)| over all n-point sets S in any dimension. This folder holds an exact table of h(n) for n up to 7, and a Lean 4 file that proves the upper and lower bounds for the exponent 1/2.

## What is new and what is not

The exponent 1/2 and the bound h(n) <= sqrt(n) exp(C sqrt(log n)) were published in July 2026 by ProofCouncil (arXiv:2607.09474, Theorem A.1). The construction here is the same idea, rebuilt independently, with two minor differences: it uses dimension 2^k, and it gives the constant 4.1. The lower bound proved here, ceil(sqrt(2n - 1)), is weaker than their Proposition A.4.

The best known lower bound is by Sarfraz-Ahmed (Zenodo 23481037, October 2026, not refereed), which also contains the fixed-dimension recursion and the planar order n^(2/3). None of that is claimed as new.

Two things were not found in either preprint:

| Result | Evidence |
|---|---|
| h(n) = n for n <= 6 and h(7) = 6, in every dimension | exact decision trees in `certs/`, checked by `verify_posdiff.py` |
| the 2^k-dimension bound, exponent 1/2, product rule, lower bound and hexagon in Lean 4 with no imports | `PosDiffBounds.lean`, no `sorry`, no `native_decide`, standard axioms only |

The small-n result has not been compared with the two classical papers behind the problem (Granville and Roesler; Hegyvari, Lev and Pach), which could not be read. Both preprints already have Lean proofs that use Mathlib; the difference here is the lack of imports.

## Files

- `REPORT_POSDIFF.md`: statements, proofs and the full verifier output.

- `verify_posdiff.py`: exact checker (standard library, integers and fractions only).

- `certs/tree2.txt` to `certs/tree6.txt`: decision trees. Each leaf is either a contradiction or a count of n distinct values. The n = 6 tree uses all 232802 extreme vectors, because a tree checked only on a bounded box can pass there and still fail in general.

- `PosDiffBounds.lean`: the formal proofs.

## Run

```bash
cd studies/posdiff-small-n-and-lean
python3 -I -B verify_posdiff.py
lean PosDiffBounds.lean
```

The verifier takes about 7 seconds and prints ALL CHECKS PASSED. The Lean file compiles with Lean 4.36.0 and 4.37.1 with no errors or warnings.
