# Butson BH(19,15) nonexistence and an order-65 maximal determinant bound

This study holds the verification artifacts for two results about Hadamard matrices. The first is a computer-assisted nonexistence proof for the Butson Hadamard matrix BH(19,15), a 19 by 19 matrix whose entries are 15th roots of unity and whose rows and columns are mutually orthogonal.

The second is a strictly improved upper bound on the maximal determinant of a 65 by 65 sign matrix, alongside a construction that attains the previously known lower bound.

## Contents

| File | What it is |
|---|---|
| `verify_bh19_15_nonexistence_maxdet.py` | The exact-integer verifier, no floating point. Enumerates the projected Gram configurations, runs the finite-field elimination over the fifth roots, checks the BH(10,5) control, recomputes the order-65 determinant with Bareiss, and brackets the new upper bound with integer square roots. |
| `ButsonBH19Maxdet.lean` | A pure-`Init` Lean 4.37.1 module proving the terminal obstructions and the rounding inequality by kernel `decide`. |
| `lp115_ntt_check.cpp` | An independent C++20 transform cross-check for the Legendre-pair computation at length 115. |
| `certificate_tables.md` | The certificate and status tables. |
| `verification_output.txt` | The expected verifier output. |
| `lakefile.toml`, `lean-toolchain` | The minimal Lake project for the Lean module. |

## Results

BH(19,15) does not exist. The proof projects each entry onto its cube-root part, normalizes rows and columns, and shows the surviving configurations collapse to a handful of histograms. Each remaining case dies on a finite-field rank computation over the fifth-root phases, or on a pigeonhole contradiction: eleven rows would need eleven distinct symbols from an alphabet of five.

The Aalto Butson tables list BH(19,15) as undecided, so the nonexistence claim resolves an open table entry, subject to the caveats below.

For order 65, writing g_65 for the maximal determinant divided by 2^64, the achieved lower bound is 148 * 16^31 = 3147611894018680787036215118743855955968. The new upper bound is 3827929643007201715298525311575818292460, strictly below the Barba ceiling 16^32 * sqrt(129).

The improvement comes from forcing a minimum excess of 20 in the two Gram matrices of any normalized sign matrix. That raises the spectral variance and lowers the determinant ceiling.

## Verification performed

The Python verifier was run under `-I -B`, `-I -O -B`, and `-I -B -W error` with bytecode writing disabled. All three runs exited 0 with byte-identical output matching `verification_output.txt`. The script raises on failed checks rather than using `assert`, so optimized mode cannot skip anything.

All 400 fifth-root mutations of the BH(10,5) control and all 100 sign flips of the order-65 construction were rejected. The C++20 cross-check reproduced 3850 profiles with 0 complementary matches.

The Lean module built under Lake and passed `leanchecker --fresh` with exit 0. All four `#print axioms` checks report no axiom dependencies, and the module contains no `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`.

## Caveats

The Lean module proves the terminal obstructions and the rounding inequality. The reduction from a hypothetical BH(19,15) to those obstructions, meaning the projection enumeration and the finite-field rank computation, is verified only by the Python code, not formalized in Lean.

Global priority is not certified. Concurrent work on order-65 determinant bounds exists and has not been fully reconciled against this bound. Read the nonexistence claim as a verified computer-assisted certificate whose enumeration code is compact and exact, not as a fully formalized proof.

## Reproduce

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bh19_15_nonexistence_maxdet.py
g++ -O2 -std=c++20 -o lp115_ntt_check lp115_ntt_check.cpp && ./lp115_ntt_check
lake build && lake env leanchecker --fresh ButsonBH19Maxdet
```
