# CoreCertKernelV2 Tier-1: 345 pure-`Init` Lean 4.37.1 theorems

This study adds a self-contained Lean package of 345 theorems that compile with zero errors under warnings-as-errors. Every module imports only `Init` from Lean 4.37.1. No file uses `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`, and `#print axioms` on the main theorems reports only Lean's standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contents

| File | Theorems | Content |
|---|---|---|
| `CoreCertKernelV2/K9.lean` | 42 | Integer certificate family: `dichotomy`, `distanceIffCoeff`, `hookLaw` (run/tick closed form), `pairData`/`kPiBlind` (`[[4,2,2]]` schedules A/B), `ghostSetSum`, `distanceByContractions`, `lr_commute`, `factorisation`, `lockArithmetic` |
| `CoreCertKernelV2/K11a.lean` | 50 | Norm-one classification for finite fields (`noNormOne`, `fiveFails`), plus Hermitian coset bounds over F_4: `hermitianBound` 2^(m+1) N_r <= (2^m+1) M, `lineBound` 4 N_r <= 3M, `planeBound` 8 N_r <= 5M, and the `splits` cases (1,3), (10,6), (28,36) |
| `CoreCertKernelV2/GapRows.lean` | 253 | Gap-row verifier: a 110-step straight-line program with 107 kernel-checked shards, soundness lemmas `ev2_*`, and the main theorem `famG_pos : 2 <= q -> 1 <= y -> 0 < famG q y` in every ordered commutative ring |

Total: 345 theorems across the three modules, plus the root module `CoreCertKernelV2.lean` that imports them.

## What this PR does not include

The Landau bound (K-10) is drafted but not finished. Four of its kernel-checked cap computations exceed the kernel memory limit at the 1.5 GB budget, and one script error remains. It is left out of this package and remains open follow-up work. In that draft the Landau pairing inequalities are hypotheses, not proved results.

## Verification

Requires `leanprover/lean4:v4.37.1` (`lean`, `lake`, `leanchecker`).

```bash
cd studies/corecert-kernel-v2-tier1
lake build
lake env leanchecker --fresh CoreCertKernelV2
lake env leanchecker --fresh CoreCertKernelV2.K9
lake env leanchecker --fresh CoreCertKernelV2.K11a
lake env leanchecker --fresh CoreCertKernelV2.GapRows
sha256sum -c SHA256SUMS
```

All commands above exited with code 0 at submission time.
