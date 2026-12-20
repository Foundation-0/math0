# Threshold CMI: Private-Tag Sharpening and KL Walls

Pure-`Init` Lean 4.36.0 formalization of the exact constant budget for the
Steinke–Zakynthinou agnostic threshold learner's conditional mutual information
(CMI), with sharpened constants and tightness barriers.

## Constant Progression

| Bound | Value (nats) | Source |
|-------|-------------|--------|
| Lean baseline | 299 (loose) / 294.75 (exact ln) | `SteinkeZakynthinou.lean:81` |
| Written loose | C_I ≤ 9, proper ≤ 21 | written proof, loose rational bounds |
| Written exact | C_I < 5.78, proper < 13.48 | written proof, exact enclosures |
| **Sharpened C\*** | **C_I < 1.04, proper < 4.01** | **this package** |
| Method floor | proper ≥ 3.00 | tightness barrier |

Improvement: **3.37×** over the written exact bound, **74.9×** over the Lean 300 baseline.

## Sharpening Optimizations (SOP-27 Layer Peel)

1. **Tight geometric CS constant**: `(r+1)/(r-1)` instead of `r²/(r-1)²` (factor ~3.77×)
2. **Leaf-cost bound 3 instead of 4**: factor `(6/8)² = 9/16` on the non-ln2 term
3. **Active-node charge 4 instead of 8**: factor 1/2 (proved `ceil(M/2^j)·2^j/n ≤ 4`)
4. **Transport `exp(D_0)` instead of `e`**: `D_0 = 6√2/(128η) ≤ 15/32`, factor `(1+32/17)/(1+11/4)`

## Modules

- `ThresholdCMI/ExactKLBudget.lean` — rational enclosures for ln 2, e, √2, 2^{1/4}, ln(1+√2),
  derived enclosures (η, 1-2^{-1/2}, CS constants), algebraic certifications
- `ThresholdCMI/PrivateTagSharpening.lean` — CMI budget formula, baseline comparisons,
  sharpened constant C*, improvement factors
- `ThresholdCMI/TightnessBarrier.lean` — method floor (2·ln2 + 2·ln(1+√2) ≥ 3),
  finite witnesses, gap ratio

## Verification

```bash
lake clean && lake build --wfail     # RC=0, 0 warnings
leanchecker -v ThresholdCMI           # RC=0
leanchecker --fresh <module>          # RC=0 for all 4 modules
```

All theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
No placeholders, no custom axioms, no native computation.

## Independent Verifier

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -I -B scripts/verify_threshold_cmi.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B scripts/verify_threshold_cmi.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error scripts/verify_threshold_cmi.py
```

53/53 checks pass under all 3 R4 modes. Zero floats, zero bare asserts.
stdout SHA-256: `411be55d06b4c2d6ccc647cd642862058d942b7bf52c480e6bd02ac1c9f0db59`
