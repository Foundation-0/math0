# Threshold CMI: rational budget arithmetic and structural side lemmas

Pure-`Init` Lean 4.36.0 checks of rational arithmetic for a candidate
Steinke–Zakynthinou threshold-learner CMI budget, under assumed analytic
enclosures and an unformalized probabilistic derivation. No improved CMI
bound is proved by this package.

## Constant Progression

| Bound | Value (nats) | Source |
|-------|-------------|--------|
| Lean baseline | 299 (loose) / 294.75 (exact ln) | `SteinkeZakynthinou.lean:81` |
| Written loose | C_I ≤ 9, proper ≤ 21 | written proof, loose rational bounds |
| Written exact | C_I < 5.78, proper < 13.48 | written proof, exact enclosures |
| **Candidate arithmetic C\*** | **C_I < 1.04, proper < 4.01** | **rational template evaluation under unformalized assumptions** |

Numerical ratios of candidate budgets are 3.37× and 74.9×; these are not established improvements to learner CMI.

## Proposed arithmetic substitutions

1. **Tight geometric CS constant**: `(r+1)/(r-1)` instead of `r²/(r-1)²` (factor ~3.77×)
2. **Leaf-cost bound 3 instead of 4**: factor `(6/8)² = 9/16` on the non-ln2 term
3. **Active-node charge 4 instead of 8**: factor 1/2 (proved `ceil(M/2^j)·2^j/n ≤ 4`)
4. **Transport `exp(D_0)` instead of `e`**: `D_0 = 6√2/(128η) ≤ 15/32`, factor `(1+32/17)/(1+11/4)`

## Modules

- `ThresholdCMI/ExactKLBudget.lean` — assumed rational enclosures for ln 2, e, √2, 2^{1/4}, ln(1+√2),
  derived enclosures (η, 1-2^{-1/2}, CS constants), algebraic certifications
  including fine-grained √2 brackets `(1414213/10⁶)² < 2 < (1414214/10⁶)²`
- `ThresholdCMI/PrivateTagSharpening.lean` — precomputed rational budget values, baseline comparisons,
  candidate C* and arithmetic ratios; no learner link
- `ThresholdCMI/ExpressionFloor.lean` — literal rational comparison at the assumed lower-bound template value 3; no transcendental or learner theorem
- `ThresholdCMI/StructuralTheorems.lean` — genuinely quantified structural theorems:
  - `node_charge` (∀ n s : Nat): `ceil(2(n+1)/s)·s ≤ 4n` for `n≥1, s≥1, s≤2n`
  - `geom_cs_identity` (∀ k : Nat, ∀ r : Int, r>1): exact geometric CS identity
  - `transport_bound_int` (∀ p q : Int): cross-multiplied `1/(1-D) ≤ 32/17`
  - `sqrt2_bracket_lower/upper`: exact algebraic √2 brackets

## What is Proved Universally in Lean vs Companion Derivation

**Proved in Lean (universally quantified):**
- Node charge `∀ n≥1, s≥1, s≤2n`: `ceil(2(n+1)/s)·s ≤ 4n` (by induction + `Nat` lemmas)
- Geometric CS identity `∀ k, r>1`: `(∑r^j)²·(r-1)·(r^{k+1}+1) = (r+1)·(r^{k+1}-1)·(∑r^{2j})`
  (by induction on `k` + `Int` ring lemmas)
- Transport bound `∀ p,q` (cross-multiplied): `32p ≤ 15q → 17q ≤ 32(q-p)`
- Exact algebraic √2 brackets: `(1414213/10⁶)² < 2 < (1414214/10⁶)²`

**Requires a companion analytic derivation (not formalized by this package):**
- Full probability-space CMI / shifted-tree learner proof
- Transcendental enclosures for `ln 2`, `ln(1+√2)`, `e` (Taylor series with remainder)
- The strict geometric CS inequality `(∑r^j)²·(r-1) < (r+1)·(∑r^{2j})` (follows from
  the identity since `r^{k+1}+1 > r^{k+1}-1 > 0` for `r>1`)

## Verification

```bash
lake clean && lake build --wfail     # RC=0, 0 warnings
leanchecker -v ThresholdCMI           # RC=0
leanchecker --fresh <module>          # RC=0 for all modules
```

All theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
No placeholders, no custom axioms, no native computation.

## Independent Verifier

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -I -B scripts/verify_threshold_cmi.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B scripts/verify_threshold_cmi.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error scripts/verify_threshold_cmi.py
```

All 50 finite rational checks pass under all three R4 modes. Zero floats, zero bare asserts. The Python verifier does not certify the probabilistic argument or true transcendental enclosure definitions; it checks rational/algebraic relations. No reproducible independent blinded audit is included.
