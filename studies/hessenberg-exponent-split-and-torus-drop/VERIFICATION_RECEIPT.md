# Verification Receipt

## Toolchain

Lean 4.36.0 (`leanprover/lean4:v4.36.0`), x86_64 Linux.

## Lean build (`-DwarningAsError=true`)

```
✔ Built HessenbergBasic
✔ Built HessenbergDet
✔ Built WindowBounds
✔ Built CheckAxioms
Build completed successfully (13 jobs).
```

Source counts: `HessenbergBasic.lean` (12 theorems), `HessenbergDet.lean`
(14 theorems), `WindowBounds.lean` (21 theorems); 47 theorems total.

Forbidden-construct scan over all Lean modules: 0 `sorry`, 0 `admit`, 0 custom
`axiom`, 0 `native_decide`, 0 `partial`, 0 `unsafe`.

## Kernel replay

```
leanchecker -v HessenbergBasic         -> replaying HessenbergBasic
leanchecker -v HessenbergDet           -> replaying HessenbergDet
leanchecker -v WindowBounds            -> replaying WindowBounds
leanchecker -v --fresh HessenbergBasic -> replaying HessenbergBasic with --fresh
leanchecker -v --fresh HessenbergDet   -> replaying HessenbergDet with --fresh
leanchecker -v --fresh WindowBounds    -> replaying WindowBounds with --fresh
```

All six replays exit 0.

## Axiom audit

Every audited theorem depends only on `[propext, Classical.choice, Quot.sound]`.

## Independent exact verifier

`scripts/verify_independent.py` uses only exact integers and `fractions.Fraction`.
It has 0 float literals, 0 `float` calls, and 0 bare `assert` statements (checked
by AST audit and by the script's own self-audit). All checks route through
`need(cond, msg)` which raises `CheckFailure`.

### Check breakdown

| Section | Checks | Result |
|---|---:|---|
| entry_identity | 1,008 | PASS |
| bidiagonal_reduction | 735 | PASS |
| determinants_and_corner | 540 | PASS |
| adjugate_and_minimum | 7,092 | PASS |
| cyclic_quotient | 1,260 | PASS |
| exponent_obstruction | 126 | PASS |
| rank_cyclic_peak | 162 | PASS |
| torus_drop | 356 | PASS |
| cubic_sturm | 91 | PASS |
| ast_audit | 1 | PASS |
| **Total** | **11,371** | **PASS** |

### Parameters covered

- Entry identity, determinants, exponent obstruction, cyclic peak:
  `R = 1..6`, `m = 2..10`.
- Bidiagonal reduction: `R = 1..5`, `m = 2..8`.
- Adjugate identity and lattice minimum: `R = 1..5`, `m = 2..7`. For each pair the
  exact adjugate bound is at most 1, so the exhaustive coefficient cube over
  `{-1, 0, 1}^d` is a rigorous finite certificate for `lambda_1 = m^R`.
- Cyclic quotient, elimination, axis periods: `R = 1..5`, `m = 2..8`.
- Torus drop: exact `mu` values for `(n,R) = (9,2), (28,2), (17,3)`; exhaustive
  primitive-vector drop for `(R,m) = (2,2), (2,3), (2,4), (2,5), (3,2)`; canonical
  generator witness for `R = 2..5`, `m = 2..10`; `m = 2` pigeonhole structure for
  `R = 2..8`; even-`R` divisor ceiling for `R = 2, 4, 6`.
- Cubic / Sturm: exact `Fraction` polynomial identities, Bernstein coefficients,
  global `|T| <= 1` bound, and rejection of two unstable witnesses.

### 3-mode replay parity

All three invocations exit 0 with empty stderr and byte-identical stdout:

```
python3 -I -B verify_independent.py
python3 -I -O -B verify_independent.py
python3 -I -B -W error verify_independent.py
```

SHA-256 of identical stdout:

```
a11974cc62f6547345bb72fb6644c35c642c833189a8397d548a7c482a2e73b8
```

## Scope note

The Lean files define `latticeGoals` and `torusGoals` as propositions and prove 47
kernel-checked lemmas (entry identity, bidiagonal cancellation, determinant
locality, determinant-cut equality, column and row-0 facts, and the counting /
window / overlap / mass lemmas). The full conjunction proofs, the general rational
Sturm decision rule, and the all-parameter torus drop are established in the study
memo and independently checked by `scripts/verify_independent.py`; they are not yet
mechanized end-to-end in Lean.
