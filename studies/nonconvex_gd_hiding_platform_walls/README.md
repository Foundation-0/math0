# Nonconvex gradient descent: sharp walls for hiding-platform lower bounds

This study proves sharp suprema and class walls for randomized first-order
nonconvex stationary-point complexity in the hiding-platform construction of
Zhou, Liu, and Suzuki (arXiv:2612.39689v1). Every claim is backed by exact
rational arithmetic in two independent Python verifiers and by 26 theorems
formalized in Lean 4.37.1 using only `Init`.

## Results

For dimension `d` and smoothness parameter `beta` in `(0, 1]`, write `alpha`
for the exponent in the lower bound `T >= c * epsilon^(-alpha)` on the number
of first-order oracle calls needed to find an epsilon-stationary point.

Sharp suprema at `beta = 1`:

| d | supremum | inclusive value attained |
|---|----------|--------------------------|
| 3 | 5/4      | 1249/1000                |
| 4 | 3/2      | 100/67                   |
| 5 | 7/4      | 1000/573                 |
| 6 | 19508/9849 (approx 1.980709) | 99/50 = 1.98 |

Universal wall for all `d >= 3` and `beta` in `(0, 1]`:

    alpha <= (d + 1 + beta) / (3 + beta)

At `d = 6` and `beta = 1` this gives `alpha <= 2`, but the exact supremum in
this LP class is `19508/9849`, strictly below 2. The gap is certified by an
exact 95-unit slab deficit identity:

    2 - 19508/9849 = (2/9849) * sum_{i=1}^4 (38, 1118, 364, 1040)_i * (3/4)^i / 12
                   = 2 * 95 / 9849

So `alpha = 2` is impossible at `d = 6` in this LP class.

## Scope

These are walls for the hiding-platform LP class. They are not minimax upper
bounds against arbitrary lower-bound constructions. The necessity direction
relies on explicit volume, coverage, escape, and terminal charging assumptions
stated in the verifiers.

## Key analytical repairs

- Conditioning first on the fresh short coordinate on leg 1, which resolves
  an ambiguity where two different remaining long lengths produce the same
  observed center.
- Rounded-front regularity: the smoothing front satisfies explicit slope and
  curvature bounds that keep the gradient norm bounded away from zero outside
  the well.
- Terminal join: the final block connects to a terminal tree with exact
  rational level counts.
- Explicit volume, coverage, escape, and terminal charging assumptions for
  the necessity direction.

## Reproducibility

Python verifiers (stdlib only, exact rational arithmetic, zero float literals,
zero bare asserts):

    python3 -I -B verify_counter_audit.py
    python3 -I -B verify_hop4_standalone.py

Each runs three times under `python3 -I -B`, `python3 -I -O -B`, and
`python3 -I -B -W error` with byte-identical stdout. See `R4.txt` for the
recorded SHA-256 values and check counts.

Lean 4.37.1 formalization (26 theorems, pure `Init`):

    lake build
    lake env lean -DwarningAsError=true GdCounterAuditPlus.lean
    lake env lean Audit.lean

`Audit.lean` prints the axiom dependencies of every theorem. The union is
exactly `{propext, Classical.choice, Quot.sound}`. See `lean_receipt.txt`.

An independent kernel re-check:

    lake env leanchecker --fresh GdCounterAuditPlus

## Files

- `GdCounterAuditPlus.lean`: 26 theorems formalizing the wall certificates,
  chain schedules, and finite tree realizations.
- `verify_counter_audit.py`: exact checks for the counter-audit (52882 checks).
- `verify_hop4_standalone.py`: standalone exact audit (78113 checks, 50/50
  adversarial mutations rejected).
- `Audit.lean`: prints axioms for all 26 theorems.
- `R4.txt`: 3x isolated-mode byte-identical run receipt.
- `lean_receipt.txt`: Lean build, warning-as-error, leanchecker, and axiom
  receipt.
- `SHA256SUMS`: SHA-256 of every committed file.
