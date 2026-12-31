# Nonconvex gradient descent: sharp walls for hiding-platform lower bounds

This study investigates sharp bounds within an exponent-LP/chain model
motivated by the hiding-platform construction attributed to Zhou, Liu, and
Suzuki ([arXiv:2612.39689v1](https://arxiv.org/abs/2612.39689v1)).
The correspondence with that source and the analytic construction has not
been independently verified here. The Lean theorems concern exponent
inequalities and finite schedules only; exact Python arithmetic checks
algebraic certificates and finite models.

## Exponent model and assumptions

Let `n=d-1`, `B=n-1`, `p=1/(1+beta)`, and `0<g<p`.
The candidate complexity exponent is `alpha=1/(1-g)`; connecting it
to an oracle lower bound `T >= c * epsilon^(-alpha)` requires separate
analytic and probabilistic arguments.

The model uses logarithmic platform coordinates `(x_i,a_i,l_i)`
(block duration, short semiaxis, common long semiaxis) and volume
`A_i=a_i+B*l_i`. Set `x_0=1`, `f_i=g-p*(1-x_(i-1))`,
and `h_i=g-p*(1-x_i)`. The necessary LP rows, all non-strict, are:

- connection: `A_i-a_i >= n*f_i`;
- fit: `a_i >= f_i`;
- last: `A_i <= B*x_i`;
- stage (i>1): `A_i+x_(i-1) <= A_(i-1)`;
- last-short (i>1): `A_i <= a_(i-1)+(B-1)*x_i`.

These rows are premises of the wall certificates, not proved geometric
necessity statements. Their interpretation relies on the volume,
coverage, escape and terminal-charging assumptions in the verifier.

For sufficient exponent-chain witnesses (the `chain` predicate and
independent LP solver in the Python files), the strict rows require
`a_i<l_i<x_i`, `f_i<a_i`, `n*f_i<B*l_i`,
`A_i<B*x_i`, `x_i+n*h_i<A_i`, and
`2*l_i<x_(i-1)+h_i`. Root nesting is `x_1<1`; for i>1,
also require `x_i<l_(i-1)`, `a_i<a_(i-1)`,
`n*f_i<a_(i-1)+(B-1)*l_i`, strict stage and last-short
rows, and `x_i<a_(i-1)` for the straight variant.
Terminal width satisfies `h_m=0`. The closed LP relaxes the
strict inequalities to non-strict; the d=3 special endpoint permits
the equalities `A_i=B*x_i` and `x_i=A_i` as checked in Python.
These are algebraic models, not a continuum realization.

## Results within the exponent model

At `beta=1`, the listed closed exponent-LP optima, conditional on the
above rows, are:

| d | model supremum | feasible example in exponent model |
|---|----------------|------------------------------------|
| 3 | 5/4            | 1249/1000                          |
| 4 | 3/2            | 100/67                             |
| 5 | 7/4            | 1000/573                           |
| 6 | 19508/9849     | 99/50 = 1.98                       |

**Machine-checked scope:** `wallD3` through `wallD6` prove the
corresponding upper inequalities on scaled integer exponent variables
under their listed premises (rational cases via positive common
denominators); the individual Lean chain and optimum declarations
check explicit d=4,5,6 witnesses and the straight variants.
The d=3 endpoint witness and finite schedules, rational LP optimization
and the additional Hölder instances are checked in Python. In particular,
the exact 95-unit slab deficit arithmetic is checked by the independent
Python verifier:

    2 - 19508/9849 = (2/9849) * sum_{i=1}^4 (38, 1118, 364, 1040)_i * (3/4)^i / 12
                   = 2 * 95 / 9849

Thus exponent 2 is excluded for d=6, beta=1 under the listed wall rows.
The feasible examples attain exponents in the algebraic model, not
established oracle-call lower bounds.

The proposed general-parameter wall for d>=3, 0<beta<=1 is

    alpha <= (d + 1 + beta) / (3 + beta).

This is an all-parameter derivation sketch, not a formalized theorem.
Python checks specific grids of rational p and integer n: the
two-step coefficient identity where (n+1)*p>=n-2; the separate budget
cap where the opposite inequality holds; and conversions to alpha.
Lean checks beta=1, d=3..6, not the universal quantitative claim.
The arbitrary-parameter argument and its applicability to geometric
constructions remain to be established.

## Scope and proposed analytical steps

These exponent-model walls are not minimax upper bounds against
arbitrary lower-bound constructions. The analytic construction,
probability bounds and oracle model are not formalized. Finite checks
do not establish continuum arguments. The following observations
motivate further work, not certified analytical repairs:

- Conditioning on the fresh short coordinate on leg 1 to disambiguate
  remaining long lengths at an observed center.
- Rounded-front regularity and proposed gradient bounds outside the well.
- A terminal join with exact finite tree level counts.
- Establishing the volume, coverage, escape and terminal charging
  assumptions in the intended continuous construction.

## Reproducibility

Python verifiers (stdlib only, exact rational arithmetic, zero float literals,
zero bare asserts):

    python3 -I -B verify_counter_audit.py
    python3 -I -B verify_hop4_standalone.py

Each runs three times under `python3 -I -B`, `python3 -I -O -B`, and
`python3 -I -B -W error` with byte-identical stdout. See `R4.txt` for the
recorded SHA-256 values and check counts.

Lean 4.37.1 exponent/finite-model formalization (26 theorems, pure `Init`):

    lake build
    lake env lean -DwarningAsError=true GdCounterAuditPlus.lean
    lake env lean Audit.lean

`Audit.lean` prints the axiom dependencies of every theorem. The union is
exactly `{propext, Classical.choice, Quot.sound}`. See `lean_receipt.txt`.

An independent kernel re-check:

    lake env leanchecker --fresh GdCounterAuditPlus

## Files

- `GdCounterAuditPlus.lean`: 26 theorems on conditional exponent wall inequalities,
  specific chain schedules, and finite tree models.
- `verify_counter_audit.py`: exact checks for the counter-audit (52882 checks).
- `verify_hop4_standalone.py`: standalone exact audit (78113 checks, 50/50
  adversarial mutations rejected).
- `Audit.lean`: prints axioms for all 26 theorems.
- `R4.txt`: 3x isolated-mode byte-identical run receipt.
- `lean_receipt.txt`: Lean build, warning-as-error, leanchecker, and axiom
  receipt.
- `SHA256SUMS`: SHA-256 of the listed committed study artifacts (excluding the manifest itself).
