# Delsarte LP bounds for kissing numbers

This study certifies upper bounds for kissing numbers in nine dimensions using Lean 4 and exact Python arithmetic. The kissing number in dimension d is the largest number of equal spheres that can touch a central sphere without overlap.

## Certified bounds

The Delsarte linear programming (LP) method bounds the size of a spherical code using a polynomial f with nonnegative Gegenbauer coefficients, positive constant Gegenbauer coefficient f0, and f(t) <= 0 on [-1, 1/2]. The resulting upper bound is f(1)/f0.

| Dimension | Polynomial degree | Integer LP upper bound |
| --- | --- | --- |
| 3 | 10 | 13 |
| 4 | 9 | 25 |
| 5 | 10 | 46 |
| 6 | 10 | 82 |
| 7 | 10 | 140 |
| 8 | 6 | 240 |
| 9 | 11 | 380 |
| 10 | 11 | 595 |
| 24 | 10 | 196560 |

The LP ratios are exact and sharp in dimensions 8 and 24. In the other seven dimensions, exact primal and dual certificates establish the optimal integer floor of the LP bound, with the unrounded primal ratios giving upper bounds on the LP optimum.

## Lean certificate

`DelsarteKissingBounds.lean` uses the implicit Lean Init environment and has zero explicit imports.

- `master` bounds the double sum of polynomial values from above and below, proving N f0 <= f(1).

- `Q` defines the normalized Gegenbauer recurrence with positive denominators cleared. `factorSign` proves the sign of the factored certificate over the entire rational interval [-1, 1/2].

- `expansion3` through `expansion10` and `expansion24` verify the polynomial identities. The corresponding `sign*` and `kissing*` theorems certify the signs and integer upper bounds. `ratio8` and `ratio24` verify the exact sharp ratios.

- All 72 theorems have guarded axiom audits. Of these, 17 depend on no axioms and 55 depend only on `propext`. The file contains no proof holes or declared axioms.

The formal statements use integer matrix entries with a common positive denominator B. Each `kissing*` theorem assumes `PD`, the nonnegativity of the Gegenbauer matrix totals up to the required degree. The geometric theorem establishing that hypothesis for spherical codes lies outside the Lean formalization, as do arbitrary real Gram matrices.

## Exact Python certificate

`verify_delsarte_kissing.py` uses integers and the standard library's `Fraction` type. It checks the polynomial expansions and signs, searches rational LPs by simplex pivots and certifies polynomial inequalities on whole intervals using Bernstein coefficients.

- Dual distributions put nonnegative rational mass on off-diagonal inner products. If their total mass is R-1 and all Gegenbauer moments including the diagonal are nonnegative, every admissible LP polynomial satisfies f(1) >= R f0.

- A decreasing quadratic energy for the Gegenbauer recurrence bounds the infinite moment tail after an exact finite prefix. This proves feasibility for all degrees. The dual distributions are witnesses for the LP relaxation.

- For E8, the verifier constructs all 240 roots and checks each row of inner products. At inner products (-1, -1/2, 0, 1/2, 1), the counts are (1, 56, 126, 56, 1). It verifies the four off-diagonal contact roots and vanishing moments in degrees 1 through 6.

- For antipodal codes (codes closed under negation), the even-polynomial LP gives N <= 42, 72 and 126 in dimensions 5, 6 and 7, respectively.

- In dimension 5, excluding inner products below -73/100 gives N <= 42. For hypothetical codes of sizes 44, 45 and 46, the verifier derives lower bounds on the number of unordered pairs with inner product below a given threshold.

| Dimension 5 code size | Below -73/100 | Below -7/10 | Below -3/5 |
| --- | --- | --- | --- |
| 44 | 4 | 13 | 13 |
| 45 | 8 | 16 | 14 |
| 46 | 11 | 19 | 16 |

The cap tests allow f to be positive below a threshold -t0 and charge for at most M exceptional neighbours per row, each contributing at most H. This gives N <= (f(1) + MH)/f0. Cauchy bounds and a projected quadratic LP give the counts M.

| Dimension | t0 | M | H | Compensated floor |
| --- | --- | --- | --- | --- |
| 5 | 77/100 | 5 | 99999/100000000 | 46 |
| 6 | 7/10 | 10 | 99999/100000000 | 82 |
| 7 | 87/100 | 1 | 49999/50000000 | 140 |

The dual distributions for these dimensions have zero first moment and satisfy the tested nested cap counts. Those cuts leave the classical integer LP bounds unchanged.

## Reproduce

From this directory, use Lean 4.37.1 or 4.36.0 and Python 3.14.8.

```sh
lean DelsarteKissingBounds.lean
python3 -I -B verify_delsarte_kissing.py > normal.out
python3 -I -O -B verify_delsarte_kissing.py > optimized.out
python3 -I -B -W error verify_delsarte_kissing.py > strict.out
cmp normal.out optimized.out
cmp normal.out strict.out
sha256sum normal.out
```

Lean exits 0 without output on both tested versions. The three Python runs exit 0 with byte-identical stdout (R4 parity). Its SHA-256 is

```text
65438813000c66cc5652440d07fc48d8bfe8db69cc611a524155af47d2a4c0dc
```

The path-scoped CI workflow repeats the hygiene checks, Lean compilation and three Python runs.

## Novelty

N1. Standalone zero-import certification of classical Delsarte LP bounds, with exact rational dual witnesses and refined antipodal, cap and forced-pair calculations. The unrestricted cap tests retain the classical LP floors.
