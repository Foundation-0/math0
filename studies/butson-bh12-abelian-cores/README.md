# Bordered abelian-core search for Butson matrices BH(n, 12)

Ahraz Arifuddin

This study searches for Butson Hadamard matrices of order n with 12th-root
of unity entries, in bordered form, whose core is developed over an abelian
group. It ships the exhaustive search program, an independent exact Python
verifier that uses no floating point, and a Lean module that certifies the
arithmetic the search relies on.

## Contents

- `core_search.cpp`: the exhaustive search. All arithmetic is exact in
  cyclotomic integer rings.

- `verify_bh12_abelian_cores.py`: an independent verifier written from
  scratch. It re-derives the search results with exact integer and rational
  arithmetic. It also checks the explicit witnesses as full matrices.

- `ButsonBH12AbelianCores.lean`: pure-Init Lean 4.37.1 certificates for the
  ring arithmetic, the witnesses, the character-sum identities behind the
  search, and the pool stage of the n = 15 case.

- `lakefile.toml`, `lean-toolchain`: build files for the Lean module.

## Results

Every run below was re-executed fresh from the audited search source. Each
row is one abelian group G of order n-1 over which the core is developed.
"pool" counts candidate half-cores passing the exact norm filter,
"sumpairs" counts pairs passing the sum and character-norm conditions, and
"solutions" counts pairs that also pass the cross-term conditions.

| n | G | pool | sumpairs | solutions |
|---|---|---|---|---|
| 7 | Z6 | 78 | 72 | 12 |
| 13 | Z12 | 67650 | 6912 | 0 |
| 13 | Z6xZ2 | 67650 | 6912 | 0 |
| 15 | Z14 | 282240 | 0 | 0 |
| 15 | Z7xZ2 | 282240 | 0 | 0 |
| 17 | Z16 | 2657032 | 69632 | 0 |
| 17 | Z8xZ2 | 2657032 | 69632 | 0 |
| 17 | Z4xZ4 | 2657032 | 106496 | 0 |
| 17 | Z4xZ2xZ2 | 2657032 | 106496 | 0 |
| 17 | Z2^4 | 2657032 | 344064 | 0 |

These cover all abelian groups of order 6, 12, 14, and 16.

## Positive control

For n = 7 the search finds 12 bordered Z6-core solutions. One witness has
core exponents (8, 6, 2, 10, 2, 6) on Z6. The verifier checks it
entry-exactly as a full 7x7 matrix. All 21 row pairs are orthogonal in
exact Z[zeta_12] arithmetic, every row has self inner product 7, and the
bordered sum condition holds.

The verifier also re-derives the whole n = 7 search independently. It
reproduces pool 78, sumpairs 72, and solutions 12, and verifies all 12
solutions as complete matrices. This shows the search pruning does not
exclude genuine solutions.

## The n = 15 obstruction, scoped

For n = 15, both abelian groups of order 14 (Z14 and Z7xZ2) give
sumpairs = 0. No pair of pool candidates even satisfies the necessary sum
and character-norm conditions. So no bordered core developed over either
group exists.

The verifier certifies this independently. An exhaustive meet-in-the-middle
over all 282240 pool assignments in exact Z[zeta_12] arithmetic finds zero
matching pairs. This covers bordered group-developed cores only. It says
nothing about other BH(15, 12) matrices.

## CMS linear program: a negative finding

The Czifra-Matolcsi-Szolosi positive-definite relaxation for (n, q) =
(17, 12) was solved by column generation over all 459927 Galois classes of
constraint multisets. The relaxation is feasible. Witness weights 23/2,
2/3, 17/6, and 1 on four vanishing classes sum to exactly 16. So this
relaxation does not obstruct BH(17, 12) and cannot prove nonexistence.

The verifier re-checks the witness, the final 43 constraint rows, and all
enumerations exactly. It re-derives the 459927 class count by an exact
Burnside count. The claim that no constraint among all 459927 classes is
violated rests on a floating-point separation oracle. It is not re-proven
here exactly.

## Verification

Python verifier, three flag sets, all exit 0 with identical output
(17128 exact checks, no floating point, no bare asserts):

```
python3 -I -B verify_bh12_abelian_cores.py
python3 -I -O -B verify_bh12_abelian_cores.py
python3 -I -B -W error verify_bh12_abelian_cores.py
```

Lean module (imports only `Init`; no `sorry`, `admit`, `axiom`,
`native_decide`, or `unsafe`; 35 kernel-checked `decide` certificates):

```
lake build
lake env leanchecker --fresh ButsonBH12AbelianCores
```

## Scope

Everything here concerns bordered matrices whose core is developed over an
abelian group. No claim is made about BH(15, 12) or BH(17, 12) in general,
and the CMS feasibility is a negative finding for that proof strategy, not
a nonexistence result.