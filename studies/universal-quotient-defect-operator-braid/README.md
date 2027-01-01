# Universal Quotient-Defect Operator Braid

This bundle studies what happens when a quotient map meets an operation that does not descend cleanly. A digit can vanish on reduction, a state can vanish from a history, and a level can vanish from a filtration. The same question applies in each case: which inputs became indistinguishable, and does the next operation still tell them apart?

Three exact transfers come out of this. Among distinct projective probes in at least three variables, the first cancellation of a Witt carry takes seven probes in characteristic two and 3p in odd characteristic.

For a quadratic return clock, one fixed coordinate is optimal for every sampling schedule. For two observable linear systems, the signed relative positions of their kernel flags give the exact rank gains from combining observations.

The atlas classifies all 21 pairs of comparison operators: 16 typed maps, 4 structural obstructions, and 1 unsupported analogy. An independent program rebuilds every witness from stated parameters using only integer and rational arithmetic.

## Verify the sealed bundle

Run from the bundle directory with Python 3.8 or later and the standard library.

```sh
export PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS.txt
python3 -I -B verify_universal_defect_braid.py
python3 -I -O -B verify_universal_defect_braid.py
python3 -I -B -W error verify_universal_defect_braid.py
python3 -I -B verify_operator_atlas.py
python3 -I -O -B verify_operator_atlas.py
python3 -I -B -W error verify_operator_atlas.py
python3 -I -B verify_universal_defect_independent.py
python3 -I -O -B verify_universal_defect_independent.py
python3 -I -B -W error verify_universal_defect_independent.py
```

All 9 runs across the 3 scripts and 3 interpreter modes produce byte-identical stdout, empty stderr, and no bytecode files.

## Finite checks

| Check | Result |
|---|---|
| Pair classification | 21 pairs: 16 typed maps, 4 obstructions, 1 unsupported analogy |
| Sharp support threshold | 7 probes at p=2, 3p at odd p, none for r<=2 |
| Plane equality count at p=5 | (p-1)(p^2+p+1) binom(p+1, p-2) = 2,480 weight-15 relations |
| Plane equality count at p=7 | 19,152 weight-21 relations |
| Ternary 15-cube lift | Tied ranks 16/17, independent ranks 60/60, diagonal (6,6,0,0) mod 9 |
| Return clock schedules | 840 cases before row enumeration, all scalar rows, 5 schedules |
| Greedy clock | Fixed point counts 1,1,1,1,6 for words through length 5 |
| Radix powers | 1,298 powers for 2<=b<=12, k=2,3 |
| Erasure bounds | 45 exact equalities at 15/4, 630 repeated-basis controls, bound 31/29 at (36,6) |
| Base-12 section | Joint minimum (r,k) = (3,3) replacing ordinary (11,12) |

## Files

| File | Role |
|---|---|
| `UNIVERSAL_DEFECT_REPORT.md` | Full proofs of the three main transfers and sharp boundaries |
| `RELATIONAL_OPERATOR_ATLAS.md` | All 21 pair classifications with maps and obstructions |
| `INDEPENDENT_TRANSFER_REVIEW.md` | Independent review of every pair and the plane equality count |
| `RECURSIVE_WHY_PEEL_UNIVERSAL_DEFECT.md` | Why the quotient tests agree and where they separate |
| `universal_defect_core.py` | Shared exact arithmetic for the primary verifier |
| `verify_universal_defect_braid.py` | Primary verifier for the report theorems |
| `verify_operator_atlas.py` | Verifier for the atlas pair classifications |
| `verify_universal_defect_independent.py` | Independent oracle with its own arithmetic |
| `SHA256SUMS.txt` | Detached integrity manifest |
