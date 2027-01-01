# True distance of the pair-deleted 4x10 weight-8 CSS family

## Question

The pair-deleted 4x10 support (row i is zero on column blocks 2i and 2i+1, row weight 8)
has cofactor (permanent) ceiling 40. That beats the 24 of the two-block J_{3x8} support.
A 19-parameter monomial family built on it is CSS for every circulant size P.

Known witnesses:
P = 61 ([[610, 122]], least cofactor weight 24) and P = 127 ([[1270, 254]], least cofactor weight 36).
Open question: is the true distance d = min(d_X, d_Z) at least 25, or are there lighter logicals
that are not cofactors?

## Answer

| Instance | n | k | Least cofactor | Lightest nontrivial logical found | Status |
|---|---|---|---|---|---|
| P = 61 | 610 | 122 | 24 | **19** (Z and X sectors) | upper bound, exact certificate (Lean) |
| P = 127 | 1270 | 254 | 36 | 36 (on 5 or 6 column blocks) | upper bound only; d not determined |

1. **P = 61 has d <= 19.** The vector v has weight 19 and spreads over all 10 column blocks.
   It satisfies H_X v = 0. A cycle x of H_Z (weight 99) overlaps v in 3 coordinates, an odd number.
   So v lies outside rowspace(H_Z) = (ker H_Z)^perp and is a nontrivial Z-logical: d_Z <= 19 < 24.

   Separately, the search found a weight-19 X-logical. So d_X <= 19 too, but that one is not
   Lean-certified.

   These logicals are not cofactors: cofactors are supported on 5 blocks, and the
   5-block search finds nothing below 24. They are the hidden low-weight obstruction the
   question asked about.

2. **Search on few blocks.** Shortened codes on block subsets give these minima.
   P = 61: 24 on 5 blocks, 23 on 6, 21 on 7, 19 on all 10. P = 127: 36 on 5 blocks and 36 on 6.

3. **The full-code search at P = 127 is weak.** 19805 Lee-Brickell (p = 2) iterations in 110 s gave
   only 88. At rate 0.6 this does not test whether words below 36 exist. So for P = 127 the best
   proven bound is still d <= 36, and **no lower bound d >= 25 is established**.

## Scope

- Every distance figure here is an upper bound. No exact distance and no lower bound is claimed for
  any instance.

- Only the P = 61 Z-logical is checked in Lean. The kernel checks that the witness pair is CSS,
  has row weight 8, that H_X v = 0 and H_Z x = 0, and that |v ∩ x| is odd.

- The general odd-pairing lemma `Dist.not_in_span` is also proved. One link is not formalised: the step
  connecting the sparse rows `rowsOf` to the indicator-function `dot` of the lemma. It is the
  standard identification; Python and C++ check the same condition exactly.

- Whether sub-24 non-cofactor logicals affect the whole 19-parameter family at large P was not
  decided. P = 127 needs a stronger full-length search (Stern/Dumer collision decoding) or an
  exact lower-bound method.

## Files

- `py/build_codes.py`: builds H_X and H_Z for P = 61 and 127. Checks H_X H_Z^T = 0, the ranks,
  k, and the row and column weights. Writes `data/code_P*.txt`.

- `cpp/isd.cpp`: randomised information-set search (Prange / Lee-Brickell, p <= 3). Works on the full
  code or on shortened block subsets. Every candidate gets an exact syndrome check and an exact
  rowspace test.

- `py/certify.py`: re-checks the ISD witnesses and finds an odd-overlap partner. Writes
  `results/certificate_P61.json` and `lean/Dist/Data61.lean`.

- `lean/`: Lean 4.37.1, `Init` only, 0 `sorry`, 0 custom axioms. Modules `Dist.Basic` (pairing
  lemmas) and `Dist.Witness61` (kernel-checked certificate).

- `results/`: search logs, certificate, axiom list, leanchecker log, interpreter-mode log.

- `reproduce.sh`: reruns everything. The searches are capped by time, so a rerun can return
  different witnesses that are just as valid. The shipped files are the ones that were checked.
