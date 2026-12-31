# Equiangular Lines with Common Angle 1/7 and Infinite Non-Attainment

Exact upper bounds for equiangular line systems with a prescribed common angle, proved with integer and rational arithmetic only and reproduced by the programs in this directory.

At angle arccos(1/7) the study lowers the relative bound of Lemmens and Seidel in fifteen dimensions, proves the exact value N(14) = 18, and gives an infinite family of dimensions where the integer part of the relative bound is never attained. Full proofs are in `MANUSCRIPT.md`.

## Main results

Write N_{1/a}(d) for the maximum number of equiangular lines in R^d with common angle arccos(1/a), a odd. For d < a^2 the relative bound gives N_{1/a}(d) <= d(a^2 - 1)/(a^2 - d).

**Theorem 1.1 (infinite non-attainment).** For every a >= 7 with a ≡ 7 (mod 18) and d = (6a^2 - a + 1)/9, the integer part of the relative bound is n = (2a + 1)(a - 1) and it is never attained: N_{1/a}(d) <= n - 1. First members (a, d, bound): (7, 32, 89), (25, 414, 1223), (43, 1228, 3653).

**Theorem 1.2 (fifteen lowered bounds at angle 1/7).** The relative bound drops by one in dimensions 14, 19, 20, 22, 23, 24, 26, 29, 31, 32, 33, 36, 38, 39 and 40. Twelve rows follow from published methods; the bounds in dimensions 31, 36 and 38 (81, 131 and 164) have no known earlier derivation.

**Theorem 1.3 (exact value).** N_{1/7}(14) = 18. The upper bound is a first-order refinement; the system of 18 lines is rebuilt entry by entry, both from a quadratic form over F_2 and from a tensor construction.

**Corollary 7.1 (two-distance sets).** A spherical two-distance set in R^D with inner products s > t, s + t < 0 and (2 - s - t)/(s - t) = 7 has at most N_{1/7}(D + 1) points, giving 18, 29, 41, 68, 81, 89, 131 and 164 for D = 13, 18, 22, 28, 30, 31, 35 and 37.

## Method

A slack ("defect") in the first-order refinement leaves at most a bounded number of eigenvalues outside two consecutive admissible values, so the possible spectra form an explicit finite list. Four obstructions eliminate whole lists: unit diagonal, odd diagonal and zero-weight vertices for even order, cubic trace and residue three for odd order.

All enumeration uses exact Sturm sequences and sign conditions; no floating point appears anywhere.

## Novelty tags

**N0, derivable from published methods.** The eight first-order refinement rows; the odd-diagonal rows in dimensions 19, 23 and 32 (Greaves, Corollary 2.8); the cubic-trace row in dimension 29 and all type C rows of Remark 6.2 (Greaves, Corollary 4.6); both halves of N_{1/7}(14) = 18; the a = 7 member of Theorem 1.1; row (11, 84) of Remark 6.2 (GKMS, Theorem 5.25).

No published record of these numbers was found; they are stated here for the record.

**N1, new proofs and reformulations of known mechanisms.** Lemma 2.3 refines the exceptional-eigenvalue method of GSY1 at two consecutive centres; Theorem 4.3 receives a self-contained proof; Theorem 5.2 generalizes the Greaves cubic-parity argument; Lemma 7.3 gives a short linear bound.

**N2_provisional, apparently new.** Theorem 1.1 for a >= 25; the bounds in dimensions 31, 36 and 38; the type U rows and the rows (9, 49) and (11, 71) of type Z in Remark 6.2; the obstructions behind them (Theorems 4.1, 4.2, 4.4 and 5.3). Provisional because the literature search was not exhaustive.

## Scope of the Greaves Corollary 4.6 generalization

Theorem 5.2 generalizes and reformulates the cubic-parity argument of Greaves (Lemma 4.5 and Corollary 4.6). The two inequalities coincide only for the type C spectra considered here, where the three odd eigenvalues are exactly -a, c and c + 2 and the cubic has positive sign at the simple even eigenvalue. No equivalence is claimed for arbitrary four-integral-eigenvalue spectra with a simple even eigenvalue.

## Verification

All computation is exact: integers and rationals only, no floats.

`verify_equiangular.py` reports 29/29 checks passed (VERDICT PASS), covering the lemmas, the spectrum lists by two independent enumerations, every proof table, both constructions of 18 lines and the quoted external controls.

`mutate_equiangular.py` reports 153/153 mutants killed, 0 survivors, 0 misattributed.

`run_r4.py --check` runs the verifier in three interpreter modes with byte-identical stdout and JSON and empty stderr (3x R4); 15/15 malformed-argument probes exit 2 with no stdout; the receipt matches `R4_RECEIPT.json`.

`SHA256SUMS.txt` seals all six files, and `sha256sum -c SHA256SUMS.txt` reports 6/6 OK.

## Reproduce

```bash
cd studies/equiangular-lines-1-7-nonattainment
python3 -I -B verify_equiangular.py        # 29/29 checks, VERDICT PASS
python3 -I -B mutate_equiangular.py        # 153/153 mutants killed
python3 -I -B run_r4.py --check            # 3x R4 parity, 15/15 probes, receipt current
sha256sum -c SHA256SUMS.txt                # 6/6 OK
```
