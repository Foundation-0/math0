# Sym² Cubic Hankel Moment Cones and Higher Symmetric-Power Trace Cones

A pure-`Init` Lean 4 development (Lean `v4.36.0`, no mathlib dependencies) on
the exact moment cones of finite atomic probability laws and on the trace
polynomials of the symmetric powers `Sym² E`, `Sym³ E`, `Sym⁴ E` of a
two-dimensional representation.

All proofs are constructive and kernel-checked; the development uses only the
standard Lean axioms. An exact rational-arithmetic companion script
(`scripts/verify_sym_cubic_hankel.py`) independently re-verifies every numeric
claim with `int`/`fractions.Fraction` arithmetic.

## Layout

- `Sym2CubicHankel.lean` — umbrella module importing the three modules below.
- `Sym2CubicHankel/HankelMomentCone.lean` (56 theorems) — the `Sym²` cubic
  Hankel moment cone on the interval `[-1, 3]`.
- `Sym2CubicHankel/CubicSkewSeparator.lean` (33 theorems) — separation of laws
  by cubic and quartic functionals; quadratic-invisibility of cubic skew.
- `Sym2CubicHankel/HigherSymPowers.lean` (46 theorems) — `Sym³`/`Sym⁴` trace
  polynomials, Chebyshev structure, sharp ranges, and rational moment
  witnesses.

## `HankelMomentCone`: the `Sym²` cubic Hankel cone

Finite weighted atomic laws `μ` on `[-1, 3]` with raw moments `m_k`. The
non-negativity of the quadratic forms `E[(a + b x)²]`, `E[(a + b x + c x²)²]`,
and of the boundary-weighted forms `E[(x+1)(3-x)(a+bx)²]`, `E[(x+1)(a+bx)²]`,
`E[(3-x)(a+bx)²]` yields, after exact expansion (`q2_expand`, `q3_expand`,
`boxQ_expand`, `lowQ_expand`, `upQ_expand`):

- `det1_nonneg`: the first Hankel determinant `m2 - m1² ≥ 0`.
- `box_discriminant` / `m4_upper_bound`: the box discriminant inequality
  `B² ≤ 4 A C` with `A = 3m0 + 2m1 - m2`, `B = 2m3 - 4m2 - 6m1`,
  `C = 3m2 + 2m3 - m4`.
- `m4_lower_bound`: the exact lower Hankel bound
  `m3² - 2 m1 m2 m3 + m2³ ≤ (m2 - m1²) m4`.

Sharp fourth-moment intervals for the two classical moment sequences:

- `nonCM_m4_interval`: `(m1,m2,m3) = (0,1,1)` forces `2 ≤ m4 ≤ 9/2`.
- `CM_m4_interval`: `(m1,m2,m3) = (0,2,3)` forces `17/2 ≤ m4 ≤ 11`.
- `tuple_0_2_2_forces_six` / `tuple_0_2_2_7_infeasible`: the tuple
  `(m1,m2,m3) = (0,2,2)` forces `m4 = 6`, so `(0,2,2,7)` is infeasible.

Sharpness is witnessed by explicit rational laws (`nonCM_upper_sharp`,
`CM_upper_sharp`) and by generic two-atom boundary laws over any ordered field
carrying the required square roots (`nonCM_lower_sharp_generic` with `s² = 5`,
`CM_lower_sharp_generic` with `s² = 41/4`).

## `CubicSkewSeparator`: cubic and quartic separation

- `flipLaw` reflects a law `x ↦ -x`; `mom_flip_zero`…`mom_flip_four` show even
  moments are preserved and odd moments negated, and
  `flipLaw_isSymBoxLaw` preserves symmetry-box laws.
- `quadratic_invisible_cubic_skew`: there exist exact rational laws on the
  symmetric box `[-2, 2]` with identical `(m0, m1, m2, m4)` but opposite cubic
  skew `m3 = ±1` — no quadratic moment condition detects cubic skew.
- `low_det_nonneg`, `up_det_nonneg`, `shifted_determinants_couple`: the
  shifted discriminant inequalities for the lower/upper shift forms, coupled
  with the box discriminant.
- `cubicSep_nonneg`, `cubicSep_expect`: the cubic separator
  `(x+1)(x-1)²` has expectation `m3 - m2 - m1 + m0`.
- `quarticSep_decomp`, `quarticSep_nonneg`, `quarticSep_expect`: the quartic
  separator `(x-1)²(x+1)(3-x)` is non-negative on `[-1,3]` with expectation
  `3m0 - 4m1 - 2m2 + 4m3 - m4`.
- `nonCM_CM_fourth_moment_separation`: the non-CM and CM fourth-moment ranges
  are disjoint (`m4 ≤ 9/2 < 17/2 ≤ m4'`).
- `nonCM_strict_interior`, `CM_strict_interior`, `ST_and_CM_interior_witnesses`:
  explicit rational laws realize strict-interior fourth moments for both
  moment sequences.

## `HigherSymPowers`: `Sym³` and `Sym⁴` trace cones

- Chebyshev polynomials of the second kind `chebU` with recurrence
  `chebU_recur` and closed forms `chebU_zero`…`chebU_six`.
- Power-sum traces `symTrace` of the `Sym²` eigenvalues with recurrence
  `symTrace_recur`; the `Sym³`/`Sym⁴` trace polynomials
  `sym3Trace t = t³ - 2t = U₃(t)` and `sym4Trace t = t⁴ - 3t² + 1 = U₄(t)`
  (`sym3Trace_eq_chebU`, `sym4Trace_eq_chebU`), with parity
  (`sym3Trace_odd`, `sym4Trace_even`).
- Sharp range of the `Sym⁴` trace on `[-2, 2]`: `sym4Trace_lower_sharp`
  (`-5/4 ≤ U₄(t)`, via `U₄(t) + 5/4 = (t² - 3/2)²`),
  `sym4Trace_upper_sharp` (`U₄(t) ≤ 5`, via `5 - U₄(t) = (4 - t²)(t² + 1)`),
  combined in `sym4Trace_range`; the upper-box certificate
  `sym4_box_poly_nonneg` / `sym4_upper_box_certificate` on `[-1, 5]`.
- Exact Sato–Tate and CM moment tables `stMoment`, `cmMoment` built from the
  Chebyshev expansion: odd moments vanish (`stMoment_odd_zero`,
  `cmMoment_odd_zero`, `sym3_odd_moments_vanishing`); `ST_sym3_moments`,
  `CM_sym3_moments`, `ST_sym4_moments`, `CM_sym4_moments` give the exact
  values; `sym3_sym4_moment_separation` records that the `(m1, m2)` pairs
  `(0,1)` vs `(0,2)` for `Sym³` and `(0,1)` vs `(1,3)` for `Sym⁴` are distinct.
- `rational_trace_moment_witnesses`: explicit finite rational laws on the
  trace boxes `[-4, 4]` and `[-5, 5]` realizing all four `(m1, m2)` pairs
  (`wSym3ST`, `wSym3CM`, `wSym4ST`, `wSym4CM`, with `*_isLaw` and `*_moments`).

## Verification

```console
lake clean && lake build --wfail
python3 scripts/verify_sym_cubic_hankel.py           # exact rational checks
python3 -I -O -B scripts/verify_sym_cubic_hankel.py  # isolated, optimized
python3 -I -B -W error scripts/verify_sym_cubic_hankel.py  # warnings as errors
```

The script performs exact `Z`/`Q` (and `Q(√q)`) arithmetic only — no floating
point — and prints `CHECKS=<n>` followed by `ALL_CHECKS_PASSED`.
