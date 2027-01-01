# Hasse–Weil L-function over ℚ

These modules use the pinned `bsd-further` proof of modularity to study the
L-function of every elliptic curve over ℚ.

- [`HasseWeilFE.lean`](HasseWeilFE.lean) gives an entire continuation `L` of
  `E.LSeries`, a level `N > 1` supported exactly at the bad primes and a sign
  `w = ±1`. The removable completion `F` satisfies `F(2 - s) = w * F(s)`.
  The exact arithmetic conductor exponents remain open here.
- [`HasseWeilParity.lean`](HasseWeilParity.lean) identifies `w` with
  `(-1)^r` for the finite analytic order `r` of `L` at `s = 1`. Sign −1
  forces central vanishing.
- [`ModularityRat.lean`](ModularityRat.lean) proves the width-one normalized
  eigenform statement with the minimal local Euler factors and identifies all
  Fourier coefficients with `E.LFunction`.
- [`ModularityObstruction.lean`](ModularityObstruction.lean) refutes the
  formal-conjectures formulation using `qExpansion N` and exhibits the
  dependence of its raw prime traces on the supplied rational equation.
- [`HasseWeilZeros.lean`](HasseWeilZeros.lean) proves nonvanishing to the right
  of `Re(s) = 3/2` and confines the zeros of `F` to the closed critical strip
  `1/2 ≤ Re(s) ≤ 3/2`. This allows zeros on both boundaries. To the left of
  the strip, the zeros of `L` are exactly the nonpositive integers, each simple
  with an explicit first derivative. Reflection preserves the zeros and finite
  analytic orders of `F`.
- [`HasseWeilRealAxis.lean`](HasseWeilRealAxis.lean) proves conjugation symmetry,
  reality on the real axis, positivity of `L` and `F` for real `s > 3/2`,
  and the sign of `F` for real `s < 1/2`. It gives the derivative formula
  `L'(0) = w * N/(4π²) * E.LSeries(2)`, determines the signs of the derivatives
  at the trivial zeros, proves conjugation and reflection symmetry of the
  analytic orders of `F`, and proves finiteness of strip zeros at bounded height
  for both functions.

- [`HasseWeilGlobalParity.lean`](HasseWeilGlobalParity.lean) proves global
  rank parity and related consequences assuming ellipticity and
  `WeakBSDEndpoint E` for its first 12 theorems. The finite-points theorem
  additionally assumes `[Module.Finite ℤ E.toAffine.Point]`; its companion
  instead assumes equality of the cardinal rank and natural rank.

These results make no critical-line or generalized Riemann hypothesis claim.

[`CheckFE.lean`](CheckFE.lean) checks the statements and permitted axioms,
including exact signatures for all 26 zeros and real-axis theorems and 14 global parity theorems. The
package builds with Lean 4.34.1, with implicit variable creation disabled
and warnings treated as errors. CI replays the proofs with `leanchecker`.
