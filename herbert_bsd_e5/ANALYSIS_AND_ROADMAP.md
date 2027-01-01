# Analysis and roadmap: the Herbert E_5 BSD benchmark

Source: Roy D. Herbert, *Continuity and the Birch-Swinnerton-Dyer Problem*,
31 December 2026, https://doi.org/10.5281/zenodo.25838980. This folder ships a
standalone Lean 4.37.1 formalisation of the finite and conditional claims for
the congruent-number curve E_5: y^2 = x^3 - 25x, together with an independent
exact Python verifier.

## Scope and Table 2 coverage

The paper's Table 2 lists, for each section, which obligations are proved and
which rest on admitted classical parents. The Lean module covers the finite
core of every row.

| Paper section | Kernel results in `HerbertBSDBenchmarkE5.lean` | External parents that stay named hypotheses |
|---|---|---|
| 2 (circle covers) | covering monoid, CRT kernels, adjoint and averaging identities | bundle classification, Chern classes, Haar measure |
| 3 (Schur crossing) | block Schur complement, crossing order equivalence, two-sided positivity obstruction, one-sided witness | Fredholm theory, trace-class analyticity |
| 4-5 (2-isogeny descent) | isogeny identities, local quartic obstructions, F_2 coordinate matrix, conditional rank one | Kummer theory, Selmer exactness |
| 6 (Mellin bounds) | exact rational brackets, 1/5 < L'(E_5,1) < 109/20 | modularity, root number, Mellin split |
| 7-8 (height saturation) | duplication gcd bound, telescoping, exhaustive search leaving {-4, 25/4, -5/9}, 53-digit M_3 exclusion, torsion order 4, conductor 800, Tamagawa product 8 | canonical height quadraticity, Tate's algorithm |
| 9 (Schatten threshold) | prime-block summability test, central S_1/S_2 failure | Hasse bound, trace ideals |
| 10-12 (odd modes, comparison) | formal coefficient identities, order 2r-1, ratio 0 < L'/C_arith < 981/280 < 4 | symmetric-square nonvanishing, strong BSD coefficient identity |

## Independent verification

- Lean 4.37.1 compiles the module with `lean -o` (return code 0, no warnings),
  and `leanchecker --fresh` replays it from a fresh kernel environment
  (return code 0, no output). All 213 explicit declarations report their axiom
  dependencies; 15 are axiom-free and the others use only `propext`,
  `Classical.choice` and `Quot.sound`.

- The Python verifier shares no code or data with Lean. It returns 0 in three
  isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical
  output.

- The replay covers the finite covers, symbolic Schur determinants, isogeny
  and reduction tests, descent counts, analytic rational brackets, the
  3081-pair saturation search, local factors, the Schatten exponent test, odd
  mode projections and the conditional coefficient ratio.

- All five C++20 audit programs from the source archive reproduce their
  expected outputs byte-for-byte when recompiled with
  `c++ -std=c++20 -O2 -Wall -Wextra -pedantic`. An independent exact Python
  cross-check confirms every numeric claim, including the 53-digit
  M_3 = 62425319345774489875576913540908007654663493663770881.

## TeX audit tightenings

Line numbers refer to the archived 550-line source. None of these findings
alters the E_5 conclusion.

- Line 139: the crossing coefficient should read "coefficient of t^r"; it need
  not be the first nonzero coefficient when the middle block is singular.

- Lines 185-190: the local argument must require an odd prime explicitly. For
  p = 3 mod 8 the admissible set is contained in {1, p} and even p fails,
  which sharpens the conditional rank bound to zero in that subfamily.

- Lines 398-400: the integral comparison needs an integer cutoff P >= 2 (or a
  floor). For real P = 29/10 the sum starts at 3 and the convexity bound gives
  a square of 169/108, which exceeds 40/29; the intermediate comparison fails
  as a real-cutoff assertion while convergence is unaffected.

- C++ hygiene: the height saturation program keeps its verification power in
  `assert`, which `-DNDEBUG` compiles out. The Python verifier uses explicit
  failures instead, so its checks survive every build mode.

## Structural obstructions

- Prime-diagonal blocks cannot carry the central zero. Every local block has
  spectral radius at most 1/sqrt(2) at s = 1, so eigenvalue 1 stays separated
  from the spectrum. The Hasse bound with the divergent prime harmonic sum
  forces the direct prime-block operator into S_3 but outside S_1 and S_2 at
  the centre. A central zero of L(E,1) is a global interference phenomenon
  across infinitely many primes.

- Two-sided positivity kills odd rank. If A(t) >= 0 on both sides of t = 0
  then the compressed derivative B vanishes and the determinant order is at
  least 2r; over the reals even a non-symmetric B leaves an odd-dimensional
  skew part with zero determinant. One-sided admissibility (t >= 0) is the
  paper's repair, and any global operator must break two-sided positivity.

- E_5 has complex multiplication by Z[i] via (x, y) -> (-x, i y). This
  explains a_p = 0 for p = 3 mod 4 and makes its L-function a Hecke
  Grossencharacter L-function. Any future test of a candidate global BSD
  operator should also include a non-CM rank-one curve.

## Honest scope

The Lean module verifies in the kernel: exact algebra, finite saturation
computations (the three candidate abscissae {-4, 25/4, -5/9} and the 53-digit
M_3 exclusion), rational bounds, and conditional implications.

Rank, classical Sha finiteness (Gross-Zagier-Kolyvagin, Cassels-Tate) and the
strong BSD coefficient identity remain explicit named hypotheses. The global
arithmetic operator and the continuity-first derivation remain open, with
proved obstructions against prime-diagonal S_1/S_2 blocks and two-sided
nonnegative A(t) >= 0 crossings at odd rank.

## Formalisation roadmap

- Tier 1 (shipped here): standalone Lean 4.37.1 module with `import Init`
  only, plus the independent exact Python verifier. Covers every finite and
  rational obligation in the table above.

- Tier 2 (Mathlib4, feasible): elliptic curve group law and 2-isogeny
  homomorphisms, minimal model and Tate's algorithm on E_5, real analysis for
  the transcendental brackets, canonical height existence and quadraticity,
  circle characters and the Schatten summability threshold.

- Tier 3 (stays as named hypotheses): modularity and the functional equation,
  Gross-Zagier-Kolyvagin and Cassels-Tate, symmetric-square nonvanishing, the
  strong BSD coefficient identity, and any construction of a global
  prime-coupled operator realising L(E, s) and the regulator at s = 1.
