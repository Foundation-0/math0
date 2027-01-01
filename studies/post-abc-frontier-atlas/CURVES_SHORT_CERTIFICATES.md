# Two-variable Diophantine equations are decidable, with short certificates

Status: written argument, not machine-checked. Every step that is new here is
elementary; the weight is carried by two theorems of the December 2026 release,
which I did not rebuild or audit. Novelty label: N0 until a prior-art search is
done (see "Prior art" below). 19 December 2026.

## What is claimed

Write `siegel_effective` and `mordell_effective` for the theorems of those names
in `lsernau/abc-lean` at commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`
(`src/Theorems/Siegel.lean`, `src/Theorems/Mordell.lean`). Over `K = ℚ` with
`S = ∅` they read as follows. Let `G ∈ ℚ[x, y]` be absolutely irreducible of
degree at most `δ`, with coefficients of logarithmic height at most `H`, with
smooth projective model of genus `g` and with `n` points at infinity (points of
the model where `x` or `y` has a pole).

- `siegel_effective`: if `2g + n > 2`, every integer point `(x, y)` on `G = 0`
  has `log max(1, |x|), log max(1, |y|) ≤ (225 δ³)^(2·10⁸) · H + (225 δ³)^(10¹⁵)`.
- `mordell_effective`: if `g ≥ 2`, every rational point has coordinates of
  logarithmic height at most `(15 δ)^(2·10⁸) · H + (15 δ)^(10¹⁵)`.

Both bounds are polynomial in `δ` and linear in `H`. The exponents are absurd,
but they are fixed numbers. That shape, not finiteness, is what the corollaries
below use.

**Theorem A (relative to `siegel_effective`).** There is an algorithm that,
given `F ∈ ℤ[x, y]`, decides whether `F(x, y) = 0` has a solution in `ℤ²`,
decides whether it has finitely many, and lists them when there are finitely
many. The same holds for solutions in `ℕ²`.

This is Hilbert's tenth problem restricted to two variables. It was open: the
standard reference tables list it as unknown "even for general polynomials of
degree 4 (or general curves of genus 2)", and name an effective form of Siegel's
theorem as the missing ingredient (Gasarch, *Hilbert's tenth problem for fixed d
and n*; Rojas, *Algebraic geometry over four rings and the frontier to
tractability*, arXiv:math/0005204; Waldschmidt, *Open Diophantine problems*,
arXiv:math/0312440). For comparison, the problem is undecidable for 11 integer
unknowns (Sun) and 9 natural-number unknowns (Matiyasevich, Jones).

**Lemma P (not proved here; the one remaining obligation).** Let `C` be an
absolutely irreducible plane curve over `ℚ` of genus 0 whose two points at
infinity are conjugate over a real quadratic field. Then (i) if `C` has
finitely many integer points, their bit-length is polynomial in `δ` and `H`;
and (ii) if `C` has an integer point at all, there is a certificate of that
fact of size polynomial in `δ` and `H`, checkable in polynomial time.

Part (ii) cannot be "the point itself": already for `x² − dy² = 1` the least
solution can have exponentially many digits. For conics it is the theorem of
Lagarias, whose certificates are compact representations built from
continued-fraction (Pell) steps, not written-out solutions. The lemma asks for
the same for every genus-0 curve of this kind, which reduces to norm-form
equations in an order of the real quadratic field together with congruence
conditions on the unit exponent. A reviewer of this note asked that this be
stated as an explicit hypothesis, and that is right: Theorem B below is proved
outside this case and rests on part (i) inside it; Corollary C part 3 rests on
part (ii).

**Theorem B (relative to `siegel_effective` and, for one case, Lemma P (i);
polynomial size).** Let
`F ∈ ℤ[x, y]` have degree `δ` and coefficients of absolute value at most `e^H`.
Suppose `F = 0` has finitely many integer points. Then every one of them has
bit-length bounded by a fixed polynomial in `δ` and `H`. For the absolutely
irreducible components with `2g + n > 2` the polynomial is the one displayed
above (applied to the component, whose height exceeds `H` by at most `δ log 4`
by Gelfond's inequality).

**Corollary C (complexity).** Consider the decision problem `CURVE-ℤ`: given
`F ∈ ℤ[x, y]` in dense encoding, is there an integer point on `F = 0`?
1. Restricted to curves all of whose components satisfy `2g + n > 2` (for
   example every `F` whose components have positive genus), `CURVE-ℤ` is in NP:
   the certificate is the point.
2. The same holds over `ℕ²`, and over `ℕ²` the unrestricted problem is NP-hard,
   already for `αx² + βy = γ` (Manders and Adleman, 1978).
3. The only instances not covered by 1 are those with a component of genus 0
   with one or two points at infinity. For conics these are in NP by Lagarias
   (succinct certificates for binary quadratic equations; reference below).
   **Conditional on Lemma P**, all of `CURVE-ℤ` and `CURVE-ℕ` are in NP and
   `CURVE-ℕ` is NP-complete. Lemma P is the only thing missing, it is a
   statement about Pell-type certificates and not about heights, and no
   further height bound would help. I have not proved it.

**Theorem D (relative to `mordell_effective`).** For plane curves over `ℚ` of
geometric genus at least 2 the set of rational points is computable, and "is
there a rational point" is in NP with the point as certificate. Deciding
existence of a rational point on a two-variable equation over `ℚ` therefore
reduces to curves of genus 1. (Genus 0 is classical: a conic has a point iff it
has one everywhere locally, and Holzer's theorem bounds the smallest one.)
Genus 1 stays open and is tied to the finiteness of Tate–Shafarevich groups.

## Proof of Theorem A

Input `F ∈ ℤ[x, y]`, not constant (constants are trivial).

1. *Factor over `ℚ`.* `F = c · ∏ F_i^{e_i}` with `F_i ∈ ℤ[x, y]` irreducible over
   `ℚ`. Factoring is effective. The solution set of `F` is the union of those of
   the `F_i`.

2. *Components that are not absolutely irreducible.* Suppose `F_i` is
   irreducible over `ℚ` but factors over `ℚ̄` as `∏_σ G^σ`, the product over the
   conjugates of a factor `G` defined over a number field `L ≠ ℚ`. If `P ∈ ℚ²`
   and `F_i(P) = 0` then some `G^τ(P) = 0`, and applying Galois automorphisms,
   which fix `P`, every `G^σ(P) = 0`. There are at least two distinct
   conjugates, and two distinct irreducible curves meet in at most `δ²` points
   (Bézout). So the rational points of `F_i = 0` lie in a finite set that is
   computed by a resultant; test each for integrality. Absolute factorisation is
   effective (Kaltofen; Noether's irreducibility forms).

3. *Absolutely irreducible components.* If `F_i` is linear, solve the linear
   Diophantine equation. Otherwise compute the genus `g` and the number `n` of
   points at infinity of `F_i = 0`; both are computable (Puiseux expansions at
   the singular points and at infinity). Since the curve is affine, `n ≥ 1`.

   - If `2g + n > 2`: `siegel_effective` gives the explicit bound `B` above.
     Enumerate all `(x, y)` with `|x|, |y| ≤ e^B` and test. This case covers all
     components of genus at least 1, and genus 0 with at least three points at
     infinity.
   - If `2g + n ≤ 2`: then `g = 0` and `n ∈ {1, 2}`. This is the classical
     exceptional case of Siegel's theorem, where infinitely many integer points
     can occur, and it is algorithmic: Poulakis and Voskos, *Solving genus zero
     Diophantine equations with at most two infinite valuations*, J. Symbolic
     Comput. 33 (2002) 479–491, give a procedure that decides whether there are
     finitely or infinitely many integer solutions, lists them in the first
     case, and describes them in the second (polynomial parametrisations when
     `n = 1`; Pell-type recurrences when `n = 2` and the two points are
     conjugate over a real quadratic field; finitely many when the two points
     are rational or conjugate over an imaginary quadratic field). The
     classification behind it is Siegel's, in the form of Alvanos, Bilu and
     Poulakis, *Characterizing algebraic curves with infinitely many integral
     points*, arXiv:0907.2097.

The union over `i` answers all three questions. Solutions in `ℕ²` are obtained by
filtering, and in the infinite genus-0 case by inspecting the parametrisation or
recurrence. ∎

Hypotheses of the Lean theorem and where they are met: the curve must be
geometrically irreducible and not a vertical line, and then
`Theorems.exists_smoothCurve_isPlaneModel` supplies the smooth model the
statement quantifies over; the statement allows singular `G`. Its header says
"Only plane curves are treated", which is why everything here is phrased for one
equation in two unknowns. A curve given by several equations in more unknowns
can be projected to the plane by a generic integral linear map, which keeps
integer points integral, keeps the genus, and maps points at infinity onto
points at infinity; I have not written that reduction out.

## Proof sketch of Theorem B and Corollary C

For a component with `2g + n > 2` the bound is `siegel_effective` verbatim. For
step 2 the points are common zeros of two polynomials of degree at most `δ`, so
their coordinates are roots of a resultant of degree at most `δ²` whose
coefficients have bit-length polynomial in `δ` and `H`; an integer root of an
integer polynomial divides its constant term or is bounded by Cauchy's bound.
For genus 0 with finitely many integer points one of three things holds: `n = 1`
and the points are singular points or come from finitely many parameter values
(bounded by the resultant argument); `n = 2` with rational or imaginary
quadratic points at infinity, where Runge's method applies and gives a bound
polynomial in `δ` and `H` on the logarithmic scale (Walsh, *A quantitative
version of Runge's theorem on Diophantine equations*, Acta Arith. 62 (1992));
or `n = 2` with real quadratic points at infinity but no integer point of
infinite order. The last case is Lemma P (i). The argument I expect to work,
and did not check line by line: integer points correspond to solutions of a
norm equation in an order, finitely many classes modulo units; the integrality
conditions on the parametrisation are congruences, and the unit acts
periodically modulo any integer, so each class gives either no integer points
or infinitely many. Finitely many integer points would then mean none from
this source, and only the singular and exceptional points remain, which the
resultant argument bounds.

Corollary C part 1: a certificate is a pair of integers of polynomial
bit-length; checking `F(x, y) = 0` is polynomial time. The verifier does not
need to know `g` or `n`: the promise is on the instance. Part 2: Manders and
Adleman, *NP-complete decision problems for binary quadratics*, J. Comput.
System Sci. 16 (1978).

## Why this is worth the team's time

- It is a named open problem with a one-page reduction to a theorem that now
  exists in Lean. A formal statement in the style of the release's own
  `skolem_decidable` (which uses Mathlib's `Computable`) is the natural next
  file: `curve_integer_points_decidable`. The work is in formalising the genus-0
  branch (Poulakis–Voskos) and the computability of `g` and `n`; none of it
  needs new number theory.
- Theorem B is, as far as I can tell, not stated anywhere in the release, in the
  verification notes, or in the 62 further theorems listed there (searched for
  "decidab", "Hilbert", "tenth"). The complexity statement in Corollary C is the
  kind of consequence that reaches a different audience (computability,
  complexity) from the Diophantine one.
- It is falsifiable in a useful direction. The polynomial bound contradicts
  nothing known: Hall's conjecture predicts `log |x| ≤ (2 + ε) H + O(1)` on
  `y² = x³ + k`, of the same shape. But any family of curves with `2g + n > 2`
  whose smallest integer point grows faster than polynomially in `(δ, H)` on the
  logarithmic scale would refute the upstream statement. Families worth running
  as a stress test: `y² = x³ + k` (Elkies's large examples), `y² = x(x² − N²)`,
  Thue equations of degree 3 with large fundamental units, and the genus-2
  curves with the largest known integral points.

*Kill:* an explicit absolutely irreducible `F` with `2g + n > 2` and an integer
point above the displayed bound; or an error in reading `siegel_effective` (the
quantities `δ`, `H`, `S`, the role of `rootDiscr`).

## Prior art

References for Lemma P, from memory and to be checked before citing: J. C.
Lagarias, *Succinct certificates for the solvability of binary quadratic
Diophantine equations*, Proc. 20th IEEE Symposium on Foundations of Computer
Science (1979), 47–54, with an expanded version posted as arXiv:math/0611209;
and, for the hardness of deciding `x² − dy² = −1`, his paper in Trans. Amer.
Math. Soc. 260 (1980). For genus-0 curves with at most two points at
infinity: Poulakis and Voskos, *On the practical solution of genus zero
Diophantine equations*, J. Symbolic Comput. 30 (2000), and *Solving genus zero
Diophantine equations with at most two infinite valuations*, J. Symbolic
Comput. 33 (2002).

I searched for the decidability statement as a theorem and found it only as an
open problem conditional on effective Siegel (the three references above). I
did not find Theorem B or Corollary C stated, conditionally or otherwise, but I
only ran a short search. The conditional implication "effective Siegel implies
two-variable decidability" is folklore and I claim nothing for it. Before
anything here is labelled above N0, run a full-text search in at least:
computability theory (Hilbert's tenth problem in few variables), symbolic
computation (Poulakis; Bilu; Strambi; Beukers–Tengely on Runge), and complexity
of Diophantine problems (Lagarias; Manders–Adleman; Adleman–Manders 1977).

No claim of priority is made.
