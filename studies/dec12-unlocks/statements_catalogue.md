# Catalogue of `statements_only/*.lean` on `origin/levent-alpoge-dec7` (PR #97)

Source: commit `2e8a9f6` ("upload of raw statement release from levent alpoge"), 41 files, each ending in
`def Statement : Prop := ...` and `theorem statement : Statement := sorry`.

Conventions and global remarks (read first)

- Every file was read in full from `git show origin/levent-alpoge-dec7:statements_only/<File>.lean`. Nothing was compiled
  (no Mathlib is available in this checkout), so remarks about how Lean parses an expression (operator precedence,
  where casts are inserted) are my reading of the source, not compiler output. Where precedence matters I say how I parsed it.
- `a ^ b ^ c` is right-associative in Lean: `2 ^ 2 ^ x = 2^(2^x)`, and `2 ^ (A) ^ 864 = 2^(A^864)`.
- `tower h x` (defined identically in several files) is the h-fold iterated base-2 exponential: `tower 0 x = x`,
  `tower (h+1) x = 2 ^ tower h x`. So `tower 3 x = 2^2^2^x`.
- Small parameters are encoded by naturals: "epsilon" is almost always `1/(n+1)` (or `1/(t+1)`), so epsilon ranges over
  {1, 1/2, 1/3, ...}. Statements for arbitrary real epsilon > 0 follow by monotonicity where applicable but are not what is literally stated.
- Heights: `Height.logHeight₁ x` / `Height.logHeight x` are Mathlib's number-field heights. As far as I know Mathlib's
  normalisation is the one relative to the field (product over places with local degrees, NOT divided by `[F:ℚ]`);
  the files consistently divide by `finrank ℚ F` when they call something `absoluteLogHeight`, which is consistent with that.
  I flag below the places where a height is not divided by the degree.
- "Practical size" column: "astronomical" means no numerical consequence can be extracted by computation
  (double exponential or worse, or exponents like 10^9); "usable" means a number one could actually plug into a search.
- Section 4 of each entry ("differences / caveats") only lists things that can be justified from the text.
- No claim is made here about whether any statement is true or proved; every `statement` is `sorry`.

---

## AbcInequalityRationals.lean (51 lines)

1. **Statement.** For every natural `n` and all naturals `a, b, c` with `0 < a`, `0 < b`, `gcd(a,b) = 1`, `a + b = c`:
   `c ≤ K_n · rad(abc)^(1 + 1/(n+1))`, where `rad(m) = ∏_{p | m} p` and `K_n = tower 3 (12*n + 90)`.
   Objects: ℕ only (i.e. classical abc over ℚ).
2. **Constants.** `K_n = tower 3 (12*n+90) = 2^(2^(2^(12n+90)))`. With epsilon = 1/(n+1) this is `2^2^2^(12/ε + 78)`:
   triple exponential in 1/ε. Smallest case (ε = 1, n = 0): `K = 2^2^2^90`. Astronomical.
3. **Effectivity.** Fully explicit constant, depends only on ε.
4. **Caveats.** None noticed; this is the standard abc conjecture with ε = 1/(n+1) and an explicit K(ε). (Unused `open`s only.)
5. **Definitions.** `naturalRadical`, `NaturalInequalityAt ε K`, `tower`, `AbcInequality`.

## AbcInequalityFields.lean (89 lines)

Auxiliary: for `x` in a number field `F`,
`absoluteLogHeight x = logHeight₁(x) / [F:ℚ]` (absolute log Weil height h(x)),
`logarithmicRadical x = (1/[F:ℚ]) · Σ log N(v)` over finite primes `v` of `O_F` with `v(x) ≠ 1` or `v(x−1) ≠ 1`
(i.e. primes where x or x−1 is not a unit; poles of x are included through `v(x) ≠ 1`).
`SharpInequalityAt d ε C`: for every number field F with `[F:ℚ] = d` and every `x ∈ F`, `x ≠ 0, 1`:
`h(x) ≤ (1+ε)·(rad(x) + log|disc F| / d) + C`.

1. **Statement** = conjunction of three:
   - (a) `SharpInequalityAllDegrees`: ∀ d n, `SharpInequalityAt d (1/(n+1)) C` with
     `C = 2 ^ 2 ^ 2 ^ ((d+3)! ^ (80*(d+1)) * (n+2) ^ (d+1))`.
   - (b) `SharpInequalityFixedDegree`: ∀ d n, `SharpInequalityAt d (1/(n+1)) C` with
     `C = 2 ^ 2 ^ ((d+3)! ^ 160 * (n+2) ^ 2)`.
   - (c) `InequalityFixedDegree` (namespace `AllDegreesForm.BoundedDegree`): ∀ t, ∀ number field F (any degree), ∀ x ≠ 0,1:
     `h(x) ≤ (1 + 1/(t+1))·rad(x) + tower 2 (2^16*(t+2)) · ( log|disc F|/[F:ℚ] + (1 + log [F:ℚ]) ^ (2 ^ (2^13*(t+2))) )`.
2. **Constants.** (a) triple exponential, additive constant on a *logarithmic* height (so multiplicative constant is e^C: quadruple exponential).
   (b) double exponential, e.g. d = 1, n = 0: `C = 2^2^(24^160 · 4)`, 24^160 ≈ 2^733. (c) `tower 2 (2^16 (t+2)) = 2^2^(65536 (t+2))`,
   exponent `2^(8192 (t+2))` on `(1+log d)`. All astronomical.
3. **Effectivity.** Explicit. (a),(b): uniform over all fields of a given degree d, with the sharp coefficient (1+ε) on
   both radical and log-root-discriminant. (c): uniform over all number fields of all degrees, sharp coefficient (1+ε) on the radical
   only; the root-discriminant term has a huge coefficient and there is an explicit (log degree)^huge term.
4. **Caveats.**
   - (a) is redundant: (a) and (b) are the same predicate `SharpInequalityAt d (1/(n+1)) ·` and the constant in (b) is smaller than
     that in (a) for all d, n (with A = (d+3)!^80, m = n+2: (b) has exponent A²m², (a) has exponent ≥ 2^(A·m)). So (b) ⇒ (a).
     The names are also swapped relative to content ("AllDegrees" has the constant that depends worse on d; both quantify over all d).
   - d = 0 instances are vacuous (no number field has degree 0).
   - Specialising (b) to F = ℚ gives abc over ℚ with multiplicative constant `exp(2^2^(24^160 (n+2)^2))`, which is *worse* than the
     constant in AbcInequalityRationals; so the ℚ file is not formally a corollary of this file.
   - This is the "uniform abc for number fields" (Vojta/Elkies/Masser-type with discriminant term), not just abc for a fixed field.
5. **Definitions.** `absoluteLogHeight`, `logarithmicRadical`, `tower`, `SharpInequalityAt`, three named Props.

## AbcInequalityRelative.lean (72 lines)

Same `absoluteLogHeight` and `logarithmicRadical` as above.

1. **Statement** = `RelativeForm ∧ AllDegrees`, i.e. three inequalities:
   - (a) `AbcRelativeFixedDegree`: ∀ r n, ∀ number fields k ⊂ F (given by `[Algebra k F]`) with `[F:k] = r`, ∀ x ∈ F, x ≠ 0,1:
     `h(x) ≤ (1 + 1/(n+1))·(rad(x) + log|disc F|/[F:ℚ]) + C·( log|disc k|/[k:ℚ] + (1 + log [k:ℚ])^E )`
     with `C = 2 ^ 2 ^ ((r+3)! ^ 160 * (n+2)^2)` and `E = 2 ^ ((r+3)! ^ 160 * (n+2)^2)`.
   - (b) `SlopeTwoExplicit`: ∀ t, ∀ number field F, ∀ x ≠ 0,1:
     `h(x) ≤ (2 + 1/(t+1))·rad(x) + (2 + 1/(t+1))·log|disc F|/[F:ℚ] + C_t·(1 + log [F:ℚ])^(2^60)`,
     `C_t = 2 ^ (4096*(t+1)) ^ 864` which I parse as `2^((4096(t+1))^864)`.
   - (c) `SlopeOneExplicit`: ∀ t, ∀ F, ∀ x ≠ 0,1:
     `h(x) ≤ (1 + 1/(t+1))·rad(x) + 2^(2^13 (t+2))·log|disc F|/[F:ℚ] + 2^2^(2^16 (t+2))·(1 + log [F:ℚ])^(2^(2^13 (t+2)))`.
2. **Constants.** (a) double exponential in (r, n). (b) `C_0 = 2^(4096^864) = 2^(2^10368)`; exponent `2^60` on (1+log d).
   (c) discriminant coefficient `2^(8192(t+2))` (single exponential: `2^16384` at t=0), additive coefficient `2^2^(65536(t+2))`. All astronomical.
3. **Effectivity.** Explicit; (a) uniform in everything given relative degree r; (b),(c) uniform over all number fields of all degrees.
4. **Caveats / relations.**
   - (a) with k = ℚ, r = d is literally `AbcInequalityFields` conjunct (b) (same constant; `log|disc ℚ| = 0`, `(1+log 1)^E = 1`).
   - (c) implies `AbcInequalityFields` conjunct (c) (same shape, smaller coefficient on the discriminant term, since log|disc| ≥ 0).
   - (b) has slope 2+ε, i.e. it is weaker than abc in the exponent, but with all dependence on F through the root discriminant with the same slope
     and a polylog-in-degree term.
   - None other noticed.
5. **Definitions.** `RelativeAt r n C E`, `AllFieldsAt A B C E`, `SlopeTwoWith`, `SlopeOneWith`, `SlopeTwoExplicit`, `SlopeOneExplicit`.

## ArtinHolomorphy.lean (62 lines; uses the Lean `module` system with targeted Mathlib imports rather than `import Mathlib`)

1. **Statement (`ArtinConjecture`).** For all number fields K ⊂ L with L/K Galois, every finite-dimensional complex vector space V (`V : Type`)
   and representation ρ of Gal(L/K) on V such that V is nontrivial, ρ is irreducible (the only ρ-stable subspaces are ⊥ and ⊤) and
   ρ is not the trivial representation (`∃ g, ρ g ≠ 1`):
   - (i) every finite prime v of K has an Euler factor: there are a prime Q of O_L above v, a σ ∈ Gal(L/K) with
     `σ x ≡ x^{N v} (mod Q)` for all x ∈ O_L, and an endomorphism A of the inertia invariants `V^{I_Q}` agreeing with ρ(σ),
     with `P(z) = det(1 − z·A)`; and
   - (ii) for every choice of Euler factors `P_v` (one for each v), there is an entire function f : ℂ → ℂ
     (`Differentiable ℂ f`) with `f(s) = ∏_v P_v(N(v)^{-s})^{-1}` for Re s > 1, the product being a convergent `HasProd` (unconditional) product.
2. **Constants.** None.
3. **Effectivity.** Not applicable (qualitative).
4. **Caveats.** This is Artin's holomorphy conjecture for nontrivial irreducible Artin L-functions of all Galois extensions of number fields.
   It asserts only entire continuation (no functional equation, no order of growth). Part (i) (existence of Frobenius/Euler factors) and the
   absolute convergence for Re s > 1 are bundled into the statement. None noticed as misformalisation.
5. **Definitions.** `inertiaInvariants`, `IsFrobeniusAt`, `IsEulerFactor`, `ArtinConjecture`.

## DedekindConjecture.lean (26 lines)

1. **Statement** = `Quotient ∧ Compositum`.
   - `Quotient`: for all number fields k, K with a k-algebra structure on K (any extension K/k, not necessarily Galois), there is an entire g with
     `g(s)·ζ_k(s) = ζ_K(s)` for Re s > 1. (Dedekind's conjecture: ζ_K/ζ_k is entire.)
   - `Compositum`: for all number fields K, M taken as intermediate fields of ℚ ⊂ `AlgebraicClosure ℚ`, there is an entire g with
     `g(s)·ζ_K(s)·ζ_M(s) = ζ_{KM}(s)·ζ_{K∩M}(s)` for Re s > 1.
2. **Constants.** None.
3. **Effectivity.** Not applicable.
4. **Caveats.** `Compositum` is an additional statement not usually called "Dedekind's conjecture". The `NumberField` instances for K ⊔ M and K ⊓ M are
   taken as instance hypotheses (they are automatically satisfiable). Relations are only asserted on Re s > 1 (where Mathlib's `dedekindZeta`,
   an L-series, converges); g entire then encodes the divisibility. None noticed as misformalisation.
5. **Definitions.** `Quotient`, `Compositum`.

## ExtendedRiemannHypothesis.lean (16 lines)

1. **Statement.** For every number field F there is an entire Z : ℂ → ℂ with `Z(s) = (s−1)·ζ_F(s)` for Re s > 1 and such that every zero of Z with
   Re s > 0 has Re s = 1/2.
2. **Constants.** None. 3. **Effectivity.** n/a.
4. **Caveats.** This is RH for all Dedekind zeta functions (which also gives RH for the Dirichlet/Hecke/Artin factors only insofar as they divide a ζ_F);
   it is not stated for general Hecke or automorphic L-functions. Analytic continuation of (s−1)ζ_F is part of the statement. None noticed.
5. **Definitions.** None.

## EffectiveRoth.lean (29 lines)

1. **Statement.** For every n ∈ ℕ, every f ∈ ℤ[X] of degree ≥ 2 irreducible over ℚ, every real root α of f, and all integers x, y with y > 0 and
   `T(deg f, n)·(1 + log ‖f‖₁) ≤ log y` (‖f‖₁ = sum of |coefficients|): `|α − x/y| > y^(−2 − 1/(n+1))`.
   Objects: real algebraic α, rational approximations (ℚ only; no number-field or p-adic version here). No coprimality hypothesis on x, y.
2. **Constants.** `rothExplicitThreshold e n = 2 ^ (2^64 * (n+1)^6 * (Nat.log 2 (e*(n+1)) + 2)^5)` with e = deg f.
   It multiplies `1 + log‖f‖₁` and lower-bounds **log y**, so the statement only concerns `y ≥ exp(2^(2^64·…)·…)`.
   Smallest case (e=2, n=0, i.e. exponent 3): `2^(2^64·3^5) ≈ 2^(2^72)`; y must exceed exp of that. Astronomical.
3. **Effectivity.** Fully effective Roth: explicit threshold in terms of degree, ε = 1/(n+1), and ‖f‖₁; polynomial in 1/ε and log-degree inside one
   exponential (so the bound on log y is single exponential in a quantity ~2^64 ε^-6, on y double exponential).
4. **Caveats.** f need not be primitive (only makes ‖f‖₁ larger). ε restricted to 1/(n+1) ≤ 1. None noticed.
5. **Definitions.** `rothExplicitThreshold`, `rpow_lt_abs_sub_of_rothExplicitThreshold`.

## EffectiveRidout.lean (55 lines)

1. **Statement.** For all d ≥ 2, t ∈ ℕ, f ∈ ℤ[X] of degree exactly d irreducible over ℚ, real root α, finite set S of primes, integers x ≠ 0, y > 0
   with `IsCoprime x y`, if `C(d,t)·(1 + log‖f‖₁ + Σ_{l∈S} log l) ≤ log y` then
   `y^(−2 − 1/(t+1)) < |α − x/y| · ∏_{l∈S} |x|_l·|y|_l` (l-adic absolute values `padicNorm`).
2. **Constants.** `ridoutExplicit d t = 2 ^ ((d+t+2) ^ (2*d+4) ^ (24*(t+1)^2 + 2) + 2) ^ 16000`, which I parse as
   `2^( ( (d+t+2)^((2d+4)^(24(t+1)^2+2)) + 2 )^16000 )`. For d=2, t=0: inner = 4^(8^26) = 2^(2^79), so C ≈ 2^(2^(2^93)) — triple exponential,
   and it bounds log y. Astronomical, and far larger than the Roth threshold of the previous file.
3. **Effectivity.** Explicit in d, ε = 1/(t+1), ‖f‖₁ and S (through Σ log l).
4. **Caveats.** Only the classical Ridout shape (archimedean approximation to a real algebraic number, with S-adic weights on numerator and denominator);
   ground field ℚ. Requires x ≠ 0 and coprimality, which EffectiveRoth does not; with S = ∅ it gives Roth's inequality but with a much worse threshold,
   so neither file formally contains the other. None else noticed.
5. **Definitions.** `coefficientNorm`, `logSum`, `RidoutBound d ε C`, `RidoutWith`, `ridoutExplicit`.

## EffectiveSubspace.lean (77 lines)

Auxiliary (K number field, vectors in K^n): `infiniteNorm w x = max_i |x_i|_w`, `finiteNorm v x = max_i |x_i|_v`;
`relativeLogHeight x = ∏_{w|∞} ‖x‖_w^{mult w} · ∏_{v finite} ‖x‖_v` (despite its name this is the *multiplicative* field-relative height H_K(x), with no max with 1,
i.e. a projective height); `affineHeight x = log(H_K(x)) / [K:ℚ]`; `formHeight l = affineHeight (1, l)`; `listHeight L = max_r formHeight (L_r)`;
`leftHandSide L T fI fF x = ∏_{w|∞} ∏_{i<n} (|L_{fI(w,i)}(x)|_w / ‖x‖_w)^{mult w} · ∏_{v∈T} ∏_{i<n} |L_{fF(v,i)}(x)|_v / ‖x‖_v`;
`Frames`: for each infinite w, and each v ∈ T, the n selected forms are K-linearly independent.

1. **Statement.** For all r ≥ 2, R, n ∈ ℕ, number field K, linear forms L_1..L_R in r variables with coefficients in K, finite set T of finite places,
   selections fI, fF of r independent forms at each infinite place / each place of T, and all nonzero x ∈ K^r: if
   - `leftHandSide ≤ exp(−(r + 1/(n+1))·[K:ℚ]·h(x))` (the Schmidt–Schlickewei subspace inequality with exponent r + ε, h = `affineHeight`), and
   - `singleBound r R [K:ℚ] n · (1 + listHeight L + log|disc K| + Σ_{v∈T} log N(v)) < h(x)`,
   then there is a nonzero y ∈ K^r with `y·x = 0` and `h(y) ≤ 4^r·(r+1)^2·(1 + listHeight L)`.
   Objects: arbitrary number fields, finite sets of places (p-adic subspace theorem), forms with coefficients in K (not in K̄).
2. **Constants.** `singleBound n R d t = 2 ^ ((16*(n+R+1))^(3*n+70) * ((d+1)^7 * (t+1)^6 * (Nat.log 2 ((d+1)*(t+1)) + 1)^7))` (called with n := r, d := [K:ℚ], t := n).
   For r = R = 2, K = ℚ, ε = 1: exponent ≈ 80^76·2^7·… ≈ 2^490; threshold on the log-height h(x) is 2^(2^490). Astronomical.
   The conclusion constant `4^r (r+1)^2 (1 + listHeight L)` is small and usable (r=2: 144·(1+h(L))).
3. **Effectivity.** Fully effective subspace theorem: explicit height threshold above which every solution lies in a hyperplane of explicitly bounded height.
   Threshold depends on r, R, [K:ℚ], ε, heights of forms, disc K, T. The bound on the exceptional hyperplanes depends only on r and the heights of the forms
   (not on ε, K, T).
4. **Caveats.** Much stronger in form than the classical (ineffective, "finitely many subspaces") theorem: it bounds the *height* of the containing hyperplane
   by a quantity independent of ε, K and T. Forms have coefficients in K itself. `listHeight` with R = 0 is a sup over the empty set (0 in Lean) but then
   `Frames` is unsatisfiable since r ≥ 2. None noticed as misformalisation.
5. **Definitions.** as listed above, plus `singleBound`, `exists_hyperplane_of_singleBound`.

## ErdosSzemeredi.lean (65 lines)

`sums h A` = h-fold sumset {a_1+…+a_h}, `prods h A` = h-fold product set.

1. **Statement** = `ThreeSets ∧ ManyTerms`.
   - `ThreeSets`: ∀ d, n, number field F with `[F:ℚ] ≤ d`, finite nonempty A, B, C ⊂ F with 0 ∉ A, 0 ∉ C, and N with |A|,|B|,|C| ≤ N and
     `N ≥ tower 9 (10^9*(n+1)^2 + d)`: `|A+B| > |A||B|·N^(−1/(n+1))` or `|A·C| > |A||C|·N^(−1/(n+1))`.
   - `ManyTerms`: ∀ h ≥ 2, d, n, F with `[F:ℚ] ≤ d`, finite nonempty A ⊂ F:
     `|A|^(h − 1/(n+1)) ≤ c·max(|hA|, |A^(h)|)` with `c = tower 9 (10^9*h^4*(n+1)^2 + d + 1)`.
2. **Constants.** 9-fold iterated exponentials (`tower 9`). Astronomical.
3. **Effectivity.** Explicit; uniform over all number fields of degree ≤ d.
4. **Caveats.** Scope is finite subsets of number fields of bounded degree (contains ℤ, ℚ; not ℝ or ℂ). `ThreeSets` is an asymmetric three-set
   strengthening (A+B versus A·C, with the saving measured against an upper bound N for all three sizes); A=B=C, N=|A| gives the usual
   `max(|A+A|,|AA|) > |A|^(2−ε)` for |A| ≥ N₀. `ManyTerms` is the full h-fold conjecture (exponent h − ε); A may contain 0 there. None else noticed.
5. **Definitions.** `sums`, `prods`, `tower`, `SumProductWith`, `ManyFoldWith`, `ThreeSets`, `ManyTerms`.

## FourTermEquation.lean (39 lines)

`count P = Σ_{v : P v} log N(v)` over finite primes of F (not divided by degree).

1. **Statement (`OffLines`).** For every number field F, every N ≥ 7 with N ≠ 8, all c, x ∈ F^4 with all c_i ≠ 0, `Σ_{i<4} c_i x_i^N = 0`, and no vanishing
   two-term subsum (`c_i x_i^N + c_j x_j^N ≠ 0` for all i ≠ j):
   `N·logHeight(x) ≤ logHeight(c^{-1}) + ack 13 28 · count{v : some c_i is not a v-unit} + ack 13 ([F:ℚ] + 29)·(1 + log|disc F|)`.
   Here `logHeight` is Mathlib's height of the 4-tuple (projective log height, not divided by [F:ℚ] in this file), and `c^{-1}` is the coordinatewise inverse.
2. **Constants.** `ack 13 28` and `ack 13 ([F:ℚ]+29)`, Mathlib's two-argument Ackermann function at first argument 13. This is far beyond any fixed-height
   exponential tower. Astronomical in the strongest sense.
3. **Effectivity.** Explicit (in Ackermann terms), uniform in N and in the coefficients (linear in the height of c^{-1} and in the log-norm of the bad primes of c).
4. **Caveats.** The exponent N = 8 is explicitly excluded, although the enclosing namespaces are named `PlaneOctic` / `LevelSeven`; the constant 29 is a hard-coded
   argument (`HeightLe 29 N c x`). The hypotheses force at least three x_i ≠ 0, and allow one x_i = 0, so the three-term generalised Fermat equation
   `a x^N + b y^N + c z^N = 0` over number fields is included; with all four nonzero it is a height bound for points on diagonal surfaces of degree N in P^3 away
   from the two-term-vanishing loci (the lines). Not a standard named conjecture in this exact form.
5. **Definitions.** `count`, `HeightLe`, `OffLines`, `Bound`.

## FueterPolyaExplicit.lean (21 lines)

1. **Statement.** For every odd n with `n ≥ (x ↦ 2^x)^[6] 421` (six-fold iterated exponential of 421, i.e. `tower 6 421`), the map
   ℚ × ℚ → ℚ, `(x, y) ↦ x^n + 3·y^n` is injective.
2. **Constants.** Threshold on the exponent n: `2^2^2^2^2^2^421`. Astronomical; no concrete n is accessible.
3. **Effectivity.** Explicit threshold.
4. **Caveats.** Despite the file name, this is not the Fueter–Pólya conjecture: it is an explicit injective polynomial ℚ×ℚ → ℚ (existence of such a polynomial is a
   known open question). Only odd n above the threshold; nothing about small n (e.g. 5 or 7).
5. **Definitions.** `InjectiveFrom z`.

## MordellPlaneCurves.lean (72 lines)

Auxiliary: `AlgebraicNumbers = AlgebraicClosure ℚ`. For a field Ω over ℚ̄: `Place Ω` = surjective valuations Ω → ℤᵐ⁰ trivial on ℚ̄^×;
`Genus Ω g` := ∃ N, for all divisors D (finitely supported ℤ-valued functions on places) with deg D ≥ N,
`dim_ℚ̄ span{f : v(f) ≤ exp(D v) ∀v} + g = deg D + 1` (Riemann–Roch characterisation of the genus).
`HasLargeHeight G` (a misnomer: it means "geometrically irreducible of genus ≥ 2") := G ∈ ℚ̄[X,Y] irreducible and there are a field Ω ⊇ ℚ̄ generated by x, y with
x transcendental, G(x,y) = 0, and `Genus Ω g` for some g ≥ 2.

1. **Statement.** For all δ ∈ ℕ, number field K with a ring embedding i : K → ℚ̄, G ∈ K[X,Y] with total degree ≤ δ whose image in ℚ̄[X,Y] is irreducible
   with function field of genus ≥ 2, η ∈ ℝ bounding the absolute log height of every coefficient of G, and all (x,y) ∈ K² with G(x,y) = 0:
   `max(h(x), h(y)) ≤ (15·δ·[K:ℚ])^(2·10^9·[K:ℚ]) · (1 + η + log|disc K|) + (15·δ·[K:ℚ])^(4·10^16·[K:ℚ])`,
   h = absolute logarithmic Weil height.
   Objects: affine K-points of plane curve models of genus ≥ 2 over arbitrary number fields.
2. **Constants.** Exponents `2*10^9 * finrank` and `4*10^16 * finrank`, base `15·δ·[K:ℚ]`. For K = ℚ, δ = 4: 60^(2·10^9) ≈ 10^(3.6·10^9) multiplying (1+η),
   plus 60^(4·10^16). No towers, but still far beyond any search (it bounds a *log* height). Astronomical in practice.
3. **Effectivity.** Effective Mordell with a height bound polynomial in the degree δ of the model for fixed K, linear in the coefficient height η and in
   log|disc K|; no dependence on the genus or on the Mordell–Weil rank.
4. **Caveats.** Only affine points of the given plane model. The bound is independent of the genus (only δ enters). Genus is defined by hand via Riemann–Roch on
   the function field rather than via Mathlib. None noticed as misformalisation.
5. **Definitions.** `absoluteLogHeight`, `Place`, `Genus`, `HasLargeHeight`, `mordell_height_max_le`.

## PolynomialValues.lean (58 lines)

1. **Statement** = `FewValues ∧ (DegreeTwo ∧ SectorPacking)`.
   - `FewIfBelow`: for every f ∈ ℚ[X,Y], if the set f(ℤ²) ⊂ ℚ is bounded below then there is C (depending on f, not explicit) such that for all real N ≥ 2
     the number of distinct values r ∈ f(ℤ²) with |r| ≤ N is at most `C·N/√(log N)`.
   - `DegreeTwo`: for all reals s < t and f ∈ ℝ[X,Y], if `(m,n) ↦ f(m,n)` restricted to the lattice points of the closed angular sector
     {r(cos θ, sin θ) : r ≥ 0, s ≤ θ ≤ t} is a bijection onto ℕ, then f has total degree 2.
   - `SectorPacking`: for all real α > 0 and f ∈ ℝ[X,Y], if f restricted to {(m,n) ∈ ℕ² : n ≤ α·m} is a bijection onto ℕ, then deg f = 2 and α is rational.
2. **Constants.** None explicit (C is existential).
3. **Effectivity.** Qualitative.
4. **Caveats.** With s = 0, t = π/2, `DegreeTwo` says every real polynomial bijection ℕ² → ℕ is quadratic, which is the open part of Fueter–Pólya (the
   classification of quadratic packing polynomials being classical). The sector is allowed to have opening ≥ 2π (whole plane). `FewIfBelow` is a Landau-type
   density bound for *all* bounded-below binary rational polynomials. None noticed as misformalisation.
5. **Definitions.** `BinaryPolynomial`, `evaluation`, `integerEvaluation`, `LandauFew`, `FewIfBelow`, `SectorPacking`, `sector`, `DegreeTwo`.

## ClassGroupsAndFields.lean (142 lines)

Auxiliary: `Subfields` = finite-degree subfields of a fixed `AlgebraicClosure ℚ` (so fields are counted as subfields of ℚ̄, not up to isomorphism:
an isomorphism class is counted once per conjugate subfield). `AtMost S x` := S finite and |S| ≤ x.
`index K σ` := Σ over cycles of σ acting on the embeddings K → ℚ̄ of (cycle length − 1) (the permutation index used in Malle's conjecture);
the condition `∀ σ, index K σ = 0 ∨ a ≤ index K σ` says the minimal index of a nontrivial element is ≥ a.

1. **Statement** = `CountsFiveExponentials ∧ countsSixExponentials`. Each is a bundle of five bounds (ε is `1/(g+1)`):
   - Unramified outside m: #{K : [K:ℚ] = d, every prime dividing disc K divides m} ≤ C·m^(1/(g+1)), for every m > 0.
   - Discriminant multiplicity: #{K : [K:ℚ] = d, |disc K| = D} ≤ C·D^(1/(g+1)).
   - Nearly linear count: #{K : [K:ℚ] = d, |disc K| ≤ X} ≤ C·X^(1 + 1/(g+1)), X ≥ 1.
   - Malle-type upper bound: #{K : [K:ℚ] = d, |disc K| ≤ X, minimal index ≥ a} ≤ C·X^(1/a + 1/(g+1)), a > 0, X ≥ 1.
   - ℓ-torsion in class groups: |Cl(K)[l]| ≤ C·|disc K|^(1/(g+1)) (l any positive integer, not necessarily prime).
   In the **five-exponential** bundle d and g are independent (all d, g): `C = fiveExponentialsConstant d g = tower 5 (2^(7*(d+4)^4) * (g+1)^6)`
   for the four field counts, and `C = fiveExponentialsConstant ((d+1)*l) g` for class groups with `[K:ℚ] = d`, any l > 0.
   In the **six-exponential** bundle ε is tied to the degree bound: for all d ≤ g (class groups: 0 < l ≤ g, [K:ℚ] ≤ g), `C = towerConst g = tower 6 ((g+2)^27)`.
2. **Constants.** `tower 5 (2^(7(d+4)^4)·(g+1)^6)` and `tower 6 ((g+2)^27)`. Astronomical.
3. **Effectivity.** Explicit constants in (degree, ε); bounds are "ε-conjecture" shaped (exponent ε on discriminant / m).
4. **Caveats.**
   - The six-exponential conjunct appears to be implied by the five-exponential one: for d ≤ g, `2^(7(d+4)^4)(g+1)^6 ≤ 2^((g+2)^27)`, so
     `fiveExponentialsConstant d g ≤ towerConst g` by monotonicity of `tower` (same for class groups with (d+1)·l ≤ (g+1)·g).
   - These are the discriminant-multiplicity conjecture, the ε-version of the ℓ-torsion conjecture, the weak (upper bound, X^(1/a+ε)) form of Malle's
     conjecture and an X^(1+ε) bound for fields of fixed degree, all over base field ℚ only (no relative versions, no lower bounds/asymptotics).
   - Counting subfields of ℚ̄ rather than isomorphism classes only strengthens upper bounds by a factor ≤ d.
5. **Definitions.** `tower`, `Subfields`, `AtMost`, `index`, two families `UnramifiedOutsideWith / DiscriminantMultiplicityWith / NearlyLinearWith / MalleUpperWith / ClassGroupTorsionWith`,
   `towerConst`, `fiveExponentialsConstant`.

## EffectiveFaltings.lean (124 lines)

Auxiliary: `Ground` = subfields of `AlgebraicClosure ℚ`. `AbelianVariety K` = a group object in schemes over Spec K (`Grp (Over (Spec K))`) that is proper and
geometrically integral. `A.Charts m` = data describing a projective embedding into P^(m−1): affine opens `domain j` covering A, functions `ratio j i` (= x_i/x_j)
with the cocycle and "generate the coordinate ring" conditions. `c.Coordinates P y`: y ∈ ℚ̄^m are homogeneous coordinates of the geometric point P.
`coeffHeight p = Σ_coefficients logHeight₁` (NOT divided by degree). `c.IsLawOn X law`: `law` is a finite family of polynomial difference laws: for geometric
points P, Q in X with coordinates x, y, some law is not identically zero at (x,y), and every nonvanishing law gives coordinates of `P * Q⁻¹`.

1. **Statement** = `(∃ a : ℕ → ℕ, StatementWith a) ∧ AdditionLawsExist`.
   - `StatementWith a`: a is `Computable`, `a b ≤ ack 17 (b+5)` for all b, and `OffCosetsWith a (fun g d => a (g+d))`:
     for all g, number fields F ⊂ ℚ̄, abelian varieties A/F with charts c into P^r, subsets X of A, homogeneous polynomials σ_1..σ_m over F cutting out exactly the
     geometric points of X in these coordinates, difference laws `law` (n of them) valid on X, with `m + n + r ≤ g`, all `deg σ_i ≤ g`, all `deg law ≤ g`:
     for every point P of X with coordinates z ∈ F^(r+1) (an F-rational point), **either** there is an infinite subgroup H of A(ℚ̄) with P·H ⊂ X **or**
     `logHeight z ≤ a(g)·(Σ_i coeffHeight σ_i + Σ_{j,l} coeffHeight (law j l)) + a(g + [F:ℚ])·(1 + log|disc F|)`.
   - `AdditionLawsExist`: for every closed X ⊂ A and charts c, such σ and `law` exist (so the hypothesis of the first part is never vacuous).
2. **Constants.** Existential `a` bounded by `ack 17 (b+5)`. Astronomical (Ackermann level 17).
3. **Effectivity.** Effective Faltings/Mordell–Lang for rational points on subvarieties of abelian varieties: height bound for rational points not lying on a translate
   of a positive-dimensional subgroup inside X, linear in the heights of the defining equations and of the addition laws, and in log|disc F|; the single parameter g
   bounds number of equations, embedding dimension and degrees. The parameter g is a *complexity* bound, not dim A.
4. **Caveats.**
   - Because every term multiplied by `a(·)` is ≥ 0, the inequality remains valid with a replaced by `b ↦ ack 17 (b+5)`; so the `∃ a, Computable a` wrapper adds
     nothing beyond the explicit Ackermann bound.
   - Heights here (`logHeight z`, `coeffHeight`) are field-relative (not divided by [F:ℚ]), and log|disc F| is not divided by the degree either.
   - Exceptional locus is phrased as "P lies in a coset of an infinite subgroup of A(ℚ̄) contained in X" rather than "translate of an abelian subvariety".
   - Only F-rational points (coordinates in F), not points of bounded degree; no bound on the number of points.
   - The bound depends on the chosen projective embedding and on the addition-law presentation (their heights enter linearly).
5. **Definitions.** `AbelianVariety`, `specMap`, `value`, `Point`, `Charts`, `Charts.Coordinates`, `Homogeneous`, `coeffHeight`, `IsLawOn`, `OffCosetsWith`,
   `AdditionLawsExist`, `StatementWith`.

## EffectiveMordell.lean (123 lines)

Same `absoluteLogHeight`, `Place`, `Genus`, `HasLargeHeight` (= "geometrically irreducible plane curve whose function field has genus ≥ 2") as MordellPlaneCurves.
Additionally a scheme-theoretic `SmoothCurve F` (scheme X over Spec F, smooth of relative dimension 1, proper, geometrically integral) with
`genus = dim_F` of the space of everywhere-regular Kähler differentials of the function field (`forms = ⋂_x span_F{c·du : c,u ∈ O_{X,x}}`).

1. **Statement** = `Plane ∧ PlaneGenus`.
   - `Plane`: for all d, δ, number field K with `[K:ℚ] = d`, embedding i : K → ℚ̄, G ∈ K[X,Y] with total degree ≤ δ and `HasLargeHeight (i G)`, H bounding
     the absolute log heights of all coefficients, every P ∈ K² with G(P) = 0 and each coordinate j:
     `h(P_j) ≤ (15·δ·d)^(2·10^9·d)·(1 + H + log|disc K|) + (15·δ·d)^(4·10^16·d)`.
   - `PlaneGenus`: for every G ∈ ℚ̄[X,Y], `HasLargeHeight G` ⟺ (G irreducible and there is a `SmoothCurve` C over ℚ̄ with x, y generating its function field,
     x transcendental, G(x,y) = 0, `C.genus ≥ 2`). This is a consistency lemma between the two genus definitions; it has no arithmetic content.
2. **Constants.** As in MordellPlaneCurves: exponents `2*10^9*d` and `4*10^16*d` on base `15*δ*d`. Astronomical in practice (but no towers).
3. **Effectivity.** Effective Mordell for plane models over any number field; see MordellPlaneCurves.
4. **Caveats.** `Plane` is the same inequality as `MordellPlaneCurves.Statement` (coordinatewise instead of `max`, d named). The file also defines `HasModel` and
   `JointStatement` (the same bound with the scheme-theoretic genus hypothesis) but these are NOT part of `Statement`. None else noticed.
5. **Definitions.** `absoluteLogHeight`, `Place`, `Genus`, `HasLargeHeight`, `Plane`, `SmoothCurve` (+ `formsOn`, `constants`, `localRing`, `field`, `forms`, `genus`),
   `PlaneGenus`, `HasModel`, `JointStatement`.

## EffectiveMordellSharp.lean (126 lines)

Auxiliary: `Smooth N G`: G ∈ F[X0,X1,X2] homogeneous of degree N whose partial derivatives have no common zero in F̄³ ∖ {0}.
`SuperellipticCondition N m`: `2 ≤ N ∧ ∃ a, 3 ≤ a*(N−1) ∧ (m = a*N ∨ m+1 = a*N)` (so m ≡ 0 or −1 mod N only).
`hP`, `hU` = sum of absolute log heights of coefficients. `Type' G g n`: G irreducible over ℚ̄, function field of genus g (Riemann–Roch definition), with exactly n
places at infinity (places where x or y has a pole). `fieldTerm K = log|disc K|/[K:ℚ] + (1 + log [K:ℚ])^(2^55)`.

1. **Statement** = `(SmoothPlane ∧ Superelliptic) ∧ (Mordell ∧ Siegel)`.
   - `SmoothPlane`: N ≥ 4, F with [F:ℚ] = d, G smooth plane curve of degree N over F, P ∈ F³ with G(P) = 0, any i, j with P_i ≠ 0:
     `h(P_j/P_i) ≤ (15·N·d)^(2·10^8·d)·(1 + hP G + log|disc F|) + (15·N·d)^(4·10^15·d)`.
   - `Superelliptic`: (N, m) satisfying the condition, F with [F:ℚ] = d, f ∈ F[X] squarefree of degree m, s, t ∈ F with `s^N = f(t)`:
     `h(t) ≤ (15·(m+1)·d)^(2·10^8·d)·(1 + hU f + log|disc F|) + (15·(m+1)·d)^(4·10^15·d)`.
   - `Mordell` (all degrees): δ, number field K, G ∈ K[X,Y] of total degree ≤ δ with genus ≥ 2, H bounding coefficient heights, P ∈ K² on the curve, each j:
     `h(P_j) ≤ δ^(2^420)·(H + fieldTerm K)`.
   - `Siegel` (all degrees): δ, g, n, K, G of total degree ≤ δ and type (g, n) with `2 < 2g + n`, finite set S of primes, P ∈ K² on the curve with both coordinates
     S-integral: `h(P_j) ≤ δ^(2^420)·(H + (Σ_{v∈S} log N(v))/[K:ℚ] + fieldTerm K)`.
2. **Constants.** `2*10^8*d`, `4*10^15*d` (ten times smaller exponents than EffectiveMordell); `δ^(2^420)` (2^420 ≈ 2.7·10^126) and `(1+log d)^(2^55)`.
   All astronomical in practice; the all-degrees bounds are polynomial in δ, linear in H, in the log root discriminant and in the normalised log-norm of S.
3. **Effectivity.** Explicit. First pair: for a field of fixed degree d (exponential in d). Second pair: uniform over all number fields of all degrees, depending on K only
   through the root discriminant and a polylog of the degree.
4. **Caveats.**
   - `Superelliptic` only covers deg f ≡ 0 or −1 (mod N).
   - `Mordell`/`Siegel` are not comparable to `EffectiveMordell.Plane`: for small d the exponent 2^420 is far worse than 2·10^9·d, for large d it is better.
   - `Siegel` covers all hyperbolic affine plane curves, including genus 0 with ≥ 3 places at infinity. E.g. for `G = XY(1−X) − 1` (genus 0, three places at infinity,
     δ = 3, H = 0), S-integral points correspond to S-unit solutions of u + v = 1, and the bound reads `h(u) ≤ 3^(2^420)·(Σ_{v∈S} log N(v)/[K:ℚ] + fieldTerm K)`,
     i.e. a height bound *linear in the log of the product of the primes of S* (an abc-type inequality with a huge exponent instead of 1+ε). This is my derivation
     from the text, not something stated in the file.
   - The multiplicative form has no "+1" inside the bracket (`H + fieldTerm K`), harmless since fieldTerm ≥ 1.
5. **Definitions.** `Smooth`, `SuperellipticCondition`, `hP`, `hU`, `Place`, `Genus`, `HasLargeHeight`, `Type'`, `fieldTerm`, `Superelliptic`, `SmoothPlane`, `Mordell`, `Siegel`.

## EffectiveShafarevich.lean (104 lines)

Auxiliary: `SmoothCurve` and `genus` as in EffectiveMordell. `HasGoodReduction O`: there is a smooth proper scheme over Spec O whose base change to F is C.
`IsGoodOutside S`: good reduction at every finite prime not in S. `HasPlaneModel F K n B`: the function field K is generated over F by z_1, z_2 satisfying an irreducible
G ∈ F[X,Y] of total degree ≤ n with `Σ_coefficients h(coeff) ≤ B` (absolute log heights).
`conductorSize F S = 1 + (Σ_{l∈S} log N(l))/[F:ℚ] + log|disc F|` (log disc not divided by the degree).

1. **Statement.** For every number field F, every smooth projective geometrically integral curve C/F of genus g ≥ 2 and every finite set S of primes such that C has good
   reduction outside S: the function field of C has a plane model of total degree ≤ `8g − 8` whose coefficient heights sum to at most
   `ack 28 (g + [F:ℚ] + 5) · conductorSize F S`.
2. **Constants.** `ack 28 (b+5)` with b = g + [F:ℚ]. Astronomical (Ackermann level 28). Degree bound `8*g − 8` is small and explicit.
3. **Effectivity.** Effective Shafarevich for curves over arbitrary number fields: explicit height bound for a model, *linear* in the log-norm of the bad primes and in log|disc F|.
4. **Caveats.** Curves only (not abelian varieties; see ShafarevichVarieties). The model is of the function field (birational), with irreducibility over F.
   The bound is on existence of *one* small model; finiteness of isomorphism classes follows only via counting such models. None noticed as misformalisation.
5. **Definitions.** `absoluteLogHeight`, `HasPlaneModel`, `conductorSize`, `SmoothCurve` etc., `HasGoodReduction`, `IsGoodOutside`, `SmallModel`.

## TorsionConjecture.lean (90 lines)

Auxiliary: `AbelianVariety` as in EffectiveFaltings; `dimension` = topological Krull dimension of the underlying space.
`IsCM x` for x ∈ ℚ̄: ∃ y such that e(y) = conj(e(x)) for every embedding e : ℚ̄ → ℂ (complex conjugation acts on x independently of the embedding;
"x lies in a CM or totally real field"). `bound g d = (ack 6 (g+9) * d) ^ ack 6 (g+9)`.

1. **Statement** = `Torsion ∧ CMFieldProperties`.
   - `Torsion`: for all g, d, number field K ⊂ ℚ̄ with [K:ℚ] ≤ d and abelian variety A/K with dim A ≤ g, both of the following sets have at most `bound g d` elements:
     (i) torsion points of A(ℚ̄) fixed by every s ∈ Gal(ℚ̄/K) that fixes all CM numbers (i.e. torsion of A over the compositum of K with the field of all CM numbers);
     (ii) torsion points of A(K).
   - `CMFieldProperties`: every root of unity in ℚ̄ is CM, and every element of a totally real or CM number field F ⊂ ℚ̄ is CM (sanity lemma showing the field in (i)
     contains ℚ^ab and all CM / totally real fields).
2. **Constants.** `(ack 6 (g+9)·d)^(ack 6 (g+9))`: polynomial in d for fixed g, with Ackermann-size coefficient and exponent. Astronomical.
3. **Effectivity.** Explicit, uniform in A; depends only on dim A and [K:ℚ].
4. **Caveats.** Part (ii) is the strong uniform boundedness (torsion) conjecture for abelian varieties with polynomial dependence on the degree. Part (i) is considerably
   stronger than the usual torsion conjecture: it bounds torsion over the infinite extension K·ℚ^CM ⊇ K·ℚ^ab (a uniform version of Ribet-type finiteness), with the
   same bound. (ii) is formally implied by (i) (K-rational torsion points are Galois-fixed) up to identifying K-points with Galois-fixed ℚ̄-points; both are stated.
   No CM/non-CM hypothesis on A.
5. **Definitions.** `AbelianVariety`, `Point`, `dimension`, `bound`, `GeometricPoint`, `arithmeticAction`, `IsCM`, `TorsionCM`, `CMFieldProperties`, `Torsion`.

## UniformBombieriLang.lean (104 lines)

Purely algebraic, affine and birational formulation; no schemes.
Auxiliary: `Closed U Z` / `Irred U Z`: Z is a Zariski closed / irreducible closed subset of U ⊂ k^ι. `Regular D m g`, `GeneralType k K`: K/k finitely generated and there
are a transcendence basis z_1..z_n, dual derivations D_i, m > 0, g ≠ 0 such that g·(dz_1∧…∧dz_n)^m and all z_i·g·(dz)^m are "regular at every discrete valuation ring of K
containing k" (so the m-canonical map has n-dimensional image). `CutOutInWeight δ X`: X ⊂ k^N is the zero set of polynomials of total degree ≤ δ.
`Dominates δ X`: X is irreducible (has a generic point ξ) and there are δ rational functions of degree ≤ δ on X generating a field W ≠ k with `GeneralType k W`
(X dominates a positive-dimensional variety of general type by a map of complexity ≤ δ). `points K X` = points of X with all coordinates in K.
`Uniformly p`: for every algebraically closed field k of characteristic 0, every σ, N ≤ σ, every set t ⊂ k algebraically independent over ℚ, every intermediate field
ℚ(t) ⊂ K ⊂ k with `rank_{ℚ(t)} K ≤ σ`, every X ⊂ k^N cut out in degree ≤ σ: `p (ack 23 (σ+1)) K X`.

1. **Statement** = `Uniform ∧ Lang ∧ Count`, each under `Uniformly` with B = `ack 23 (σ+1)`:
   - `Uniform`: if X dominates a positive-dimensional general type variety (`∃ e, Dominates e X`), then there is a polynomial P of degree ≤ B, not identically zero on X,
     vanishing at all K-points of X (K-points are not Zariski dense, with a degree bound).
   - `Lang`: (no hypothesis on X) there is a family of at most B subsets Z of X, each irreducible closed in X, cut out in degree ≤ B, none dominating a
     positive-dimensional variety of general type, whose union contains all K-points of X.
   - `Count`: if for every point ξ of X in any extension field L the field k(ξ) is of general type (i.e. every irreducible subvariety of X is of general type), then
     `#X(K) ≤ B`.
2. **Constants.** `ack 23 (σ+1)`. Astronomical.
3. **Effectivity.** Explicit and extremely uniform: the bound depends only on σ, which simultaneously bounds the number of variables N, the degrees of the equations of X
   and the degree of K over a purely transcendental extension of ℚ. No dependence on the discriminant, heights, or the transcendence degree of K.
4. **Caveats.**
   - K ranges over finite extensions of ℚ(t) for an arbitrary (possibly infinite) algebraically independent set t: number fields are t = ∅; function fields over number
     fields are included, and K need not be finitely generated.
   - X is an arbitrary affine algebraic set over k (not required to be defined over K).
   - "General type" is a hand-made birational definition via pluricanonical forms regular at all DVRs; I have not checked it against the standard one.
   - This is a uniform (Caporaso–Harris–Mazur-style) form of Bombieri–Lang / strong Lang, stronger than the plain conjecture ("X of general type ⇒ X(K) not dense").
   - In `Lang`, single points are allowed as members Z (a point does not dominate a positive-dimensional variety).
5. **Definitions.** `Closed`, `Irred`, `Regular`, `GeneralType`, `CutOutInWeight`, `Dominates`, `points`, `Uniformly`, `Uniform`, `Lang`, `Count`.

## UniformMordellCount.lean (75 lines)

1. **Statement.** For every number field F and every smooth projective geometrically integral curve C/F (`SmoothCurve`) of genus g ≥ 2:
   `#C(F) ≤ degreeBound (g + [F:ℚ])`, where C(F) = sections of C → Spec F.
2. **Constants.** `jump G b = G^[G^[99] b] b` (iterate G, `G^[99](b)` times, starting from b), and
   `degreeBound = jump^[16] (fun b => ack (4*b+21) (b+5))`: sixteen applications of the `jump` operator to a diagonal Ackermann function. This grows faster than any
   fixed Ackermann level `ack k ·` (not primitive recursive). Astronomical in the strongest sense.
3. **Effectivity.** Explicit (computable) bound, uniform in the curve; depends only on genus + degree of the field (so also uniform over all fields of bounded degree).
4. **Caveats.** This is the Caporaso–Harris–Mazur uniformity statement with the bound depending on g and [F:ℚ] only. It appears to be implied by
   `UniformMordellCountSharp.Count` (bound `ack 11 (b+5)`, same predicate `UniformPoints`), since `degreeBound b ≥ ack (4b+21)(b+5) ≥ ack 11 (b+5)`.
5. **Definitions.** `jump`, `degreeBound`, `SmoothCurve` (+ `forms`, `genus`), `Point`, `UniformPoints`.

## UniformMordellCountSharp.lean (118 lines)

Auxiliary: `IsModel G t y` for G ∈ k[X][X] and t, y in a field K/k: t transcendental, k(t,y) = K, G(t,y) = 0, deg_Y G > 0 and deg_Y G = [K : k(t)].
`DegreeLe G n`: degree ≤ n in both variables. `height G` = sum of absolute log heights of all coefficients.

1. **Statement** = `Count ∧ Model`.
   - `Count`: for every number field F and smooth projective geometrically integral curve C/F of genus g ≥ 2: `#C(F) ≤ ack 11 (g + [F:ℚ] + 5)`.
   - `Model`: for every such F, C: if `#C(F) > ack 18 (g+5)` (a threshold depending on g only) then the function field of C has a model P(t,y) = 0 with both degrees
     ≤ `ack 18 (g+5)` and `height P ≤ ack 18 (g + [F:ℚ] + 5)·(1 + log|disc F|)`.
2. **Constants.** `ack 11 (b+5)`, `ack 18 (g+5)`. Astronomical.
3. **Effectivity.** Explicit. `Count`: uniform in C, depends on g + [F:ℚ]. `Model`: says that, outside a set of curves of explicitly bounded height (hence finitely many
   per field and genus), the number of points is bounded in terms of the genus alone.
4. **Caveats.** `Model` is a form of the "universal generic bound" strengthening of Caporaso–Harris–Mazur (bound N(g) independent of the field, with finitely many
   exceptions per field), made effective. `Count` appears to imply `UniformMordellCount.Statement`. `absoluteLogHeight` is used via `height`. None noticed as misformalisation.
5. **Definitions.** `absoluteLogHeight`, `IsModel`, `DegreeLe`, `height`, `strongBound`, `SmoothCurve` etc., `UniformPoints`, `UniformModel`, `Count`, `Model`.

## SerreUniformityQuestion.lean (113 lines)

Auxiliary: `Points W` = points of the Weierstrass curve over F̄; Galois action via `Affine.Point.map`.
"Without CM" (inlined in three of the four conjuncts, named `WithoutComplexMultiplication` in the fourth): for every embedding σ : F → ℂ and every lattice L (Mathlib
`PeriodPair`) with `g₂(L) = c₄/12`, `g₃(L) = c₆/216`, every α ∈ ℂ with αL ⊂ L is an integer (no geometric CM).
"Image contains g": there is an additive injection e : (ℤ/p)² → E(F̄) whose image contains all p-torsion, and a σ ∈ Gal(F̄/F) with σ(e v) = e(g v) for all v.

1. **Statement** = conjunction of four:
   - (a) `LargeImageAbove (2^2^2^20)`: for every number field F, elliptic curve W/F without CM, prime `p > 2^2^2^20 · [F:ℚ]^4`: the mod-p image contains SL₂(𝔽_p),
     and if p ∤ disc F it is all of GL₂(𝔽_p).
   - (b) `StrongUniformity`: same conclusion (one basis e realising every g with det g = 1, and every g if p ∤ disc F) for primes `p > 2^2^2^(360·[F:ℚ]^2 + 13)`.
   - (c) `SerreUniformity`: for F, W non-CM, p prime with `p > 2^2^(252500·2^[F:ℚ] + 8) · (2 + ⌊log₂|disc F|⌋)^120` and p ∤ disc F: mod-p image is GL₂(𝔽_p).
   - (d) `SerreUniformityRatAbove (2^2^161)`: for every non-CM elliptic curve over ℚ and every prime `p > 2^(2^161)`: mod-p image is GL₂(𝔽_p).
2. **Constants.** (a) `2^(2^1048576)·d^4`; (b) `2^2^2^(360 d² + 13)`; (c) `2^(2^(252500·2^d + 8))·(2+log₂|D|)^120`; (d) `2^(2^161)` ≈ 10^(8.8·10^47).
   All astronomical ((d) is the smallest; it is still nowhere near the conjectural 37).
3. **Effectivity.** Explicit, uniform over all non-CM curves. (a),(b) depend only on [F:ℚ] (polynomially in (a)); (c) depends on degree and (polylogarithmically) on disc F.
4. **Caveats.**
   - (b) appears redundant given (a): the threshold of (a) is smaller for every d ≥ 1 and its conclusion yields that of (b) (use the GL₂ basis if p ∤ disc F, the SL₂ basis otherwise).
   - (d) is stronger than (c) at F = ℚ (smaller threshold); (c) is better than (a) only for [F:ℚ] ≤ 2 (and small discriminant).
   - Over ℚ, (d) is Serre's uniformity question with an explicit (huge) bound; (a) is the uniform version over all number fields of given degree, which is stronger
     than what Serre asked.
   - The conclusion is about surjectivity mod p only (not p-adic / adelic index).
5. **Definitions.** `Points`, `arithmeticAction`, `WithoutComplexMultiplication`, `ContainsSpecialLinear`, `Full`, `StrongUniformity`, `SerreUniformity`,
   `SerreUniformityRatAbove`, `LargeImageAbove`.

## SkolemProblem.lean (183 lines)

Objects: linear recurrence sequences over ℤ (integer coefficients, integer initial values), of any order N.
`recSeq N c u0` is the sequence with `u_{k+N} = Σ_i c_i·u_{k+N−1−i}` and initial values u0; `recSeqList` is the same on lists. No non-degeneracy hypothesis
and no requirement that the last coefficient be nonzero in the Skolem parts.
`skolemPeriod N = ((2·N!)^(N!+1))!`. "Simple" recurrence = characteristic polynomial separable with nonzero constant term.

1. **Statement** = conjunction of seven:
   - `SkolemDecidable`: the predicate "∃ k, u_k = 0" on pairs of integer lists (coefficients, initial values) is a `ComputablePred` (Skolem problem decidable, all orders).
   - `SkolemZeroSet`: there is a computable Z returning a finite list of indices and a finite list of (start, period) pairs such that the zero set of the sequence is exactly
     the listed indices together with {k ≥ start : k ≡ start mod period} (effective Skolem–Mahler–Lech).
   - `skolemBound_explicit`: if all |c_i|, |u0_i| ≤ M and the sequence has a zero, it has a zero at an index ≤ `skolemExplicit N M`.
   - `computable_skolemExplicit`: `Computable₂ skolemExplicit` (sanity clause).
   - `positivityDecision`: there is a computable f deciding, for every simple recurrence given by lists, whether u_m ≥ 0 for all m (Positivity for simple LRS, all orders).
   - `skolemZerosPeriodic_explicit`: for all N, M and data bounded by M: for k, k' > `skolemExplicit N M` with k ≡ k' mod `skolemPeriod N`, u_k = 0 ⟺ u_k' = 0.
   - `positivity_explicit`: with `signsExplicit k H = (2^·)^[7] (k! + H + 490)` (= `tower 7 (k!+H+490)`), for every simple recurrence of order k with |a_i|, |u_i| ≤ H:
     (i) if u is eventually ≥ 0 then u_m ≥ 0 for all m ≥ signsExplicit k H; (ii) if u_m ≥ 0 for all m ≤ signsExplicit k H then u_m ≥ 0 for all m.
2. **Constants.** `skolemExplicit N M`, copied:
   `F := N!`, `P := ((2*F)^(F+1))!`, `R := N^2 * (M+1)^P * (2*P)^N * (F * (N^N * (M+1)^N)^N)`,
   `T := (N+1) * ((F+1) * 2 ^ 2 ^ tower 4 (N+N+F+440)) * (1 + P*(M+1) + N*R + (N+1)*((F+1)*(2*F^3))*(M+2)) + R + 1`, result `(N+1)*(P*(T+1)) + N + P`.
   So: a factor `tower 6 (2N + N! + 440)` depending only on the order, times a polynomial in M of degree about P + N² + 1 (polynomial in the size of the data, i.e.
   exponential in bit length, for fixed order). `signsExplicit` = 7-fold tower with H *inside* the tower. Astronomical.
3. **Effectivity.** Fully explicit bounds on the first zero and on the eventual period of the zero set; decidability statements via Mathlib's `Computable`/`ComputablePred`.
4. **Caveats.** Integer sequences only (rational ones reduce by scaling; algebraic ones are not covered). Positivity is claimed only for *simple* recurrences here
   (see SkolemPositivity for more). Decidability is in the promise form "∃ computable f correct on all inputs of the class". None noticed as misformalisation.
5. **Definitions.** `tower`, `recStep`, `recSeq`, `SkolemBound`, `recSeqList`, `SkolemDecidable`, `SkolemZeroSet`, `IsLinearRecurrence`, `recurrenceCharPoly`, `IsSimpleRecurrence`,
   `torsionBound`, `ZerosPeriodicFrom`, `skolemPeriod`, `SkolemZerosPeriodic`, `skolemExplicit`, `PositivityThresholdWith`, `PositivityFiniteWith`, `recurrenceStep`,
   `listRecurrence`, `IsSimpleList`, `positivityDecision`, `signsExplicit`.

## SkolemPositivity.lean (215 lines)

Objects: integer linear recurrences `u(m+k) = Σ_{i<k} a_i·u(m+i)` with nonzero constant term of the characteristic polynomial (a_0 ≠ 0); `IsRecurrence k H a u` also bounds
|a_i|, |u_i| ≤ H. L := `skolemPeriod k = ((2·k!)^(k!+1))!`. A *class form* for the residue r mod L is a representation `u(L·m + r) = Σ_i Q_i(m)·β_i^m` with distinct nonzero
β_i ∈ ℂ and nonzero Q_i ∈ ℂ[X]. "Dominant" = the β_i of maximal modulus; `dominantPart β Q x m = Re Σ_dominant Q_i(x)·β_i^m`; `dominantDegree`, `dominantLead`
(leading coefficients), `dominantCount = Σ_dominant (deg Q_i + 1)`.
Class types: *stable* (dominantPart(x,m) ≥ 0 for all m and all large real x), *oscillating* (`dominantLead` negative for some m), *critical c* (a specific shape
`ρ^m·((A x + C)(1 − Re(l^m/z)) + B·Im(l^m/z))` with |l|=|z|=1, 0 < A, 0 < |B| < c·A), *tame* := stable ∨ oscillating ∨ dominantCount ≤ 5 ∨ dominantCount = 7 ∨
(dominantCount = 6 ∧ not critical with c = 7).

1. **Statement** = conjunction of ten:
   - `ClassFormExists`: every residue class of every such recurrence has a class form. `ClassFormCount`: in any class form, Σ_i (deg Q_i + 1) ≤ k.
   - `SignThresholdEffective`: there is a computable N(k,H) such that for every recurrence, residue r, class form with at least one term, and every m ≥ N(k,H):
     `u(L·m + r) · dominantPart β Q m m > 0` (the term is nonzero and has the sign of its dominant part evaluated at x = m).
   - `PositivityStableOrOscillating`: (a) effective dichotomy: computable N, N' such that on every stable-or-oscillating class either u(Lm+r) ≥ 0 for all m ≥ N, or u(Lm+r) < 0
     for some m ∈ [N, N'] and for infinitely many m; (b) Positivity and (c) Ultimate Positivity are decidable (computable f) on recurrences all of whose classes are
     stable or oscillating.
   - `PositivityTame`: the same three assertions with "tame" in place of "stable or oscillating".
   - `PositivitySimpleDominant`: Positivity and Ultimate Positivity decidable on recurrences all of whose classes have `dominantDegree = 0`.
   - `PositivityOrderFive`: Positivity and Ultimate Positivity decidable for all recurrences of order ≤ 5 (with a_0 ≠ 0).
   - `simpleListDominant`: simple recurrences (separable characteristic polynomial) have all classes with dominantDegree 0.
   - `positivitySimple`, `ultimatePositivitySimple`: Positivity and Ultimate Positivity are decidable for simple recurrences of all orders.
2. **Constants.** No explicit numeric bounds (N, N' are existential computable functions); structural constants `skolemPeriod`, the thresholds 5, 6, 7 on `dominantCount`
   and the constant 7 in the critical-class exception.
3. **Effectivity.** Decidability / computability statements only.
4. **Caveats.** This is NOT the full Positivity problem: decidability is asserted for simple recurrences, for order ≤ 5, and for the "tame" family, which explicitly excludes the
   non-simple case with dominantCount = 6 of critical type and everything with dominantCount ≥ 8 that is neither stable nor oscillating. `SignThresholdEffective` in particular
   asserts that the dominant part (at x = m) is nonzero beyond a computable threshold on every class. `positivitySimple` duplicates `SkolemProblem.positivityDecision`
   (same definitions). Integer sequences only. None noticed as misformalisation.
5. **Definitions.** `IsLinearRecurrence`, `recurrenceCharPoly`, `torsionBound`, `expPolySum`, `skolemPeriod`, `recurrenceStep`, `listRecurrence`, `IsSimpleList`, `IsRecurrence`,
   `IsClassForm`, `IsRecList`, `dominantModulus/Indices/Part/Degree/Lead/Count`, `IsStableClass`, `IsOscillatingClass`, `IsCriticalClass`, `IsTameClass`, `ClassesSatisfy`,
   `SignThresholdWith`, `ClassDichotomyWith`, `PositivityDecisionOn`, `UltimatePositivityDecisionOn`.

## SzpiroConjecture.lean (195 lines)

Auxiliary (number field F, Weierstrass curve W/F): `minDiscOrd v W` = minimum of ord_v(Δ') over v-integral models W' of W; `condExp v W` = 0 if that is 0, 1 if some minimal
model has c₄ a v-unit, else 2 (a "tame conductor exponent", capped at 2: no wild part); `logMinDisc` and `logTameCond` = (1/[F:ℚ])·Σ_v (exponent)·log N(v).
Over ℚ: `IsGloballyMinimal W` for W/ℤ (|Δ| minimal among integral models); a hand-made `conductor` of E/ℚ defined through Tate-algorithm normal forms
(`KodairaSymbol`, `IsTateForm`) and Ogg's formula `f = ord(Δ) + 1 − (number of components)`, as `sInf` over admissible models.
`sizeRoot ε K N = 6·(K·(36N)^(1+ε))^(1/(2(1−5ε)))`. `integerConstant n = tower 3 (12n+90)`; `sharpConstant d n = tower (100*(d+1)) (d+n)`.

1. **Statement** = `OverField ∧ ConstantComputable ∧ OverRationals`.
   - `OverField`: for all d, m, number field F with [F:ℚ] = d, W/F with Δ ≠ 0:
     `logMinDisc W ≤ (6 + 1/(m+1))·(logTameCond W + log|disc F|/d) + C(d,m)`, `C(d,m) = 7 * sharpConstant d (36*m+40) + 72 = 7·tower (100(d+1)) (d+36m+40) + 72`.
   - `ConstantComputable`: that C is `Computable₂` (sanity clause).
   - `OverRationals`: for all n and every globally minimal W/ℤ with Δ ≠ 0, with ε = 1/(n+6), K = `tower 3 (12(n+5)+90)`, N = conductor, B = sizeRoot ε K N:
     `max(|c₄|³, c₆², 1728|Δ|) ≤ B^12 = 6^12·(K·(36N)^(1+ε))^(6/(1−5ε))`.
2. **Constants.** Over fields: an exponential tower whose *height* is 100(d+1) (height 200 already for F = ℚ). Over ℚ: `tower 3 (12n+150)` raised to the power 6/(1−5ε);
   the exponent of N is 6(1+ε)/(1−5ε), which is 42 at n = 0 and tends to 6. Astronomical.
3. **Effectivity.** Explicit. `OverField` is uniform over all fields of degree d and all elliptic curves, with slope 6+ε on both the conductor and the log root discriminant.
4. **Caveats.**
   - `OverField` uses the tame conductor (exponents ≤ 2), which is ≤ the true conductor, so it is formally stronger than Szpiro with the true conductor; it also carries
     the field-discriminant term (uniform Szpiro).
   - `OverField` appears to be implied by `SzpiroConjectureSharp.OverField` (same predicate, far smaller constant).
   - `OverRationals` bounds the naive height max(|c₄|³, c₆², 1728|Δ|), i.e. it is the Frey/"height" form, stronger than the discriminant-only Szpiro.
   - The conductor over ℚ is hand-defined (Tate forms + Ogg, `sInf` of a set of candidate values; `sInf ∅ = 0` in Lean). I did not verify it equals the true conductor.
   - `szpiroIndex`, `sizeRoot` etc. are bookkeeping from an abc ⇒ Szpiro deduction (K is the abc constant of AbcInequalityRationals at n+5).
5. **Definitions.** `tower`, `integerConstant`, `sharpConstant`, `IsGloballyMinimal`, `DivAt`, `IntegralAt`, `IsModelAt`, `minDiscOrd`, `condExp`, `logMinDisc`, `logTameCond`,
   `szpiroIndex`, `SzpiroFieldSharpWith`, `szpiroFieldSharpConst`, `KodairaSymbol`, `componentCount`, `HasCoefficientOrders`, `HasCuspAtOrigin`, `cubicDisc`, `HasStarOrders`,
   `SatisfiesStarCondition`, `IsTateForm`, `IsModelOf`, `oggValues`, `conductorExponent`, `conductor`, `sizeRoot`.

## SzpiroConjectureSharp.lean (255 lines)

Same auxiliary definitions as SzpiroConjecture, plus: `jInv W = c₄³/Δ`; `naiveCurveHeight W = logMinDisc W + (1/[F:ℚ])·Σ_{σ:F→ℂ} log max(1, |σ(j)|)`;
`curveArea W = 2·∫_ℂ |4x³ + b₂x² + 2b₄x + b₆|^{-1} dx` and `faltingsHeightInt W = −(1/2)·log(curveArea)` for W/ℤ (a Faltings height with this specific normalisation,
no factors of π); `localIndex` = index in E(ℚ_p) of the subgroup generated by points with nonsingular reduction, `tamagawaProduct` = product over p.

1. **Statement** = `OverField ∧ OverRationals`.
   - `OverField`: with `C(d,m) = 7 * 2 ^ 2 ^ ((d+3)! ^ 160 * (36*m+42)^2) + 72`, for all d, m, F with [F:ℚ] = d, W/F with Δ ≠ 0, each of
     `logMinDisc W`, `h(j(W))` (absolute log height), `naiveCurveHeight W` is `≤ (6 + 1/(m+1))·(logTameCond W + log|disc F|/d) + C(d,m)`.
   - `OverRationals`: for all n and globally minimal W/ℤ with Δ ≠ 0, B as in SzpiroConjecture (ε = 1/(n+6), K = `tower 3 (12(n+5)+90)`):
     (i) `max(|c₄|³, c₆², 1728|Δ|) ≤ B^12`; (ii) `faltingsHeightInt W ≤ log B`; (iii) for every k ≥ 1, `tamagawaProduct W ≤ (2k)^(2^k)·B^(12/k)`.
2. **Constants.** Field constant is double exponential (`7·2^2^((d+3)!^160·(36m+42)^2) + 72`): exactly 7·(AbcInequalityFields (b) constant at n = 36m+40) + 72.
   ℚ constants as in SzpiroConjecture. Astronomical.
3. **Effectivity.** Explicit; uniform in the curve and in fields of fixed degree.
4. **Caveats.** Same remarks as SzpiroConjecture on the tame conductor and the hand-made conductor. The third field inequality dominates the first
   (naiveCurveHeight ≥ logMinDisc trivially). (i) is identical to `SzpiroConjecture.OverRationals`. (iii) says the Tamagawa product is smaller than any power of the conductor,
   with explicit constants. `faltingsHeightInt` is a specific normalisation; compare constants with care.
5. **Definitions.** as SzpiroConjecture plus `absoluteLogHeight`, `jInv`, `twoCubic`, `curveArea`, `faltingsHeightInt`, `naiveCurveHeight`, `JInvariantHeightFieldSharpWith`,
   `GeneralisedSzpiroFieldSharpWith`, `nonsingularPoints`, `localIndex`, `tamagawaProduct`.

## FueterPolyaConjecture.lean (284 lines; about 200 of them are a chain of numeric constant definitions `kappa1 … kappa41`)

1. **Statement** = `IntegerStatement ∧ RationalCase`.
   - `PairingUnique` (the Fueter–Pólya conjecture): for every f ∈ ℝ[X,Y] and bijection e : ℕ×ℕ ≃ ℕ, if f(x,y) = e(x,y) for all x, y ∈ ℕ then
     `2f = (X+Y)² + 3X + Y` or `2f = (X+Y)² + X + 3Y` (the two Cantor polynomials). No degree restriction.
   - `NotOntoNat`: for every f ∈ ℚ[X,Y], f(ℤ²) ≠ ℕ (as subsets of ℚ).
   - `NoIntPairing`: no f ∈ ℚ[X,Y] restricts to a bijection ℤ² → ℤ.
   - `NoRatPairing`: no f ∈ ℚ[X,Y] induces a bijection ℚ×ℚ → ℚ.
   - `RatInjective (24 + 2*termsConst)`: for every odd n > 24 + 2·termsConst, (x,y) ↦ x^n + 3y^n is injective on ℚ×ℚ.
2. **Constants.** `termsConst = subspaceConstant 2 1 0 + subspaceConstant 3 1 0`, where `subspaceConstant = kappa40 (kappa39 kappa41 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36)`
   is built from ~45 nested definitions, among them `constantSizeC k = 2^2^2^(k+4)`, `auxiliaryConstant m = 2^2^(100000*m+100000)`,
   `kappa2 m Ds = (2*Ds+2)^4^m + (m+1)*Ds`, `kappa10 = 4^(…) − 1`, `comparisonConstant` (a polynomial-exponential expression), and compositions
   `constantM D P k = P(2k·D(20k⁴))`, `constantC F k = (F(sizeC k)+1)·sizeC k`, `constantH F k = (10⁴k⁸(F(1000k⁸)+1))²`. I did not evaluate it; from the nesting it is a
   multiply-iterated exponential. Astronomical. (FueterPolyaExplicit gives the closed-form threshold `tower 6 421` for the same injectivity claim; I did not verify which
   threshold is larger.)
3. **Effectivity.** The four "pairing" statements are qualitative; the injectivity threshold is an explicit closed term.
4. **Caveats.** `PairingUnique` is the Fueter–Pólya conjecture as usually stated (real coefficients). The other four conjuncts are separate statements (polynomial images/bijections
   on ℤ² and ℚ², and an explicit injective polynomial on ℚ²) that are not part of Fueter–Pólya. `NotOntoNat` follows from `PolynomialValues.FewIfBelow` (if f(ℤ²) = ℕ the
   value count up to N is N+1). The `∀ A, A = c → …` wrapper is just a let-binding. None noticed as misformalisation.
5. **Definitions.** `BinaryPolynomial`, `evaluation`, `integerEvaluation`, `NotOntoNat`, `PairingUnique`, `NoIntPairing`, `NoRatPairing`, `RatInjective`, the constants
   (`constantSizeC`, `comparisonConstant`, `auxiliaryConstant`, `constantM/C/H`, `derivativeConstant`, `constantZero`, `primitiveElementConstant`, `normFormConstant`,
   `blockSize`, `kappa1`–`kappa41`), `subspaceConstant`, `sumOfTwoBounds`, `termsConst`.

## BombieriLangConjecture.lean (228 lines)

Hand-made algebraic setting (no schemes). `ProjVariety k` = homogeneous prime ideal of k[X_0..X_M] not containing every X_b (an integral projective variety over k, not
required geometrically integral); `functionField` = field generated by coordinate ratios; `IsPoint x` = nonzero x ∈ F^(M+1) killed by the ideal;
`PointsNotDense F` = some homogeneous G ∉ ideal vanishes on all F-points.
`PluriForm k K n m` = (Λ^n Ω_{K/k})^{⊗m}; `IsDivisorial n O` = valuation subring ≠ K containing k whose residue field has n−1 algebraically independent elements;
`IsGeneralType k K n` := trdeg n and there are n+1 m-pluricanonical forms, regular at every divisorial valuation, whose ratios are algebraically independent.
Size bookkeeping: `Bounded g P` (P ∈ ℤ[..]: total degree ≤ g and Σ|coeff| ≤ 2^g); `Exceptional e t` (t satisfies a nonzero integer polynomial relation of size ≤ e);
`AlgOfSize`, `QuotOfSize` (algebraic over / rational in given elements with size ≤ g); `BigDivisorial k m t f` (the forms f_i·(dt_1∧…∧dt_n)^{⊗m} witness general type).

1. **Statement** = `(BombieriLang ∧ BombieriLangWith (g ↦ ack 17 (g+5))) ∧ (LangVojtaGenerated ∧ HyperbolicFinite)`.
   - `BombieriLang`: for every number field k, projective variety V/k whose function field is of general type of dimension n > 0, and every number field F ⊇ k:
     the F-points of V are not Zariski dense (the hypersurface may depend on F). Varieties of every dimension.
   - `BombieriLangWith G`: effective form. Data: k = ℚ(θ), V, an index b with X_b ∉ I, n coordinates T, functions f_0..f_n, an integer m, a size g with `V.M + m ≤ g`,
     such that the t_l = x_{T l}/x_b are algebraically independent over ℚ, θ and all x_i/x_b are algebraic over t of size ≤ g, the f_i are quotients of size ≤ g, and
     `BigDivisorial k m t f`. Then for every number field F ⊇ k and F-point x with x_b ≠ 0: **either** (t_l(x))_l satisfies a nonzero integer polynomial relation of size
     ≤ `G g` **or** `logHeight x / [F:ℚ] ≤ G(g + [F:ℚ])·(1 + log|disc F|)`.
   - `LangVojtaGenerated`: for every characteristic-0 field k finitely generated over ℚ, every finitely generated K/k presented by a projective model Y, of dimension n > 0,
     with boundary given by forms g_1..g_s of degree d (not all vanishing on Y) such that (Y, boundary) is of *log general type* (defined via log pluricanonical forms at all
     valuation rings containing k): there is a hypersurface G not containing Y such that for every finitely generated F/k and finite T ⊂ F, the set of F-points of Y off G
     that are integral with respect to the boundary at every valuation ring of F containing T is finite. (Lang–Vojta for integral points, with an exceptional set
     independent of F and T.)
   - `HyperbolicFinite`: for a number field k with a fixed embedding into ℂ (`[Algebra k ℂ]`) and a set G of homogeneous polynomials over k in N variables: if every
     holomorphic f : ℂ → ℂ^N ∖ {0} landing in the cone {G = 0} is projectively constant, then for every number field F ⊇ k the projective zero set of G has finitely many
     F-points. (Lang: Brody hyperbolic ⇒ finitely many rational points.)
2. **Constants.** `ack 17 (g+5)` (size of exceptional relations) and `ack 17 (g + [F:ℚ] + 5)` (height coefficient). Astronomical.
3. **Effectivity.** `BombieriLangWith` is explicit: height bound off an exceptional family of hypersurfaces whose size depends only on g (not on F), linear in log|disc F|.
   The other three conjuncts are qualitative.
4. **Caveats.**
   - "General type" and "log general type" are hand-made birational definitions; not checked against the standard ones by me.
   - In `BombieriLangWith` the height is absolute (divided by [F:ℚ]) but log|disc F| is not divided by the degree.
   - `HyperbolicFinite` assumes hyperbolicity only for the one embedding k → ℂ given by the instance.
   - `BombieriLangWith` needs explicit pluricanonical data of size g as input; existence of such data is asserted separately in BombieriLangHypersurface (`SizedDataExist`).
   - `LangVojtaGenerated` is over all finitely generated fields of characteristic 0, stronger than the number-field statement.
5. **Definitions.** `Bounded`, `Exceptional`, `AlgOfSize`, `QuotOfSize`, `ProjVariety` (+ `FracField`, `coord`, `functionField`, `IsPoint`, `PointsNotDense`), `Model`, `wedgeD`, `PluriForm`,
   `IsRegularOn`, `HasTrdeg`, `IsDivisorial`, `IndependentRatios`, `IsGeneralType`, `indeterminateValues`, `BigDivisorial`, `IsPointOf`, `OffBoundary`, `IsLogOn`, `IsLogGeneralType`.

## BombieriLangHypersurface.lean (194 lines)

Same setting and definitions as BombieriLangConjecture (first 120 lines are identical).

1. **Statement** = `WithForms ∧ FromEquations ∧ SizedDataExist`.
   - `WithForms` = `OneHypersurface (g ↦ ack 17 (g+5))`: under the same hypotheses as `BombieriLangWith` (explicit general-type data of size g) and n > 0: for all d, D
     there is a homogeneous Ψ ∈ ℤ[X_0..X_M], Ψ ∉ I(V), with `Bounded (2 ^ (G g + 3) ^ (g + 2) + 2 ^ (20 * (d+1)^2 * (d * G (g+d) * (Nat.log 2 D + 2) + 1))) Ψ`,
     vanishing at every F-point of V for **every** number field F ⊇ k with [F:ℚ] ≤ d and |disc F| ≤ D.
   - `FromEquations`, with `G = g ↦ ack 19 (g+6)`, hypotheses only "equations of size g (V.M ≤ g) and `IsGeneralType k V.functionField n`" (no forms given):
     (i) `GeneralOver`: every F-point x has x_b = 0, or its t-coordinates satisfy an integer relation of size ≤ G g, or
     `logHeight x ≤ G(g + [F:ℚ])·(1 + log|disc F|)` (here the height is NOT divided by [F:ℚ]);
     (ii) `OneHypersurfaceOver`: as `WithForms` with n > 0 and size bound `2 ^ (G g + 3) ^ (g + 2) + 2 ^ (20 * (d+1)^2 * (G (g+d) * (Nat.log 2 D + 2) + 1))`.
   - `SizedDataExist`: every V whose function field is of general type (any n) admits data (θ, b, m, T, f) satisfying the hypotheses of `WithForms` for all g ≥ some g₀.
2. **Constants.** `ack 17 (g+5)`, `ack 19 (g+6)`, and double exponentials of these (I parse `2 ^ (G g + 3) ^ (g + 2)` as `2^((G g + 3)^(g+2))`). Astronomical.
3. **Effectivity.** Explicit bound on degree and coefficients of a single hypersurface containing all points of bounded degree and discriminant; in `FromEquations` the bounds
   depend only on the size of the equations (uniform over all general type varieties cut out with complexity ≤ g).
4. **Caveats.** Same hand-made "general type". `GeneralOver` does not require n > 0. With `SizedDataExist`, these statements appear to give the qualitative
   `BombieriLangConjecture.BombieriLang` (via Northcott), and `GeneralOver` is the "no forms needed" strengthening of `BombieriLangWith` (with ack 19 in place of ack 17 and an
   un-normalised height). None noticed as misformalisation.
5. **Definitions.** as BombieriLangConjecture, plus `OneHypersurface`, `GeneralOver`, `OneHypersurfaceOver`, `SizedDataExist`.

## HeightConjecture.lean (312 lines)

Auxiliary. `AbelianVariety F` (object over Spec F with group structure, proper, geometrically integral), `dim`, `functionField`, `points`.
`TopFormModel L K g` encodes a top-degree differential form `coeff·d(coord_1)∧…∧d(coord_g)` on a finitely generated model of the function field K/L;
`archSqNorm s` = ∫ over ℂ^g of Σ_{points above z} |coeff|² (the L²-norm ∫|ω∧ω̄| at the embedding s, without constants); `Regular` = this is finite and positive at every
embedding. `HasGoodReductionAt A w`: inertia at w acts trivially on all prime-to-w torsion (Néron–Ogg–Shafarevich criterion used as the definition).
`SmoothModel A R` (smooth separated quasi-compact model), `IsNeron` (Néron mapping property), `multipliers ω` = {c : c·ω is regular on the model},
`smoothMultipliers` = same using all "smooth places" instead of a model. `DegreeBelow m 𝔞 H`: 𝔞 is a nonzero fractional ideal I and
`−( log N(I)/[L':ℚ] + (Σ_{s : L→ℂ} ½·log archSqNorm s)/[L:ℚ] ) ≤ H` (i.e. "Faltings height computed with ω and the lattice 𝔞" ≤ H).
`stableHeight m` = infimum of H valid after all sufficiently large finite base extensions (stable Faltings height, in this normalisation).
`ForAllVarieties C P`: for all n, number fields K ⊂ ℚ̄, A/K, finite S with good reduction outside S, regular m:
P holds with `H = (dim A/2 + 1/(n+1))·( (Σ_{w∈S} log N(w) + log|disc K|)/[K:ℚ] ) + C(dim A, n, [K:ℚ])`.

1. **Statement** = conjunction of five, with `C(g,n,d) = ack 28 (g+n+d+5)`:
   - `StableHeightWith C`: the stable height is a genuine greatest lower bound and `stableHeight ≤ H` (H as above).
   - `StableNeronHeightWith C`: after a suitable finite extension L₁/K, for every further extension L' and every smooth model of A_{L'} over O_{L'} that is Néron or proper,
     the height computed on that model is ≤ H.
   - `DegreeIsStable`: at any level where a model with semiabelian reduction exists, the height computed from the Néron model (or that model) equals `stableHeight`.
   - `SlopeSharp`: for every number field K, g > 0, real a < g/2 and C, there is A/K of dimension g with `a·(Σ_S log N + log|disc K|)/[K:ℚ] + C < stableHeight`
     (the slope g/2 cannot be lowered).
   - `AllVarietiesOccurInFamilies`: every A/K has good reduction outside a finite set and has a regular top form, unique up to scalars (non-vacuity of the hypotheses).
2. **Constants.** Slope `dim A/2 + 1/(n+1)`; additive constant `ack 28 (g+n+d+5)`. The slope is clean; the additive constant is astronomical.
3. **Effectivity.** Explicit; uniform over all abelian varieties of dimension g over fields of degree d.
4. **Caveats.**
   - This is a "height conjecture" for abelian varieties of all dimensions: stable Faltings height ≤ (g/2 + ε)·(log of the product of norms of bad primes + log|disc K|)/[K:ℚ] + C.
     The bad primes enter through their *radical* (each prime of S once), not through conductor exponents.
   - The Faltings height normalisation is the file's own (no π factors); comparisons with the literature shift C only.
   - Good reduction is defined by the Néron–Ogg–Shafarevich criterion; the Faltings height via hand-made form/lattice data. I did not verify these against standard definitions.
   - For g = 1 this is the same shape as Szpiro/Frey (slope 1/2 for the height ↔ exponent 6 for the discriminant), but no formal link between the files.
5. **Definitions.** `TopFormModel` (+ `archSqNorm`, `Regular`, `formIn`), `AbelianVariety` (+ `points`, `pointsMap`, `dim`, `functionField`, `geometricPoints`, `galoisAct`, `IsInertiaAt`,
   `HasGoodReductionAt`), `IsCompositum`, `RegularOn`, `IsSmoothPlace`, `smoothMultipliers`, `SmoothModel` (+ `IsNeron`, `localRing`, `multipliers`), `DegreeBelow`, `Eventually`,
   `ForAllVarieties`, `StableNeronHeightWith`, `AllVarietiesOccurInFamilies`, `GroupScheme`, `baseChange`, `splitTorus`, `IsTorus`, `IsSemiabelian`, `HasSemiabelianComponent`, `IsLaw`,
   `HasSemiabelianReduction`, `bounds`, `stableHeight`, `DegreeIsStable`, `StableHeightWith`, `SlopeSharp`.

## BogomolovMiyaokaYau.lean (331 lines)

Setting: arithmetic surfaces. `SmoothCurve` and `genus` as elsewhere. `IsModel C f i`: 𝒳 → Spec R is proper, flat, geometrically reduced, with generic fibre C, and every point
has a chart on which a "dualising derivation" exists and is nodal (i.e. a nodal/semistable model). `IsStable`: a model on which some power of the relative dualising sheaf is
locally generated with affine non-vanishing loci (ampleness of ω; stable model). `GlobalSections C f i m` = the O_E-lattice H⁰(𝒳, ω^{⊗m}) inside m-fold differentials of the
function field. `IsFrame`: a basis ξ of that lattice written as s_j·(dt)^{⊗m}. Archimedean sizes: `integral`/`wedgeNorm` use ∫|s|^{2/m} with measure a·Lebesgue and an infimum over
determinant-one changes of basis; `detDegree a ξ s t = log[Λ^n lattice : ξ-span] − Σ_σ log wedgeNorm` (an Arakelov-type degree of det H⁰(ω^m) in this specific normalisation).
Nodes: `IsNode f y b` (étale-locally xy = b), `IsThick … m` (xy = π^m, thickness m), `Node f P` = geometric nodes in the fibre at P with thickness;
`nodeSum f = Σ_P Σ_nodes thickness·log N(P)` (the discriminant δ of the model). For a prime l of F: `nu C l` = minimum over nodal models over the local ring at l of the number
of nodes (⊤ if no nodal model exists; 0 iff good reduction); `rho g s = 3s if 3s ≤ g−1 else 2g−2−(g−1)²/(3s)`;
`tau C l` = inf of `2g−2` and of `rho g (Σ_nodes 1/thickness)` over local nodal models.

1. **Statement** = `ComputableBounds` ∧ six structural clauses.
   - `ComputableBounds`: there is a computable `A : ℕ×ℕ×ℕ → ℕ` such that for all g ≥ 2, d, n and real ε ≥ 1/(n+1), `BoundsWith g d ε (A(g,d,n))` holds, where
     `BoundsWith g d ε A` says: for all number fields F ⊂ E with [F:ℚ] ≤ d, curves C/F of genus g, and stable models of C_E over O_E, with
     `κ := (detDegree(ω²) − detDegree(ω))/[E:F]` (metric parameter a = 2), `δ := nodeSum/[E:F]`, `Δ := log|disc F|`, `N_l := log N(l)`:
     - the set of primes l of F with `nu C l ≠ 0` is finite;
     - `κ ≤ (2g−2+ε)·Δ + (1+ε)·Σ_l min(2g−2, 3·nu C l)·N_l + A`;
     - `δ ≤ (4g+2+ε)·(Δ + Σ_{l : nu ≠ 0} N_l) + A`;
     - `κ ≤ (2g−2+ε)·Δ + Σ_{l : nu ≠ 0} (tau C l + ε)·N_l + A`;
     - `δ ≤ (4g+2+ε)·Δ + Σ_{l : nu ≠ 0} ((2g+1)/(g−1)·tau C l + ε)·N_l + A`.
   - `SectionIdentities`, `DegreeIdentities`, `NodeIdentities`, `RankEq`, `FibreIdentities`: consistency lemmas about the definitions (global sections form a finite lattice spanning
     the regular m-differentials; frames exist; indices/integrals are finite and positive; behaviour under rescaling the metric; thickness is well defined and there are finitely many
     nodes; rank H⁰(ω) = g and rank H⁰(ω^m) = (2m−1)(g−1); `IsModel` ⟺ proper flat with geometrically nodal fibres). `GlobalModel`: some curve over ℚ of genus ≥ 2 has a stable
     model over ℤ (non-vacuity).
2. **Constants.** Slopes `2g−2+ε`, `1+ε` (with weights `min(2g−2, 3ν)`), `4g+2+ε`, `(2g+1)/(g−1)`; additive constant A(g,d,n) only asserted computable — no explicit expression or
   bound is given in this file.
3. **Effectivity.** Effective in the sense "∃ computable A"; uniform over all curves of genus g over fields of degree ≤ d. The bad primes of C over F enter through their radical
   (with weights ≤ 2g−2 or tau).
4. **Caveats.**
   - This is an arithmetic Bogomolov–Miyaoka–Yau / Parshin-type inequality: κ plays the role of the self-intersection ω² (via det H⁰(ω²) − det H⁰(ω), Mumford/Noether style) and δ is the
     stable discriminant. The archimedean metrics are the file's own (L^{2/m}-type norms and an infimum over unimodular frames), not the Arakelov or Faltings metrics;
     I did not check how they compare, so "κ = ω²" should be read as "in this normalisation".
   - Δ = log|disc F| is not divided by [F:ℚ]; κ and δ are normalised per F (divided by [E:F]).
   - The δ-inequality has slope 4g+2 (= 6 for g = 1, the Szpiro exponent), but the file is only for g ≥ 2.
   - The constant is not explicit (contrast with most other files).
5. **Definitions.** `SmoothCurve` etc., `power`, `pluriformsOn`, `HasValue`, `pluriforms`, `mass`, `IsBaseChange`, `jacobianWith`, `IsDualising`, `IsNodal`, `PlaneRing`, `IsChart`, `restrict`,
   `IsModel`, `IsGenerator`, `IsStable`, `integral`, `wedgeNorm`, `GlobalSections`, `IsFrame`, `wedgeIndex`, `detDegree`, `ForModels`, `NodeRing`, `IsNode`, `IsThick`, `Node`, `Local`, `nu`,
   `rho`, `tau`, `nodeSum`, `ForCurves`, `BoundsWith`.

## ShafarevichVarieties.lean (245 lines)

Auxiliary: `IsSmoothForm F` (a form over a ring whose zero locus is smooth at every field-valued point of the base); `subst g F` = F∘g;
`GoodReduction v F`: some `a·F∘g` (a ∈ K^×, g ∈ GL_n(K)) has v-integral coefficients and is a smooth form over O_v;
`cond S = 1 + Σ_{v∈S} log N(v) + log|disc K|` (not normalised by degree).
For varieties: ideals I ⊂ K[X_1..X_N]; `IsSmooth n I` (geometrically integral, non-degenerate, smooth of dimension n), `IsGeneral n d I` (smooth, I is the saturation of its
degree-d part, and the function field is of `GeneralType` — the same hand-made birational definition as in UniformBombieriLang), `GoodOutside n S I` (for v ∉ S some GL_N(K)-translate
of I has a smooth O_v-model inside the same projective space), `Birational`, `Isomorphic` (same function field and same local rings), `IsCanonicallyPolarised`, `IsMinimalSurface`,
`IsRigid n d I` := canonically polarised, or (n = 2 and minimal surface of general type).

1. **Statement** = `(Count ∧ Szpiro) ∧ General`, each of the three with its own `∃ G : ℕ → ℕ, Computable G`:
   - `Szpiro`: for n, d ≥ 3, number field K, finite S, and F homogeneous of degree d in n variables with good reduction outside S: some equivalent form `a·F∘g` has all coefficients of
     `logHeight₁ ≤ (2[K:ℚ])^G(n+d) · cond S`.
   - `Count`: for n, d ≥ 3, K, S there is a finite set T of forms with `|T| ≤ exp((2[K:ℚ])^G(n+d) · cond S)` containing a representative of every such F.
   - `General`: with `κ = (2[K:ℚ])^G(N+d)`: (i) every `IsGeneral n d` variety with good reduction outside S becomes, over an extension L with [L:ℚ] ≤ κ, birational to a hypersurface
     χ = 0 with χ ∈ K[T_0..T_n], deg χ ≤ κ and coefficient heights ≤ κ·cond S; (ii) these varieties fall into at most `exp(κ·cond S)` K-birational classes;
     (iii) the `IsRigid` ones (canonically polarised, or minimal surfaces of general type) with good reduction outside S fall into at most `exp(κ·cond S)` isomorphism classes.
2. **Constants.** `(2·[K:ℚ])^G(n+d)` with G only asserted computable (no explicit G). The *shape* is notable: height bound linear in `cond S`, hence a count that is polynomial in
   `N(S)·|disc K|` with exponent `(2[K:ℚ])^G`.
3. **Effectivity.** "∃ computable G"; uniform in K (polynomial in the degree for fixed n, d) and in S.
4. **Caveats.**
   - Good reduction is *embedded* good reduction: a smooth model in the same projective space up to GL_N(K) (resp. as a hypersurface up to GL_n and scaling). This is a stronger
     hypothesis than abstract good reduction, so the statement is weaker than the usual Shafarevich conjecture in that respect.
   - Everything is for a fixed projective embedding type (N, n, d); heights are `logHeight₁` (field-relative, not divided by the degree).
   - `Szpiro` here is a name for the height bound for hypersurfaces; it is not Szpiro's conjecture for elliptic curves. d ≥ 3 but n is unrestricted (n = 2 gives binary forms).
   - Abelian varieties are not covered (general type / hypersurfaces only).
   - "General type", "canonically polarised", "minimal surface" are hand-made definitions that I did not verify.
5. **Definitions.** `IsSmoothForm`, `subst`, `GoodReduction`, `cond`, `Szpiro`, `Count`, `Regular`, `GeneralType`, `IsSaturated`, `tangent`, `move`, `IsSmooth`, `IsFunctionField`, `Birational`,
   `Smooth`, `GoodOutside`, `IsGeneral`, `Local`, `SameModel`, `Generate`, `Isomorphic`, `IsCanonicallyPolarised`, `IsMinimalSurface`, `IsRigid`, `General`.

## VojtaConjecture.lean (390 lines)

Setting (scheme-theoretic): `Variety k` = integral scheme, proper and smooth of relative dimension `dim` over a field k (not assumed projective). `Point F` = F-valued point.
`Place F` = infinite ⊕ finite places with normalised absolute values `norm`; `logNorm` = log N(v) (0 at infinite places); `bound w N = max(‖N‖_w, ‖N‖_w^{-1})`.
`Divisor` = Cartier divisor given by local equations; `support`; `IsSection m f` (f ∈ H⁰(mD)); `IsBig` (h⁰(mD) ≥ c·m^dim for infinitely many m); `IsCanonical` (divisor of a top form);
`IsNormalCrossings` (at closed points, after a formally smooth local extension and completion, the equation is a product of part of a regular system of parameters).
`LocalHeight`; `IsWeilFunction D l` (l is a system of local Weil functions for D); `height l P = Σ_w l(P,w)/[F:k]`;
`truncatedCount l P S = Σ_{w not above S} min(l(P,w), log N(w))/[F:k]` (truncated counting function N^(1)).
`Inequality lK lD lA S ε P err` :=  `h_K(P)/[k:ℚ] + h_D(P)/[k:ℚ] ≤ N^(1)_S(D,P)/[k:ℚ] + ε·h_A(P)/[k:ℚ] + err`. `logRoot F = log|disc F|/[F:ℚ]`.
Explicit data: `Atlas q s` (q+1 affine charts with s coordinate functions each), `Data K D A g` (atlas, a top form, local equations of K, D, A, and sections witnessing bigness of A,
all algebraic of size ≤ g over a transcendence basis τ); `Data.exceptional e` = supports of K, D, A ∪ points missing some chart ∪ zeros/poles of σ_0 ∪ points where some nonzero
integer polynomial of size ≤ e in τ fails to be a unit; `IsModulus` (explicit M_K-constant N for the Weil functions).

1. **Statement** = `vojtaExplicit ∧ vojtaBothDegrees`.
   - `VojtaBothDegrees` (qualitative): for every number field k, smooth proper V/k, canonical divisor K, normal crossings divisor D, big divisor A, and ε > 0:
     (a) for each r there is a proper closed Z ⊇ supp K ∪ supp D ∪ supp A such that for every finite S and Weil functions there is C with, for all F with [F:k] ≤ r and
     P ∈ V(F) ∖ Z: `Inequality … (logRoot F + C)`;
     (b) there are a proper closed Z and B ∈ ℕ (independent of the degree) such that for all S and Weil functions there is C with, for all number fields F ⊇ k and P ∈ V(F) ∖ Z:
     `Inequality … (C·log(2[F:ℚ])^B·(1 + logRoot F))`.
   - `VojtaExplicitWith G T` with `G = fiveExponentials`, `T = threeFold`: for all such (k, V, K, D, A): data of some size exist; and for every `Data` Δ of size g: every
     `Δ.exceptional e` is closed and proper; for all ε > 0 and local heights, Weil functions admit a modulus N; and for every modulus N, finite S, F ⊇ k, P ∈ V(F), B with
     `P ∉ Δ.exceptional (max (G g) B)`:
     (i) for every r ≥ [F:k], if `B = T (g + r·[k:ℚ]) ⌊1/ε⌋` then `Inequality … (logRoot F + B + weilTerm)`;
     (ii) if `B = T g ⌊1/ε⌋` then `Inequality … (2^B·(B + weilTerm)·log(2[F:ℚ])^B·(1 + logRoot F))`;
     where `weilTerm S ε N = (8+ε)·log N + 2·(log 2 + Σ_{v∈S} log N(v))`.
2. **Constants.** `fiveExponentials b = tower 5 (10^16 * (b+1)^5)`; `threeFold b j = tower 3 ((j+2) ^ 2 ^ (2 * 10^15 * (b+1)^5))`. Astronomical.
3. **Effectivity.** `vojtaExplicit` is fully explicit in terms of the size g of a presentation, ε, the degree bound r, S and the Weil-function modulus N: explicit exceptional set
   (points satisfying an integer relation of bounded size in the coordinates τ) and explicit error term. ε is an arbitrary positive real here (enters via ⌊1/ε⌋).
4. **Caveats.**
   - This is Vojta's conjecture in a strong form: for algebraic points of bounded degree, with the *truncated* counting function, coefficient 1 on the discriminant term d(P) = logRoot F,
     arbitrary big A (not just ample), on smooth proper varieties of every dimension. Part (b)/(ii) additionally treats points of unbounded degree with coefficient
     `C·log(2[F:ℚ])^B` on (1 + logRoot F).
   - The exceptional set in (a)/(i) depends on r (through B); in (b)/(ii) it does not depend on the degree.
   - For V = P¹, D = (0)+(1)+(∞) the inequality has the shape of the abc inequality for number fields with radical and root discriminant (cf. AbcInequalityFields);
     this is my remark, there is no formal link.
   - Cartier divisors, Weil functions, normal crossings and bigness are formalised by hand; I did not verify them against standard definitions. D is effective and reduced by
     construction of `IsNormalCrossings`; D = 0 is allowed.
5. **Definitions.** `tower`, `Bounded`, `Exceptional`, `AlgOfSize`, `generatedField`, `IsRegularAt`, `Place` (+ `norm`, `logNorm`, `bound`, `LiesOver`), `IsPartOfParameters`, `HasNormalCrossings`,
   `Variety`, `Point`, `Point.value`, `IsUnitAt`, `IsCoordinates`, `wedge`, `IsRegularFormAt`, `Divisor` (+ `IsEquationOn`, `support`, `IsSection`, `IsBig`, `IsDivisorOf`, `IsCanonical`,
   `IsNormalCrossings`, `IsWeilFunction`, `IsBigBy`), `LocalHeight` (+ `height`, `truncatedCount`), `Atlas` (+ `τ`, `Size`, `IsEquation`), `fiveExponentials`, `threeFold`, `HasModulus`, `Data`
   (+ `exceptional`, `IsModulus`), `Inequality`, `weilTerm`, `logRoot`, `VojtaExplicitWith`, `VojtaBothDegrees`.

## BombieriLangHeights.lean (428 lines)

Setting: base field ℚ, everything presented by integer polynomials; hand-made birational definitions as in BombieriLangConjecture (`IsGeneralType`, `IsDivisorial`, `IsLogGeneralType`,
`Bounded`, `Exceptional`, `AlgOfSize`, `QuotOfSize`), plus `Specialises w w'` (every integer relation among w holds for w').
`Pair` = a finitely generated field K = ℚ(x_0 = 1, x_1, …, x_M) (all x_b ≠ 0) with a basis of derivations and boundary forms g_j ∈ ℤ[X] (homogeneous, not all vanishing): a projective
variety over ℚ with a boundary. `IsLogForm m k f` / `IsDivisorialForm P m k f`: f is (the coefficient of) a log m-pluricanonical form twisted by O(k).
`truncCount y = (1/[F:ℚ])·Σ log N(v)` over primes v at which y reduces into the boundary (truncated counting function). `Site M` = a similar presentation with a chosen transcendence
basis x∘T and dual derivations; `count B e y` = the same sum NOT divided by the degree.
Complex hyperbolicity: `NoEntireCurve S` (every holomorphic ℂ → S ⊂ ℂ^N is projectively constant); `Chain`/`HyperbolicModulo S Δ` (a Kobayashi-type pseudo-distance built from chains
of holomorphic discs vanishes only on proportional pairs or inside Δ).

1. **Statement** = `WithForms ∧ FromEquations ∧ ExplicitlyComputed`.
   - `WithForms`: (a) `LangVojtaWith (g ↦ ack 17 (g+5))`: given a `Pair` and n+1 log pluricanonical forms f_i (divisorial log forms, k = 0) with algebraically independent ratios,
     all of size ≤ g: for every number field F and every F-point y of the variety, either (y∘T) satisfies an integer relation of size ≤ `ack 17 (g+5)` or
     `logHeight y/[F:ℚ] ≤ ack 17 (g+5)·truncCount y + ack 17 (g+[F:ℚ]+5)·(1 + log|disc F|)`. (b) `LogFormsAreDivisorial`: `IsLogForm ⇒ IsDivisorialForm` (bridging lemma).
   - `FromEquations` (heights and counts here are NOT divided by [F:ℚ]); d := [F:ℚ], L := 1 + log|disc F|:
     - `ProjectiveHeights.Level` (G = ack 19 (·+5)): as (a) in the `Site` formulation: exceptional of size G g, or `logHeight y ≤ G g·count + G(g+d)·L`.
     - `ProjectiveHeights.General` (ack 19 (·+5)): for a `Site` of size g of general type: exceptional of size G g, or `logHeight y ≤ G(g+d)·L`.
     - `ProjectiveHeights.Special` (ack 21 (·+5)): for every g, M ≤ g, number field F and y ∈ F^(M+1) with y_0 = 1: either `logHeight y ≤ G(g+d)·L`, or there is a positive-dimensional
       `Site` X of size ≤ G g, not of general type, through y, on which every integer relation of size ≤ g satisfied by y holds.
     - `ProjectiveHeights.Hyperbolic` (ack 21 (·+6)): for forms E of size ≤ g with a parameter θ ∈ F algebraic of size ≤ g, an embedding σ : F → ℂ, and y ∈ F^(M+1) ∖ 0 a zero of E:
       if the complex zero cone at σ(θ) has no entire curves — or is hyperbolic modulo {h = 0} for some form h with h(y) ≠ 0 — then `logHeight y ≤ G(g+d)·L`.
     - `LogarithmicHeights.General` (ack 19 (·+5)), `.Special` (ack 21 (·+5)), `.Hyperbolic` (ack 21 (·+5)): the same three statements for pairs (variety, boundary), with the extra
       term `G g·count` (truncated boundary count) on the right; the hyperbolic one requires θ ∈ O_F.
   - `ExplicitlyComputed` = `HyperbolicAlgorithm`: there is a partial recursive f which, given an encoding of the minimal polynomial of θ, of homogeneous equations G and H, and a degree d,
     halts whenever zeros(G) ∖ 0 is hyperbolic modulo zeros(H) (at a complex root θ) and returns C with `logHeight y ≤ C·(1 + log|disc F|)` for all number fields F of degree d
     and all F-points y of zeros(G) ∖ zeros(H).
2. **Constants.** `ack 17 (g+5)`, `ack 19 (g+5)`, `ack 21 (g+5)`, `ack 21 (g+6)`. Astronomical.
3. **Effectivity.** Explicit height bounds depending only on the *size of the equations* g and on [F:ℚ], linear in log|disc F| and in the truncated boundary count; plus a
   computability statement for hyperbolic varieties.
4. **Caveats.**
   - These are effective/uniform forms of Bombieri–Lang, Lang–Vojta (integral points, log general type) and Lang's hyperbolicity conjecture ("hyperbolic ⇒ bounded height"), all with
     bounds uniform in the variety once its presentation size is bounded. The `Special` clauses are statements about *all* points of projective space.
   - Hyperbolicity is assumed only at one embedding σ.
   - Normalisation differs inside the file: (a) uses height/[F:ℚ] and the normalised `truncCount`; `FromEquations` uses un-normalised `logHeight` and `count`. log|disc F| is never
     divided by the degree.
   - Hand-made notions (general type, log forms, Kobayashi chains) not verified by me.
   - `ProjectiveHeights.General` is the base-ℚ analogue of `BombieriLangHypersurface.GeneralOver` (there: base ℚ(θ), ack 19 (g+6)).
5. **Definitions.** `Bounded`, `Exceptional`, `AlgOfSize`, `QuotOfSize`, `Specialises`, `wedgeD`, `PluriForm`, `IsRegularOn`, `HasTrdeg`, `IsDivisorial`, `IndependentRatios`, `IsGeneralType`,
   `Pair` (+ `chart`, `RegularAt`, `UnitOff`, `logJacobian`, `IsLogForm`, `truncCount`), `PairBounded`, `FormsBounded`, `LangBound`, `IsDivisorialForm`, `LangVojtaWith`, `Site` (+ `Size`, `volume`,
   `IsSection`), `count`, `Data`, `Space`, `NoEntireCurve`, `Chain`, `HyperbolicModulo`, `OffBoundary`, `IsLogOn`, `IsLogGeneralType`, `value`, `IsForm`, `cone`, `boundary`, `zerosAt`,
   `LevelWith`, `GeneralWith`, `SpecialWith`, `HyperbolicWith` (two namespaces), `LogGeneral`, `SearchProcedure`, `zerosOf`, `HyperbolicAlgorithm`, `LogFormsAreDivisorial`.

## EffectiveFaltingsCosets.lean (433 lines)

Contains everything in EffectiveFaltings (`AbelianVariety`, `Charts`, `IsLawOn`, `OffCosetsWith`, `AdditionLawsExist`) plus a second, purely polynomial setting:
`LogForms ρ` = a projective variety {ρ = 0} ⊂ P^r with a family of logarithmic 1-forms given by homogeneous coefficient polynomials and boundary index sets Λ; `Spanning` (the forms
span the cotangent space at interior points), `Closed` (dω = 0), `GroupLaw` (commutative group structure on interior points with polynomial subtraction laws, forms translation
invariant) — i.e. a commutative algebraic group with a compactification (abelian or semiabelian-type); `boundaryCount z = Σ log N(v)` over primes where z reduces to the boundary
(not divided by degree); `SizedSubgroup g H` (H is the set of specialisations of a generic point of size ≤ g, i.e. an algebraic subgroup of bounded complexity).
`jump G b = G^[G^[99] b] b`. `vojtaConst = jump^[7] (baseBound constantZero blockSize)` with
`baseBound B bs k = (k+2)^(k+2) + Σ_{j ≤ k} (B(bs j)+1)·(bs j + 1)` and `constantZero`, `blockSize` the same nested constants as in FueterPolyaConjecture
(`constantSizeC k = 2^2^2^(k+4)`, `auxiliaryConstant m = 2^2^(100000*m+100000)`, `comparisonConstant`, …).

1. **Statement** = `ExplicitWith vojtaConst ∧ AckermannBounds ∧ CutOutInWeight`.
   - `ExplicitWith V` (V = vojtaConst):
     (1) `jump^[j] V` is computable for every j; (2) `jump^[j] V b ≤ ack (12+j) (b+5)` for all j, b (a purely arithmetic claim about these explicit functions);
     (3) `AdditionLawsExist`; (4) `OffCosetsWith (jump^[5] V) (g,d ↦ jump^[5] V (g+d))` (the statement of EffectiveFaltings with this explicit a);
     (5) `CosetsUniform (jump^[4] V) (…)`: in the `LogForms` setting over a number field F, with complexity g bounding the numbers of equations, r, and all degrees: an F-rational
     interior point P on the subvariety {σ = 0} either has P + H ⊂ {σ = 0} for an infinite subgroup H, or
     `logHeight z ≤ A g·(boundaryCount z + Σ coefficient heights of ρ, σ and the forms) + A(g + [F:ℚ])·(1 + log|disc F|)`;
     (6) `CosetListWith (jump^[6] V) (…)`: (data of size g over k = ℚ(θ)) for every F-rational point P on {σ = 0} there are an algebraic subgroup H of size ≤ A g, a point Q defined
     over an extension F'/F of degree ≤ A g, with P − Q ∈ H, Q + H ⊂ {σ = 0}, and
     `logHeight(Q) ≤ A g·boundaryCount z + A(g + [F:ℚ])·(1 + log|disc F|)`.
   - `AckermannBounds`: `OffCosetsWith (ack 17 (g+5)) (ack 17 (g+d+5))` and `CosetListWith (ack 18 (g+5)) (ack 18 (g+d+5))`.
   - `CutOutInWeight`: `OffCutCosetsWith` with the same ack 17 constants: as `OffCosetsWith`, but the infinite subgroup H and the coset P·H can be taken cut out by homogeneous
     equations of degree ≤ `(g+2)^(2*(g+2)^2)`.
2. **Constants.** `jump^[j] vojtaConst` (explicit closed terms, beyond any fixed tower; asserted ≤ `ack (12+j) (b+5)`), `ack 17`, `ack 18`; degree bound `(g+2)^(2(g+2)^2)` for the
   exceptional subgroups (this last one is of ordinary size: g = 1 gives 3^18). Height constants astronomical.
3. **Effectivity.** Explicit and computable; effective Mordell–Lang-type statements for subvarieties of abelian varieties (rational points) and, in the `LogForms` setting, with a
   boundary term (integral points on semiabelian-type groups): every rational point lies on a coset, contained in the subvariety, of an algebraic subgroup of bounded complexity whose
   representative has bounded height.
4. **Caveats.**
   - `AckermannBounds` appears to be implied by `ExplicitWith` (4), (6) together with (2) (all occurrences of the constants are monotone); it is stated separately.
   - `EffectiveFaltings.Statement` appears to be implied by this file (take a = jump^[5] vojtaConst).
   - Heights are field-relative (`logHeight`, `coeffHeight`), log|disc F| not divided by the degree.
   - No bound on the *number* of cosets is stated; the subgroup H in (6) depends on the point P.
   - The `LogForms`/`GroupLaw` structure is a hand-made encoding of a commutative group variety with log forms; not verified by me against semiabelian varieties.
5. **Definitions.** as EffectiveFaltings plus `jump`, `Bounded`, `Exceptional`, `AlgOfSize`, `Tangent`, `specialise`, `Interior`, `logValue`, `LogForms` (+ `InChart`, `value`, `Spanning`, `Closed`,
   `boundaryCount`, `Point`, `Has`, `On`, `GroupLaw`, `IsGenericPoint`, `Specialises`, `SizedSubgroup`, `LawsOfSize`), `Sized`, `DataOfSize`, `CosetListWith`, `coeffHeight`, `CosetsUniform`,
   `OffCosetsWith`, `AdditionLawsExist`, the constants (`constantSizeC`, `comparisonConstant`, `auxiliaryConstant`, `constantM/C/H`, `derivativeConstant`, `constantZero`,
   `primitiveElementConstant`, `normFormConstant`, `cRel`, `blockSize`, `baseBound`, `vojtaBound`, `vojtaConst`), `IsCutOut`, `OffCutCosetsWith`, `ExplicitWith`, `AckermannBounds`, `CutOutInWeight`.

## LangSilvermanConjecture.lean (381 lines)

Auxiliary: the abelian-variety and Faltings-height infrastructure of HeightConjecture (`AbelianVariety`, `TopFormModel`, `archSqNorm`, `SmoothModel`, `IsNeron`, `DegreeBelow`,
`smoothMultipliers`, `Eventually`, `HasGoodReductionAt`), plus `relFaltingsHeight` (a height over the ground field defined through local "log lattices"), `IsSemistable` (smooth model,
surjective onto the base, on which every multiplication-by-n extends to a quasi-finite map).
`Embedding A m` = projective embedding data (charts and coordinate ratios, injective on points). `RationalPoint A = A(K)`.
`height P` = (sup over charts of `logHeight` of the coordinate vector)/[K:ℚ]; `canon P = lim h(nP)/n²` (canonical height attached to the embedding, absolute);
`reg P` = determinant of the associated pairing matrix. `module S` = subgroup generated by images of S under all endomorphisms of A; `Generates S` := for some n ≠ 0 every nonempty open
of A contains a point Q with nQ ∈ module S (the saturated End(A)-module generated by S is Zariski dense).
`Below A H` := `1 ≤ H`, and the sum of log norms of some set containing all bad primes is ≤ H, and for every regular top form: the stable Faltings height is ≤ H,
`relFaltingsHeight ≤ [K:ℚ]·H`, and the height computed on every semistable or proper smooth model over O_K is ≤ H.
`Over A H` := `1 ≤ H` and the (non-stable) height over K computed from smooth places and from the Néron model is ≤ H.
All three conjuncts are instances of `ForAllData`: for every number field K ⊂ ℚ̄, abelian variety A/K, and **every** projective embedding c, with `B = (2·[K:ℚ])^(ack 32 (dim A))`.

1. **Statement** = `LangSilverman ∧ OverGround ∧ HeightGap`.
   - `LangSilverman`: if dim A ≠ 0, for every P ∈ A(K) with `Generates {P}`: `Below A (B·ĥ(P))`. In particular `ĥ(P) ≥ 1/B`, `Σ_{bad} log N(w) ≤ B·ĥ(P)` and
     `h_Faltings(A) ≤ B·ĥ(P)` (stable, relative and model versions as in `Below`).
   - `OverGround`: if dim A ≠ 0: (i) same with `Over` for generating P; (ii) if the points of canonical height ≤ t generate, then `Over A (B·t)`; (iii) for ℤ-linearly independent
     P_1..P_r generating: `Over A ((B·r)^r · reg(P))` (Faltings height bounded by the regulator).
   - `HeightGap`: (i) every non-torsion P ∈ A(K) has `ĥ(P) ≥ 1/B` (no generating hypothesis); (ii) for every subgroup Γ ≤ A(K) of rank ≤ r and every T ∈ ℕ:
     `#{P ∈ Γ : ĥ(P) ≤ T} ≤ B·(⌊√(B·T)⌋ + 1)^r`.
2. **Constants.** `B = (2 * finrank ℚ K) ^ ack 32 A.dim`: polynomial in the degree of K with exponent `ack 32 (dim A)`. Astronomical.
3. **Effectivity.** Explicit; uniform over all abelian varieties of a given dimension, all number fields of a given degree, and all projective embeddings (the constant does not depend
   on the embedding or on the discriminant of K).
4. **Caveats.**
   - Stronger than the usual Lang–Silverman conjecture in several ways: the constant depends on K only through [K:ℚ] and polynomially; the hypothesis is density of the saturated
     End(A)-orbit of P (weaker than density of ℤP); it also bounds the bad primes; and `HeightGap` (i) is a uniform Lehmer-type lower bound for all non-torsion rational points.
   - `HeightGap` (ii) with r = 0, T = 0 gives `#A(K)_tors ≤ B`, a uniform torsion bound (with a much larger constant than TorsionConjecture's `ack 6`).
   - Only K-rational points (not points over extensions).
   - The canonical height is taken with respect to an arbitrary embedding (not assumed symmetric); `canon` is defined with `limUnder`.
   - Faltings-height formalisation is the file's own (see HeightConjecture); not verified by me.
5. **Definitions.** as HeightConjecture, plus `placeOrder`, `IsAbovePlace`, `normalizedLogAbs`, `InLogLattice`, `logNormSet`, `finLogNorm`, `finLogNormSum`, `relFaltingsHeight`, `sectionValue`,
   `IsSemistable`, `HeightBelow`, `IsMember`, `Embedding` (+ `height`, `canon`, `reg`), `RationalPoint`, `module`, `Generates`, `Below`, `ForAllData`, `Over`.

## ZilberPinkConjecture.lean (315 lines)

Setting: Shimura varieties are encoded by Lie-algebra data, not schemes.
Pure case: `LieLattice n` = integer structure constants of a Lie algebra on ℤ^n; `periodPoints` = {J ∈ g_ℝ : ad(J)³ = −ad(J) and −(Killing·(1 + 2·ad(J)²)) positive definite};
`hermitianDomain` = connected component of J₀; `complexDimension = rank(ad J₀)/2`; frames = bases of the i-eigenspace of ad J. `IsAut γ` (γ ∈ GL_n(ℤ) a Lie automorphism preserving
the domain); `Arithmetic Γ` (Γ of finite index in the group of all such γ). `IsForm k f` = automorphic forms of weight k on frames (holomorphic, Γ-invariant, bounded Petersson norm);
`Closed` = common zero sets of such forms; `Subvariety` = nonempty irreducible closed set; `krullDimension` via chains;
`Special S` := S = Γ·(domain ∩ U_ℝ) for a ℚ-Lie subalgebra U; `defect W` = (least dimension of a special set containing W) − dim W;
`Optimal V W` := W ⊆ V and every strictly larger subvariety of V has strictly larger defect; `Atypical S V W` := W is a component of V ∩ T, T ⊆ S special, with
dim V + dim T < dim W + dim S.
Mixed case: `Datum` = Lie lattice with a weight element w (ad w has eigenvalues 0, 1, 2) and a rational subspace u of the weight-2 part; analogous complex period domain, forms with
characters, orbit equivalence including translations by u_ℂ, special sets from ℚ-Lie subalgebras containing u; generic `OptimalSubvarieties` versions of the notions above.

1. **Statement** = conjunction of four:
   - `PureShimura.ZilberPink`: for every Lie lattice L, J₀ ∈ periodPoints, arithmetic Γ: (a) `WellDefined` (Γ-orbits of points and special sets are subvarieties, the dimension
     is as expected, every subvariety has a smallest special set containing it); (b) every subvariety V has only finitely many optimal subvarieties; (c) for every special S and
     subvariety V ⊆ S there is a finite set of atypical subvarieties containing every atypical subvariety.
   - `MixedShimura.ZilberPink`: the same three assertions for every mixed datum (dimension `complexDimension − dim u`).
   - `PureShimuraBounds.EffectiveBound`: if n ≤ s, all structure constants have absolute value ≤ s and Γ has index ≤ s in the integral automorphism group, then with
     `C δ = ack 22 (δ+s+1)`: every closed V is cut out by forms of some weight ≤ δ, and for every such δ the number of optimal subvarieties of V is ≤ C δ and each is a component of a
     set cut out by forms of weight ≤ C δ.
   - `MixedShimuraBounds.EffectiveBound`: the same for mixed data (with additionally the heights of w, of generators of u and of the characters bounded) with `C δ = ack 26 (δ+s+1)`.
2. **Constants.** `ack 22 (δ+s+1)`, `ack 26 (δ+s+1)`. Astronomical.
3. **Effectivity.** The first two conjuncts are qualitative (finiteness). The last two are explicit and uniform: the number and the "degree" (weight of defining forms) of optimal
   subvarieties are bounded in terms of the weight δ cutting out V and the size s of the datum only — in particular independent of any field of definition of V.
4. **Caveats.**
   - This is the Zilber–Pink conjecture in the "finitely many optimal subvarieties" form for pure and mixed Shimura varieties (it contains André–Oort-type statements as the
     zero-dimensional optimal case), for complex subvarieties. Shimura varieties appear as quotients of Hermitian domains attached to integral Lie algebras (adjoint-type presentation),
     with the algebraic structure defined through automorphic forms. I did not verify these hand-made encodings against the standard definitions.
   - Subvarieties are Γ-stable subsets of the domain rather than subsets of the quotient.
   - `Special` is defined with the full intersection `domain ∩ U_ℝ`; irreducibility of special sets is asserted inside `WellDefined` rather than built into the definition.
   - Semiabelian varieties / tori (the multiplicative Zilber–Pink) are not treated in this file's pure part; the mixed part covers what mixed Shimura data of this shape give.
5. **Definitions.** `LieLattice`, `adjointMatrix`, `killingMatrix`, `periodPoints`, `hermitianDomain`, `complexDimension`, `FrameMatrix`, `IsFrame`, `arithmeticAction`, `IsAut`, `Arithmetic`,
   `IsForm`, `Closed`, `Subvariety`, `chains`, `krullDimension`, `domain`, `Special`, `defect`, `Optimal`, `Atypical`, `AtypFinite`, `WellDefined`, `ZilberPink`; generic
   `OptimalSubvarieties.*` (`OptFinite`, `hull`, `ZilberPinkHolds`, `exponentialCharacter`, `spanOver`); `MixedShimura.*` (`gradedPart`, `Datum`, `Pure`, `periodPoints`, `forms`,
   `OrbitEquivalent`, …); `Small`, `Index`, `Comp`, `CutOutInWeight`, `OptimalBound`, `EffectiveBound` (pure and mixed), `HeightAtMost`, `formsLe`, `OptimalWithin`.


## ZilberPinkHeights.lean (397 lines)

Setting: the same hand-made `PureShimura` / `MixedShimura` / `OptimalSubvarieties` definitions as in ZilberPinkConjecture.lean (Lie lattices, period points, Hermitian domain,
forms, closed sets, subvarieties, special sets, defect, optimal subvarieties; mixed data), but this file contains none of the qualitative `ZilberPink` propositions. It adds
quantitative statements about explicit projective models and about fields of definition and heights.

1. **Statement** = `PureShimuraBounds.ModelHeights ∧ PureShimuraBounds.AnyModelBounds ∧ MixedShimuraBounds.Models.Heights`.
   Common quantification `ForAllData P` := ∀ n, Lie lattice L of rank n, J₀ ∈ periodPoints, M, s with `Small L s` (n ≤ s and all structure constants |c i j k| ≤ s),
   `0 < M`, `3 ∣ M`, `M ≤ s`: P L J₀ M s. Abbreviations: `A(s) := ackermannBound s = ack 20 (s+9)`.
   - `ModelHeights` (ForAllData): for every arithmetic Γ of index ≤ s there exist r, forms θ_1..θ_r and a complex number ζ such that
     (i) `ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup M) (A s) ζ`: r ≤ A(s); the θ_i are forms of one common weight k ≤ A(s) for the group Γ ∩ Γ(M); they generate all forms of
     weights k·j locally as ratios; the cone over the image does not contain 0; they separate orbits; ζ is algebraic of size ≤ A(s); and the cone of the whole domain is defined by
     integer polynomial equations and inequations of size ≤ A(s) (`SizeAtMost R P`: total degree ≤ R and all |coefficients| ≤ R). In words: an explicit quasi-projective model,
     defined over ℚ(ζ), with all data of size ≤ `ack 20 (s+9)`.
     (ii) `ModelBound L J₀ θ Γ ζ C κ` with `κ = A(A(s))` and `C δ e = towerBound n κ δ e = iteratedTower (n^2+99) (δ+e+κ)`: every closed V is cut out over some finitely generated
     field K ∋ ζ in some degree δ; and for all δ, D, e > 0 and every K ∋ ζ which is `FinitelyGeneratedOfDegree D` (finite of degree ≤ D over a purely transcendental extension
     ℚ(t), t ⊂ ℂ finite and algebraically independent) such that V is cut out over K in degree ≤ δ: `FewOptimal K (C δ e · D^(1/e)) ((C δ 1 · D)^κ) V`, i.e. V has finitely many
     optimal subvarieties, at most `C δ e · D^(1/e)` of them, each a component of a set cut out over K in degree ≤ `C δ e · D^(1/e)`, and the smallest special set containing each
     has complexity ≤ `(C δ 1 · D)^κ` (`ComplexityAtMost ω S`: S comes from a ℚ-Lie subalgebra spanned by integer vectors with entries ≤ ω).
     (iii) `OptimalHeights L J₀ θ Γ c` with `c b = A^[12] (b + s)` (12-fold iterate of `ack 20 (·+9)`): if V is cut out by integer polynomials of size ≤ b in the θ's and an
     algebraic number η of size ≤ b (`CutOutOverIntegers b`), then V has finitely many optimal subvarieties, at most c(b); each optimal W is cut out over the integers with size
     ≤ c(b); and each zero-dimensional optimal W has all coordinate ratios θ_i/θ_j algebraic of size ≤ c(b).
   - `AnyModelBounds` (ForAllData): for every arithmetic Γ of index ≤ s and ANY given projective model θ of size s (with its ζ), there is ξ such that `ProjectiveModel` holds at size
     `A(s)` with ξ, and the same `ModelBound` (same C, κ) and `OptimalHeights` (same c) hold for that model.
   - `MixedShimuraBounds.Models.Heights`: with `A'(s) := ack 26 (s+1)`: ∀ n, mixed datum D, μ₀ ∈ periodPoints, N, s with `Small D s`, 0 < N ≤ s: there exist an arithmetic Λ, an
     index set κ and forms θ with: index of Λ ≤ A'(s); Λ ≡ 1 mod N; `Model` at size A'(s) (card κ ≤ R, forms with characters of height ≤ R, non-vanishing, separation, closedness,
     equations of size ≤ R); `Eqns (ω ↦ A'(ω+s))` (special sets from subalgebras of height ≤ ω are cut out over the integers with size ≤ A'(ω+s)); `HeightsAtMost (b ↦ A'(b+s))` (for
     arithmetic Γ ⊇ Λ and V cut out with size b: at most A'(b+s) optimal subvarieties, each cut out with size ≤ A'(b+s)).
2. **Constants.** `ack 20 (s+9)`; its 2-fold iterate (as κ) and 12-fold iterate (`ackermannBound^[12] (b+s)`); `iteratedTower (n^2+99) (δ+e+κ)` (a tower of 2's of HEIGHT n²+99
   whose top exponent already contains κ = ack 20 (ack 20 (s+9)+9)); `ack 26 (s+1)`, `ack 26 (ω+s+1)`, `ack 26 (b+s+1)`. All astronomical.
   The only "usable" feature is the shape of the dependence on the field of definition: the number and degree of optimal subvarieties are ≤ `C(δ,e)·D^(1/e)` for every e > 0
   (sub-polynomial in the degree D of the field of definition) and the complexity of their special closures is ≤ `(C(δ,1)·D)^κ` (polynomial in D, with astronomical exponent κ).
3. **Effectivity.** Fully explicit in the size s of the datum, the level M (N), the defining degree δ, the degree D of the field of definition, and the size b of integer equations.
   Includes explicit bounds on the heights of zero-dimensional optimal subvarieties (special points and isolated atypical points) in the given model.
4. **Caveats.**
   - Same hand-made encodings as ZilberPinkConjecture.lean (not verified against standard definitions). New encodings: projective models through generators of rings of forms,
     "size" as max of total degree and coefficient absolute values, "algebraic of size ≤ R" as a root of an integer polynomial of size ≤ R.
   - Pure case requires the auxiliary level M to be divisible by 3 (`3 ∣ M`) and ≤ s; the model is for Γ ∩ Γ(M) while the optimality statements are for Γ.
   - `D^(1/e)` is a real power (the exponent `1/e` is a real number, not natural-number division, as the bound is real-valued; read by inspection).
   - The mixed statement asserts existence of one sufficiently small Λ with a model (no "any model" version, no field-of-definition version).
   - The finiteness of optimal subvarieties (qualitative Zilber–Pink) is re-asserted inside `FewOptimal` / `OptimalHeights` / `HeightsAtMost`, so this file implies the finiteness
     parts of ZilberPinkConjecture.lean for the varieties covered, though not literally its `WellDefined`/`Atypical` conjuncts.
5. **Definitions.** All of ZilberPinkConjecture's basic ones, plus `iteratedTower`, `Small`, `Index`, `Comp`, `congruenceSubgroup`, `SizeAtMost`, `cone`, `CutOutOverField`,
   `FinitelyGeneratedOfDegree`, `ComplexityAtMost`, `FewOptimal`, `ackermannBound` (two different ones: `ack 20 (s+9)` pure, `ack 26 (s+1)` mixed), `towerBound`, `ForAllData`,
   `CutOutOverIntegers`, `ProjectiveModel`, `ModelBound`, `OptimalHeights`, `ModelHeights`, `AnyModelBounds`; mixed: `HeightAtMost`, `OptimalWithin`, `Models.SizeAtMost`,
   `AlgebraicOfSize`, `Model`, `Eqns`, `HeightsAtMost`, `Heights`.

## SharpMordellConjecture.lean (787 lines)

The largest file. Its subject is a "sharp Mordell" inequality that is UNIFORM OVER MODULI: a height of a pointed curve with a marked divisor `(C, x, Δ)` is bounded by
`(1+ε)·(log of the bad primes + log|disc F|)` plus a constant. It is not literally "h(P) ≤ (1+ε)d(P) + C_C on a fixed curve C".

Objects.
- `SmoothCurve F`: scheme X smooth of relative dimension 1, proper, geometrically integral over Spec F. `genus` = dim of global regular differentials (defined via Kähler
  differentials of the function field regular at every point). `Point` = F-rational section. `HasGoodReduction O` = smooth proper model over the valuation ring O.
- `Pair F` = (C, x, Δ): curve, F-rational point x, finite set Δ of closed points not containing x. `degree` = Σ of residue degrees of points of Δ. `IsGoodAt O` = there is a smooth
  proper model over O and a closed subscheme Z of it, étale over O, whose generic fibre is {x} ∪ Δ ("the marked points stay distinct and unramified mod the prime").
  `bad` = set of primes where this fails; `conductor P = ( Σ_{l bad} log N(l) + log|disc F| ) / [F:ℚ]`.
- Second, ring-theoretic language (namespace `MilnorWood`): a pointed curve is a subalgebra `A ⊂ F((X))` (functions regular away from x, expanded at x) with `IsPointedCurve g A`
  := A smooth over F, every element has order ≤ 0, and exactly g natural numbers k are not pole orders (Weierstrass gap count = g). `IsDisc g v ι μ`: a re-expansion ι of A over E
  with leading coefficients rescaled by powers of μ ≠ 0 such that for each k ∈ [2g, 4g] some element of the E-span of ι(A) has order −k, leading coefficient 1 and all
  coefficients of v-absolute value ≤ 1. `HeightLe g A h`: over some finite extension E there are such μ_v (infinite v) and ν_v (finite v, almost all of absolute value 1) with
  `−( Σ_{v|∞} mult(v)·log|μ_v|_v + Σ_{v finite} log|ν_v|_v ) ≤ [E:F]·h`. Variants with marked points (`IsMarkedDisc`, `MarkedHeightLe`: the functions must also be integral at the
  marked points χ_i) and with a divisor given by a radical ideal I (`IsDivisorDisc`, `DivisorHeightLe`). `regularOff j` translates a scheme-theoretic curve with an expansion j at x
  into such a subalgebra.
- Heights through forms: `FormsLe m A h`, `PolarFormsLe m χ h`, `CanonicalLe x T m h`: for families of m-fold (log-)pluricanonical forms regular at x and not vanishing there,
  normalised at each infinite place by an L^(2/m)-mass ≤ 1 and at each finite place by an integrality/logarithmicity condition, `Σ_v log|value at x|_v ≤ h`.
- Genus 0: `Pair.IsPolynomial u f` (the function field is F(u), u has its pole at x, f monic with zero set Δ); `diffHeight α = logHeight of the vector (α_i − α_j)_{i,j}` for
  the roots α of f.
- `Pair.DiscLe P h` := (genus-0 clause) for all u, f, E and roots α as above, `diffHeight α ≤ [E:ℚ]·h`; and (genus > 0 clause) for every expansion j and ideal I of Δ,
  `DivisorHeightLe genus I ([F:ℚ]·h)`. (The first clause is vacuous if genus > 0 since it needs F(u) = function field; the second is restricted to genus > 0.)
  `discHeight F P := sInf {h | P.DiscLe h}`.
- Families: `NodalFamily` (integral X, proper π : X → T with geometrically connected fibres, T proper over ℚ, a relative differential θ with local "dualising/nodal" charts and
  local generators c), `PointedFamily` (adds a closed Z ⊂ X étale over T with local equations f); `log y = c y / f y` (local generator of the log relative dualising sheaf);
  `IsAmple`; `IsPresentation log s r k` (families of rational functions s, r presenting the k-th power of that sheaf as a difference of globally generated ones);
  `WeilFamily` (a PointedFamily with such s, r, k and ampleness). `Pair.Split E n` (base change to E in which Δ splits into n rational points);
  `Φ.HasHeight s r k n P w` := over some E, the split pair is a fibre of Φ with marked points = Z and `w = (logHeight a − logHeight b)/(k·[E:ℚ])`, a, b the images of x under s, r.
  So w is the Weil height of the point x of the total space with respect to the log relative dualising sheaf (a "ψ-class height" on the moduli of pointed curves).
  `IsPsiHeight γ n h`: one family with `FiniteModuli (n−1)` contains every pair of genus γ and degree n−1 and h is within O(1) of its height.
  `IsHeightOfPsi γ n h`: for EVERY Weil family, h is within O(1) of its height wherever that is defined.

1. **Statement** = `ExplicitInequalities ∧ SharpInequality ∧ Comparisons ∧ ExplicitConstantsForm ∧ AckermannBounds ∧ AuxiliaryInequalities ∧ Families ∧ Rings`.
   Throughout n counts ALL marked points (x and Δ), so pairs have `degree = n − 1`; the range is `1 ≤ n`, `3 < 2γ + n` (i.e. 2γ − 2 + n ≥ 2: (0,≥4), (1,≥2), (γ≥2, ≥1)).
   - **ExplicitInequalities**:
     (a) `SharpMordellExplicit (s ↦ ack 19 (s+5))`: for all such γ, n: `discHeight` is a height of ψ (`IsHeightOfPsi γ n discHeight`), and for all r, s, real ε with r ≤ s,
     γ + n ≤ s + 1, 1 ≤ ε(s+1): for every number field F with [F:ℚ] ≤ r and every pair P over F of genus γ and degree n − 1:
     `discHeight F P ≤ (1+ε)·conductor(P) + ack 19 (s+5)`.
     (b) `SharpMordellAllWith (s ↦ ack 19 (s+5))`: for every h with `IsHeightOfPsi γ n h` there is a real c (depending on h only) such that for all s, F with [F:ℚ] ≤ s,
     γ + n ≤ s + 1 and all pairs: `h F P ≤ (1 + 1/(s+1))·conductor(P) + ack 19 (s+5) + c`.
   - **SharpInequality**: `PsiExists` (for each (γ,n) a height of ψ exists and the heights of ψ are exactly the functions within bounded distance of it on pairs of that type);
     `SharpMordellAll` (∀ γ, n, r ≥ 1, ε > 0, every height of ψ h: ∃ C, ∀ F of degree ≤ r, ∀ pairs: `h F P ≤ (1+ε)·conductor(P) + C`); `FiniteBad` (every pair has finitely many
     bad primes).
   - **Comparisons**: `Complete` (for 2 < 2g + m finitely many Weil families give a height to every pair of genus g, degree m over every number field); `Comparable` (heights of
     the same pair from two Weil families differ by a bounded amount); `PsiOfOne` (`IsPsiHeight → IsHeightOfPsi`); `SharpMordellAllWith (nestedBound 24)`.
   - **ExplicitConstantsForm**: `DiscIsPsi`; `SharpMordellDisc (nestedBound 24)`: ∀ s, F with [F:ℚ] ≤ s, pairs with 2 < 2g + deg and g + deg ≤ s:
     `discHeight F P ≤ (1 + 1/(s+1))·conductor(P) + nestedBound 24 s`; `DiscsOfWeil` (for every ample presented family: ∃ c, `P.DiscLe (w + c)` whenever P has height w);
     `Least` (for 2 < 2g + deg, `discHeight` is the greatest lower bound of {h | DiscLe h}, so that set is nonempty and bounded below).
   - **AckermannBounds**:
     `SharpMordellWith (ack 19 (s+5))` (as (b) but for `IsPsiHeight` h);
     `DiscMordell (ack 19 (s+5))`: ∀ s, F of degree ≤ s, pairs with g + deg ≤ s: `P.DiscLe ((1 + 1/(s+1))·conductor(P) + ack 19 (s+5))` — NO hyperbolicity hypothesis here;
     `HeightAckermannBounds`: ∀ s: [genus 0] ∀ n ≤ s, `LineHeightWith n s (1+1/(s+1)) (1+1/(s+1)) (ack 16 (s+5))`, i.e. for F of degree ≤ s, a genus-0 pair whose Δ has n geometric
     points with u-coordinates α_1..α_n ∈ E, and S ⊇ bad primes: `diffHeight α / [E:F] ≤ (1+1/(s+1))·Σ_{l∈S} log N(l) + (1+1/(s+1))·log|disc F| + ack 16 (s+5)`;
     [genus g > 0, g ≤ s] `DiscHeightAt g s (1/(s+1)) (ack 19 (s+5))` (pointed curve (C,x), C good outside S ⇒ `HeightLe g (regularOff j) ((1+ε)ΣS + (1+ε)log|disc F| + B)`) and
     `HeightWith … (ack 19 (s+5) + 4*s)` (the same for the pluricanonical-form height, every m > 0, bound multiplied by m·[E:F]); [g > 0, g + n ≤ s] `PairHeightAt` (divisor-disc
     height of a pair of degree n, constant `ack 19 (s+5)`) and `PoleHeightAt` (polar-form height, constant `ack 19 (s+5) + 4*s`);
     `CanonicalAckermannBounds`: g > 0, g + n ≤ s: `CanonicalHeightWith g n s (1+1/(s+1)) (1+1/(s+1)) (ack 19 (s+5) + 4*s)`;
     `DivisorAckermannBounds`: `DivisorFormsAt 0 n s (1/(s+1)) (ack 16 (s+5) + 4*s)` for 2 ≤ n ≤ s, and `DivisorFormsAt g n s (1/(s+1)) (ack 19 (s+5) + 4*s)` for g > 0, g + n ≤ s.
   - **AuxiliaryInequalities**: `WeilOfDiscs` (∃ c: w ≤ h + c for every h with `DiscLe h`), `PsiFibre` (∃ h, `IsPsiHeight 0 4 h`), `SharpMordell` (as `SharpMordellAll` but for
     `IsPsiHeight` h).
   - **Families**: `PointedHeight g n` for all 2 < 2g + n (for every pointed family Φ with ample log sheaf, `FiniteModuli n` and a presentation: ∀ d, ε > 0 ∃ B: for all F of
     degree ≤ d, all splittings and all fibres identified with the pair: `logHeight a − logHeight b ≤ k·[E:F]·((1+ε)ΣS + (1+ε)log|disc F| + B)`); `DivisorForms` (as
     `DivisorAckermannBounds` but with constants `nestedBound 24 s + 4*s` (g = 0) and `nestedBound 23 s + 4*s` (g > 0)); `SplittingProperties` (Δ splits into exactly `degree`
     points, and does so over some finite extension of any E).
   - **Rings**: `PointHeightDiagonal` := `Computable (nestedBound 22)` ∧ ∀ s, 0 < g ≤ s: `PointHeightAt g s (1/(s+1)) (nestedBound 22 s)` (ring-language pointed curves A over F of
     degree ≤ s with `GoodReduction` outside S: `HeightLe g A ((1+ε)(Σ_{w∈S} log N(w) + log|disc F|) + B)`); `PairHeightDiagonal` := `Computable (nestedBound 23)` ∧
     ∀ s g n, 0 < g, g + n ≤ s: `MarkedHeightAt g n s (1/(s+1)) (nestedBound 23 s)` ∧ `DivisorHeightAt g n s (1/(s+1)) (nestedBound 23 s)`.
2. **Constants.** `ack 16 (s+5)` (genus 0), `ack 19 (s+5)` (general), the same `+ 4*s` for the form-heights; `nestedBound n = jump^[n] (b ↦ ack (4*b+21) (b+5))` with
   `jump G b = G^[G^[99] b] b`, used with n = 22, 23, 24. All astronomical (Ackermann level 16–19 in the "good" versions; the `nestedBound` versions are far larger still, since
   already the base function has Ackermann level 4b+21 growing with the argument). The multiplicative constants are sharp and small: exactly `1 + ε` on BOTH the bad-prime term and
   the discriminant term, with ε any real ≥ 1/(s+1) in (a), where s ≥ max([F:ℚ], γ + n − 1).
3. **Effectivity.** (a), `SharpMordellDisc`, `DiscMordell`, `HeightAckermannBounds`, `CanonicalAckermannBounds`, `DivisorAckermannBounds`, `DivisorForms`, `Rings` are completely
   explicit (no unspecified constant), uniform over all curves of the given genus, all number fields of degree ≤ s, and all marked divisors of the given degree; the additive
   constant depends only on s (which bounds the degree, the genus + number of points, and 1/ε). `SharpMordellAll`, `SharpMordell`, `PointedHeight` are of the form "∃ C".
   Dependence on the degree of F is through s only (the constant grows with the degree; this is not an all-degrees statement).
4. **Caveats.**
   - Shape versus the usual conjecture. The usual sharp Mordell / Vojta inequality fixes a curve C and bounds `h_K(P) ≤ (1+ε)d(P) + O_C(1)`. Here the curve varies; the height is
     a ψ-class height of (C, x, Δ) on the moduli of pointed curves; the right side contains the bad primes of the pointed curve with coefficient (1+ε) (a truncated/conductor term)
     in addition to the discriminant; and the constant is uniform in C. So it is at the same time a sharp abc-type and Szpiro/Shafarevich-type statement. For a fixed curve C of
     genus ≥ 2 and Δ = ∅ (γ ≥ 2, n = 1) the bad set should reduce to the bad primes of C (my reading: a rational point always extends over a smooth proper model), which gives
     heights of F-rational points bounded by `(1+ε)·conductor(C, F) + const` — the file does not state this corollary.
   - (γ, n) = (0, 4) (three points plus x = ∞ on P¹) is an abc inequality over number fields with exponent 1 + ε: `LineHeightWith 3 …` reads
     `h(α_i − α_j) / [E:F] ≤ (1+1/(s+1))(Σ_S log N(l) + log|disc F|) + ack 16 (s+5)`, S the primes where the three points collide/degenerate. The heights there are relative to F
     (`Height.logHeight` over E divided by [E:F], right side not divided by [F:ℚ]); in the `conductor` versions both sides are divided by [F:ℚ].
   - `DiscMordell`, `DiscHeightAt`, `PointHeightAt`, `PairHeightAt`, `MarkedHeightAt`, `DivisorHeightAt` carry no hyperbolicity hypothesis: they include genus 1 with x only
     (pointed elliptic curves; a Szpiro-type inequality in this file's own normalisation of the "disc" height, which I did not match against Faltings height or minimal
     discriminant) and, in `DiscMordell`, genus 0 with ≤ 2 further points (where `diffHeight` is the height of a vector with at most one nonzero entry up to sign).
   - `discHeight` is a real `sInf`; in Lean it is 0 if the set is empty or unbounded below. `Least` asserts it is a genuine greatest lower bound in the hyperbolic range.
   - `SharpMordellAllWith (nestedBound 24)`, `SharpMordellDisc (nestedBound 24)` and `DivisorForms` have the same shape as (b), (a) and `DivisorAckermannBounds` but with the larger
     `nestedBound` constants; assuming `nestedBound k s ≥ ack 19 (s+5)` (monotonicity of `ack`; my derivation, not in the file) they are implied by the `ack` versions, i.e. the
     file states each bound twice at two strengths. `SharpMordell` follows from `SharpMordellAll` + `PsiOfOne`; `SharpMordellWith` from (b) + `PsiOfOne`.
   - In (b)/`SharpMordellWith` the constant c depends on the chosen height function h (unavoidable, heights are defined up to O(1)); the constant-free content is in the
     `discHeight` versions.
   - `IsPsiHeight γ n` requires a single family with finite moduli containing all pairs of that type; its existence is asserted only for (0,4) (`PsiFibre`). For other (γ,n)
     statements quantified over `IsPsiHeight` could be vacuous; the `IsHeightOfPsi` versions together with `PsiExists`/`Complete` are the non-vacuous forms.
   - Number fields only; x must be F-rational; Δ may consist of non-rational closed points. Constants depend on a bound for [F:ℚ].
   - `Computable (nestedBound 22)`, `Computable (nestedBound 23)` are asserted as part of the statement (computability of an explicitly defined recursive function).
   - All geometric notions (genus, good reduction with marked divisor, nodal families, log dualising sheaf, ampleness, presentations, mass-normalised and integral pluricanonical
     forms, discs) are hand-made, long, and unverified by me against the standard notions; nothing was compiled.
5. **Definitions.** `jump`, `nestedBound`; MilnorWood: `primeSum`, `diffHeight`, `IsPointedCurve`, `IsDisc`, `GoodReduction`, `HeightLe`, `PointHeightAt`, `PointHeightDiagonal`,
   `IsPluriform`, `IsIntegralForm`, `HasUnitMass`, `FormsLe`, `extend`, `regularOff`, `IsMarkedDisc`, `MarkedReduction`, `MarkedHeightLe`, `MarkedHeightAt`, `IsDivisorDisc`,
   `DivisorReduction`, `DivisorHeightLe`, `DivisorHeightAt`, `PairHeightWith`, `PairHeightDiagonal`, `IsPolarForm`, `PolarFormsLe`, `SamePoints`; SmoothCurve: `formsOn`,
   `constants`, `localRing`, structure `SmoothCurve`, `forms`, `genus`, `Point`, `HasGoodReduction`, `IsGoodOutside`, `IsExpansion`, `HeightWith`, `VanishesAt`,
   `HasEtaleReduction`, structure `Pair` (`degree`, `IsGoodAt`, `IsIdeal`, `IsPolynomial`, `IsGoodOutside`, `bad`, `conductor`, `DiscLe`, `Split`), `IsValue`, `bound`,
   `DiscHeightAt`, `PairHeightAt`, `PoleHeightAt`, `LineHeightWith`, `power`, `pluriformsOn`, `IsLogarithmic`, `HasValue`, `pluriforms`, `mass`, `IsParameter`, `IsSection`,
   `CanonicalLe`, `IsBaseChange`, `CanonicalHeightWith`, `jacobianWith`, `IsDualising`, `IsNodal`, `IsUnitAt`, `Value`, `IsFrame`, `IsImage`, `IsPresentation`, `Base`,
   `IsNodalChart`, structures `NodalFamily`, `PointedFamily`, `WeilFamily`, `IsAmple`, `ForSplits`, `log`, `FiniteModuli`, `HeightAt`, `PointedHeight`, `SplittingProperties`,
   `DivisorFormsAt`, `DivisorForms`, `PairFunction`, `HasHeight`, `IsPsiHeight`, `FiniteBad`, `SharpMordell`, `PsiFibre`, `ForHeights`, `WeilOfDiscs`, `DiscsOfWeil`, `DiscMordell`,
   `SharpMordellWith`, `HeightAckermannBounds`, `CanonicalAckermannBounds`, `DivisorAckermannBounds`, `Complete`, `IsHeightOfPsi`, `PsiExists`, `SharpMordellAll`, `Comparable`,
   `SharpMordellAllWith`, `PsiOfOne`, `discHeight`, `DiscIsPsi`, `SharpMordellDisc`, `SharpMordellExplicit`, and the eight top-level conjuncts.

---

# Summary table

"Usable?" = are the explicit constants of a size one could use in a numerical argument. Where the answer is "no", the note says what, if anything, is small.
Nothing was compiled; "caveats" are abbreviations of point 4 of the sections above.

| File | Named result | Scope | Explicit constants usable in practice? | Caveats |
|---|---|---|---|---|
| AbcInequalityRationals | abc, exponent 1+ε | coprime naturals a+b=c (ℚ) | No: `K = tower 3 (12n+90)`, ε = 1/(n+1) | none noticed |
| AbcInequalityFields | abc over number fields (sharp slope 1+ε on rad; disc term) | all number fields; fixed-degree and all-degree forms | No: `2^2^((d+3)!^160 (n+2)^2)`, `tower 2 (2^16(t+2))` | conjunct (a) weaker than (b) (redundant); in (c) the disc term has a huge coefficient, not 1+ε |
| AbcInequalityRelative | abc relative to a base field; slope-1 and slope-2 all-degree forms | extensions F/k of number fields | No: `2^2^((r+3)!^160(n+2)^2)`, `2^((4096(t+1))^864)`, exponent `2^60` | (a) with k = ℚ gives Fields (b); precedence of `2^(4096(t+1))^864` read by inspection |
| ArtinHolomorphy | Artin holomorphy conjecture | Galois extensions of number fields, nontrivial irreducible complex reps | n/a (qualitative) | Euler factors and L-function hand-defined; only entire continuation of the Euler product (no functional equation) |
| DedekindConjecture | Dedekind conjecture ζ_K/ζ_k entire | arbitrary extensions of number fields | n/a | adds a `Compositum` statement beyond the usual conjecture; identities asserted on Re s > 1 |
| ExtendedRiemannHypothesis | RH for Dedekind zeta functions | all number fields | n/a | Dedekind zeta only (no Hecke/Artin/automorphic L); zeros with Re s > 0 |
| EffectiveRoth | effective Roth | real algebraic α, rational x/y | No: needs `log y ≥ 2^(2^64 (n+1)^6 (…)^5)(1+log‖f‖₁)` | real roots, ℚ only |
| EffectiveRidout | effective Ridout (Roth with S-adic weights) | real algebraic α, coprime integers x, y, finite set S of rational primes (ℚ only) | No: `2^((d+t+2)^(2d+4)^(24(t+1)^2+2)+2)^16000` | precedence of the constant read by inspection; with S = ∅ gives Roth's inequality with a worse threshold |
| EffectiveSubspace | effective Schmidt–Schlickewei subspace theorem (single small hyperplane beyond a height threshold) | number fields, finite place sets, forms over K | Threshold no (`singleBound`, `2^(2^490)`-size); conclusion `h(y) ≤ 4^r (r+1)^2 (1+h(L))` yes | one hyperplane per large solution, small solutions not covered; forms have coefficients in K |
| ErdosSzemeredi | sum-product, exponent 2−ε (and h-fold) | finite subsets of number fields of degree ≤ d | No: `tower 9 (…)` | not for ℝ/ℂ; three-set asymmetric form |
| FourTermEquation | height bound for 4-term generalised Fermat equations | number fields, exponent N ≥ 7, N ≠ 8 | No: `ack 13 28`, `ack 13 ([F:ℚ]+29)` | N = 8 excluded; no vanishing 2-term subsums; heights not normalised by degree |
| FueterPolyaExplicit | injectivity of x^n + 3y^n on ℚ² | odd n ≥ `tower 6 421` | No | not the Fueter–Pólya conjecture itself |
| MordellPlaneCurves | effective Mordell for plane curves | number fields; plane curves of geometric genus ≥ 2 | No: `(15δd)^(2·10^9 d)(1+η+log|disc|) + (15δd)^(4·10^16 d)` | "small" compared with the Ackermann files but still far beyond computation |
| PolynomialValues | values of polynomials on ℤ² (few values; sector pairings are quadratic) | ℚ[X,Y], ℝ[X,Y] | n/a (existential C) | `DegreeTwo` at s=0, t=π/2 contains the degree part of Fueter–Pólya |
| ClassGroupsAndFields | counting number fields, discriminant multiplicity, Malle-type bound, ℓ-torsion ε-conjecture | number fields of degree d over ℚ | No: `tower 5 (2^(7(d+4)^4)(g+1)^6)`, `tower 6 ((g+2)^27)` | upper bounds only; l need not be prime; five-exponential bundle implies the six-exponential one |
| EffectiveFaltings | effective Faltings (Mordell–Lang for rational points on subvarieties of abelian varieties) | abelian varieties over number fields, F-rational points | No: `a ≤ ack 17 (b+5)` (a itself existential, computable) | constant existential with Ackermann bound; hand-made abelian varieties, charts, addition laws |
| EffectiveMordell | effective Mordell (plane form + genus lemma) | as MordellPlaneCurves | No (same constants) | `JointStatement`/`HasModel` defined but unused |
| EffectiveMordellSharp | effective Mordell for smooth plane curves (degree ≥ 4) and superelliptic curves; all-degree Mordell; all-degree Siegel for S-integral points | number fields | No: `(15Nd)^(2·10^8 d)`, `(15Nd)^(4·10^15 d)`, `δ^(2^420)`, `(1+log d)^(2^55)` | fixed-degree part only for smooth plane and restricted superelliptic curves (m ≡ 0, −1 mod N) |
| EffectiveShafarevich | effective Shafarevich for curves | curves of genus ≥ 2 over number fields | No: `ack 28 (g+[F:ℚ]+5)`; model degree ≤ 8g−8 is small | bound for one birational plane model, linear in conductor |
| TorsionConjecture | uniform boundedness of torsion, polynomial in degree; also over K·ℚ^CM | abelian varieties over number fields | No: `(ack 6 (g+9)·d)^(ack 6 (g+9))` | part (i) much stronger than the usual conjecture |
| UniformBombieriLang | uniform Bombieri–Lang (Caporaso–Harris–Mazur type) | projective varieties over number fields, size σ | No: `ack 23 (σ+1)` | hand-made general type; σ also bounds field data (see section) |
| UniformMordellCount | uniform bound for #C(K) | curves of genus ≥ 2 | No: `jump^[16](ack (4b+21)(b+5))` | implied by UniformMordellCountSharp.Count |
| UniformMordellCountSharp | uniform Mordell count; bound in genus alone outside curves with a small model | curves of genus ≥ 2 over number fields | No: `ack 11 (g+[F:ℚ]+5)`, `ack 18 (g+5)` | none noticed |
| SerreUniformityQuestion | Serre uniformity (surjectivity of mod-p Galois for non-CM elliptic curves) | elliptic curves over number fields of degree d; ℚ | No: `2^2^2^20·d^4`, `2^2^(252500·2^d+8)(2+log₂|D|)^120`, ℚ: `p > 2^2^161` | one conjunct redundant; not the conjectural p > 37 |
| SkolemProblem | Skolem problem decidable; effective Skolem–Mahler–Lech; Positivity for simple LRS | integer linear recurrences, all orders | No: `tower 6 (2N+N!+440)`·poly(M), `tower 7 (k!+H+490)` | Positivity only for simple recurrences |
| SkolemPositivity | Positivity in restricted cases | simple / order ≤ 5 / tame recurrences | No | not full Positivity |
| SzpiroConjecture | Szpiro (conductor–discriminant) with explicit exponent and constant | elliptic curves over ℚ and number fields | No: field constant `7·tower (100(d+1)) (d+36m+40)+72` (tower HEIGHT grows with degree) | hand-made conductor (tame part); ℚ exponent 6(1+ε)/(1−5ε) form |
| SzpiroConjectureSharp | same, better constants | same | No: `7·2^2^((d+3)!^160 (36m+42)^2)+72` | implies the non-sharp file |
| FueterPolyaConjecture | Fueter–Pólya (no degree restriction) plus no-pairing statements over ℤ, ℚ and injectivity of x^n+3y^n | ℝ[X,Y], ℚ[X,Y] | No (threshold `24 + 2·termsConst`, built from ~45 nested constants) | first conjunct is the true conjecture; qualitative |
| BombieriLangConjecture | Bombieri–Lang; effective version; Lang–Vojta; hyperbolic finiteness | varieties of general type, number fields / f.g. fields | No: `ack 17 (g+5)` | hand-made general type via explicit forms |
| BombieriLangHypersurface | Bombieri–Lang with one hypersurface for all fields of bounded degree and discriminant | same | No: `ack 17`, `ack 19`, doubly exponential expressions in them | in `FromEquations` (i) the height is not divided by [F:ℚ] |
| HeightConjecture | height conjecture: h_Fal ≤ (g/2+ε)·(log conductor + log disc) + C; slope sharp | abelian varieties over number fields | Slope g/2+ε usable; constant `ack 28 (g+n+d+5)` no | radical of bad primes instead of conductor; own Faltings height |
| BogomolovMiyaokaYau | arithmetic BMY-type inequalities | arithmetic surfaces / curves over number fields | n/a for the constant (only "∃ computable A"); slopes 2g−2+ε, 4g+2+ε explicit | own metrics; constant not explicit |
| ShafarevichVarieties | Shafarevich for varieties (count of models with good reduction) | embedded smooth varieties over number fields | n/a for G ("∃ computable G"); shape `exp((2d)^G·cond S)` | embedded good reduction notion |
| VojtaConjecture | Vojta with truncated counting, explicit | smooth proper varieties over number fields, normal crossings D, points over fields of degree ≤ r | No: `tower 5 (10^16 (b+1)^5)`, `tower 3 ((j+2)^2^(2·10^15 (b+1)^5))` | coefficient 1 on d(P); hand-made setup |
| BombieriLangHeights | Lang–Vojta / Bombieri–Lang with height bounds | (log) general type varieties, all number fields | No: `ack 17/19/21` | some heights not divided by [F:ℚ] |
| EffectiveFaltingsCosets | effective Mordell–Lang with cosets | subvarieties of abelian varieties | No: `ack (12+j)(b+5)`-type; coset degree `(g+2)^(2(g+2)^2)` moderately small | implies EffectiveFaltings; `AckermannBounds` conjunct redundant |
| LangSilvermanConjecture | Lang–Silverman; uniform Lehmer-type gap; point counting; torsion | abelian varieties over number fields | No: `B = (2[K:ℚ])^(ack 32 (dim A))` | includes much more than Lang–Silverman (bad primes and Faltings height ≤ B·ĥ) |
| ZilberPinkConjecture | Zilber–Pink (finitely many optimal subvarieties) + explicit bound | pure and mixed Shimura varieties, complex subvarieties | No: `ack 22 (δ+s+1)`, `ack 26 (δ+s+1)` | hand-made Shimura varieties via Lie lattices and forms |
| ZilberPinkHeights | Zilber–Pink with models, fields of definition, heights | same | No: `ack 20 (s+9)` and iterates, `iteratedTower (n^2+99) (…)`, `ack 26` | only the D^(1/e) dependence on degree of definition is "clean"; 3 ∣ M |
| SharpMordellConjecture | sharp Mordell (Vojta for curves) uniform over moduli of pointed curves | pointed curves with marked divisor over number fields of degree ≤ s | Coefficient 1+ε (on bad primes and on disc) clean; constants `ack 16 (s+5)`, `ack 19 (s+5)`, `nestedBound 22–24` no | not the fixed-curve formulation; (0,4) case is abc; some conjuncts have no hyperbolicity hypothesis (include pointed elliptic curves); several conjuncts stated twice at two strengths |

Overall: no file has an additive/threshold constant usable in a numerical argument. Usable pieces are only structural: slopes/exponents (1+ε, g/2+ε, 2g−2+ε, …), the linear dependence
on conductor and discriminant, and a few small auxiliary bounds (subspace conclusion `4^r (r+1)^2 (1+h(L))`, Shafarevich model degree `8g−8`, coset degree `(g+2)^(2(g+2)^2)`).

# Logical dependencies visible between the statements

"⇒" means implied by direct specialisation or monotonicity of the constants, as read from the formal text (not machine-checked). "~" marks informal/expected relations that
would need an argument not contained in the files.

Within / between the abc files
- AbcInequalityFields (b) ⇒ AbcInequalityFields (a) (smaller constant, same shape).
- AbcInequalityRelative (a) with k = ℚ ⇒ AbcInequalityFields (b) (same constant `2^2^((d+3)!^160 (n+2)^2)`; the k-terms become a constant).
- AbcInequalityRelative `SlopeOneExplicit` ⇒ AbcInequalityFields (c).
- AbcInequalityFields over F = ℚ ~ AbcInequalityRationals (same conjecture, different constants; neither constant dominates by direct substitution).
- SharpMordellConjecture, case (γ, n) = (0, 4) / `LineHeightWith 3`, is an abc inequality over number fields of bounded degree with slope 1+ε on both rad and disc
  (constant `ack 16 (s+5)`): same shape as AbcInequalityFields (b) but with a worse constant; ~ equivalent conjecture.

Szpiro
- SzpiroConjectureSharp ⇒ SzpiroConjecture (same statements, smaller constants).
- The Szpiro ℚ constant equals the abc-ℚ constant at shifted n (`tower 3 (12(n+5)+90)`-type) and the SzpiroSharp field constant is `7·(abc Fields (b) constant)+72`: the Szpiro
  files are visibly derived from the abc files (~ abc ⇒ Szpiro with the stated exponents).
- HeightConjecture for g = 1 ~ Szpiro; SharpMordellConjecture's pointed genus-1 cases (`DiscMordell`, `PointHeightAt` with g = 1) ~ Szpiro-type.

Mordell / Faltings / Shafarevich
- EffectiveMordell.`Plane` ≡ MordellPlaneCurves (identical statement); EffectiveMordell adds a plane-model genus lemma.
- EffectiveMordellSharp ~ EffectiveMordell / MordellPlaneCurves: ten times smaller exponents but for smooth plane curves of degree ≥ 4 (and superelliptic curves) rather than all
  plane curves of geometric genus ≥ 2, so no literal implication either way; its all-degree `Mordell` conjunct (`δ^(2^420)`) is a different regime.
- UniformMordellCountSharp.`Count` (`ack 11 (b+5)`) ⇒ UniformMordellCount (`jump^[16] (ack (4b+21)(b+5))`), by monotonicity.
- UniformBombieriLang.`Count` in dimension 1 ~ UniformMordellCount (different parametrisation of "size").
- EffectiveFaltingsCosets ⇒ EffectiveFaltings (the coset version specialises); inside EffectiveFaltingsCosets the `AckermannBounds` conjunct is implied by the `jump`-free form.
- EffectiveFaltings applied to a curve in its Jacobian ~ effective Mordell (with Ackermann-type constants; the plane-curve files have far smaller constants).
- EffectiveShafarevich (curves) ~ special case of ShafarevichVarieties (dimension 1), but the two use different notions (birational small model vs embedded good reduction) and
  different constant regimes (`ack 28` vs "∃ computable G").
- SharpMordellConjecture with γ ≥ 2, n = 1 ~ effective Mordell uniform in the curve with slope 1+ε; ~ VojtaConjecture for curves.

Bombieri–Lang / Vojta
- BombieriLangHypersurface.`SizedDataExist` + the explicit bounds ⇒ qualitative `BombieriLang` of BombieriLangConjecture.
- BombieriLangConjecture.`BombieriLangWith (ack 17)` and BombieriLangHypersurface.`WithForms` use the same data and constant; the hypersurface form is the uniform-in-(d, D) version.
- BombieriLangHeights.`WithForms`(a) (Lang–Vojta with truncated counting) ⇒ the general-type case with empty boundary ~ BombieriLangConjecture.`BombieriLangWith`.
- VojtaConjecture ~ implies Bombieri–Lang/Lang–Vojta height bounds and, on P¹ minus three points, abc over number fields.
- UniformBombieriLang ~ uniform version of BombieriLangConjecture (bounds depending only on size σ).

Abelian varieties
- LangSilvermanConjecture.`HeightGap` ⇒ a uniform torsion bound of the type in TorsionConjecture (ii) (count of points of height 0 in a rank-0 subgroup ≤ B), with a different constant.
- LangSilvermanConjecture (Faltings height ≤ B·ĥ(P)) and HeightConjecture are independent in shape (lower bound for ĥ vs upper bound for h_Fal).
- TorsionConjecture (ii) for g = 1 ~ consistent with, but not implied by or implying, SerreUniformityQuestion.
- SerreUniformityQuestion: its `2^2^2^(360d²+13)` conjunct is implied by the `2^2^2^20·d^4` conjunct; the ℚ form (`2^2^161`) is a sharpening of the d = 1 case.

Others
- ZilberPinkHeights ⇒ the finiteness-of-optimal-subvarieties parts of ZilberPinkConjecture (re-asserted inside its bounds); the explicit `EffectiveBound`s of ZilberPinkConjecture
  (`ack 22`, `ack 26` in terms of weight δ) are a different parametrisation and not literally implied.
- ExtendedRiemannHypothesis, ArtinHolomorphy, DedekindConjecture: Artin holomorphy for all Galois extensions ~ implies Dedekind's `Quotient` in the Galois-closure sense (classical
  argument, not in the files); no formal link.
- EffectiveRidout over ℚ with no finite places ~ EffectiveRoth; EffectiveSubspace with r = 2 ~ Roth/Ridout-type (different constants and shape: hyperplane conclusion).
- FueterPolyaExplicit (odd n ≥ `tower 6 421`) and FueterPolyaConjecture.`RatInjective (24 + 2·termsConst)`: same statement with different thresholds (no direct implication
  without comparing the constants); FueterPolyaConjecture.`NoRatPairing` is independent of them (injectivity of x^n + 3y^n gives an injection ℚ² → ℚ, not a bijection).
- PolynomialValues.`FewIfBelow` ⇒ `NotOntoNat` of FueterPolyaConjecture (a polynomial with image ℕ would have ≫ N values up to N); PolynomialValues.`DegreeTwo` (s = 0, t = π/2)
  reduces Fueter–Pólya to the known quadratic case.
- SkolemPositivity.`positivitySimple` = SkolemProblem.`positivityDecision` (same statement); the remaining SkolemPositivity conjuncts cover non-simple cases of order ≤ 5 / tame.
- ClassGroupsAndFields: five-exponential bundle ⇒ six-exponential bundle (after comparing constants for d ≤ g).
