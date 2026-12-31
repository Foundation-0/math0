# Proof report: Hagihara Example 3.7 sign changes

Date: 2026-12-30. Scope: pure mathematics, CPU only, exact rational arithmetic.
Prior-art notes and the triage of the four issues are in `PRIOR_ART_CONJECTURES.md`. All effort
went to `#3904` (Hagihara, arXiv:2611.10920, Example 3.7).

## 0. Headline

> **Theorem A (gap closed, unconditional).** Let α = −0.150644251426… be the unique real root in
> (−1,0) of t³ − 24t² + 3t + 1. For n = 0,1,2,… use the sum from Example 3.7
>
>   f(n,t) = Σ_{k=0}^{⌊n/2⌋} t^k C(2n−k, n+k) C(n,k).
>
> For **every real t < α**, f(n,t) < 0 for infinitely many n **and** f(n,t) > 0 for infinitely many n.

Consequences:
- This settles the open case t < α of Hagihara's Example 3.7: f is not positive there, and not even
  ultimately positive or ultimately nonnegative.
- Example 3.7 asks about real algebraic t in (−1,0). Conjecture 3.3 motivates
  an expectation of failure of positivity there below α. The two strict signs
  infinitely often and the extension to all real t < α are stronger.

- The open gap (β, α) = (−0.181958…, −0.150644…) is closed in full, by one analytic
  argument and no interval subdivision. The issue had covered (−1, β] with 611 certified intervals.

Together with Hagihara's own result at t = α (f(n,α) > 0 for all n, Example 6.2), α is the exact
threshold at its lower end: every t < α fails, and t = α passes.

The proof uses Pringsheim's theorem, a Lagrange-inversion formula for the generating function, and a
one-line polynomial certificate:

  **p(t) − 27 t² g(w,t) = (3tw + 1 + t)² · (1 + t − 6tw)**,

where g(w,t) = 2tw³ + (1+t)w² − 1 is the saddle-point polynomial.

What is **not** claimed:
- Conjecture 3.3 itself is a general statement about classes of third-order recurrences. It is not
  proved here.
- Positivity for t ∈ (α, 0) is not addressed. The paper gives a procedure
  for real algebraic inputs with a termination guarantee outside an exceptional plane.

## 1. The objects

- φ_t(y) = (1+y)(1+y+ty²) = 1 + 2y + (1+t)y² + ty³.
- g(y,t) = yφ'(y) − φ(y) = 2ty³ + (1+t)y² − 1. Its roots are the saddle points.
- p(t) = t³ − 24t² + 3t + 1. We have disc_y g = 4p(t). The polynomial p is irreducible over ℚ and is
  the minimal polynomial of α.

- χ_t(λ) = 4tλ³ + (t²−22t+1)λ² − (22t²−22t+4)λ + t² − 4t³ = 4t(λ³ − p₂λ² − p₁λ − p₀). Here p₂, p₁, p₀
  are exactly the limits printed in Hagihara's Example 3.7, so χ_t is the characteristic polynomial of
  the recurrence. Its discriminant is disc_λ χ_t = 16p(t)³.

- w(z) is the power series with w(0) = 0 and w = zφ(w). Equivalently, P_w(z,w) = tzw³ + (1+t)zw² +
  (2z−1)w + z = 0. Its discriminant is disc_w P_w = z · z³χ_t(1/z).
- F(z) = Σ_{n≥0} f(n,t) zⁿ.

## 2. Lemmas (check IDs in brackets give the scope of the computations)

**L1. Coefficient form.** f(n,t) = [yⁿ] φ_t(y)ⁿ. *Proof.*
φⁿ = (1+y)^{2n}(1 + ty²/(1+y))ⁿ = Σ_k C(n,k) t^k y^{2k}(1+y)^{2n−k}. Then [yⁿ] y^{2k}(1+y)^{2n−k} =
C(2n−k, n−2k) = C(2n−k, n+k), which vanishes for 2k > n. ∎
[B2: checked in ℤ[t] for 0 ≤ n ≤ 36; independent re-check C04.]

**L2. Lagrange.** F(z) = z w'(z)/w(z) = 1/(1 − zφ'(w)) = φ(w)/(φ(w) − wφ'(w)) = φ(w)/(−g(w)).
*Proof.* Since φ(0)=1, w=z+O(z²) exists uniquely, formally and locally analytically. For m≥1,
Lagrange-Bürmann applied to log φ gives m[zᵐ]log φ(w)=[yᵐ⁻¹]φ'φᵐ⁻¹=[yᵐ]φᵐ. Thus
1+z(log(w/z))'=F, including the constant term 1. Differentiate w = zφ(w) to get w' = φ(w)/(1 −
zφ'(w)), so zw'/w = 1/(1 − zφ'(w)).

Then substitute z = w/φ(w). ∎ [B2: the series identity checked through z³⁶ in ℤ[t].]

**L3. Key inequality certificate.** p(t) − 27t²g(w,t) = (3tw+1+t)²(1+t−6tw) [B5; C07].
- For t ∈ (−1,0) and w ≥ 0 the factor 1+t−6tw is positive, so 27t²g(w,t) ≤ p(t).
- For t ≤ −1 and w ≥ 0: 27t²g = 54t³w³ + 27t²(1+t)w² − 27t² < 0 [B5].
- For t ∈ (−1,0) the maximum of g on [0,∞) is p(t)/(27t²), attained at w* = −(1+t)/(3t).

**L4. α.**
- p'(t) = 3t² − 48t + 3 > 0 for t ≤ 0, while p(−1) = −27 and p(0) = 1. So p has exactly one root
  α ∈ (−1,0) on (−∞,0], and p < 0 on (−∞,α).
- p has no rational roots (p(±1) ≠ 0), so it is irreducible.
- Certified bracket of width 2⁻⁶⁴:
  α ∈ (−694723988058456011/2⁶², −2778895952233824043/2⁶⁴).
- β = −200065405507/2⁴⁰ < α.
[B6; C08 also checks this with a Sturm chain.]

**Corollary.** For every real t < α and every w ≥ 0, g(w,t) < 0. For t ∈ (−1,α) this follows from L3
and L4. For t ≤ −1 it follows from L3.

**L5. Where the singularities can be.** For every real t < α:
- χ_t has one real root λ₀ > 0 and a non-real conjugate pair λ±. This holds because the discriminant
  16p³ < 0, χ_t(0) = t²(1−4t) > 0, and the leading coefficient 4t < 0. [B7; C09]

- Every **finite nonzero** singular point of any continuation of w or F lies in
  {1/λ₀, 1/λ₊, 1/λ₋}. In particular this holds on a positive-radius convergence circle.
  Other sheets can ramify at zero, since h(1/u)=u²/(t+(1+t)u+2u²+u³).
  - disc_w P_w = z·z³χ_t(1/z) and the leading coefficient tz vanishes only at z = 0, where the
    principal branch is analytic [B8; C10].

  - w(z) ≠ 0 for z ≠ 0, because P_w(z,0) = z.
  - A denominator zero of F = φ(w)/(−g(w)) requires g(w) = 0. Since y³χ_t(φ(y)/y) = g(y)·K(y) [B9; C11], these points
    sit at z = τ/φ(τ) = 1/λ for a root λ of χ_t. The quadratic in φ has
    discriminant 1−4t>0 and takes value t≠0 at −1. Hence φ has no double root
    and φ(τ) ≠ 0 there.

## 3. Proof of Theorem A

Fix a real t < α.

**The real branch.**
- Let y_φ > 0 be the least positive root of φ. It exists because φ(0) = 1 and the leading
  coefficient t < 0. Explicitly y_φ=(−1−√(1−4t))/(2t).
- On [0, y_φ), the function h(w) = w/φ(w) satisfies h(0) = 0 and h' = −g/φ² > 0 by the Corollary,
  and h → +∞ as w → y_φ⁻.

- So h is a real-analytic increasing bijection [0, y_φ) → [0, ∞) with h' ≠ 0. Its inverse ψ is real
  analytic on [0, ∞).
- At every x₀ ≥ 0, ψ extends holomorphically to a disc around x₀, by the holomorphic inverse
  function theorem.

**Step 1: R < ∞.**

- Suppose F were entire. Since F(0) = f(0,t) = 1, the function w(z) = z·exp(∫₀^z (F(s)−1)/s ds) would
  be entire. The integrand extends at 0. L2 identifies the germ since
  (log(w/z))' = (F−1)/z and w/z starts at 1. By the identity theorem
  w=zφ(w) everywhere. The same construction works on any centered disc
  of convergence, and L2 gives positive radius by local analytic inversion.

- For |z| ≥ 1, w(z) is a root of tzW³ + (1+t)zW² + (2z−1)W + z. Cauchy's root bound gives
  |w(z)| ≤ 1 + max(|1+t|/|t|, 3/|t|, 1/|t|).
- So w would be a bounded entire function, hence constant by Liouville. That contradicts w'(0) = 1.
- Hence the radius of convergence R of F is finite. Also, w is holomorphic on |z| < R, where
  w = zφ(w) holds.

**Step 2: F is regular at z = R.**
- On [0, R), w(x) is real and real-analytic. Both w and ψ solve W = xφ(W) with W(0) = 0.
- By the implicit function theorem at (0,0), where ∂_W(W − xφ(W)) = 1, they agree near 0. By real
  analyticity they agree on all of [0, R).

- Take ε > 0 so that φ(ψ̃) ≠ 0 and g(ψ̃) ≠ 0 on D(R,ε). This is possible because φ(ψ(R)) > 0 and
  g(ψ(R)) < 0. Then F̃ := φ(ψ̃)/(−g(ψ̃)) is holomorphic on D(R,ε).
- The cross-multiplied L2 identity holds on the whole convergence disc
  by the identity theorem. Taking ε<R gives F̃ = F on (R−ε, R).
  The set D(0,R) ∩ D(R,ε) is connected, so F̃ = F there.

- Hence F continues analytically across z = R.

**Step 3: Pringsheim.**
- Suppose f(n,t) ≥ 0 for all n ≥ N₀. Then G = F − Σ_{n<N₀} f(n,t)zⁿ has nonnegative coefficients and
  radius R < ∞.
- By Pringsheim's theorem z = R is a singular point of G, hence of F. This contradicts Step 2.
- So f(n,t) < 0 for infinitely many n.

- If the terms were eventually nonpositive, remove the corresponding
  finite prefix from −F and repeat. Thus f(n,t) > 0 for infinitely many n. ∎

## 4. Theorem B: exact radius and growth (t < α)

> For every real t < α, the radius of convergence of F is R(t) = 1/|λ±(t)|. Both non-real points
> 1/λ₊ and 1/λ₋ are singularities of F on its circle of convergence, and the real point 1/λ₀ > 0 is
> not. Hence limsup_n |f(n,t)|^{1/n} = |λ±(t)|, the modulus of the non-real roots of Hagihara's χ_t.

*Proof.*
- A power series with finite radius has a singular point on its circle. By L5 that point is one of
  1/λ₀, 1/λ±.
- The point 1/λ₀ is positive real. If it lay on the circle it would equal R, but Step 2 (which does
  not use any sign hypothesis) shows R is a regular point.

- Thus one nonreal point is singular. Reflection of any holomorphic extension
  gives one at the conjugate, so both are singular. Cauchy-Hadamard gives the limsup.
  Along the entire positive ray the inverse ψ stays regular even when other
  roots collide over 1/λ₀. ∎

Numerically (untrusted, mpmath): at t = −1/2, R ≈ 0.31588, while 1/λ₀ ≈ 26.73. At t = −0.151 the
magnitude of the principal argument of 1/λ₊ is ≈ 8.37·10⁻⁶·π.
These illustrations give no uniform first-negative estimate as t → α⁻.

At t = α, g has a double root τ* = −(1+α)/(3α) ≈ 1.879385 > 0. It is the zero of the L-factor.
Here φ(τ*)>0 since 1+τ*+ατ*²=1+(2−α)τ*/3. Thus h' has a double zero and the inverse has
a positive real branch point, consistent with Hagihara's positivity at α. For t ∈ (α, 0), g has two
positive roots and Pringsheim gives no obstruction.

## 5. Theorem C: explicit holonomic recurrence with a telescoping certificate

For all n ≥ 0: a₃(n,t)f(n+3) + a₂(n,t)f(n+2) + a₁(n,t)f(n+1) + a₀(n,t)f(n) = 0. Here (full data in
`cert/hagihara_certificate.json`):

```
a3 = 2t(n+3)(2n+5)·(2n·p(t) + 4t^3 - 75t^2 + 6t + 4)
a0 = -t^2(n+1)(n+2)(4t-1)·(2n·p(t) + 6t^3 - 123t^2 + 12t + 6)
a1 = -2(n+2)(22n^2t^5 - 550n^2t^4 + ... + 18)          (degree 2 in n, 5 in t, times (n+2))
a2 = 2n^3t^5 - 92n^3t^4 + 1064n^3t^3 - ...  + 24        (degree 3 in n, 5 in t)
```

*Certificate.* There is a polynomial Q(y) = Σ_{i=0}^{6} q_i(n,t) yⁱ with
Σ_j a_j φ^j y^{3−j} = yQ'φ + (n+1)Qφ'y − (n+3)Qφ. Multiplied by φⁿ y^{−n−4}, the right side is
d/dy[Q φ^{n+1} y^{−n−3}]. A derivative of a Laurent polynomial has zero residue, so
Σ_j a_j [y^{n+j}]φ^{n+j} = 0 [B10; C12 checks this on a 5×9×11 grid].

The n³-coefficient of a_j equals 2p(t)·[λʲ]χ_t [B11]. For t < α the monic limiting
characteristic polynomial is χ_t/(4t). The n-degree drops at α, where the leading
terms must be recomputed. The polynomial identity holds even when a₃ vanishes
at individual indices. Forward iteration requires a separate nonzero check.

For t < α the discriminant implies a nonreal pair. Dominance needs a modulus
comparison. Put s=−t, B=s²+22s+1, C=22s²+22s+4, d³=s(4s+1)/4, d>0.
Then λ₀|λ±|²=d³ and χ_t(d)=d(Bd−C). For 0<s≤1, d<4/3<C/B
since 3C−4B=62s²−22s+8>0. Thus in the paper's range below α,
λ₀<d<|λ±|. This ordering reverses for example at s=1000.

## 6. Exact witnesses (illustrative; Theorem A supersedes them)

For each witness, f(N,t) is computed exactly from the definition and is negative. f(m,t) > 0 for all
m < N is checked with the proved recurrence of Theorem C in exact integer arithmetic, and the
recurrence value at N must equal the definition value.

| t | first n with f(n,t) < 0 | in old gap (β, α)? | status |
|---|---|---|---|
| −1/2 | 8 (f = −5477/8) | no | reproduces the issue |
| −4/25 | 682 | yes | reproduces the issue |
| −17/100 | 237 | yes | new |
| −33/200 | 365 | yes | new |
| −31/200 | 2114 | yes | new |
| −153/1000 | 5290 | yes | new |

An untrusted floating-point recurrence search also reproduced the issue's 27 (t = −1/4),
12103 (t = −19/125) and 90115 (t = −151/1000).

## 7. Verification

| Artifact | Role | Result |
|---|---|---|
| `verify_conjectures_exact.py` | trusted stdlib verifier, 14 checks (A0-A1, B1-B12) | ACCEPT |
| `mutate_conjectures_exact.py` | adversarial mutants: certificate text/JSON/poly/bracket/witness, plus verifier-source mutants for the self-audit | **346 mutants: 346 killed, 0 survived, 0 crashed**, baseline ACCEPT |
| `independent_recheck.py` | written blind by an independent reviewer who never saw the verifier; grid evaluation, Sylvester resultants, Sturm chains, divmod-exact recurrence | ACCEPT (19 checks) |
| `R4.json`, `SHA256SUMS` | 3 scripts × 4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C -I -B`), Python 3.14.8 | 12/12 runs: rc=0, 0 stderr bytes, byte-identical stdout per script (`all_rc0_no_stderr_identical: true`) |

Hygiene:
- The three scripts screen their ASTs for inexact literals, true division
  and assertions. This is a syntax check with limited scope.
- JSON parsing is canonical and strict: no duplicate keys, no floats or NaN, and rationals must be in
  lowest terms.
- The untrusted builder `build_certificate.py` (sympy) is kept only for provenance. Exploration
  scripts live in `explore/`.

### 7.1 Mutation suite
Result: `SUMMARY mutants=346 killed=346 survived=0 crashed=0 baseline=ACCEPT`, the same in all four
modes. Counts record rejections. Earlier checks can also reject malformed
data. The suite requires the later-negative case to reach the prefix guard.
The mutant classes are
- raw JSON strictness;
- dropped or extra keys;
- 12 mutation types for each of the 19 polynomials;

- rescaling the recurrence together with its certificate (the telescoping identity still holds, but
  B11 catches it);
- alpha bracket, β and α-quote tampering;
- 7 mutation types for each witness, plus duplicate, out-of-range and "not first" witnesses;

- 10 verifier-source injections (float literal, `/`, `/=`, `assert`, `float()`, `import math`,
  `from math`, `import subprocess`, complex literal, `eval`).

## 8. Caveats

1. **What the machine checks cover.** These include polynomial identities,
   sign ingredients, root isolation, six exact witnesses and finite L1/L2 checks
   through degree 36. The general coefficient and inversion arguments and the
   deductions from inequalities are mathematical proofs. The analytic steps are used in §3-4
   and not formalized:
   - Pringsheim;

   - the holomorphic and real implicit/inverse function theorems;
   - the identity theorem;
   - Cauchy's root bound and Liouville;
   - "singularities of an algebraic function lie over zeros of the discriminant or the leading
     coefficient".

   No Lean formalization was done.
2. **Novelty** is `N1_provisional`. The check was bounded to the paper, the issue text and its stated
   prior art. The Pringsheim and saddle-point mechanism is standard. Its application here, and the
   certificate L3, were not found in those sources.

3. **Conjecture 3.3 is not resolved.** Theorem A confirms the expectation for the
   specified sequence. This particular solution is not ultimately positive.
   Existence of *some* robustly ultimately positive solution is not addressed.
4. **The quoted α.** The issue quotes "≈ −0.150645". The exact root is −0.15064425142615…;
   the certificate records the quote and checks it is within 10⁻⁶.

5. **Secondary targets #3655, #3644, #3657** were inspected but not worked; see the prior-art file
   for why.
