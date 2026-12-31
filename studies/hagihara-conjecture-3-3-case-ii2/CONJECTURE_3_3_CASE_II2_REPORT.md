# Hagihara Conjecture 3.3, case (II-2): proof report

Date: 2026-12-30. Scope: pure mathematics, CPU only, no Lean build. The triage of the four
candidate issues is in `PRIOR_ART_WAVE2.md`.

- #3648 and #3658 already contain claimed complete answers (`N0`).
- #3649 has a reviewed counterexample for disconnected H; its open connected case is a deep
  extremal problem.
- All effort went to **Hagihara, arXiv:2611.10920v2, Conjecture 3.3**.

## 0. Headline

> **Corollary 2: Conjecture 3.3 holds in case (II-2).** Let P, Q ∈ ℝ(x) have no poles in ℕ, with
> 0 ∉ Q(ℕ), and
>
>   P(x) = −1/3 + p₁/x + O(x⁻²),  p₁ > 0.

> Then the recurrence f(n+3) = f(n+2) + P(n)f(n+1) + Q(n)f(n) admits a robustly ultimately positive
> solution **if and only if** Q(x) ⪰₂ R_P(x) = 1/27 − p₁/(3x).

> If Q ⪰₂ R_P fails, the ultimately positive solutions span a linear subspace of dimension ≤ 2. If
> moreover Q < 0 eventually, there is no ultimately positive solution at all.

What is new and what is not:

- "If" is Hagihara's Theorem 3.1 (II-2).

- **"Only if" appears new within the search in §8.** The paper says (p. 18): *"we failed to show
  the necessity of Theorem 3.1 in case (II-2)"*. Its first-order-basis construction cannot produce
  any P = −1/3 + p₁/x + O(x⁻²) with p₁ > 0.

Corollary 2 follows from a general criterion:

> **Theorem 1 (Kneser-Casoratian criterion at the triple root 1/3).** Let P, Q be as above, with no
> asymptotic assumption yet. Put
>
>   B(x) := 9P(x) + 3,  a(n) := 1 − 27Q(n) − B(n−1),  b(n) := B(n−1).

> Suppose that for some K > 0 and all sufficiently large n:
>
>  (i) B(n) ≥ 0 and B(n) → 0, i.e. P ≥ −1/3 eventually and P → −1/3;
>  (ii) a(n) ≥ K · max(b(n), n⁻²).

> Then (5) has **no three linearly independent ultimately positive solutions**. In particular it has
> no robustly ultimately positive solution. If in addition Q(n) < 0 for all large n, it has no
> ultimately positive solution at all.

Further consequences:

- **Corollary 3 (case II-3, partial).** Suppose p₀ = −1/3, p₁ = 0 and P ≥ −1/3 eventually. If
  Q ⪰₃ 1/27 − p₂/(3x²) fails, then (5) has no robustly ultimately positive solution. This covers
  failures of Hagihara's (II-3) condition at order x⁰, x⁻¹ or x⁻² and differences tending to −∞.

- **Corollary 4 (Theorem 3.6, partial decision procedure).** Use real algebraic coefficients
  and initial values as on pp. 2 and 7 of Hagihara. Suppose P = −1/3 + p₁/x + O(x⁻²) with p₁ > 0.
  Allow any Q in this domain (0 ∉ Q(ℕ)).

- There is a subspace H(P,Q) ⊂ ℝ³ with dim ≤ 2 such that "run Procedure 1 if Q ⪰₂ R_P, else search
  for a non-positive term" halts iff the initial value is ∉ H(P,Q) or the solution is not positive.
  The paper says this relaxation of Theorem 3.6 needs Conjecture 3.3. Here it is unconditional for
  p₀ = −1/3, p₁ > 0.

The proof uses only elementary summation, monotonicity and the Casoratian. It needs **no**
Birkhoff-Trjitzinsky asymptotics, no Poincaré-Perron theorem and no Pringsheim. The checks in §6
cover the stored polynomials and examples.

**What is not claimed:**

- Conjecture 3.3 in full.
- Case (II-1) outside Hagihara's Theorem 3.4.
- (II-3) failures at order x⁻³.
- (II-3) with P eventually below −1/3, including p₂ = 0 with a negative later leading term.

## 1. Setting and notation

The recurrence is

  (5) f(n+3) = f(n+2) + P(n) f(n+1) + Q(n) f(n),  n ∈ ℕ,

where P, Q ∈ ℝ(x) have no poles in ℕ and Q(n) ≠ 0 on ℕ. A solution is *robustly ultimately positive*
if every initial vector in some open neighbourhood of (f(0), f(1), f(2)) gives an ultimately
positive solution (Hagihara, Thm 1.2). Hagihara's quasi-orders:

- P ⪰_d R iff P > R − M x⁻ᵈ for some M > 0 and all large x;
- P ≺_d R iff P < R and P − R ≠ O(x⁻ᵈ).

For rational functions, failure of Q ⪰_d R means that the leading term of Q − R is c·xᵉ with c < 0
and e > −d.

**The g-form.** Put g(n) := 3ⁿ f(n). Then

  g(n+3) = 3g(n+2) + 9P(n) g(n+1) + 27Q(n) g(n),
  **Δ³g(n) = A(n) g(n) + B(n) Δg(n)**,  A := 9P + 27Q + 2,  B := 9P + 3.   [V02]

The coefficient 3 of g(n+2) cancels the Δ² term for every P,Q.
At limiting coefficients (−1/3, 1/27) we have λ³ − λ² + λ/3 − 1/27 = (λ − 1/3)³.

**The functional.** For n ≥ 1 let

  V(n) := Δ²g(n) − b(n) g(n),  b(n) := B(n−1).

A direct computation gives

  **ΔV(n) = −a(n) g(n)**,  a(n) = −A(n) + B(n) − B(n−1) = 1 − 27Q(n) − B(n−1),   [V03]

and in particular a(n) + b(n) = 1 − 27Q(n). With D := Δg, the triple (g, D, V) evolves by the exact
first-order system

  g(n+1) = g(n) + D(n),  D(n+1) = D(n) + V(n) + b(n) g(n),  V(n+1) = V(n) − a(n) g(n).   (S)

## 2. Proof of Theorem 1

Assume (i) and (ii). Fix N₁ so that for every n ≥ N₁:

- b(n) ≥ 0 and a(n) > 0;
- b(n) ≤ Λ a(n), with Λ := 1/K;
- a(n) ≥ K/n².

Let g be ultimately positive. Enlarging N₁ if needed, g(n) > 0 for n ≥ N₁. By (S), V is then strictly
decreasing on [N₁, ∞).

### Lemma B (no "bad" positive solutions). V(n) ≥ 0 for every n ≥ N₁.

*Proof.* Suppose V(n₁) < 0 for some n₁ ≥ N₁.

Step 1: a kernel representation. Sum Δ²g(i) = V(n₁) − Σ_{k=n₁}^{i−1} a(k)g(k) + b(i)g(i)
with weight n−1−i from i = n₁ to n−2. The sum of the weights for i > k is
(n−2−k)(n−1−k)/2. This gives, for n ≥ n₁ + 2 [V04],

  g(n) = p(n) + Σ_{k=n₁}^{n−2} κ(n,k) g(k),
  p(n) = g(n₁) + (n−n₁)D(n₁) + V(n₁)(n−n₁)(n−n₁−1)/2,
  κ(n,k) = (n−1−k)·[b(k) − a(k)(n−2−k)/2].

Here p is a quadratic with leading coefficient V(n₁)/2 < 0, so p(n) → −∞.

Step 2: only a bounded window of κ is positive. Let d := ⌈2Λ⌉ + 2.

- If k ≤ n − d − 1, then n − 2 − k ≥ 2Λ ≥ 2b(k)/a(k), so κ(n,k) ≤ 0.
- For the at most d remaining indices k ∈ [n−d, n−2], we have κ(n,k) ≤ d·b(k).

Since g ≥ 0 on [n₁, ∞), for n ≥ n₁ + d it follows that

  g(n) ≤ p(n) + d²·β_n·max_{k∈[n−d, n−2], k≥n₁} g(k),  β_n := sup_{k≥n−d} b(k) → 0.

Step 3: contradiction. Choose n₂ ≥ n₁ + d + 2 such that, for all n ≥ n₂, d²β_n ≤ 1/2 and p(n) < 0.
Let M := max_{[n₁,n₂]} g.

- By induction, g(n) ≤ p(n) + M/2 < M for every n > n₂. So g ≤ M throughout.
- Therefore g(n) ≤ p(n) + M/2 → −∞, which contradicts g > 0. ∎

### Step 1: the shape of every ultimately positive solution

By Lemma B and strict decrease, V(n) > 0 for all n ≥ N₁. So V ↓ L ≥ 0, and

  Σ_{k≥N₁} a(k)g(k) = V(N₁) − L < ∞.

*g is convex.* For n ≥ N₁ we have Δ²g(n) = V(n) + b(n)g(n) > 0. So D is strictly increasing.

*g is nonincreasing.* Suppose D(n₂) > 0 for some n₂ ≥ N₁.

- Then g(n) ≥ D(n₂)(n − n₂) for n ≥ n₂.
- So Σ a(k)g(k) ≥ K·D(n₂)·Σ (k−n₂)/k² = ∞, a contradiction.
- Hence D ≤ 0 on [N₁, ∞).

*The limits.*

- g ↓ G ≥ 0 and D ↑ D_∞ ≤ 0. If D_∞ < 0 then g → −∞, so D_∞ = 0.
- Hence −D(j) = Σ_{i≥j} Δ²g(i).
- Since Δ²g ≥ V ≥ L, this forces L = 0. Hence V(i) = Σ_{k≥i} a(k)g(k).

*Identity (\*).* Sum −D(j) over j ≥ n. Each Δ²g(i) occurs i−n+1 times, and the resulting
weight of a(k)g(k) is Σ_{i=n}^k (i−n+1). Tonelli applies by nonnegativity. This gives
the following identity (V05 checks the finite analogue).

  (\*) g(n) − G = Σ_{i≥n} (i−n+1) b(i) g(i) + Σ_{k≥n} w(k−n) a(k) g(k),  w(m) = (m+1)(m+2)/2.

- If G > 0, the right side is ≥ G·K·Σ_k w(k−n)/k² = ∞. So G = 0.
- Since g is positive and nonincreasing, 0 ≤ g(n+1) ≤ g(n), and 0 ≤ Δ²g(n) ≤ −D(n) ≤ g(n).

**Consequence (one-step bound).** Keep only the i = n term of the b-sum and the k = n, n+1 terms of the
a-sum in (\*). Using a(n) + b(n) = 1 − 27Q(n):

  27 Q(n) g(n) ≥ 3 a(n+1) g(n+1).   (R)

### Step 2: no ultimately positive solution when Q < 0 eventually

If Q(n) < 0 for all large n, the left side of (R) is negative while the right side is positive, a
contradiction.

### Step 3: Casoratian comparison

Let g₁, g₂, g₃ be linearly independent ultimately positive solutions. Let N ≥ N₁ be such that all three
have the Step-1 shape on [N, ∞). Their g-scale Casoratian

  W(n) := det[g_i(n+j)]_{i=1..3, j=0..2}

satisfies W(n+1) = 27Q(n) W(n) [V11 checks this exactly on an example]. The first two shifted columns
and the old first column form an even permutation. Independence gives W(0) ≠ 0, and Q ≠ 0 on ℕ gives
W(N) ≠ 0. The sign can flip before the common positive tail. On that tail (R) forces Q > 0.
Every entry lies in [0, g_i(n)], so

  0 < |W(N)| ∏_{k=N}^{n−1} |27Q(k)| = |W(n)| ≤ 6 g₁(n) g₂(n) g₃(n).   (C)

Condition (ii) gives a(n) > 0, so 27Q(n) < 1 − b(n), and Q is bounded above. Let q₀ := lim Q ∈ [−∞, 1/27].
The cases:

- **q₀ < 0 or Q → −∞.** Then Q < 0 eventually, which is Step 2.

- **q₀ = 0.** If Q < 0 eventually, use Step 2. Otherwise Q > 0 eventually.

  - (R) gives g_i(n+1) ≤ 9Q(n) g_i(n)/a(n+1), with a(n+1) → 1.
  - Then (C) gives |W(N)| ≤ C·∏_{k=N}^{n−1} 27Q(k)²/a(k+1)³.
  - Each factor tends to 0, so the product tends to 0. Contradiction.

- **0 < q₀ < 1/27 (renewal).** Here a(k) → K₀ := 1 − 27q₀ ∈ (0,1). Choose a fresh 0 < K < K₀ and
  N_K ≥ N with a(k) ≥ K for k ≥ N_K. By (\*), g(n) ≥ K Σ_{m≥0} w(m) g(n+m).

  - Take 1 < s < 1/(1 − K^{1/3}). Then K Σ_m w(m)s⁻ᵐ = K s³/(s−1)³ > 1 [V06: Σ w(m)yᵐ = (1−y)⁻³].

  - Pick J with K Σ_{m≤J} w(m)s⁻ᵐ ≥ 1 + δ, for some δ > 0. Multiplying by sⁿ and summing over
    n ∈ [N_K, M] gives
    S_M ≥ (1+δ)(S_M − Σ_{j=N_K}^{N_K+J−1} g(j)sʲ), where S_M := Σ_{n=N_K}^{M} sⁿ g(n).
    Indeed each shift m ≤ J covers [N_K+J, M] when M ≥ N_K+J. Discard only nonnegative terms.

  - So S_M is bounded uniformly in M, and g(n) = O(s⁻ⁿ).

  - For 0 < ε < 27q₀ bound all sufficiently late factors below by 27q₀ − ε.
    Thus (C) gives (27q₀ − ε)ⁿ ≤ C s⁻³ⁿ with C allowed to depend on ε, K and s.

  - Take nth roots and send n to infinity first. Let K ↑ K₀, s ↑ 1/(1 − K₀^{1/3}) and ε ↓ 0.
    This contradicts the strict inequality (1 − K₀^{1/3})³ < 1 − K₀ = 27q₀, which holds because
    (1−u³) − (1−u)³ = 3u(1−u) > 0 on (0,1) [V07].

  - In f-terms: ultimately positive solutions are O((μ+ε)ⁿ), where μ = 1/3 − (1/27 − q₀)^{1/3} is the
    real characteristic root. For the f-Casoratian, |W_f(n)|^{1/n} → q₀ = μ|λ|² with |λ| > μ
    for either nonreal root λ, by the product formula. Polynomial prefactors can occur.

- **q₀ = 1/27 (doubling, the threshold case).** Here a(k), b(k) = O(1/k), because 1 − 27Q = O(1/k) for
  rational Q → 1/27.

  - Keep k ∈ [n, 2n] in (\*) and use monotonicity, a(k) ≥ K/(2n)² and
    Σ_{m=0}^{n} w(m) = (n+1)(n+2)(n+3)/6 ≥ n³/6 [V06]. This gives

      g(2n) ≤ (24/(K n))·g(n).

  - For each M, if n ≥ 24·2ᴹ/K then g(2n) ≤ 2⁻ᴹ g(n). Iterate at n = 2ʲn₀ from a sufficiently large
    integer n₀. Monotonicity bounds g between these points and gives g(n) = O(n⁻ᴹ) for every M > 0.

  - Increase N until 0 ≤ a(k)+b(k) ≤ C/k ≤ 1/2 for k ≥ N. Then log(27Q(k)) ≥ −2C/k.
    The left side of (C) is ≥ c·n^{−2C} for some c > 0. The right side is O(n^{−3M}).
    Choose 3M > 2C for a contradiction.

So there are no three linearly independent ultimately positive solutions. Equivalently, their span has
dimension ≤ 2. An open set of initial vectors contains three independent vectors, so no solution is
robustly ultimately positive. ∎

## 3. Proof of Corollary 2 (case II-2)

Let P = −1/3 + p₁/x + O(x⁻²) with p₁ > 0.

- "If": Hagihara, Theorem 3.1 (II-2).
- "Only if": suppose Q ⪰₂ R_P fails, where R_P = 1/27 − p₁/(3x). Since a nonzero rational difference
  has integral leading exponent, this means 27(Q − R_P)(x) ≤ −κ/x for some κ > 0 and all large x.

Verify (i) and (ii):

- B(x) = 9P + 3 = 9p₁/x + O(x⁻²). So (i) holds, and b(n) = 9p₁/n + O(n⁻²).
- By the exact identity [V08]

    1 − 27R_P(n) − B(n−1) = 9p₁/n − 9p₁/(n−1) − 9E(n−1)/(n−1)² = O(n⁻²),   with P = −1/3 + p₁/x + E(x)/x²,

  we get a(n) = −27(Q − R_P)(n) + O(n⁻²) ≥ κ/(2n).
- Eventually b(n) ≤ 10p₁/n. So a(n) ≥ K max(b(n), n⁻²) with K = min(κ/(20p₁), κ/2). That is (ii).

Theorem 1 applies. ∎

*Remark (why (ii) is stated with a(n) and not A(n)).* Example **E3** below has A(x) < 0 everywhere,
yet a(n) < 0, and Hagihara's condition holds there, so robustly ultimately positive solutions exist.
The sign of A alone is the wrong test. The discrete shift B(n) − B(n−1) = −9p₁/n² + … matters at
order n⁻².

## 4. Corollary 3 (II-3, partial) and Corollary 4

**Corollary 3.** Let p₀ = −1/3, p₁ = 0, and P ≥ −1/3 eventually; this holds e.g. if p₂ > 0.

- B = 9p₂/x² + O(x⁻³), so b(n) = O(n⁻²) and B(n) − B(n−1) = O(n⁻³).
- A = 27(Q − 1/27 + (P+1/3)/3), and (P+1/3)/3 = p₂/(3x²) + O(x⁻³).
- So if Q ⪰₃ 1/27 − p₂/(3x²) fails, then A ≤ −κ/x², a(n) ≥ κ/(2n²), and (ii) holds.
  Indeed, take b(n) ≤ C/n² eventually with C ≥ 1 and use K = κ/(2C). Theorem 1 applies.

For orientation [V09]: Hagihara's (II-3) condition Q ⪰₄ R_P is equivalent to A ⪰₄ −c′/x³, where
c′ = 9p₂ + (2/(3√3))(1+9p₂)^{3/2}. So Corollary 3 covers every (II-3) failure except those exactly at
order x⁻³.

**Corollary 4.** Case (II-2), for the real algebraic inputs of Theorem 3.6.
The quasi-order test is effective by comparing leading coefficients after cancellation.
Use Procedure 1 with (8) and the parameters of Lemma 5.2 in the first branch only.

- If Q ⪰₂ R_P: Theorem 3.6 (2) applies directly. Inequality (6) with κ = P fails because
  P → −1/3 < −1/4, and P ≻₂ −1/3.

- Otherwise: let H(P,Q) be the span of the ultimately positive solutions' initial vectors. By
  Theorem 1, dim H ≤ 2. Every positive solution lies in H.

- In the failure branch, searching for an n with f(n) ≤ 0 halts iff the initial value is ∉ H or f is
  not positive. That is the halting characterization of Theorem 3.6. No membership test for H is
  needed. ∎

## 5. Exact examples (all machine-checked, V10/V11)

| | P | Q | Hagihara (II-2)? | a(n) | role |
|---|---|---|---|---|---|
| **E1** | (2−x)/(3x+3) = −1/3 + 1/(x+1) | (2x−53)/(54x+27) | **fails**: x(Q−R_P) → −2/3 | (36n−9)/(2n²+n) > 0 | Theorem 1 applies: no robustly ultimately positive solution |
| E2 | same | (18x−53)/(486x+27) | holds: x(Q−R_P) → 2/9 | (−108n−9)/(18n²+n) < 0 | control: Hagihara gives robust positivity |
| E3 | same | (x²−7x−9)/(27(x+1)²) | holds: x²(Q−R_P) → 8/27 | (−8n−9)/(n(n+1)²) < 0 | trap: A = −1/(x+1)² < 0, but (ii) fails, correctly |

For E1, the following are certified for all n ≥ 1, using reduced cleared numerators in m = n − 1 with
nonnegative coefficients:

- b(n) = 9/n ≥ 0 and B → 0;
- a(n) > 0;
- a(n) − b(n) = 18(n−1)/(n(2n+1)) ≥ 0, so Λ = 1;
- a(n) − 1/n² = (36n² − 11n − 1)/(n²(2n+1)) ≥ 0, so K = 1. In m the numerator is 36m² + 61m + 24.

Non-vanishing of Q on ℕ and absence of poles are certified by the rational root theorem.

E1 orbit data (exact Fractions, n < 300, illustrative only; Theorem 1 is the proof):

- Six initial vectors, the unit vectors among them, give 30-33 sign changes each, 187 in total.
- The Casoratian recursion W(n+1) = 27Q(n)W(n), W(0) = 27, holds exactly for all n ≤ 296.

## 6. Machine verification

In this study the target, roles, parameters, E1-E3 inputs and six ordered initial triples are fixed.
Both checkers require reduced rational functions and unpadded witness lists. Run
sha256sum -c SHA256SUMS against the trusted manifest separately to check file bytes, including this
report. The scripts validate certificate data.

| Artifact | Role | Result |
|---|---|---|
| `verify_wave2_exact.py` | trusted stdlib verifier: own strict JSON parser, AST self-audit, int/Fraction only, no `/`, no `assert`, no float | **ACCEPT (12 checks V00-V11)** |
| `independent_recheck.py` | written blind by a separate agent from `CLAIMS_SPEC.md` only, sharing no code; recomputes R1-R10 | **ALL CHECKS PASS (103 checks)** |
| `mutate_wave2_exact.py` | adversarial mutants over parser, structure, polynomials, examples, orbit and verifier source | **681 mutants: 681 killed, 0 survived, 0 crashed** |
| `run_R4.sh` → `R4.json` | 3 scripts × 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`), with `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`, Python 3.14.8 | **9/9 runs: rc 0, 0 stderr bytes, byte-identical stdout per script** (`all_rc0_no_stderr_identical: true`) |
| `SHA256SUMS` | `LC_ALL=C sha256sum -c SHA256SUMS` | exit 0 |
| `build_cert.py` | untrusted builder of `cert/wave2_certificate.json` (provenance only) | - |

Check IDs:

- V02: operator identity, and a(n) + b(n) = 1 − 27Q(n).
- V03: ΔV = −a·g.

- V04: Lemma B kernel identity. Checked symbolically, with a₀…a₇, b₀…b₇, g, D, V as indeterminates,
  up to n − n₁ = 8; and on 8 random exact systems up to n − n₁ = 60.
- V05: finite tail identity behind (\*), on 8 random exact systems of depth 50.

- V06: the sum identities, the doubling-gap polynomial 6n²+11n+6, and the series (1−y)⁻³.
- V07: the rate identity 3u(1−u).
- V08: the (II-2) reduction.
- V09: the (II-3) reduction.

- V10: examples E1-E3, with positivity certificates and rational-root non-vanishing.
- V11: the exact E1 orbit claims and the Casoratian recursion.

Mutation classes:

- parser (35): duplicate keys, floats, exponents, NaN, ±Infinity, −0, booleans as ints, leading zeros,
  lone surrogates, bad escapes, raw control characters, trailing data, BOM, comments, rationals with a
  newline, not in lowest terms, "1/1", "+1", "−0", "0/5", decimal or integer-typed;

- struct (33): key sets and protocol constants (seeds, depths, g-scale);

- poly (388): ±1 per coefficient, negation, dropping or adding terms, exponent bumps, zero
  coefficients, duplicates, reordering, variable renaming, empty polynomials;

- example (141): every coefficient, closed form, limit, flag, Λ, K and positivity-certificate entry,
  plus pole and zero injection on ℕ;

- orbit (71);

- source (13): injected float literal, `/`, `/=`, `assert`, `float()`, complex, `eval`, `exec`,
  `__import__`, and banned imports.

### 6.1 Independent recheck

Before hardening, a separate agent wrote `independent_recheck.py` (103 checks). It saw only
`CLAIMS_SPEC.md` and the certificate, never the verifier, the builder or the harness.

What it does:

- It uses its own polynomial arithmetic and its own strict JSON parser.
- It re-derives every closed form, positivity certificate (exact canonical primitive numerators) and
  orbit fact.
- Its own random and symbolic checks of the kernel and tail identities are larger than the verifier's:
  630 and 10,200 instances, and offsets n₁ ∈ {0,3} in the symbolic mode.
- It rejected all 25 corruptions it tried on its own.

Claims it found false: **none**. It made two clarifying remarks, both now reflected here:

1. **R8 / V09** concerns A(x) = 9P(x) + 27Q(x) + 2, with the *unshifted* P. That is correct for the
   stated equivalence "Q ⪰₄ R_P ⟺ A ⪰₄ −c′/x³".

   - The quantity a(n) = −A(n) + B(n) − B(n−1) also carries the discrete shift
     B(n) − B(n−1) = −18p₂/n³ + O(n⁻⁴).

   - If Q = R_P + O(x⁻⁴) in (II-3), then x³·a(x) tends to 2r − 9p₂,
     where r = ((1+9p₂)/3)^{3/2}. This limit equals c′ precisely when p₂ = 0.

   - This does not affect Corollary 3, which only uses failures at order ≤ x⁻². It is one more
     reason to separate the x⁻³ level. There a(n) = O(n⁻³), so the n⁻² lower bound
     fails. For p₂ > 0, b cannot be O(|a|), whereas for P ≡ −1/3 we have b = 0.

2. **R7 / V08**: the O(x⁻²) in the (II-2) reduction needs E(x) = x²(P + 1/3 − p₁/x) bounded. That holds
   because P = −1/3 + p₁/x + O(x⁻²).

## 7. Analytic content not machine-checked

Section 6 lists the finite checks. The general determinant identity, infinite sums,
inequalities and limits require the proof in §2. In particular it uses:

- monotone sequences converge;
- Tonelli rearrangement of nonnegative double and triple series;
- divergence of Σ1/k and Σ(k−n)²/k²;
- ∏(1 − C/k) ≥ c n^{−2C};
- the renewal truncation argument.

No asymptotic theorem (Birkhoff-Trjitzinsky, Poincaré-Perron, Levinson) and no complex analysis is
used. Hagihara's Theorem 3.1 (II-2) is used for the "if" direction only. No Lean formalization was done.

## 8. Novelty (Law 4) and caveats

**Corollary 2, `N1_provisional`.**

- The source paper explicitly reports failure in exactly this case.
- No follow-up was found: arXiv lists v2 as latest, and an API search for follow-ups found nothing.
- The repository's issues mention Hagihara only in #3904 (Example 3.7).
- The bounded search was arXiv plus the repository; no wider literature search was done.

**Theorem 1 and Corollaries 3-4, `N1_provisional`.** The technique is a Kneser-type decreasing
functional V for the exact Δ³-form at the triple root, plus a Casoratian comparison. It resembles
classical third-order oscillation theory (Kneser solutions, Lazer's functional), but its use here and
the "bad case" kernel lemma were not found in the paper or the issue.

Caveats:

1. Conjecture 3.3 is **not** fully resolved. Regions outside this result include

   - (II-1) outside Theorem 3.4, including expansions at p₀ = −1/4 and p₀ = 0
     for which its hypotheses fail, at the double-root threshold,

   - (II-3) failures exactly at order x⁻³ (the Euler-exponent level). Here a(n) = O(n⁻³)
     prevents the harmonic divergence argument,

   - (II-3) with P < −1/3 eventually, including p₂ = 0 with a later negative term. Here b < 0 breaks
     the convexity step.

   The formal asymptotic discussion in `PRIOR_ART_WAVE2.md` is heuristic.

2. Example E3 rules out using just A < 0 in place of (ii). Under (i) for rational P,
   B(n) − B(n−1) = o(max(b(n),n⁻²)), so a quantitative lower bound of the same
   form on −A would also suffice after reducing K.

3. The orbit data are illustrative. Finitely many sign changes prove nothing about ultimate
   behaviour; Theorem 1 is the proof.
