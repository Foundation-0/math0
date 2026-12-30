# Prior art notes: four candidate issues

Written 2026-12-30. Sources: the live issue texts (read-only) and the arXiv PDF of
Hagihara, arXiv:2611.10920v2 (23 Dec 2026), Example 3.7, Conjecture 3.3 and Example 6.2.
Novelty tags are conservative. `N0` means known or already claimed. `N1_provisional` means new as far
as this bounded check could tell. No full literature search was done.

## Target 1: `#3904`, Hagihara Example 3.7  →  **worked here (all-in)**

**Statement (paper, §3.2).** Let f(n) = Σ_{k=0}^{⌊n/2⌋} t^k C(2n−k, n+k) C(n,k)
for n = 0,1,2,… and real algebraic t with −1 < t < 0. The issue considers the real interval.
Let α be "the unique t ∈ (−1,0) such that t³ − 24t² + 3t + 1 = 0". This is confirmed in the PDF;
α = −0.15064425142615… (the issue's "≈ −0.150645" differs from it by 7.5·10⁻⁷).

- t > α has a termination guarantee from Theorem 1.3 (Ibrahim and Salvy)
  outside an exceptional plane of initial values.
- t = α: the paper proves f(n) > 0 for every n (Example 6.2, Theorem 3.6 procedure).
- t < α: the paper says only that "Conjecture 3.3 leads us to expect that f is not positive". It
  suggests searching for an n with f(n) ≤ 0. **Open in the paper.**

**Conjecture 3.3** is a general converse of Theorem 3.1(II). It is about normalized third-order
recurrences f(n+3) = …, with rational functions P, Q satisfying −1/3 − 1/(9x²) ⪯₃ P ≺₂ 1 − 2/x
and 0 ∉ Q(ℕ). It says a
robustly ultimately positive solution exists iff condition (II) holds. It concerns whole recurrence
classes, not one sequence.

**Prior state in the issue** (LoiaLabsLLC, 0 comments):
- Exact witnesses: f(8,−1/2) = −5477/8 (checked in Lean), and reported first nonpositive indices 27, 65, 311,
  682, 12103, 90115 at t = −1/4, −1/5, −1/6, −4/25, −19/125, −151/1000.
- Non-positivity on (−1, β], β = −200065405507/2⁴⁰ ≈ −0.181958, from 611 certified intervals.

- The issue states explicitly: "The gap between beta and alpha is open."
- Davis, [version 2, §§2-3](https://doi.org/10.5281/zenodo.24941466), reports strict negativity
  at those indices. Its two longest prefix checks used a guessed recurrence.

**What this study adds.** These results are new as far as this check found: the paper, the issue
text, and the issue's statement that the gap is open. No wider search was done.

- **Theorem A**, tag `N1_provisional`. For **every** real t < α, f(n,t) < 0 for infinitely many n and
  f(n,t) > 0 for infinitely many n. The proof is analytic and unconditional (Pringsheim), with no
  interval subdivision. It closes the whole gap (β, α) and the paper's open case t < α of
  Example 3.7. It does **not** prove Conjecture 3.3, which is general.

- **Theorem B**, tag `N1_provisional`. The convergence circle of the germ has radius R(t) = 1/|λ±(t)|, where λ± are the
  non-real roots of Hagihara's characteristic polynomial χ_t.

- **Theorem C**, tag `N0`/`N1_provisional`. An explicit order-3 recurrence with a creative-telescoping
  certificate. The paper states that such a recurrence exists, prints only its limits, and gives the
  P_i at t = α in its Appendix B. The polynomial certificate given here is new as far as this check found.

- **Witnesses.** Reproduced: n = 8 at −1/2 and n = 682 at −4/25 (`N0`). New first-negative indices
  in the old gap (`N1_provisional`; illustrative only, since Theorem A supersedes them): n = 237 at
  −17/100, n = 365 at −33/200, n = 2114 at −31/200, n = 5290 at −153/1000. The untrusted
  recurrence search also reproduced the issue's 27, 12103 and 90115.

## Target 2: `#3655`, Cappallo's sharp digit-complexity bound  →  **not attempted (N0)**

The question is min limsup p_{ξ,b}(n)/n over μ(ξ)=2, which is one of (21+5√2)/17 or 5/3. It reduces to
whether Λ = μ(Σ ω_i 2^{−i−1}) = 2 for a specific substitutive binary word.
- Current state: the issue owner has a chain of partial reductions (parity descent, lattice split,
  "only the first lift can cancel"), giving 2 ≤ Λ < 2.000313.

- The open part is an irrationality-exponent question about an automatic-type number. A finite exact
  witness cannot settle it in either direction: Λ = 2 is an infinite statement, and Λ > 2 needs an
  infinite family of approximations.
- No clean exact theorem was reachable here. Not attempted beyond reading.

## Target 3: `#3644`, Fang-Huang Question 7.1  →  **already answered in the issue (N0)**

The issue already claims a complete negative answer to the "if" direction. H_m is the
complement of the prism C_m □ K₂, m ≥ 7, 14 vertices and 70 edges; the family uses matching
complements; #matchings(prism, m=7) = 2390480 > 2^21.

- Still open: the "only if" direction, i.e. whether a connected non-vertex-transitive H has the property.
  No counterexample is known (P4, K_{s,t} and similar graphs fail the density).

- Small-H flag-algebra work (P3, P4, K_{1,3}, paw, …) would only re-test the known failures. A
  counterexample to "only if" would need a matching upper bound 2^{−e(H)} for a non-transitive H.
  That is an extremal proof, not a finite witness. Not attempted.

## Target 4: `#3657`, Jung-Lew complete multipartite rigidity  →  **claimed by others (N0)**

The issue holder has a claimed complete criterion plus rank formula, built on
Carlini-Catalisano-Geramita, and computed ranks for d ≤ 5 and selected d = 12, 18, 23.
- Exact rational-coordinate rank computations would only duplicate their check range.

- A lower-semicontinuity full-rank witness proves rigidity of single graphs, but individual graphs
  were never the open part. The open part is the all-parameter criterion.
- Not attempted, to avoid splitting effort.

## Decision

All effort went to Target 1. It turned out to have a complete, elementary and unconditional
resolution of the paper's open case, machine-checked in its algebraic parts.
