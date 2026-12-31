# Prior art and triage notes

Written 2026-12-30. Sources:

- `gh issue view <n> --repo 1337isnot1337/solved-conjectures` (with and without `--comments`), read-only.

- The arXiv PDF of Hagihara, arXiv:2611.10920v2 (23 Dec 2026), read in full in §§1-5 (pdftotext).
- The arXiv abstract page: v2 is the latest version.
- An arXiv API query for follow-ups, which found none.

- `gh search issues` on the repository for "Hagihara", "2611.10920", "Conjecture 3.3", "third-order
  holonomic" and "robustly ultimately positive". The only hit is #3904 (Example 3.7).

Tags: `N0` means already known or already claimed by someone else. `N1_provisional` means new as far as
this bounded check could tell. No full literature search was done.

## Candidate 2: #3648 (Lassak-Szarek Problems 43, 44, projective Banach-Mazur distance) → **N0, skipped**

The issue body is itself a complete claimed answer: **"Answer: no to both"**, in every dimension n ≥ 2.

- Projective images of any polytope converge to a simplex, and those of any C² body converge to a ball.
- Hence d_π = 1 for two polytopes and for two C² bodies. The cube and the cross-polytope answer
  Problem 43 (d_π ≠ d_BM) and Problem 44 (the infimum is not attained).
- It also claims a Baire-generic d_π = 1 and a failure of the triangle inequality.

Only Problem 45 is "treated in part", and it is not one of the brief's targets. There are 0 comments.
Skipped as already solved.

## Candidate 3: #3649 (Gishboliner-Jin-Sudakov, δ_poly-rem vs δ_hom) → **N0 for the posed question, skipped**

The issue owner posted a reviewed negative answer under the journal definition (one target per degree
threshold): δ_poly-rem(H) ≤ 10/33 < 4/13 ≤ δ_hom(I_H). It builds a disconnected H from K_{13/5} and an
eight-vertex graph. Two internal readings found no gap.

Still open:

- the **connected** case;
- the variant with uniformly bounded but different targets.

Both are deep extremal-graph-limit questions. A flag-algebra certificate cannot settle a "for all H"
equality. No clean, finite, exactly checkable theorem was in reach, and the open part is the owner's
active line of work. Skipped.

## Candidate 4: #3658 (Sylvester-Zamaraev-Zhukovskii, Problem 8, powers of small classes) → **N0, skipped**

The issue body claims **"Yes, to both"**, with the proof described:

- Theorem 1 of the source (linear neighbourhood complexity) is applied to an auxiliary bipartite graph;
- distances up to r+1 inside A are read off from O(|A|) extra vertices.

The issue says "the proof is complete and is being written up" (lane 06). Skipped as already claimed.

## Candidate 1: Hagihara arXiv:2611.10920 Conjecture 3.3 → **chosen (all-in)**

**Exact statement (PDF p. 6).** Let P, Q ∈ ℝ(x) satisfy −1/3 − 1/(9x²) ⪯₃ P(x) ≺₂ 1 − 2/x and 0 ∉ Q(ℕ).
Then the recurrence f(n+3) = f(n+2) + P(n)f(n+1) + Q(n)f(n) admits a robustly ultimately positive
solution iff condition (II) of Theorem 3.1 holds.

What the paper proves:

- "If" is Theorem 3.1 (II), via S-scaled-difference certificates.

- "Only if" is proved only in part:
  - Theorem 3.4 covers P ≺₃ 0 together with P ⪰₃ −1/4 − 1/(16x²) (inside case II-1);
  - Theorem 3.5 shows R_P is sharp in (II-1).

- The paper says explicitly (p. 18): *"Even if we use this instead of Lemma 5.6, we cannot obtain any P
  such that P(x) = −1/3 + p1/x + O(x⁻²) (p1 > 0) through our construction. Because of this problem, **we
  failed to show the necessity of Theorem 3.1 in case (II-2)**. For case (II-3), we can obtain some
  results like Theorem 3.5, but these results do not cover the whole case."*

So necessity in case (II-2) is stated to be open by the author. It is also not addressed in the
Example 3.7 issue or anywhere else in the repository's issues.

**Disproof route considered and rejected.** I ran a formal Birkhoff-Trjitzinsky-style analysis of every
sub-case:

- (II-1) double root, √n splitting / Euler exponents;
- (II-2) triple root, n^{−1/3} cube-root splitting;
- (II-3) Euler-type cubic indicial equation τ³ − (1+9p₂)τ − B = 0;
- the boundary p₀ = 1 against the (−1)ⁿ mode;
- Q → −∞ (zero-mean 6-periodic pattern).

In every sub-case the formal threshold reproduces Hagihara's R_P exactly; in (II-3) it reproduces
c = (p₂+p₃)/3 + (2/(81√3))(1+9p₂)^{3/2} as the discriminant branch. So no counterexample is expected,
and the effort went into a proof.

**What this run adds** (`N1_provisional` within the bounded search above):

- **Theorem 1.** A general elementary "Kneser-Casoratian" criterion for p₀ = −1/3 with P ≥ −1/3
  eventually. It shows that the ultimately positive solutions lie in a subspace of dimension ≤ 2.

- **Corollary 2.** Conjecture 3.3 holds in all of case (II-2): p₀ = −1/3, p₁ > 0. This is exactly the
  case the author reports being unable to do.

- **Corollary 3.** Necessity in (II-3) for every failure of Q at order x⁰, x⁻¹ or x⁻², when P ≥ −1/3
  eventually.

- **Corollary 4.** For the real algebraic inputs of Theorem 3.6 its halting characterization
  extends to all admissible Q when P is in case (II-2).

The method is not in the paper: it uses no first-order basis construction and no monotone Riccati
comparison. Instead it uses the exact identity Δ³(3ⁿf) = A·3ⁿf + B·Δ(3ⁿf) and a decreasing functional
V. It was not found in the sources checked.

**Not claimed:**

- (II-1) outside Theorem 3.4's range;
- the x⁻³-level failures in (II-3);
- (II-3) with P eventually below −1/3 (including p₂ = 0 with a later negative term).
