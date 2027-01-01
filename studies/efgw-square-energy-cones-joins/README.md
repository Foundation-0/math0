# Square energy of cones and joins: conditional s⁻ ≥ n for joins with no dominating vertex

Let G be a graph on n vertices with adjacency matrix A. Write A = P − N, where P and N are positive semidefinite and PN = 0. The *square energies* are s⁺ = ‖P‖² and s⁻ = ‖N‖² (Frobenius norm). They are the sums of the squares of the positive and of the negative eigenvalues. The conjecture of Elphick, Farber, Goldberg and Wocjan says that min(s⁺, s⁻) ≥ n − 1 for every connected graph.

A *join* G₁ ∨ G₂ joins two non-empty graphs by adding every edge between them. A *cone* is a join where one side is a single vertex, and a *dominating vertex* is one adjacent to all others.

This study develops lower-bound arguments for s⁻ on cones and joins. The new join results B, C and D are conditional on cograph theorems from an unavailable earlier report. The conjecture for all connected graphs is not addressed.

## Results

| Result | Statement | Status |
|---|---|---|
| Theorem A | s⁻ ≥ n − 1 for every cone, with equality iff the graph is a star or Kₙ | Zhang 2024, Corollary 1.11 (already known) |
| Theorem B | s⁻ ≥ n − 1 for every join, with equality iff star or Kₙ | conditional on Theorems 5 and 6 of the earlier report; the equality statement was not found in the sources I read |
| **Theorem C** | **s⁻ ≥ n for every join with n ≥ 2 and no dominating vertex.** C₄ attains equality, and the inequality is strict unless G is a cograph | conditional on Theorems 5 and 6 of the earlier report; not found in the sources I read |
| Corollary D | min(s⁺, s⁻) ≥ n − k if V(G) splits into k cones and any number of joins as in Theorem C | conditional on B, C and Theorem 1 of the earlier report |

The hypothesis of Theorem C is needed: K₄ minus an edge is a join with a dominating vertex and s⁻ ≈ 3.44 < 4.

## Prior work

* S. Zhang, *Extremal values for the square energies of graphs*, [arXiv:2409.15504](https://arxiv.org/abs/2409.15504). It has the PSD distance formula, superadditivity, the P₃ deletion theorem (Lemma 1 below, his Theorem 1.10), the cone theorem with its equality cases (Corollary 1.11) and s^± ≥ n − γ(G). The cone question was already solved there.
* Y. Liu, Q. Tang, S. Zhang, *The positive and negative square-energy conjecture*, [arXiv:2607.18031](https://arxiv.org/abs/2607.18031) (July 2026). It claims min(s⁺, s⁻) ≥ n − 1 for every connected graph and reports a Lean verification. I did not check that proof and nothing here depends on it.
* S. Akbari, H. Kumar, B. Mohar, S. Pragada, S. Zhang, [arXiv:2506.07264](https://arxiv.org/abs/2506.07264). I read the abstract only. It treats s⁺, including s⁺ ≥ n for some classes.

I read these partly in summary and ran one web search. That is not a full literature review, so "not found" does not mean "new".

## Tools

**Distance formula.** s⁻(G) = min ‖A − X‖² over positive semidefinite X, attained at X = P. For a vertex set S, let cost(S) be the sum of N_ij² over pairs (i, j) with i or j in S. The block of P on V − S is positive semidefinite, so

s⁻(G) ≥ s⁻(G − S) + cost(S).  (1)

**Lemma 1 (Zhang, Theorem 1.10).** If U induces a P₃ in G, some u in U has s⁻(G) > s⁻(G − u) + 1.

*Proof.* Let b, e be the entries of P on the two edges, a, c, f its diagonal (c at the centre) and d the entry on the non-edge. Suppose all three costs are at most 1. Put y = 1 − (b+e)/2. The centre gives c² ≤ 1 − 4y². The two ends give a² + f² + 4d² ≤ 2(1 − 2y²), so (a+f+2d)² ≤ 6(1 − 2y²). Testing P on (1, −t, 1) gives c(a+f+2d) ≥ 4(1−y)². Hence 16(1−y)⁴ ≤ 6(1−4y²)(1−2y²) ≤ 6(1−3y²)². But 4(1−y)² − (5/2)(1−3y²) = (23/2)y² − 8y + 3/2 has discriminant −5, and 5/2 > √6, a contradiction. By (1) the vertex of cost above 1 works. ∎

(The paper checks its final polynomial inequality numerically. The discriminant argument is a hand proof.)

**Lemma 2 (heavy block).** Let G = G₁ ∨ G₂, let W = {w₁, w₂} be non-adjacent in G₁, and let D = {u} ∪ L in G₂, where L is a clique of r ≥ 1 vertices with the same closed neighbourhood in G, and u has no neighbour in L. For j in G₂ let b_j = 1 − (P_{w₁j} + P_{w₂j})/2. Let τ_D be 4 times the sum of b_j² over D, and c = (P_{w₁w₁} + P_{w₂w₂} + 2P_{w₁w₂})/4. If cost(D) ≤ r + 1, then 4c² + 2τ_D > 4.

*Proof.* If z, z′ are in L, then e_z − e_z′ is an eigenvector for −1, so P kills it. So P is constant on L × L (value p), on {u} × L (value q), and on W × L. Put e = P_uu, x = b_u, y = b_z, T = 2 − τ_D, h = r(1−p) − 1. Since N = P − A and squares are convex,

cost(D) ≥ e² + 2rq² + rp² + r(r−1)(1−p)² + τ_D = e² + 2rq² + h² + r − 1 + τ_D,

so e² + 2rq² + h² ≤ T. Put E = e + 2q + p. Then E = 1 − 1/r + (e + 2q − h/r), and Cauchy-Schwarz gives E ≤ 1 − 1/r + (1 + 1/r)√T. Testing P on the average of W and on e_u + (1/r) Σ_L e_z gives cE ≥ (2−B)² with B = x + y.

* *r = 1 or T ≥ 1.* Then E ≤ 2√T. Since B² ≤ τ_D/2, 1 − B² ≥ T/2. Also (2−B)² > (17/6)(1−B²), because (23/6)B² − 4B + 7/6 has negative discriminant. So 2c√T > (17/12)T. This forces T > 0 and 4c² > (289/144)T > 2T = 4 − 2τ_D.
* *r ≥ 2 and T < 1.* Then E ≤ 2, so 4c² ≥ (2−B)⁴. Here 1 < τ_D ≤ 2 and B² ≤ 3τ_D/8. If τ_D < 6/5 then B < 0.7, and 1.3⁴ + 2 > 4. Otherwise B < 0.87, and 1.13⁴ + 12/5 > 4. ∎

**Lemma 3 (structure).** Let H be a graph with no isolated vertex and G₂ its complement. Call u a *support* if it has a neighbour of degree 1 in H. Let L_u be the set of those neighbours and D_u = {u} ∪ L_u. At least one of these holds:

1. G₂ has an induced P₃ containing no support;
2. G₂ is a cograph (no induced P₄);
3. H has a leaf z that is not a support, and at least two different sets D_u. These sets are pairwise disjoint, each satisfies the hypotheses on D in Lemma 2, and deleting one leaves H non-empty with no isolated vertex.

*Proof.* Assume 1 fails and let T be the non-supports. Then G₂[T] is a disjoint union of cliques, so H[T] is complete multipartite or edgeless.

* *No leaves.* T is everything, so G₂ is a cograph.
* *Every leaf is a support.* Leaves and supports form K₂ components of H. The other components together are H[T]. So H, and hence G₂, is a cograph.
* *Some leaf z is in T.* Its neighbour is a support, so z is isolated in H[T]. An edge of H[T] together with z would give an induced P₃ of G₂ inside T, so T is independent in H. If there is one support, H is a star and G₂ is a cograph. Otherwise take supports u, u′. If u′ is in L_u, then u′ has degree 1 and is a support, so D_u = D_u′ is a K₂ component, and since z is a leaf outside the supports, its own support gives a different set. All sets D_u are otherwise disjoint, since a leaf has one neighbour. Leaves of u share the open neighbourhood {u} in H, so they have equal closed neighbourhoods in G₂. A vertex isolated by deleting D_u would have all its neighbours in D_u, so its only neighbour would be u, and it would lie in L_u. ∎

Deleting a non-support never isolates a vertex of H.

## Cones and joins: s⁻ ≥ n − 1

**Theorems A (known for cones) and B (conditional for joins).** If G = G₁ ∨ G₂ with both sides non-empty, then s⁻(G) ≥ n − 1, with equality iff G is a star or Kₙ.

*Proof.* Induct on n. If a side has an induced P₃, delete the vertex given by Lemma 1. The side stays non-empty, so s⁻(G) > (n − 2) + 1. Otherwise both sides are disjoint unions of cliques and G is a connected cograph, so Theorem 5 of the earlier report (see "Dependencies") applies. Cones are the case |V₁| = 1. Equality fails if a side has an induced P₃. Theorem C excludes graphs with no dominating vertex. For cones the equality cases are Zhang's Corollary 1.11. ∎

## Joins with no dominating vertex: s⁻ ≥ n

**Theorem C (conditional on the earlier cograph theorems).** If G is a join with n ≥ 2 and no dominating vertex, then s⁻(G) ≥ n. C₄ attains equality. If G is not a cograph the inequality is strict.

*Proof.* Let H₁, H₂ be the complements of the sides. "No dominating vertex" means neither has an isolated vertex. Induct on n.

1. If some side is in case 1 of Lemma 3, apply Lemma 1. The deleted vertex is not a support, so G − u is in the class and s⁻(G) > (n − 1) + 1.
2. If both sides are cographs, so is G. Use Theorem 6 of the earlier report.
3. Otherwise some side, say G₂, is in case 3. Pick two disjoint blocks D, D′ and a non-adjacent pair W in G₁.
   * If cost(D) > |D|, then G − D is in the class, and (1) gives s⁻(G) > (n − |D|) + |D| = n. The same holds for D′.
   * Otherwise Lemma 2 applies to both. By convexity cost(W) ≥ 4c² + τ_D + τ_D′, which is the average of 4c² + 2τ_D and 4c² + 2τ_D′, so cost(W) > 4.
     * If V₁ is not W, then G − W is a join, and Theorem B gives s⁻(G) > (n − 3) + 4 = n + 1.
     * If V₁ = W, then G − W = G₂ has n − 2 vertices. Its vertex z (a leaf of H₂) is adjacent to all others except u. So G₂ − u is a cone and s⁻(G₂) ≥ s⁻(G₂ − u) ≥ n − 4. Hence s⁻(G) > (n − 4) + 4 = n. ∎

**Corollary D (conditional on B, C and the earlier report).** If V(G) has a partition into k sets inducing cones (single vertices allowed) and any number of sets inducing joins with no dominating vertex, then min(s⁺, s⁻) ≥ n − k. With k = 0 this gives min(s⁺, s⁻) ≥ n for connected or disconnected G.

*Proof.* Superadditivity, Theorems B and C, and Theorem 1 of the earlier report (s⁺ ≥ n when both sides have at least 2 vertices). With k = γ(G) and only cones this is Zhang's bound. ∎

## Extremal cases

* C₄: s⁻ = n = 4 exactly. Stars and Kₙ: s⁻ = n − 1 exactly.
* For **all** joins with no dominating vertex and n ≤ 8, the verifier certifies exactly that C₄ is the only equality case. For 5 ≤ n ≤ 8 the least value is attained by 2K₁ ∨ (K₁ + K_{n−3}), with s⁻ − n about 0.741, 1.196, 1.512 and 1.747.
* That this family stays extremal, or that C₄ is the only equality case for all n, is not proved. Conditional on Theorem C, any other equality case is a cograph.
* The approach s⁻ − (n − 1) → 0 for a star joined to a triangle (from the earlier report) does not conflict with Theorem C, because that graph is not a join.

## Checks

```
python3 -I -B verify_efgw_cones_joins.py
lake env lean SquareEnergyConesJoins.lean
```

**Python** (`verify_efgw_cones_joins.py`, `int` and `Fraction` only): 35,576 checks, all pass, and 12 of 12 tamper tests are rejected, each for the intended reason. It checks:

* the polynomial inequalities, by discriminants and by exact Taylor bounds on cells;
* Lemma 1 on 6672 positive semidefinite sample checks and Lemma 2 on a rational grid (these are samples, not proofs);
* Lemma 3 on every H with no isolated vertex of order 2 to 7;
* the bounds for every join with n ≤ 7, and every join with no dominating vertex with n = 8;
* the P₃ deletion gain on all joins with n ≤ 6, and 120 random joins of order 9 to 14.

Eigenvalue sums are rational enclosures. Equality cases are certified by characteristic polynomial.

**Lean 4.36.0 with Mathlib** (`SquareEnergyConesJoins.lean`, no `sorry`, no `native_decide`): compiles with exit code 0. It proves over the reals the scalar form of Lemma 1, the Cauchy-Schwarz step, the scalar form of Lemma 2 and the induction arithmetic. Each of `p3_poly`, `p3_heavy_row`, `block_cs`, `heavy_block`, `pair_cost` and `red_bound` depends only on `propext`, `Classical.choice` and `Quot.sound`. I compiled it against a prebuilt Mathlib for 4.36.0. The `math0` toolchain pin is 4.33.1 and I did not test that version.

It does **not** formalise graphs, spectral theory, inequality (1), Lemma 3 or the cited theorems. Theorem C is a conditional paper argument with a machine-checked scalar core, not a machine-checked theorem.

| Item | SHA-256 |
|---|---|
| stdout of `verify_efgw_cones_joins.py` (identical under `-I -B`, `-I -O -B`, `-I -B -W error`) | `5b703d434d9f6206d6ffb4b848c0ee14f85ca2ab68805d0926d21d0dc8aef52b` |

## Dependencies

* Theorems B and C use Theorems 5 and 6 of an earlier report on square energy (cographs), and Corollary D uses its Theorem 1. Those are paper proofs. That report is not part of this study and its proofs cannot be checked here. Accordingly B, C and D are conditional on those statements, not established unconditionally by this study.
* The equality case of Theorem A uses Zhang's paper.

## Still open

1. All equality cases of Theorem C, and the exact minimum of s⁻ over such joins for each n.
2. Whether s⁻ ≥ n holds for natural classes beyond Corollary D. It fails for general non-trees with a dominating vertex.

## Files

* `SquareEnergyConesJoins.lean`: scalar core in Lean 4 (imports Mathlib).
* `verify_efgw_cones_joins.py`: exact verifier.
