# Generic d-rigidity of complete multipartite graphs: an exact rank formula and the classification for 2 ≤ d ≤ 16

## 0. Conventions

- K = K_{n₁,…,n_k} is a complete multipartite graph, N = Σnᵢ, m = N−d−1, and z_ij = nᵢ+nⱼ−m.
- **Truncated D.** For every integer x, D(x) = x(x+1)/2 if x > 0 and D(x) = 0 if x ≤ 0.
- **Truncated binomial.** C(x,2)₊ = x(x−1)/2 if x ≥ 2 and C(x,2)₊ = 0 if x ≤ 1. So D(x) = C(x+1,2)₊ for every integer x. The polynomial x(x−1)/2 is *not* meant for negative x: it is positive there and gives wrong ranks.

- The surplus is s = |E| − (dN − C(d+1,2)) = m(m+1)/2 − ΣC(nᵢ,2).
- A tuple is **reduced** (in dimension d) if all parts are ≥ 2 and N ≥ d+2. Then m ≥ 1.

- **Singleton reduction.** For d ≥ 2, K_{n₁..n_k,1} is d-rigid iff K_{n₁..n_k} is (d−1)-rigid (coning). Removing singletons one at a time while d ≥ 2 ends in one of three ways: a reduced tuple in some dimension d′ ≥ 1; dimension 1, where rigid means connected; or N′ ≤ d′+1, where rigid means complete. Coning changes neither m nor s nor any z_ij between remaining parts.

- **Size fact (F).** *A reduced tuple with s ≥ 0 has nᵢ ≤ m for every i.* If nᵢ ≥ m+1, then C(nᵢ,2) ≥ m(m+1)/2. If k ≥ 2, another part adds at least 1, so s < 0. If k = 1, then n₁ = m+d+1 ≥ m+2 and again s < 0.

## 1. Results

1. **Exact rank formula, every d and every k (Theorem 1, hand proof).** Suppose some part has n₁ ≥ d+1 and the rest has q = N−n₁ ≥ d+1 vertices. Put p = m−n₁ = q−d−1 ≥ 0. Then

   rank = dN − C(d+1,2) − max(0, Σ_{j≥2} max(0, D(nⱼ−p) − nⱼ) − n₁), where D(nⱼ−p) = C(d+2−q+nⱼ, 2)₊.

   So K is d-rigid iff **n₁ ≥ Σ_{j≥2} max(0, D(nⱼ−p) − nⱼ)**. If q ≤ d and N ≥ d+2, the edges are independent and the rank is |E|. Then K is d-rigid only when q = d and all other parts are singletons. The only case left open for general d is **all parts ≤ d**.

2. **Complete classification for 2 ≤ d ≤ 16 (Theorem 3, computer-assisted).** A *reduced* tuple is d-rigid iff it passes Maxwell, STAR and TRI (§2). Tuples with singletons are first put in reduced form by coning.
3. **Exceptions.** These are the reduced tuples that pass Maxwell and all pair bounds P but are flexible:

   | d | ≤7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
   |---|---|---|---|---|---|---|---|---|---|---|
   | count | 0 | 1 | 4 | 11 | 22 | 45 | 87 | 157 | 256 | 432 |

4. **Is Maxwell + P + O + Split-Q complete? It depends on d. Everything in this item is about reduced tuples (all parts ≥ 2, N ≥ d+2).**
   - **For d ≤ 14 it is complete.** For d ≤ 12, Maxwell + P + O alone is complete.

   - **It first fails at d = 15** if Split-Q uses whole bipartitions of the parts. The only failure there is **K_{17,7,4,4,2} in ℝ¹⁵** (rank 389 of 390). A split of the sub-family 17,7,4,4 still catches it.
   - **It first fails at d = 16** if splits of sub-families are also allowed. The failures are **K_{17,8,6,5} (rank 439 of 440) and K_{20,9,5,5} (rank 487 of 488), both in ℝ¹⁶**.

   - *The reduction matters.* If singletons are left in place, the whole-split tests already fail at d = 14, exactly at K_{15,6,5,4,1} (rank 328 of 329) and K_{17,7,4,4,1}. Coning turns these into the listed d = 13 exceptions K_{15,6,5,4} and K_{17,7,4,4}, which whole splits do catch.

5. **Split stresses are not the whole mechanism even at d = 10.** K_{11,7,6} in ℝ¹⁰ passes Maxwell, P and every Split-Q bound and has *no* split stress at all, yet it is flexible (rank 184 of 185). Its self-stress is unique up to scale and is a wedge stress (Theorem 4). O does catch this graph.

6. **Exceptions exist with every number k ≥ 3 of parts** (Proposition 6). For each k there is an explicit one in ℝ^{4k−2} whose rank is exactly one below the target.
7. **What is not proved.** For d ≥ 17 with all parts ≤ d, sufficiency of Maxwell + STAR + TRI is a conjecture (§6). The producer script finds no failure for d = 17-20, but the independent verifier does not cover those dimensions.

## 2. The criterion

- **Maxwell:** s ≥ 0, i.e. Σ C(nᵢ,2) ≤ D(m).
- **STAR** at part i: Σ_{j≠i} max(0, D(z_ij) − nⱼ) ≤ nᵢ.
- **TRI** on parts a,b,c: D(z_ab)+D(z_ac)+D(z_bc) − D(n_a+n_b+n_c−2m) ≤ n_a+n_b+n_c.
- **P** on parts i,j: D(z_ij) ≤ nᵢ+nⱼ. This is STAR with a single j.

- **O:** the greedy dimension bound on at most three parts. Add the spaces Sym²L of the parts one at a time. Subtract from each new one the largest of D(z) against each earlier part and, for the third part w after x,y, D(z_xw)+D(z_yw)−D(τ), where τ = n_a+n_b+n_c−2m.

**Lemma O.** *If s ≥ 0 and all nᵢ ≤ m, then O holds iff P and TRI hold. TRI on a,b,c also implies the two-term STAR bound D(z_ab)+D(z_ac) ≤ n_a+n_b+n_c.*

*Proof.* As every part is ≤ m, τ ≤ each of z_ab, z_ac, z_bc, so D(τ) is at most each D(z). Hence the third option above is always the largest. Every order of the three parts gives the total ΣD(nᵢ) − D(z_ab) − D(z_ac) − D(z_bc) + D(τ), and comparing with ΣC(nᵢ,2) gives TRI. One part gives nothing, two parts give P, and the trivial bound D(m) follows from Maxwell. The last claim is D(z_bc) ≥ D(τ). ∎

**So O can only miss a STAR violation with three or more contributing parts.**

## 3. Proofs

**Setup.** Let K be the N×m Gale matrix of a generic placement, with rows k_v. The self-stresses of the complete graph are the matrices KSKᵀ with S symmetric m×m. A self-stress of the multipartite graph must also vanish on same-part pairs, which means k_uᵀSk_v = 0 for each such pair.

Let Dep be the space of linear relations among these ΣC(nᵢ,2) conditions, i.e. of symmetric N×N matrices Ω with zero diagonal, supported on same-part pairs, with KᵀΩK = 0. Counting dimensions, the generic rank is dN − C(d+1,2) − dim Dep.

K may be taken to be an arbitrary generic N×m matrix. Such a matrix has a left-kernel vector u with no zero coordinate, and diag(u)K is annihilated by the all-ones vector, so it is a Gale matrix. Row scaling does not change dim Dep.

### Theorem 1 (rank formula for a part of size ≥ d+1)

*Let n₁ ≥ d+1 and q = N−n₁ ≥ d+1, with no condition on the other parts (singletons are allowed). Then the rank is as stated in §1(1).*

1. Put p = m−n₁ = q−d−1 ≥ 0. After a column change, K has rows [I 0] on V₁ and [X Y] on the other q vertices, with X (q×n₁) and Y (q×p) generic and independent.
2. Write Ω = Ω₁ ⊕ Ω_B. The equation KᵀΩK = 0 says: Ω₁ = −XᵀΩ_B X, XᵀΩ_B Y = 0, YᵀΩ_B Y = 0. Since Ω₁ only has to have zero diagonal, the first equation becomes xₐᵀΩ_B xₐ = 0 for each column xₐ of X, a = 1..n₁.

3. The other two say [X Y]ᵀ(Ω_B Y) = 0. As [X Y] is a generic q×m matrix and **m ≥ q exactly when n₁ ≥ d+1**, this forces Ω_B Y = 0.

4. Ω_B is block diagonal, so Ωⱼ Yⱼ = 0 for each j ≥ 2. If nⱼ ≤ p then Ωⱼ = 0. Otherwise put g = nⱼ−p > 0. Then Ωⱼ = AⱼSⱼAⱼᵀ, where the nⱼ×g matrix Aⱼ is a basis of the left kernel of Yⱼ and Sⱼ is symmetric. Zero diagonal means that the quadratic form Sⱼ vanishes at the nⱼ rows of Aⱼ. The column space of Aⱼ is a generic g-plane, so these rows are generic up to a base change of ℝᵍ.

  Generic points impose independent conditions on quadratic forms: the points e_a and e_a+e_b (a < b) already determine a form on ℝᵍ, so some choice of nⱼ points, and hence a generic one, has evaluation rank min(nⱼ, D(g)). The space of admissible Ωⱼ therefore has dimension max(0, D(nⱼ−p) − nⱼ). This covers p = 0, g = 1 and nⱼ ≤ p.

5. Let W be the resulting space of block-diagonal Ω_B; it depends only on Y. The n₁ remaining conditions evaluate the form Ω_B at the columns x₁,…,x_{n₁}, which are generic and independent of Y. If the subspace of W left after some of them is nonzero, it contains a form that is a nonzero polynomial. The next generic column is not a zero of it, so the dimension drops by exactly one.

  Hence dim Dep = max(0, Σⱼ max(0, D(nⱼ−p)−nⱼ) − n₁).

6. Since nⱼ−p = d+1−q+nⱼ, we have D(nⱼ−p) = C(d+2−q+nⱼ, 2)₊ with the *truncated* binomial of §0. ∎

**Small q.** Let q ≤ d and N ≥ d+2. Then the rank is |E|. At a vertex of V₁ the q ≤ d edge directions are independent, so every self-stress vanishes on its edges. What is left lives on q ≤ d affinely independent points, whose edges are independent. Here p = m−n₁ = q−d−1 < 0, so n₁ > m. K is d-rigid iff s = 0:
- If q < d, a vertex of V₁ has degree below d, so K is flexible.

- If q = d, then m = n₁−1 and s = −Σ_{j≥2} C(nⱼ,2). This is 0 iff all other parts are singletons, for example K_{2,1,1} in the plane.

For k = 2, Theorem 1 is the Bolker-Roth / Whiteley / Raymond threshold n₁+n₂ ≥ C(d+2,2).

### Theorem 2 (necessity of STAR and TRI, every d ≥ 1)

*Let N ≥ d+2. Singletons are allowed.*
- *(STAR) If **nᵢ ≤ m**, then dim Dep ≥ Σ_{j≠i} max(0, D(z_ij)−nⱼ) − nᵢ. So a d-rigid K satisfies STAR at every centre i with nᵢ ≤ m.*
- *(TRI) If **n_a, n_b, n_c ≤ m**, then dim Dep is at least the excess of TRI on a,b,c. So a d-rigid K satisfies TRI on every such triple.*

- *(Reduced form) If all parts are ≥ 2 and K is d-rigid, then nᵢ ≤ m for all i by (F). So **every reduced d-rigid tuple satisfies Maxwell and every STAR and TRI condition**.*

*Proof of STAR.* Let p = m−nᵢ ≥ 0. Steps 1, 2, 4 and 5 of Theorem 1 with centre i, without step 3, still produce elements of Dep: any Ω_B with Ω_B Y = 0 that meets the nᵢ quadratic conditions gives one. The space of such Ω_B has dimension at least Σⱼ max(0, D(nⱼ−p)−nⱼ) − nᵢ, and nⱼ−p = z_ij.

*Proof of TRI.* The conditions of part i are the products k_u⊙k_v ∈ Uᵢ = Sym²Lᵢ, where Lᵢ is a generic nᵢ-dimensional subspace of ℝᵐ. In characteristic zero Uᵢ∩Uⱼ = Sym²(Lᵢ∩Lⱼ). The map (X,Y,Z) ↦ (X+Y, −X+Z, −Y−Z) from (U_a∩U_b) ⊕ (U_a∩U_c) ⊕ (U_b∩U_c) to U_a⊕U_b⊕U_c lands in the kernel of the sum map. Its own kernel is isomorphic to U_a∩U_b∩U_c.

As all three parts are ≤ m, the generic intersections have dimensions max(0,z_ij) and max(0,n_a+n_b+n_c−2m). So dim(U_a+U_b+U_c) ≤ ΣD(nᵢ) − ΣD(z_ij) + D(n_a+n_b+n_c−2m). The three parts give ΣC(nᵢ,2) conditions, and D(nᵢ)−C(nᵢ,2) = nᵢ. The excess of conditions over this bound is dependent. ∎

**The size hypothesis cannot be dropped.** K_{3,1,1} in the plane is rigid (rank 7 of 7). There m = 2 < n₁ = 3, and the raw STAR excess at the first part is D(2)+D(2)−1−1−3 = 1 > 0. After coning it is a connected graph in dimension 1, and there is no contradiction.

### Reduction lemmas

Let the tuple be reduced with s ≥ 0, so all nᵢ ≤ m by (F).
- **Deletion:** if K minus a vertex is d-rigid, so is K (0-extension; the vertex has degree N−nᵢ ≥ N−m = d+1). Known.
- **Cone:** a singleton part lowers d by one. Known.
- **Merge:** if merging two parts gives a d-rigid graph, K is d-rigid, because K has more edges on the same vertices. Known.

- **Contraction:** let I be a set of g ≥ 2 parts with Σ_I (nᵢ−1) ≤ m and d+1−g ≥ 1. If the tuple with one vertex removed from each part of I is (d+1−g)-rigid, then K is d-rigid.

  *Proof.* Fix e ≠ 0 in ℝᵐ, give the g removed vertices the Gale vector e, and let the others be generic. Modulo e, the N−g others are generic vectors in dimension m−1 = (N−g)−(d+1−g)−1, so they are the Gale rows of the smaller tuple. The removed vertices lie in different parts, so every same-part product that involves one has the form e⊙k_v and vanishes modulo e.

In a relation among all same-part products, rigidity of the smaller tuple therefore makes the coefficients of all other products zero. What remains is e⊙(Σ c_v k_v) = 0. Multiplication by e is injective on ℝᵐ, so Σ c_v k_v = 0. This sum has Σ_I(nᵢ−1) ≤ m vectors, which are generic in ℝᵐ (in ℝᵐ itself, not modulo e) and hence independent. So all c_v = 0.

Independence at one configuration gives it generically. ∎

### Lemma E (the search is finite and complete)

Φ(d,t) denotes the criterion. For a reduced tuple it is Maxwell, STAR and TRI. Otherwise it is evaluated after singleton reduction. Let V(d) be the set of reduced tuples with s ≥ 0 that violate STAR or TRI. For tuples in V(d) all parts are ≤ m by (F), and k ≥ 2. Write n₁ ≥ n₂ ≥ … , and let M(t) = Σ_{i<j} D(z_ij) (`pair_mass`).

**E1. The violator loop `violating(d)` returns exactly V(d).** The code runs over tuples (a, b, rest) with a ≥ b ≥ max(rest), where rest is a partition of ρ ≤ d into parts ≥ 2. It tests each tuple with the exact inequalities, so only completeness needs proof.

- *(i) ρ ≤ d.* A STAR violation has a contributing j, with D(z_ij) > nⱼ > 0. A TRI violation has some D(z) > 0 in its triple. Either way some z_ij ≥ 1, hence z₁₂ ≥ 1, and ρ = N−n₁−n₂ = d+1−z₁₂ ≤ d.
- *(ii) A part of size ≥ d+1 lies in every pair with z ≥ 1,* because the parts outside such a pair sum to d+1−z ≤ d.

- *(iii) If t ∈ V(d) and r ∈ {1,2} has n_r ≥ d+1, then n_r < M(t).* For a STAR violation at i with contributing set J ≠ ∅ we get nᵢ + Σ_J nⱼ < Σ_J D(z_ij) ≤ M. Each pair (i,j) with j ∈ J has z ≥ 1, so by (ii) r ∈ {i} ∪ J, and n_r is one of the summands on the left. For a TRI violation, n_a+n_b+n_c < D(z_ab)+D(z_ac)+D(z_bc) ≤ M, and by (ii) r ∈ {a,b,c}.

- *(iv) Monotonicity.* Raise one part a by 1 and fix the rest. Then m rises by 1, so each z involving a is unchanged and every other z drops by 1. So M does not increase, for a and likewise for b.
- *(v) Inner stop.* The loop over a stops at the first a ≥ b with a ≥ d+1 and a ≥ M(a,b,rest). For a′ ≥ a, (iv) gives M(a′,b,rest) ≤ M(a,b,rest) ≤ a ≤ a′, so by (iii) (a′,b,rest) ∉ V(d).

- *(vi) Outer stop.* The loop over b stops at the first b with b ≥ d+1 and b ≥ M(b,b,rest). For a′ ≥ b′ ≥ b, (iv) gives M(a′,b′,rest) ≤ M(b,b,rest) ≤ b ≤ b′, so by (iii) with r = 2 no such tuple is in V(d).
- *(vii) Termination.* M is bounded along each loop by (iv), while a and b grow.

- *(viii) The TRI shortcut in `triangle()`.* The code skips a triple a ≥ b ≥ c when z_bc ≤ 0. Then D(z_bc) = 0, and τ = z_bc + (a−m) ≤ 0. So its TRI excess is D(z_ab)+D(z_ac)−a−b−c, which is at most the STAR excess at a. The maximum of the STAR and TRI excesses is unchanged.

**E2. Bases.** A *base* in dimension d is a reduced tuple t with all parts ≤ d and Φ(d,t) true, such that Φ(d,·) is false for every tuple obtained by deleting one vertex. `find_bases(d)` returns exactly the set of bases. It filters a candidate list by this definition, so we must show that every base t is a candidate. Let t′ be t minus a vertex of the largest part.

- *(i) N ≥ d+3.* If N = d+2 then m = 1 and ΣC(nᵢ,2) ≤ 1. With parts ≥ 2 this forces k = 1, which fails Maxwell. Also k ≥ 2.
- *(ii) If n₁ ≥ 3,* t′ is reduced (N′ ≥ d+2). Since Φ(d,t′) is false, either t′ ∈ V(d), or t′ has negative surplus. In the first case t is a violator with one vertex added to some part, and the code adds one vertex to every part of every violator.

- *(iii) If n₁ = 2,* t = (2ᵏ) and t′ = (2^{k−1},1), which cones to (2^{k−1}) in dimension d−1 with the same surplus. Its size is N−2 ≥ (d−1)+2. For d ≥ 3 this is reduced, so either it is in V(d−1), and t is that violator plus a part 2, which the code adds; or t′ has negative surplus. For d = 2 we have k ≥ 3, the reduced graph is connected, Φ(2,t′) is true, and t is not a base.

- *(iv) Negative surplus of t′.* Deletion removes N−n₁ edges and lowers the target by d, so s(t′) = s(t)−(N−n₁−d). Hence **0 ≤ s(t) ≤ N−n₁−d−1 ≤ m**, i.e. D(m)−m ≤ ΣC(nᵢ,2) ≤ D(m). These are the values `lo` and `hi` in `near_critical()`.

- *(v) The bound N ≤ 4d+4.* Let N′ = N−1. As all parts are ≤ d, 2ΣC(n′ᵢ,2) ≤ N′(d−1). Negative surplus means 2ΣC(n′ᵢ,2) > (N′−d)(N′−d−1). Put h(x) = (x−d)(x−d−1) − x(d−1). Then h(4d+4) = 5d²+21d+16 > 0 and h′(x) = 2x−3d > 0 for x ≥ 4d+4. So N′ ≤ 4d+3.

- *(vi) Pruning.* The recursion adds parts in non-increasing order. It abandons a branch when the running sum c exceeds `hi`, which is safe because c only grows. Suppose the next part is x and `rem` vertices remain. All later parts are ≤ x, and by convexity of C(·,2) they add at most ⌊rem/x⌋·C(x,2) + C(rem mod x, 2). This bound is non-decreasing in x.

  So once c plus the bound is below `lo`, the same holds for all smaller x, and leaving the loop is correct.

**E3. Consequence.** Every reduced t with all parts ≤ d and Φ(d,t) true is a base or has a one-vertex deletion t′ with Φ(d,t′) true. The verifier checks that the listed bases equal the output of `find_bases(d)` in both directions: none is missing and none is non-minimal.

**E4. The producer's loops** (`classify_multipartite_rigidity.py`) are organised differently.

- *STAR violators.* Fix the centre c and p = m−c ≥ 0; the other parts sum to p+d+1. A contributing part p+g has D(g) > p+g. Since D(g)−g = C(g,2) is non-decreasing for g ≥ 0, the largest other part p+x also satisfies D(x) > p+x, with x ≤ d+1. So x is at least the smallest such g, and p < C(d+1,2), which lies inside the loop bound D(d+1).

  For fixed p and other parts, STAR is violated iff c < w = Σmax(0, D(nⱼ−p)−nⱼ). Maxwell reads (p+1)c ≥ ΣC(nⱼ,2)−D(p). These are the two ends of the loop over c.

- *Remaining violators.* If TRI fails but STAR holds, then by (viii) all three z in the triple are ≥ 1. So the largest part of the triple plus the parts outside it is at most d, which bounds that loop.
- *`tight()`* uses the sharper bound s < N−n₁−d ≤ N−d−2 and the pruning of E2(vi).

### Theorem 3 (classification, 2 ≤ d ≤ 16; computer-assisted)

*Let 2 ≤ d ≤ 16 and let K be reduced (all parts ≥ 2, N ≥ d+2). Then K is d-rigid iff Maxwell, STAR and TRI hold. For a tuple with singletons, first apply the singleton reduction of §0.*

*Proof.* Necessity is Theorem 2 in reduced form. For sufficiency, use induction on (d, N, k) in lexicographic order. If some part is ≥ d+1, then (F) gives q = N−n₁ ≥ d+1 and Theorem 1 applies. If all parts are ≤ d and t is not a base, then by E3 a one-vertex deletion satisfies Φ. That deletion is rigid by induction (after coning if it has a singleton), and the deletion lemma applies.

This leaves the 1110 bases for d ≤ 16. Of these, 99 reduce by merging (same d and N, smaller k), 834 by contraction (smaller d), and 177 are certified by a full-rank primal rigidity matrix modulo both 2⁶¹−1 and 2³¹−1. Full rank modulo a prime gives a nonzero integer minor, so it proves full rank over ℚ. ∎

A corollary of the same enumeration: for d ≤ 16 and N ≥ d+2, if all parts are ≤ 6, K is d-rigid iff Maxwell holds. No violator for d ≤ 16 has n₁ ≤ 6, and coning preserves both m and the surplus.

### Theorem 4 (wedge stresses, valid at every placement over its own field)

*Let F be a field with F ⊆ ℝ. Let p_v ∈ Fᵈ be any placement with coordinates in F, let p̂_v = (p_v,1), and choose wᵢ ∈ F² for each part. Define*

Λ_F = { λ ∈ Fᴺ : Σᵢ wᵢ ⊗ Σ_{v∈Vᵢ} λ_v p̂_v = 0 }.

*Then dim_F Λ_F ≥ N−2d−2. For λ, μ ∈ Λ_F, the numbers*

Ω_uv = det(wᵢ,wⱼ)(λ_u μ_v − μ_u λ_v), u ∈ Vᵢ, v ∈ Vⱼ,

*lie in F and form a self-stress of K at p.*

*Proof.* The defining condition is a homogeneous system of 2(d+1) linear equations in N unknowns with coefficients in F, which gives the dimension bound over F. Both determinant factors change sign when u and v are exchanged, so Ω is symmetric. It vanishes inside parts because det(wᵢ,wᵢ) = 0. For u ∈ Vᵢ,

Σ_v Ω_uv p̂_v = λ_u·det(wᵢ, Σⱼ wⱼ⊗Σ_{v∈Vⱼ} μ_v p̂_v) − μ_u·det(wᵢ, Σⱼ wⱼ⊗Σ_{v∈Vⱼ} λ_v p̂_v) = 0,

where det(wᵢ,·) acts on the F² factor. The last coordinate says that Σ_v Ω_uv = 0. The others then say that Σ_v Ω_uv(p_v−p_u) = 0. ∎

**The field matters.** One may take F = ℝ for any real placement, F = ℚ for a rational placement, or F = ℚ(coordinates of p and w). If F ⊆ F′ then dim_{F′} Λ_{F′} = dim_F Λ_F, because the rank of a matrix does not change under field extension. The bound is *false* for rational λ at a general real placement.

If the wᵢ = (1,tᵢ) are rational and the first coordinates of the points are linearly independent over ℚ, then one of the equations reads Σ_v λ_v p_{v,1} = 0. This forces λ = 0 over ℚ, even when N−2d−2 > 0.

**How many stresses one choice of directions gives.** For a fixed w, the map λ∧μ ↦ Ω is linear on Λ²(Λ_F). So one choice gives a space of dimension at most C(dim Λ_F, 2). When dim Λ_F = 2 this is at most one stress up to scale.

**Exactly two directions.** Suppose every wᵢ is a nonzero multiple of e or of f, with e, f independent. Let A and B be the corresponding sets of parts, both nonempty. For X ∈ {A,B} let Λ_X be the space of affine dependencies (λ_v)_{v∈X} with Σλ_v p̂_v = 0.
- After rescaling λ on each part (wᵢ = cᵢe or cᵢf, λ_v → cᵢλ_v), the system splits: Λ_F = Λ_A ⊕ Λ_B.

- With λ = (α,β) and μ = (α′,β′), on A×B we get **Ω = det(e,f)·(α⊗β′ − α′⊗β)**.
- So a two-direction wedge is an element of the Bolker-Roth space Λ_A⊗Λ_B, namely a *difference of two* pure tensors. It need not be a single split stress α⊗β. The elements of Λ_A⊗Λ_B of tensor rank ≤ 2 are exactly the wedges, and those of rank ≤ 1 are the split stresses α⊗β.

- The wedges together span all of Λ_A⊗Λ_B (take β = 0 and α′ = 0). Its dimension at a generic placement is max(0,|A|−d−1)·max(0,|B|−d−1), where |·| counts vertices.
- If all wᵢ are proportional, then Ω = 0.

**Three or more directions.** Let Split be the sum of Λ_A⊗Λ_B over all bipartitions A|B of the parts. Three or more directions *can* give stresses outside Split but do not have to:
- If Split = 0, every nonzero wedge stress is non-split. At a generic placement, Split = 0 iff every bipartition has a side with at most d+1 vertices.

- If Split is the whole stress space, every wedge stress lies in it, whatever the directions. **This happens for K_{10,6,4} in ℝ⁸**: its stress space is one-dimensional and is spanned by the split stress of 10 | 6+4.

Exact results over ℚ at an integer placement. The verifier also checks that this placement attains the generic rank, so its stress space has the generic dimension:

| graph | d | dim Λ | choices of w | span of the wedges | all self-stresses | dim Split | conclusion |
|---|---|---|---|---|---|---|---|
| K_{10,6,4} | 8 | 2 | 1 | 1 | 1 | 1 | all wedges split |
| K_{12,6,5} | 9 | 3 | 1 | 2 | 2 | 2 | all wedges split |
| K_{11,7,6} | 10 | 2 | 1 | 1 | 1 | 0 | no split stress |
| K_{13,8,5} | 10 | 4 | 1 | 5 | 5 | 4 | some wedges not split |
| K_{13,7,7} | 11 | 3 | 1 | 3 | 3 | 2 | some wedges not split |
| K_{11,10,9} | 13 | 2 | 1 | 1 | 1 | 0 | no split stress |
| K_{13,10,8} | 13 | 3 | 1 | 3 | 3 | 0 | no split stress |
| K_{17,7,4,4} | 13 | 4 | 2 | 3 | 3 | 3 | all wedges split |
| K_{17,8,6,5} | 16 | 2 | 2 | 2 | 2 | 0 | no split stress |

For K_{17,8,6,5} each choice of directions contributes exactly one stress. Two different choices are needed to span the two-dimensional stress space.

## 4. Split-Q and its relation to STAR

- **Dimension (known: Bolker-Roth, Thm 1).** For a split A|B with sizes a, b, the stresses supported on K_{a,b} contain a space of dimension F = max(0,a−d−1)·max(0,b−d−1). Generically the full dimension is F + max(0, a+b−C(d+2,2)) when a, b ≥ d+1.

- **Criterion (equivalent to the row count in Sun-Ye, Prop. 5.3).** K is flexible if F > s. For a, b ≥ d+2 this is equivalent to **N + e(A) + e(B) < C(d+2,2)**, where e(·) counts edges inside a side.

### Proposition 5 (gap between STAR and Split-Q, with the truncated D)

*Let N ≥ d+2, let i be any part and split Vᵢ | rest. Put p = m−nᵢ (any sign), c = nᵢ−d−1, F = max(0,c)·max(0,p), and*

G = Σ_{j≠i} (D(nⱼ−p) − nⱼ) − nᵢ,

*the STAR expression with the truncated D but without the outer max(0,·). Then:*

**(a)** G − (F−s) = (k−2)·p(p−1)/2 − Σ_{j≠i} D(p−nⱼ−1) + (cp − max(0,c)·max(0,p)).

*The last bracket is 0 when c, p ≥ 0. When p ≥ 0 (i.e. nᵢ ≤ m) it equals −p·max(0, d+1−nᵢ). So for nᵢ ≥ d+1 and nᵢ ≤ m:*

**G − (F−s) = (k−2)·C(p,2)₊ − Σ_{j≠i} C(p−nⱼ,2)₊.**

**(b)** *If nᵢ ≥ d+1, p ≥ 0 and k ≥ 2, this gap is ≥ 0. It is 0 iff p ≤ 1 or k = 2.*

**(c)** *Let nᵢ ≥ d+1 and p ≥ 0. For a nonempty set J of other parts, the sub-family {i}∪J in dimension d_J = d − (number of omitted vertices) has the same m and p; let G_J, F_J, s_J be its values. If some part contributes to STAR at i, the STAR excess at i is max_J G_J. If d_J ≥ 1 then F_J − s_J ≤ G_J, with equality when p ≤ 1.

So STAR at i implies F_J ≤ s_J for every split Vᵢ | V_J with d_J ≥ 1. For p ≤ 1 the converse also holds.*

*Proof.* (a) Let T(x) = x(x+1)/2 for all integers. Then D(x) = T(x) − D(−x−1): for x ≥ −1 the correction is 0, and for x ≤ −2 it equals T(−x−1) = T(x). Next, T(nⱼ−p) = C(nⱼ,2) + nⱼ − pnⱼ + p(p−1)/2. With q = N−nᵢ = p+d+1, summing over j ≠ i gives

G = ΣC(nⱼ,2) − pq + (k−1)p(p−1)/2 − nᵢ − Σ D(p−nⱼ−1).

On the other hand m = nᵢ+p gives s = (p+1)nᵢ + T(p) − ΣC(nⱼ,2), and c = nᵢ−q+p. So cp − s = ΣC(nⱼ,2) − pq − nᵢ + p(p−1)/2. Subtract and use F = max(0,c)max(0,p).

(b) Put f(x) = C(p−x,2)₊ for integers x ≥ 0; this is convex and non-increasing. For p ≤ 1 all terms vanish. If k = 2, the only other part has q = p+d+1 > p vertices, so f(q) = 0 and the gap is 0. Convexity gives f(x)+f(y) ≤ f(0)+f(x+y). For p ≥ 2 and x, y ≥ 1 this is strict, because the first decrement f(0)−f(1) = p−1 is strictly larger than every later one.

Applying it k−2 times gives Σ_{j≠i} f(nⱼ) ≤ (k−2)f(0) + f(q) = (k−2)C(p,2)₊, strictly if k ≥ 3 and p ≥ 2.

(c) Omitting vertices lowers N and d equally, so m and p stay the same. The STAR excess keeps exactly the positive terms, so it is the maximum of the G_J. If d_J ≥ 1, part (b) applies to the sub-family, since nᵢ ≥ d+1 ≥ d_J+1. For the converse, a contributing j has g = nⱼ−p with D(g) > p+g, so g ≥ 2. Then the set J of contributors has at least p+2 vertices, and d_J = |V_J|−p−1 ≥ 1.

If p ≤ 1 and STAR fails at i, then F_J − s_J = G_J > 0. ∎

*Remarks.*
- Some F_J may be 0. Then "F_J > s_J" says that the sub-family itself fails Maxwell. For p = 0 this is always the case.
- The correction term is needed. For **K_{18,11,8,2} in ℝ¹⁶** we have p = 4, s = 16 and F = 4. The STAR expression is G = 17+2−2−18 = −1 and F−s = −12. The gap is 11 = 2·C(4,2) − C(2,2), not 12.
- For K_{11,7,6} in ℝ¹⁰, p = 2 and the gap is 1: F−s = 0, but the STAR excess is 1.

### All exceptions with n₁ ≥ d+1, in every dimension

Take p ≥ 0 and n₂,…,n_k ≥ 2. Set d = Σ_{j≥2} nⱼ − p − 1 and wⱼ = D(nⱼ−p) − nⱼ. The exceptions are exactly the n₁ ≥ d+1 with

max(maxⱼ wⱼ, ⌈(ΣC(nⱼ,2) − D(p))/(p+1)⌉) ≤ n₁ < Σ max(0,wⱼ), and then s = (p+1)n₁ + D(p) − ΣC(nⱼ,2).

The lower bounds are P for the pairs (1,j) and Maxwell; the upper bound is Theorem 1. P for a pair i, j ≥ 2 is automatic, because nᵢ+nⱼ ≤ q = p+d+1 ≤ p+n₁ = m gives z_ij ≤ 0.

### Minimal dimension for each surplus

Entries are exact because the classification of reduced tuples is complete through d = 16. ">16" means there is none with d ≤ 16. I found no simple closed form: the attainable surpluses in a fixed dimension have gaps.

| s | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| k=3 | 8 | 10 | 9 | 10 | 9 | 10 | 10 | 10 | 11 | 10 | 12 | 11 | 12 | 11 | 11 | 11 | 13 |
| k=4 | 12 | 11 | 12 | 11 | 12 | 12 | 12 | 13 | 12 | 14 | 13 | 14 | 13 | 13 | 13 | 15 | 14 |
| k≥5 | 13 | 14 | 13 | 14 | 14 | 14 | 15 | 14 | 16 | 15 | 16 | 15 | 15 | 15 | >16 | 16 | 16 |

Over all surpluses the first exceptions with k = 3, 4, 5, 6 parts are at d = 8, 11, 13, 15. For k = 7 it is d = 17: none exists for d ≤ 16, and K_{15,7,4,2,2,2,2} is one in ℝ¹⁷ (rank 424 of 425).

### Proposition 6 (exceptions with arbitrarily many parts)

**(a) 2-part extension.** *If t is an exception in dimension d with surplus s ≥ 1, then t ∪ {2} is an exception in dimension d+2 with surplus s−1, and its deficit is at least that of t.*

*Proof.* Write t′ = t ∪ {2}, N′ = N+2, d′ = d+2. Then m′ = N′−d′−1 = m, so every old z_ij = nᵢ+nⱼ−m is unchanged. ΣC(nᵢ,2) rises by C(2,2) = 1, so s′ = D(m′) − ΣC(n′ᵢ,2) = s−1 ≥ 0 and Maxwell still holds. All parts of t are ≤ m by the size fact (F), so for a pair (i, new), z = nᵢ+2−m ≤ 2 and D(z) ≤ D(2) = 3 ≤ nᵢ+2; pairs among old parts are unchanged. So t′ is reduced and passes Maxwell and P.

Flexibility is now proved unconditionally, in the setup of §3, without assuming that t violates STAR or TRI (which for unrestricted d is the open sufficiency conjecture). Let D₀ = dim Dep_t(K) at a generic Gale matrix K of t; the generic rank of t is dN − C(d+1,2) − D₀, so the flexibility of t gives D₀ ≥ 1.

The map K ↦ dim Dep_t(K) is the kernel dimension of the linear map Ω ↦ KᵀΩK, hence upper semi-continuous and integer-valued in K, and it equals D₀ on the dense open set of generic matrices; therefore dim Dep_t(K) ≥ D₀ for **every** N×m matrix K: a smaller value would persist on an open neighbourhood and meet the generic set.

Now take a generic Gale matrix K′ of t′ in dimension d+2 (m′ = m, so K′ is (N+2)×m; row scaling does not change dim Dep) and write K′ = [K; a; b] with K its first N rows. Every Ω ∈ Dep_t(K) extends by zero on the two new vertices to Ω′ = Ω ⊕ 0₂, which is symmetric with zero diagonal, supported on the same-part pairs of t′, and satisfies K′ᵀΩ′K′ = KᵀΩK = 0.

The extension Ω ↦ Ω′ is injective, so dim Dep_{t′}(K′) ≥ dim Dep_t(K) ≥ D₀ ≥ 1. Since K′ is generic, the generic rank of t′ is d′N′ − C(d′+1,2) − dim Dep_{t′}(K′) ≤ d′N′ − C(d′+1,2) − 1: t′ is flexible, with deficit dim Dep_{t′}(K′) ≥ D₀, at least the deficit of t. ∎

Each extension costs one unit of surplus, so arbitrarily many parts need starting exceptions of unbounded surplus.

**(b) Unbounded surplus.** *For t ≥ 6, K_{t(t−3)−1, t, t} is an exception in dimension d = 2t−2 with surplus t²−5t−1. Its rank is exactly one below the target.*

*Proof.* Here q = 2t = d+2, so p = 1. Also n₁ = t²−3t−1 ≥ 2t−1 = d+1, because t²−5t ≥ 0. Theorem 1 applies with w₂ = w₃ = D(t−1)−t = t(t−3)/2, and the deficit is t(t−3) − n₁ = 1. P for (1,j) reads t(t−3)/2 ≤ t(t−3)−1, which holds; the pair (2,3) has z ≤ 0. The surplus is 2n₁+D(1)−2C(t,2) = t²−5t−1 ≥ 5. ∎

**(c) Every number of parts.** *For every k ≥ 3, the graph with parts k²+3k−1, k+3, k+3 and k−3 parts of size 2 is an exception in ℝ^{4k−2}. It has surplus k²−4, and its rank is exactly one below the target.*

*Proof.* Take t = k+3 ≥ 6 in (b): the dimension is 2k+4 and the surplus is k²+k−7. Since k²+k−7 ≥ k−3 for k ≥ 2, (a) can be applied k−3 times. This gives dimension 2k+4+2(k−3) = 4k−2 and surplus k²+k−7−(k−3) = k²−4. For the exact deficit use Theorem 1 directly. We have n₁ = k²+3k−1 ≥ 4k−1 = d+1 and q = 2(k+3)+2(k−3) = 4k, so p = 1. A part of size 2 contributes max(0, D(1)−2) = 0, and the deficit is k(k+3) − n₁ = 1. ∎

For k = 3, 4, 5 these are K_{17,6,6} in ℝ¹⁰ (234 of 235), K_{27,7,7,2} in ℝ¹⁴ (496 of 497) and K_{39,8,8,2,2} in ℝ¹⁸ (890 of 891). The primal rigidity matrix confirms all three.

## 5. Exceptions, and which tests catch them

This section is about reduced tuples only (all parts ≥ 2, N ≥ d+2, singletons removed by coning).

Format: `parts: generic rank / target`. All 170 ranks for d ≤ 13 are exact ranks over ℚ of the primal rigidity matrix at an integer placement, and they equal the generic rank by Theorem 2. Surpluses and deficits for d ≤ 16 are in `multipartite_rigidity_data.json`.

**d = 8** (1)

`10-6-4: 123/124`

**d = 9** (4)

`12-6-5: 160/162 · 13-6-5: 170/171 · 14-7-4: 178/180 · 15-7-4: 188/189`

**d = 10** (11)

`11-7-6: 184/185 · 13-8-5: 204/205 · 15-6-6: 212/215 · 15-7-5: 211/215 · 16-6-6: 223/225 · 16-7-5: 222/225 · 17-6-6: 234/235 · 17-7-5: 233/235 · 18-7-5: 244/245 · 20-8-4: 263/265 · 21-8-4: 274/275`

**d = 11** (22)

`13-6-5-2: 219/220 · 13-7-7: 228/231 · 14-7-4-2: 229/231 · 14-7-7: 240/242 · 14-8-6: 239/242 · 15-7-4-2: 241/242 · 15-7-7: 252/253 · 15-8-6: 251/253 · 16-8-6: 263/264 · 18-7-6: 270/275 · 19-7-6: 282/286 · 19-9-5: 296/297 · 20-7-6: 294/297 · 20-8-5: 292/297 · 21-7-6: 306/308 · 21-8-5: 304/308 · 22-7-6: 318/319 · 22-8-5: 316/319 · 23-8-5: 328/330 · 24-8-5: 340/341 · 27-9-4: 372/374 · 28-9-4: 384/385`

**d = 12** (45)

`13-8-5-2: 257/258 · 13-8-8: 269/270 · 13-9-7: 268/270 · 14-9-7: 281/282 · 15-6-6-2: 267/270 · 15-7-4-3: 269/270 · 16-6-6-2: 280/282 · 16-7-5-2: 279/282 · 16-8-7: 289/294 · 17-6-6-2: 293/294 · 17-7-5-2: 292/294 · 17-8-7: 302/306 · 18-7-5-2: 305/306 · 18-8-7: 315/318 · 19-8-7: 328/330 · 19-9-6: 326/330 · 20-8-4-2: 328/330 · 20-8-7: 341/342 · 20-9-6: 339/342 · 21-7-7: 335/342 · 21-8-4-2: 341/342 ·`

`21-8-6: 334/342 · 21-9-6: 352/354 · 22-7-7: 348/354 · 22-8-6: 347/354 · 22-9-6: 365/366 · 23-7-7: 361/366 · 23-8-6: 360/366 · 24-7-7: 374/378 · 24-8-6: 373/378 · 25-7-7: 387/390 · 25-8-6: 386/390 · 26-7-7: 400/402 · 26-8-6: 399/402 · 26-10-5: 413/414 · 27-7-7: 413/414 · 27-8-6: 412/414 · 27-9-5: 409/414 · 28-8-6: 425/426 · 28-9-5: 422/426 · 29-9-5: 435/438 · 30-9-5: 448/450 · 31-9-5: 461/462 ·`

`35-10-4: 508/510 · 36-10-4: 521/522`

**d = 13** (87)

`11-10-9: 298/299 · 13-6-5-2-2: 272/273 · 13-8-5-3: 285/286 · 13-10-8: 311/312 · 14-7-4-2-2: 284/286 · 14-7-7-2: 297/299 · 14-8-6-2: 296/299 · 15-6-5-4: 298/299 · 15-7-4-2-2: 298/299 · 15-7-7-2: 311/312 · 15-8-6-2: 310/312 · 15-9-8: 321/325 · 16-6-6-3: 310/312 · 16-7-4-4: 310/312 · 16-8-6-2: 324/325 · 16-9-8: 335/338 · 17-6-6-3: 324/325 · 17-7-4-4: 324/325 · 17-7-5-3: 323/325 · 17-9-8: 349/351 ·`

`18-7-5-3: 337/338 · 18-7-6-2: 333/338 · 18-8-8: 343/351 · 18-9-8: 363/364 · 18-10-7: 361/364 · 19-7-6-2: 347/351 · 19-8-8: 357/364 · 19-9-5-2: 363/364 · 19-9-7: 356/364 · 19-10-7: 375/377 · 20-7-6-2: 361/364 · 20-8-4-3: 362/364 · 20-8-5-2: 359/364 · 20-8-8: 371/377 · 20-9-7: 370/377 · 20-10-7: 389/390 · 21-7-6-2: 375/377 · 21-8-4-3: 376/377 · 21-8-5-2: 373/377 · 21-8-8: 385/390 ·`

`21-9-7: 384/390 · 22-7-6-2: 389/390 · 22-8-5-2: 387/390 · 22-8-8: 399/403 · 22-9-7: 398/403 · 23-8-5-2: 401/403 · 23-8-8: 413/416 · 23-9-7: 412/416 · 24-8-5-2: 415/416 · 24-8-7: 406/416 · 24-8-8: 427/429 · 24-9-7: 426/429 · 25-8-7: 420/429 · 25-8-8: 441/442 · 25-9-7: 440/442 · 26-8-7: 434/442 · 26-9-7: 454/455 · 26-10-6: 451/455 · 27-8-7: 448/455 · 27-9-4-2: 453/455 · 27-9-6: 446/455 ·`

`27-10-6: 465/468 · 28-8-7: 462/468 · 28-9-4-2: 467/468 · 28-9-6: 460/468 · 28-10-6: 479/481 · 29-8-7: 476/481 · 29-9-6: 474/481 · 29-10-6: 493/494 · 30-8-7: 490/494 · 30-9-6: 488/494 · 31-8-7: 504/507 · 31-9-6: 502/507 · 32-8-7: 518/520 · 32-9-6: 516/520 · 33-8-7: 532/533 · 33-9-6: 530/533 · 34-9-6: 544/546 · 34-11-5: 558/559 · 35-9-6: 558/559 · 35-10-5: 554/559 · 36-10-5: 568/572 ·`

`37-10-5: 582/585 · 38-10-5: 596/598 · 39-10-5: 610/611 · 44-11-4: 674/676 · 45-11-4: 688/689`

In the next table, "pass" means that the test does not detect the flexibility.

| d | exceptions | pass every whole Split-Q | pass O | pass O + Split-Q | pass O + sub-family splits |
|---|---|---|---|---|---|
| 8 | 1 | 0 | 0 | 0 | 0 |
| 9 | 4 | 0 | 0 | 0 | 0 |
| 10 | 11 | 2: K_{11,7,6}, K_{13,8,5} | 0 | 0 | 0 |
| 11 | 22 | 5 | 0 | 0 | 0 |
| 12 | 45 | 10 | 0 | 0 | 0 |
| 13 | 87 | 25 | 3: K_{15,6,5,4}, K_{16,7,4,4}, K_{17,7,4,4} | 0 | 0 |
| 14 | 157 | 47 | 8 | 0 | 0 |
| 15 | 256 | 88 | 14 | **1: K_{17,7,4,4,2}** | 0 |
| 16 | 432 | 151 | 32 | **6** | **2: K_{17,8,6,5}, K_{20,9,5,5}** |

The six at d = 16 are K_{17,8,6,5}, K_{18,6,5,5,2}, K_{19,6,6,4,2}, K_{20,7,5,4,2}, K_{20,9,5,5} and K_{23,8,4,4,2}.

**Why K_{17,8,6,5} is flexible in ℝ¹⁶.** N = 36, m = 19, p = 2 and s = 1. The contributions are w = D(6)−8 = 13, D(4)−6 = 4 and D(3)−5 = 1. Their sum is 18 > 17 = n₁, so Theorem 1 gives deficit exactly 1. Any two contributions sum to at most 17, and every other centre and every triple also passes, so O passes. Every split has F = 0, because N−2d−2 = 2 would need an 18|18 split and none exists.

Its two-dimensional stress space is spanned by two wedge stresses that come from two different choices of directions; one choice gives only one of them. This is checked exactly over ℚ.

**K_{11,10,9} and K_{13,10,8} (d = 13)** are the first exceptions that violate TRI but not STAR. Both have all parts ≤ d, so Theorem 1 does not apply to them; O catches both.

## 6. Open part

**Conjecture C.** For every d ≥ 17, if all parts are between 2 and d and N ≥ d+2, then Maxwell + STAR + TRI implies d-rigidity.

With Theorems 1-3 this would settle the problem completely. For d ≤ 16 the statement is part of Theorem 3. For d = 17-20 the producer finds no failure (3056 bases; 358 of them needed a rank computation, modulo one prime), but nothing independent has re-checked those dimensions as a whole. This is evidence, not proof. The case of all parts ≤ 2 is known (Haslegrave-Michaeli-Nixon 2026).

## 7. Novelty accounting

N0 means known in the literature. N1_provisional means that I found no earlier source but do not claim priority.

| Item | Tag | Note |
|---|---|---|
| Split stresses, F = (a−d−1)(b−d−1) | N0 | Bolker-Roth 1980, Thm 1 |
| Split-Q row count | N0 | Sun-Ye, Prop. 5.3 |
| Gale identity, coning, 0-extension, merging | N0 | Connelly-Whiteley; Raymond |
| Dimension counts for quadrics through generic subspaces | N0 | general theory in Carlini-Catalisano-Geramita, Thm 4.2; the proofs above use only the direct linear algebra shown |
| All parts ≤ 2 | N0 | Haslegrave-Michaeli-Nixon, [arXiv 2609.05058](https://arxiv.org/abs/2609.05058), Thm 1.4 |
| K_{10,6,4}, the d = 9 list, K_{17,7,4,4} | earlier unpublished work of the same project | |
| Theorem 1 (exact rank when a part is ≥ d+1) | N1_provisional | all d, all k |
| STAR and TRI as a multipartite criterion | N1_provisional | may overlap an unpublished argument, announced by others, based on the Carlini-Catalisano-Geramita theorem |
| Contraction lemma | N1_provisional, elementary | probably folklore |
| Theorem 3, exception lists, minimal-dimension table | N1_provisional | computer-assisted, d ≤ 16 |
| Wedge stresses for multipartite graphs (Thm 4) | N1_provisional | the quadrics are 2×2 minors, which are classical |
| Gap identity (Prop. 5), families (Prop. 6) | N1_provisional, elementary | |
| O + Split-Q complete for d ≤ 14; failures at d = 15 and 16 (reduced tuples) | N1_provisional | |

The literature check was limited to a few searches and the papers named above. It turned up no multipartite classification, which does not establish priority. The unpublished argument was not available to compare.

## 8. Verification

| File | Role |
|---|---|
| `classify_multipartite_rigidity.py` | producer; Gale-matrix oracle mod 2⁶¹−1; writes `multipartite_rigidity_data.json` |
| `verify_multipartite_rigidity.py` | independent verifier, no shared code; primal rigidity-matrix oracle |
| `mutate_multipartite_rigidity.py` | mutation suite |
| `run_r4.py` | three-mode parity runner; `--check` compares the record with the files on disk |

**Verifier: 15,955 checks, 0 failures.** It covers:

- **Input validation (load time, before any normalization):** the dataset is rejected unless its top-level keys are exactly `dims`, `sealed_dmax` (= 16) and `extended_dmax` (= 20); every dimension `2..20` has exactly the keys `bases`, `exceptions`, `violators`; every base and exception record has exactly 3 fields (an extra certificate field is rejected);

  all parts, counts, surpluses, deficits and certificate indices are genuine Python `int`s (booleans, floats, strings and null are rejected even when `==` would hold), and duplicate JSON keys or duplicate records are rejected. Violator and exception counts must equal the sealed constants.

- **Windows (S1):** brute force over every reduced tuple with s ≥ 0 and N < C(d+2,2) (N ≤ 6 for d = 2), for d ≤ 10 (2,009,875 tuples at d = 10). The violators found equal the structured enumeration, and every other tuple has a deletion predecessor, is a listed base, or has a part ≥ d+1. For d = 11-16 only the window sizes are computed, from a generating function. This is a cross-check;

  the completeness proof is Lemma E.

- **Bases (S3, S4):** the listed bases equal the recomputed set of minimal bases for d ≤ 16, in both directions. Every merge and contraction certificate is checked. Indices must be distinct genuine integers in [0,k), so negative, out-of-range, boolean and non-integer indices are rejected. All 177 rank witnesses are checked with two placements and two primes.

- **Exceptions (S5):** exact rational primal rank for all 170 with d ≤ 13 and for the 7 graphs that pass O + Split-Q at d = 15, 16. For d ≤ 13 there are two further placements, mod p₁ and mod p₂. The other d = 14-16 exceptions have a primal rank mod p₂ only. That rank is a lower bound and Theorem 2 gives the matching upper bound, so the generic rank is exact.

  The lists and counts of tuples that escape O, whole splits and sub-family splits are fixed constants for every d from 8 to 16 (the standalone whole-split lists are pinned entry by entry, not only counted), and Lemma O is checked on every exception. Rank comparisons are mandatory:

  in full-rank mode every expected rational, p₁ and p₂ computation must return a genuine int (a `None` or omitted computation fails), and the per-dimension computation counts are pinned (177 exact rational ranks in total at d = 16). The criteria-only mode `--only S5c` runs no rank computation at all and reports that it did not.

- **Rank formulas (S6):** 1439 distinct graphs agree with the primal rank: 1220 for Theorem 1, 33 further bipartite ones, and 186 with q ≤ d. They include cases where the untruncated binomial would give a wrong rank.

- **Wedge stresses (S7):** exact equilibrium over ℚ for nine graphs. The span must equal both the stated value and the full stress dimension. The dimension of every Λ_A⊗Λ_B, of Split, and of wedges and Split together is also checked.

  The exact ordered list of the nine case identifiers (including K_{17,8,6,5} and K_{10,6,4}), their strict uniqueness, and the direction-assignment count of each graph are pinned independently of the case table, so a deleted, duplicated or substituted case fails.

- **Tables and families (S8, S9):** the full minimal-dimension table, the 2-part extension, the families of Proposition 6 up to 40 parts, and digests of the exception and certificate tables for every d. Every family member (in or out of the sealed range) is verified genuinely (Maxwell, P, STAR, and Theorem 1 giving deficit exactly one);

  the members inside the sealed range are pinned and checked against the exception table, and the CLI rejects unknown options, unknown `--only` sections, out-of-range `--dmax` and any run that executes zero checks.

- **Gap identity (S10):** Proposition 5(a) at every centre, and (b) and (c) wherever their hypotheses hold. The range is all tuples with parts ≥ 1 for d ≤ 8 (N ≤ 20 if d ≤ 4, N ≤ 18 otherwise) and all violators for d ≤ 16. At d = 16 this is 156,825 centres, of which exactly 50,447 have a nonzero truncation correction (the centre itself is never counted), including 4,174 at dimension 2;

  the per-dimension centre and correction counts are pinned, and `--only S10 --dmax 2` runs the small-dimension diagnostic cleanly.

- **Scope (S11):** for 568 tuples with singletons allowed, the criterion after coning equals the primal rank, and STAR and TRI are necessary under nᵢ ≤ m. The unreduced failures at d = 14 are confirmed.

**Extra cross-check, not sealed:** `scan.cpp`, a separate C++ brute-force scan, went through every window tuple for d = 8-13. It reproduced the violator counts (191, 383, 715, 1268, 2183, 3628) and the exception counts (1, 4, 11, 22, 45, 87).

**Mutation suite: 168 mutants, 168 killed, 0 survivors, 0 crashes.** A kill needs exit code 1 and a printed FAIL. Development versions of some mutants survived, crashed, timed out or did not apply. Some of those were equivalent to the original because a loop bound is not tight. I replaced or retargeted them, or made the verifier fail cleanly; the kill rule was not changed.

The suite covers every guard of this revision: extra certificate fields, boolean/float/null record values, altered sealed metadata, deleted or duplicated wedge cases, omitted rank computations, substituted whole-split list entries, raw integer true division, unknown CLI options and sections, out-of-range dimensions, and empty runs.

**Hygiene:** the syntax-tree scan inside the verifier finds no `assert`, no float literal and no raw true division in the four scripts (the only permitted `/` is an exact `Fraction(...)/Fraction(...)`), and `R4_PARITY.json` holds the SHA-256 of every input file, hashed before the runs and compared after each one.

### Reproduce

```sh
python3 -I -B classify_multipartite_rigidity.py     # rewrites multipartite_rigidity_data.json (byte-identical)
python3 -I -B verify_multipartite_rigidity.py       # RESULT: PASS
python3 -I -B mutate_multipartite_rigidity.py       # MUTATION: PASS
python3 -I -B run_r4.py              # all three modes for both; writes R4_PARITY.json
python3 -I -B run_r4.py --check      # record against files on disk; runs nothing else
sha256sum -c SHA256SUMS.txt
```

`verify_multipartite_rigidity.py --only S5 --dmax 13` runs a single section, and `verify_multipartite_rigidity.py --only S10 --dmax 2` runs the small-dimension gap diagnostic (4,174 genuine correction cases at d = 2). On a 16-core machine, the verifier takes a few minutes (nearly all of it in S5), and the mutation suite about half a minute.
