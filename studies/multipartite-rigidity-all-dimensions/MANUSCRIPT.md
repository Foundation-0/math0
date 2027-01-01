# Generic d-rigidity of complete multipartite graphs: the rank in every dimension

**Status: claimed.** Written proof, prepared by an AI agent, not formalised in a proof assistant and not reviewed by any human. A second automated pass with a fresh context checked §2–§9 and reported no error and nine minor items (imprecise wording and omitted short steps), all fixed; that is not independent review. The finite computations in §11 are exact controls on the statements; they are not the proof and no infinite statement is inferred from them.

## 0. Summary

Jung and Lew (arXiv:2504.01181, §7) record as open the problem of deciding, for given n_1, …, n_k and d ≥ 2, whether the complete k-partite graph K_{n_1,…,n_k} is generically rigid in ℝ^d when k ≥ 3. Three earlier studies in this repository ([jung-lew-3657](../jung-lew-3657/REPORT.md), [multipartite-d-rigidity](../multipartite-d-rigidity/MANUSCRIPT.md), [jung_lew_rigidity_d16](../jung_lew_rigidity_d16/STUDY_REPORT.md)) settled d ≤ 16, the case of a part of size ≥ d+1, and the case of at most three parts. What they left open is Conjecture C of the second study: sufficiency of the Maxwell, STAR and TRI conditions when d ≥ 17, every part is at most d, and there are four or more parts.

This study proves the conjecture and more: an exact formula for the generic rank of the rigidity matrix of every complete multipartite graph in every dimension (Theorem A). The rank deficiency is the largest of three explicit integer excesses, and after sorting the parts only one star and one triangle have to be evaluated (Corollary C).

The proof has two layers.

- §3, §4, §5, §9 are linear algebra. They reduce the rank to one quantity: the dimension of the kernel of the sum map ⊕ Sym² L_i → Sym² V for generic subspaces L_i. The reduction itself (Lemma S) is the subset-maximum formula of the study jung_lew_rigidity_d16.
- That kernel dimension (Theorem Q) is equivalent to a published theorem of Carlini, Catalisano and Geramita (J. Algebra 362 (2012), Theorem 4.3). §6, §7, §8 give a proof of it that does not rely on the citation, following their strategy with a shorter proof of the key inequality and explicit special configurations.

A reader who accepts the published theorem can skip §6–§8. What is prior and what is new is listed in §10.

## 1. Conventions

- d ≥ 1 is the dimension, n_1, …, n_k ≥ 1 are the part sizes, N = n_1 + … + n_k, and **m = N − d − 1**. E is the edge set of K = K_{n_1,…,n_k}.
- "Rank" is the rank of the rigidity matrix at a generic placement. For N ≥ d+1, K is d-rigid iff the rank equals dN − C(d+1,2).
- **T(x) = x(x+1)/2 for integers x ≥ 1 and T(x) = 0 for x ≤ 0.** The truncation matters. C(n,2) = n(n−1)/2.
- z_ij = n_i + n_j − m and t_abc = n_a + n_b + n_c − 2m.
- Maxwell excess: **μ = Σ_i C(n_i,2) − T(m)**.
- Star excess at centre c: **σ_c = Σ_{j≠c} max(0, T(z_cj) − n_j) − n_c**.
- Triangle excess: **θ_abc = T(z_ab) + T(z_ac) + T(z_bc) − T(t_abc) − n_a − n_b − n_c**.
- **δ = max(0, μ, max_c σ_c, max_{a<b<c} θ_abc)**, with the maxima over all parts and all triples of distinct parts (an empty maximum is omitted).

The numbers μ, σ_c, θ_abc and δ are functions of m and the part sizes only. In Theorems Q and D, Lemma S and Corollary C, and in §4–§9.1 and §9.4, m is a free parameter: the dimension of the ambient space of the vectors, with no reference to d. The relation m = N − d − 1 is used only when these results are applied to rigidity (§3, §9.2, §9.3).

In the notation of the study multipartite-d-rigidity, D = T, the surplus is s = −μ, STAR at i is σ_i ≤ 0 and TRI on a, b, c is θ_abc ≤ 0.

"Generic" always means: on a nonempty Zariski-open set. All matrices below have entries that are polynomials with integer coefficients in the coordinates, so the generic value of a rank is the same over ℚ, ℝ and ℂ. Subspace arguments are carried out over ℂ.

## 2. Statements

**Theorem A (rank).** *Let d ≥ 1 and let K = K_{n_1,…,n_k} have N ≥ d+2 vertices, so m ≥ 1.*

1. *If n_i ≤ m for every i, the generic rank of the rigidity matrix of K in ℝ^d is*

   **dN − C(d+1,2) − δ.**

2. *If n_i > m for some i, the generic rank is |E|.*

*If N ≤ d+1 the generic rank is |E|.*

Part 2 and the last sentence are known (§9.3); part 1 is the result of this study for four or more parts. There is no assumption on k, on d, or that parts have at least two vertices.

**Corollary B (rigidity).** *Let N ≥ d+2.*

1. *If n_i ≤ m for every i, then K is d-rigid iff μ ≤ 0, σ_c ≤ 0 for every part c, and θ_abc ≤ 0 for every triple of parts.*
2. *If n_i > m for some i, then K is d-rigid iff the other parts are exactly d singletons.*

*If N ≤ d+1, K is d-rigid iff it is complete.*

A tuple with all parts ≥ 2 that satisfies Maxwell has all parts ≤ m (size fact (F) of multipartite-d-rigidity). So for reduced tuples Corollary B.1 says: *d-rigid iff Maxwell, STAR and TRI hold*, for every d. This is Conjecture C of that study. Corollary B as a whole needs neither the restriction to reduced tuples nor the coning reduction, and it answers the question of Jung and Lew for all k and all d.

**Corollary C (three inequalities).** *Let n_1 ≥ n_2 ≥ … ≥ n_k and n_1 ≤ m. Then*

**δ = max(0, μ, σ_1, θ_123)**,

*where θ_123 is omitted if k ≤ 2. So K is d-rigid iff*

- *Σ_i C(n_i,2) ≤ T(m),*
- *Σ_{j≥2} max(0, T(n_1+n_j−m) − n_j) ≤ n_1, and*
- *T(z_12) + T(z_13) + T(z_23) − T(t_123) ≤ n_1 + n_2 + n_3.*

**Theorem Q (symmetric squares of generic subspaces).** *Let V = ℂ^m and let L_1, …, L_s ⊆ V be generic subspaces of dimensions m ≥ a_1 ≥ a_2 ≥ … ≥ a_s ≥ 1. Let w be the dimension of the kernel of the sum map ⊕_i Sym² L_i → Sym² V. Then*

**w = max(0, Mx, St, Tr)**,

*where, with z_ij = a_i + a_j − m and t_123 = a_1 + a_2 + a_3 − 2m,*

- *Mx = Σ_i T(a_i) − T(m),*
- *St = Σ_{i≥2} T(z_1i),*
- *Tr = T(z_12) + T(z_13) + T(z_23) − T(t_123) if s ≥ 3 (omitted if s ≤ 2).*

Equivalently, the space of quadrics containing L_1 ∪ … ∪ L_s has dimension q = w − Mx. In this form the statement is Theorem 4.3 of Carlini–Catalisano–Geramita, whose case list is reproduced in §8.5.

**Theorem D (deficiency).** *Let m ≥ 1 and 1 ≤ n_i ≤ m. Take N = Σ n_i generic vectors in ℂ^m, grouped into parts of sizes n_1, …, n_k. The space Dep of linear relations among the products x_u·x_v ∈ Sym² ℂ^m over pairs u ≠ v in the same part has dimension δ.*

### Examples

- **K_{13,12,10,2} in ℝ^17** (all parts ≤ d, four parts; not covered before). N = 37, m = 19, μ = 78+66+45+1−190 = 0. z_12 = 6, z_13 = 4, z_23 = 3, t_123 = −3, so θ_123 = 21+10+6−0−35 = 2, while σ_1 = (21−12) + 0 + 0 − 13 = −4. So δ = 2: the graph has exactly |E| = 476 = 17·37 − 153 edges and rank 474. It passes Maxwell and STAR and is flexible.
- **K_{9,8,8,8} in ℝ^17.** N = 33, m = 15, μ = 36+3·28−120 = 0, σ_1 = 3·max(0, T(2)−8) − 9 < 0, θ_123 = 3+3+1−0−25 < 0. So δ = 0 and the graph is minimally rigid: 408 edges, rank 408.
- **K_{17,8,6,5} in ℝ^16** (known from multipartite-d-rigidity). m = 19, σ_1 = (21−8)+(10−6)+(6−5)−17 = 1, rank 439 of 440.

Both d = 17 ranks are recomputed from the rigidity matrix in block P3 of `verify_primal.py`.

## 3. From the rigidity matrix to symmetric squares

This section recalls the Gale transfer used in the earlier studies, with proof.

Let p = (p_1, …, p_N) be a placement in ℝ^d and R(p) the rigidity matrix: one row per edge uv, with p_u − p_v in the columns of u and p_v − p_u in the columns of v. A row dependency ω ∈ ℝ^E is a self-stress: Σ_{v∼u} ω_uv (p_u − p_v) = 0 for every u. So rank R(p) = |E| − dim Stress(p).

Encode ω as a symmetric N×N matrix Ω with Ω_uv = −ω_uv on edges, Ω_uv = 0 on non-adjacent pairs u ≠ v, and row sums zero. Let P̂ be the N×(d+1) matrix with rows (p_u, 1). Then ω is a self-stress iff ΩP̂ = 0, and Stress(p) is isomorphic to the space of symmetric Ω with ΩP̂ = 0 and Ω_uv = 0 for all u ≠ v in the same part.

Assume P̂ has rank d+1 and let X be an N×m matrix whose columns are a basis of the left kernel of P̂ (a *Gale matrix*), with rows x_u ∈ ℝ^m. A symmetric Ω satisfies ΩP̂ = 0 iff Ω = XSXᵀ for a symmetric m×m matrix S, and S is unique because X has full column rank. (The columns of Ω lie in the column space of X, so Ω = XM; symmetry and a left inverse of X give Ω = XSXᵀ, and X(S−Sᵀ)Xᵀ = 0 forces S = Sᵀ.) Now Ω_uv = x_uᵀ S x_v = ⟨S, x_u·x_v⟩, where x_u·x_v = (x_u x_vᵀ + x_v x_uᵀ)/2 ∈ Sym² ℝ^m and ⟨ , ⟩ is the trace pairing. Hence

Stress(p) ≅ { S : ⟨S, x_u·x_v⟩ = 0 for all u ≠ v in the same part }.

Let Π(X) be the family of the Σ C(n_i,2) vectors x_u·x_v (u ≠ v in the same part) and Dep(X) the space of linear relations among them. Then dim Stress(p) = T(m) − Σ C(n_i,2) + dim Dep(X). Since |E| + Σ C(n_i,2) = C(N,2) and C(N,2) − T(N−d−1) = dN − C(d+1,2),

**rank R(p) = dN − C(d+1,2) − dim Dep(X).** (3.1)

**Lemma G.** *Let N ≥ d+2 and let δ₀ be the minimum of dim Dep(X) over all N×m matrices X; it is attained on a nonempty Zariski-open set. Then the generic rank of the rigidity matrix is dN − C(d+1,2) − δ₀.*

*Proof.* dim Dep(X) is the number of vectors in Π(X) minus their rank, so it is minimal on a nonempty open set. *Upper bound.* A generic p has P̂ of rank d+1, and (3.1) gives rank R(p) ≤ dN − C(d+1,2) − δ₀. *Lower bound.* Take X of rank m with dim Dep(X) = δ₀ such that the left kernel of X, which has dimension d+1 ≥ 1, is contained in no coordinate hyperplane. This excludes only a proper closed set of X: the left kernel lies in {c_u = 0} iff the unit vector e_u lies in the column space of X. Choose c in the left kernel with all coordinates nonzero and put X′ = diag(c)X. The rows of X′ are nonzero multiples of the rows of X, so the vectors of Π(X′) are nonzero multiples of those of Π(X) and dim Dep(X′) = δ₀. Also 1ᵀX′ = cᵀX = 0. Extend the all-ones vector to a basis (q_1, …, q_d, 1) of the left kernel of X′ and let p_u be row u of [q_1 … q_d]. Then P̂ has rank d+1 and X′ is a Gale matrix of p, so rank R(p) = dN − C(d+1,2) − δ₀ by (3.1). ∎

So Theorem A.1 is equivalent to δ₀ = δ, which is Theorem D (the minimum over real and over complex X is the same generic value).

## 4. The subset maximum (Lemma S)

This is the subset-maximum deficiency formula of the study jung_lew_rigidity_d16, stated there for arbitrary part counts. A complete proof is included because everything rests on it.

Fix m ≥ 1 and parts V_1, …, V_k with 1 ≤ n_i ≤ m. For generic X the rows of each part are independent. Let L_i be their span, a_i = n_i = dim L_i, and V = ℂ^m. The products x_u·x_v with u ≤ v in V_i form a basis of Sym² L_i ⊆ Sym² V. Let

Φ : ⊕_i Sym² L_i → Sym² V

be the sum map and W = ker Φ. For J ⊆ {1,…,k} let W_J be the set of elements of W supported on the components in J, w(J) = dim W_J and a(J) = Σ_{i∈J} a_i.

A relation among *all* products (u ≤ v) is an element of W. Dep(X) consists of those in which no square x_u·x_u occurs. Regard s_i ∈ Sym² L_i as a quadratic form on the dual space L_i^∨ and let (ξ_u) be the basis of L_i^∨ dual to (x_u). Then (x_u·x_v)(ξ_t) = ξ_t(x_u)ξ_t(x_v), which is 1 if u = v = t and 0 otherwise. So the coefficient of x_u·x_u in s_i is s_i(ξ_u) and

Dep(X) = { s ∈ W : s_i(ξ_u) = 0 for every i and every u ∈ V_i }. (4.1)

**Lemma 4.1 (evaluation).** *Let M_1, …, M_k be finite-dimensional complex vector spaces, Q_i the space of quadratic forms on M_i, and U ⊆ ⊕_i Q_i a subspace. For J ⊆ {1,…,k} let U_J be the set of elements of U supported on J and u(J) = dim U_J. Let c_1, …, c_k ≥ 0 be integers, c(J) = Σ_{i∈J} c_i, and for points ξ = (ξ_{i,t}), ξ_{i,t} ∈ M_i, 1 ≤ t ≤ c_i, let U(ξ) = { s ∈ U : s_i(ξ_{i,t}) = 0 for all i, t }. Then*

- *(a) dim U(ξ) ≥ max_J (u(J) − c(J)) for every ξ;*
- *(b) equality holds for all ξ in a nonempty Zariski-open set.*

*Proof.* (a) U(ξ) contains U_J ∩ U(ξ), which is cut out of U_J by the c(J) conditions at components in J.

(b) The set of ξ with dim U(ξ) ≤ r is open, so by (a) it suffices to find one ξ with dim U(ξ) ≤ max_J(u(J) − c(J)). We prove by induction on Σ c_i that there is ξ with

for every J simultaneously, the part of U(ξ) supported on J has dimension max over I ⊆ J of (u(I) − c(I)). (4.2)

For c = 0 this holds because u is monotone. Suppose ξ satisfies (4.2) for c, write U′ = U(ξ) and u′(J) = dim U′_J, and add one point η ∈ M_i. For each J ∋ i the projection of U′_J to Q_i is nonzero iff u′(J) > u′(J∖{i}), and then its common zero set in M_i is a proper closed subset. Choose η outside these finitely many proper closed subsets. The new condition s_i(η) = 0 then lowers dim U′_J by exactly one when u′(J) > u′(J∖{i}) and not at all otherwise, and it does nothing for J ∌ i. So the new dimensions are

u″(J) = max(u′(J) − 1, u′(J∖{i})) for i ∈ J, and u″(J) = u′(J) for i ∉ J.

Substituting (4.2): for i ∈ J, u″(J) is the larger of (max over I ⊆ J of u(I) − c(I)) − 1 and (max over I ⊆ J∖{i} of u(I) − c(I)). Subsets I ∌ i contribute u(I) − c(I) through the second term, and subsets I ∋ i contribute u(I) − c(I) − 1 through the first. That is (4.2) for c + e_i. ∎

**Lemma S (subset maximum).** *For generic X, dim Dep(X) = max_{J⊆{1,…,k}} (w(J) − a(J)), where w(J) is the generic value for subspaces of dimensions (a_i)_{i∈J}; J = ∅ contributes 0.*

*Proof.* The generic value w(J) is the minimum over all choices of the subspaces, because w_L(J) = Σ_{i∈J} T(a_i) − rank Φ_J. *Lower bound.* For any X with independent rows in each part, (4.1) and Lemma 4.1(a) with U = W, M_i = L_i^∨, c_i = a_i give dim Dep(X) ≥ max_J (w_L(J) − a(J)) ≥ max_J (w(J) − a(J)). *Upper bound.* Choose subspaces L_i with w_L(J) = w(J) for all J. By Lemma 4.1(b) the tuples of points with dim U(ξ) = max_J (w(J) − a(J)) form a nonempty open set; it meets the nonempty open set of tuples that are bases of the L_i^∨. Taking x_u to be the dual bases gives an X with dim Dep(X) equal to the maximum. Since generic X attains the minimum of dim Dep, the claim follows. ∎

## 5. Lower bounds for w

**Lemma 5.1.** *For subspaces A, B, C of V: Sym² A ∩ Sym² B = Sym²(A∩B), and Sym² A ∩ Sym² B ∩ Sym² C = Sym²(A∩B∩C).*

*Proof.* Take a basis of A∩B, extend it to bases of A and of B; the union is a basis of A+B and its degree-two monomials are a basis of Sym²(A+B). Sym² A and Sym² B are spanned by the monomials in their own basis vectors, and the common monomials are those in the basis of A∩B. The triple statement follows by applying this twice. ∎

For generic subspaces with all a_i ≤ m, dim(L_i ∩ L_j) = max(0, z_ij) and dim(L_a ∩ L_b ∩ L_c) = max(0, t_abc). Indeed a generic subspace of dimension a meets a fixed subspace of dimension r in dimension max(0, r + a − m). Apply this to L_j against L_i, and then to L_c against L_a ∩ L_b: if z_ab ≥ 0 the result is max(0, z_ab + a_c − m) = max(0, t_abc), and if z_ab < 0 both sides are 0 because t_abc ≤ z_ab.

**Lemma 5.2 (lower bounds).** *For generic subspaces of dimensions a_i ≤ m indexed by J:*

- *w(J) ≥ 0 and w(J) ≥ Mx(J) = Σ_{i∈J} T(a_i) − T(m);*
- *for every c ∈ J: w(J) ≥ St_c(J) = Σ_{i∈J, i≠c} T(z_ci);*
- *for distinct a, b, c ∈ J: w(J) ≥ Tr_abc = T(z_ab) + T(z_ac) + T(z_bc) − T(t_abc).*

*Proof.* The first line is a dimension count. For the star, send a family of Y_i ∈ Sym²(L_c ∩ L_i), one for each i ≠ c, to the element with component Y_i at i and −Σ Y_i at c. It lies in W_J and the map is injective. For the triangle, send (X, Y, Z) ∈ Sym²(L_a∩L_b) ⊕ Sym²(L_a∩L_c) ⊕ Sym²(L_b∩L_c) to (X+Y, −X+Z, −Y−Z) in components a, b, c. The image lies in W. The kernel is X = −Y = Z ∈ Sym²(L_a∩L_b∩L_c) by Lemma 5.1, of dimension T(t_abc). ∎

These are the Maxwell, STAR and TRI necessity arguments of Theorem 2 of multipartite-d-rigidity in the present notation.

## 6. Quadrics through subspaces: tools

A quadratic form Q on V vanishes on a subspace L iff it annihilates Sym² L under the natural pairing of quadratic forms with Sym² V (polarisation). So for a configuration L = (L_1, …, L_s),

q(L) := dim { Q : Q vanishes on every L_i } = T(m) − rank Φ, and **w(L) = Mx + q(L).** (6.1)

Both q and w take their minimum at generic configurations. Hence **any one configuration with the prescribed dimensions gives an upper bound for the generic w.**

**Lemma 6.1 (radical).** *If L + L′ = V and Q vanishes on L and on L′, then L ∩ L′ lies in the radical of Q.*

*Proof.* Let B be the bilinear form of Q. For x ∈ L∩L′ and y = ℓ + ℓ′: B(x,ℓ) = 0 because Q vanishes on L, and B(x,ℓ′) = 0 because Q vanishes on L′. ∎

Quadratic forms whose radical contains a subspace R are exactly the pull-backs of quadratic forms on V/R.

**Lemma 6.2 (four subspaces).** *Four generic subspaces of dimension h in ℂ^{2h} lie on no nonzero quadric.*

*Proof.* It suffices to give one configuration. Take P_1 = {(x,0)}, P_2 = {(0,y)}, P_3 = {(x,x)}, P_4 = {(x,Mx)} with M diagonal with distinct entries. Write Q(x,y) = xᵀAx + 2xᵀBy + yᵀCy. Vanishing on P_1 and P_2 gives A = C = 0. Vanishing on P_3 gives B skew. Vanishing on P_4 gives BM skew, so MB = BM (using Bᵀ = −B, Mᵀ = M), so B is diagonal, so B = 0. ∎

**Lemma 6.3 (rank normal form).** *Let B be an a×c matrix of rank b and C a symmetric c×c matrix. The symmetric matrix [[0, B], [Bᵀ, C]] has rank 2b + r, where r is the rank of the quadratic form yᵀCy restricted to ker B ⊆ ℂ^c.*

*Proof.* Apply a congruence by a block-diagonal invertible matrix diag(P, G): row operations on the first a rows together with the same column operations on the first a columns, and likewise on the last c. The zero block stays zero and the matrix keeps its shape. This brings B to [[I_b, 0], [0, 0]], with ker B the span of the last c−b coordinates, and C to [[C_11, C_12], [C_21, C_22]] with C_22 the restricted form. The identity blocks clear C_11, C_12 and C_21 by symmetric operations. What remains has rank 2b + rank C_22. ∎

Let Σ_ρ be the set of quadratic forms on V of rank exactly ρ. It is an irreducible locally closed variety, a single GL(V)-orbit, of dimension T(m) − T(m−ρ). For integers h ≥ 0 and a ≥ 1 put

**γ_h(a) = T(a) − T(a−h)** (with the truncated T).

**Lemma 6.4 (quadrics of rank ρ through one subspace).** *Let 1 ≤ ρ ≤ m, h = ⌈ρ/2⌉, and let L_0 ⊆ V have dimension a. Let Σ_ρ(L_0) be the set of Q ∈ Σ_ρ vanishing on L_0. If a > m − h then Σ_ρ(L_0) is empty. Otherwise dim Σ_ρ(L_0) ≤ dim Σ_ρ − γ_h(a).*

*Proof.* In coordinates with L_0 spanned by the first a basis vectors, Q has matrix [[0, B], [Bᵀ, C]] with B of size a×(m−a). By Lemma 6.3, Σ_ρ(L_0) is the disjoint union over b of the sets S_b where rank B = b and the restriction of C to ker B has rank c = ρ − 2b. S_b is nonempty only if 0 ≤ b ≤ min(a, m−a) and 0 ≤ c ≤ κ, where κ = m − a − b = dim ker B; that is, only if max(0, ρ − (m−a)) ≤ b ≤ min(a, m−a, ⌊ρ/2⌋). The binding requirement is ρ − (m−a) ≤ ⌊ρ/2⌋, which says a ≤ m − h; it implies ρ ≤ 2(m−a), and ρ − (m−a) ≤ a holds because ρ ≤ m. So such b exist iff a ≤ m − h.

The a×(m−a) matrices of rank b form a variety of dimension b(m−b). For fixed B, in coordinates adapted to ker B, the block of C on ker B ranges over symmetric κ×κ matrices of rank c, of dimension T(κ) − T(κ−c), and the other entries of C are free, of dimension T(m−a) − T(κ). So

dim S_b = b(m−b) + T(m−a) − T(m−a+b−ρ),

and a direct expansion gives

dim Σ_ρ − dim S_b = T(a) − T(a−b) + (a−b)(ρ−2b). (6.2)

It remains to see that the right side is at least γ_h(a). Put u = a − b ≥ 0 and g = ⌈c/2⌉, so h = b + g and a − h = u − g. The claim is T(u) − uc ≤ T(u−g) (truncated). If c = 0 both sides are T(u). If c ≥ 1 then c ≥ g ≥ 1 and c ≥ 2g−1. For u ≥ g: T(u) − T(u−g) = gu − g(g−1)/2 ≤ gu ≤ uc. For u < g: u + 1 ≤ g ≤ c, so T(u) = u(u+1)/2 ≤ uc. ∎

**Lemma 6.5 (parameter count).** *Let 1 ≤ ρ ≤ m, h = ⌈ρ/2⌉, and 1 ≤ a_i ≤ m. Suppose that either a_i > m − h for some i, or*

Σ_i γ_h(a_i) ≥ T(m) − T(m−ρ).

*Then a generic configuration (L_1, …, L_s) with dim L_i = a_i lies on no quadric of rank ρ.*

*Proof.* In the first case no quadric of rank ρ contains L_i at all. Otherwise let G_i be the Grassmannian of a_i-planes and 𝒢 their product. For one index, consider the incidence variety I_i = {(Q, L) ∈ Σ_ρ × G_i : Q vanishes on L}. If some I_i is empty there is nothing to prove. Otherwise I_i maps equivariantly onto the homogeneous spaces G_i and Σ_ρ, so all fibres of each projection are isomorphic. By Lemma 6.4, dim I_i ≤ dim G_i + dim Σ_ρ − γ_h(a_i), hence the fibre F_i(Q) of I_i over Q ∈ Σ_ρ has dimension at most dim G_i − γ_h(a_i). The full incidence variety I = {(Q, L_1, …, L_s)} has fibre ∏ F_i(Q) over Q, so

dim I ≤ dim Σ_ρ + dim 𝒢 − Σ_i γ_h(a_i) ≤ dim 𝒢.

If the projection I → 𝒢 were dominant, its fibre over a generic point would be nonempty of dimension at most dim I − dim 𝒢 ≤ 0. But each nonempty fibre is stable under Q ↦ λQ, λ ≠ 0, so all its components have dimension at least 1. Hence the projection is not dominant and a generic configuration is outside its image. ∎

The strategy of Lemma 6.5 is that of Carlini–Catalisano–Geramita (their §3, via Fano varieties of quadrics). The dimension count (6.2) is derived here directly from the matrix normal form.

## 7. Subspaces that do not pairwise span: the disjoint case

**Lemma 7.1 (INEQ).** *Let a_1 ≥ a_2 ≥ … ≥ a_s ≥ 1 with s ≥ 2, a_1 + a_2 ≤ m and Σ_i T(a_i) ≥ T(m). Let 1 ≤ ρ ≤ m and h = ⌈ρ/2⌉ with a_1 ≤ m − h. Then Σ_i γ_h(a_i) ≥ T(m) − T(m−ρ).*

*Proof.* For integers h ≥ 0 put Φ(h) = Σ_i γ_h(a_i) − T(m) + T(m−2h), with the truncated T. Since ρ ≤ min(2h, m), T(m−ρ) ≥ T(m−2h), so the claim follows from Φ(h) ≥ 0. We show Φ(h) ≥ 0 for all 0 ≤ h ≤ m − a_1. Let H = min(a_1, m−a_1); then 1 ≤ H ≤ m/2.

*Step 1.* For h ≥ a_1 every γ_h(a_i) = T(a_i), so Φ(h) = Σ T(a_i) − T(m) + T(m−2h) ≥ 0.

*Step 2.* Φ(0) = 0 and Φ(H) ≥ 0. If H = a_1 this is Step 1. If H = m − a_1 < a_1, then a_i ≤ a_2 ≤ H for i ≥ 2, so γ_H(a_i) = T(a_i), while γ_H(a_1) = T(a_1) − T(2a_1−m) and T(m−2H) = T(2a_1−m). So Φ(H) = Σ T(a_i) − T(m) ≥ 0.

*Step 3 (differences).* For 0 ≤ h ≤ H−1 we have m − 2h ≥ 2, and with x⁺ = max(x, 0),

Δ(h) := Φ(h+1) − Φ(h) = Σ_i (a_i − h)⁺ − (2m − 4h − 1).

For 0 ≤ h ≤ H−2, Δ(h+1) − Δ(h) = 4 − #{i : a_i ≥ h+1}. Put a_4 = 0 if s ≤ 3. So Δ(h+1) ≤ Δ(h) when h+1 ≤ a_4, and Δ(h+1) > Δ(h) when h ≥ a_4. In words: Φ is concave on {0, …, min(a_4, H−1)+1} and Δ is strictly increasing from a_4 on.

*Step 4.* If a_4 ≥ H−1, Φ is concave on {0, …, H}, so Φ(h) ≥ min(Φ(0), Φ(H)) ≥ 0 there.

*Step 5.* Let a_4 ≤ H−2. We claim Δ(H−1) ≤ 0. Only i ≤ 3 can contribute to Σ_i (a_i − H + 1)⁺, since a_i ≤ a_4 ≤ H−2 for i ≥ 4.

- If H = m − a_1 ≤ a_1: a_2, a_3 ≤ H, so their terms are at most 1 each, and the first term is 2a_1 − m + 1. So Δ(H−1) ≤ (2a_1−m+1) + 2 − (4a_1−2m+3) = m − 2a_1 ≤ 0.
- If H = a_1 < m − a_1: all three terms are at most 1, so Δ(H−1) ≤ 3 − (2m−4a_1+3) < 0.

Since Δ is increasing on {a_4, …, H−1}, Δ(h) ≤ 0 there, so Φ(a_4) ≥ Φ(a_4+1) ≥ … ≥ Φ(H) ≥ 0. On {0, …, a_4+1}, Φ is concave with nonnegative end values, so Φ ≥ 0 there too.

*Step 6.* For 0 ≤ h ≤ m − a_1: either h ≤ H (Steps 4, 5), or h > H, and then H = a_1 and Step 1 applies. ∎

This replaces the longer case analysis for the corresponding inequality in the paper of Carlini–Catalisano–Geramita.

**Theorem 7.2 (disjoint case).** *Let a_1 ≥ … ≥ a_s ≥ 1 and either s = 1 with a_1 ≤ m, or a_1 + a_2 ≤ m. For generic subspaces, q = max(0, T(m) − Σ T(a_i)), that is, w = max(0, Mx).*

*Proof.* For s = 1 this is clear. Let s ≥ 2. Let Σ T(a_i) ≥ T(m) and 1 ≤ ρ ≤ m, h = ⌈ρ/2⌉. If a_1 > m − h the first alternative of Lemma 6.5 holds, and otherwise Lemma 7.1 gives the second. So Lemma 6.5 applies for every ρ, and a generic configuration lies on no nonzero quadric: q = 0 and w = Mx. If Σ T(a_i) < T(m), add r = T(m) − Σ T(a_i) generic lines. The enlarged tuple still has a_1 + a_2 ≤ m and now Σ T = T(m), so its Φ is onto between spaces of equal dimension, hence injective. Its restriction to the original summands is injective: w = 0. ∎

## 8. Overlapping subspaces: proof of Theorem Q

Let m ≥ a_1 ≥ … ≥ a_s ≥ 1. By Lemma 5.2, w ≥ max(0, Mx, St, Tr). We show w ≤ max(0, Mx, St, Tr) by exhibiting in each case one configuration; by (6.1) this suffices.

**Case 0: a_1 = m.** Then Φ is onto and w = Mx.

**Case 1: s = 1 and a_1 ≤ m−1, or a_1 + a_2 ≤ m.** Theorem 7.2: w = max(0, Mx).

**Case 2: a_1 ≤ m−1 and a_1 + a_2 > m.** Put

b = m − a_1 ≥ 1, τ = max{ i : a_i > b } ≥ 2, z_i = a_i − b = z_1i for 2 ≤ i ≤ τ, v = z_2 + … + z_τ, h = a_1 − v.

So St = Σ_{i=2}^τ T(z_i), and a_i ≤ b for i > τ.

### 8.1 Case B1: v ≥ a_1

Choose subspaces R_i ⊆ L_1 of dimension z_i (2 ≤ i ≤ τ) with Σ R_i = L_1; this is possible because z_i < a_1 and v ≥ a_1. Let B be a complement of L_1 and L_i = R_i ⊕ B for 2 ≤ i ≤ τ, of dimension z_i + b = a_i; the other L_i are arbitrary. For 2 ≤ i ≤ τ, L_1 + L_i = V and R_i ⊆ L_1 ∩ L_i, so by Lemma 6.1 every quadric Q through the configuration has R_i in its radical. Hence L_1 lies in the radical, Q is pulled back from V/L_1, and it vanishes on L_2, which maps onto V/L_1. So Q = 0, q = 0 and **w ≤ Mx**.

### 8.2 Case B2: v ≤ a_1 − b, that is h ≥ b

Let V = U ⊕ R with dim U = h + b and R = R_2 ⊕ … ⊕ R_τ, dim R_i = z_i. (The dimensions add up: h + b + v = a_1 + b = m.) In U take generic subspaces P_1 of dimension h, P_i of dimension b for 2 ≤ i ≤ τ, and P_i of dimension a_i for i > τ. Put

L_1 = P_1 ⊕ R, L_i = P_i ⊕ R_i (2 ≤ i ≤ τ), L_i = P_i (i > τ).

The dimensions are a_i. For 2 ≤ i ≤ τ, P_1 ⊕ P_i = U, so L_1 + L_i = V and R_i ⊆ L_1 ∩ L_i. By Lemma 6.1, R lies in the radical of every quadric Q through the configuration, so Q is the pull-back of a quadric on V/R ≅ U through the images P_i; conversely every such pull-back contains all L_i. So q(L) = q_U(P).

The dimensions of the P_i in non-increasing order are h ≥ b ≥ … ≥ b ≥ a_{τ+1} ≥ …, and the two largest add up to h + b = dim U. Theorem 7.2 applies in U:

q(L) = max(0, T(h+b) − T(h) − (τ−1)T(b) − Σ_{i>τ} T(a_i)).

With T(x+y) − T(x) = T(y) + xy one finds T(m) − T(h+b) = T(v) + (h+b)v, T(a_1) − T(h) = T(v) + hv and T(a_i) − T(b) = T(z_i) + b z_i, so

T(h+b) − T(h) − (τ−1)T(b) − Σ_{i>τ} T(a_i) = T(m) − Σ_i T(a_i) + Σ_{i=2}^τ T(z_i) = St − Mx.

Hence w ≤ Mx + max(0, St − Mx), that is **w ≤ max(Mx, St)**.

### 8.3 Case B3: a_1 − b < v < a_1, that is 1 ≤ h < b

Put e = b − h ≥ 1. If τ = 2 then v = a_2 − b ≤ a_1 − b, so here τ ≥ 3.

**B3a: τ ≥ 4, or τ = 3, s ≥ 4 and a_4 ≥ h.** Let V = U ⊕ E ⊕ R with dim U = 2h, dim E = e, R = R_2 ⊕ … ⊕ R_τ, dim R_i = z_i. (Again 2h + e + v = m.) In U take generic h-dimensional subspaces P_1 and P′_2, …, P′_τ, and P_4 (equal to P′_4 if τ ≥ 4). Put

L_1 = P_1 ⊕ R, L_i = P′_i ⊕ E ⊕ R_i (2 ≤ i ≤ τ),

of dimensions h + v = a_1 and h + e + z_i = a_i. If τ = 3, let L_4 be any a_4-dimensional subspace containing P_4. The remaining L_i are arbitrary. As before, P_1 ⊕ P′_i = U gives L_1 + L_i = V and R_i ⊆ L_1 ∩ L_i, so R is in the radical of every quadric Q through the configuration. In V/R ≅ U ⊕ E the images of L_2 and L_3 are P′_2 ⊕ E and P′_3 ⊕ E; they span U ⊕ E and both contain E, so E is in the radical too. So Q comes from a quadric on U through the four generic h-dimensional subspaces P_1, P′_2, P′_3, P_4. By Lemma 6.2, Q = 0. So q = 0 and **w ≤ Mx**.

Here h = a_1 − z_2 − z_3 = 2m − a_1 − a_2 − a_3 when τ = 3, so "a_4 ≥ h" reads a_1 + a_2 + a_3 + a_4 ≥ 2m.

**B3b: τ = 3, and s = 3 or a_4 < h.** Then h = −t_123 > 0 and e = a_2 + a_3 − m = z_23 ≥ 1. Let V = U ⊕ E ⊕ R_2 ⊕ R_3 with dim U = 2h, dim E = e, dim R_i = z_i. In U take generic subspaces P_1, P_2, P_3 of dimension h and P_i of dimension a_i for i ≥ 4. Put

L_1 = P_1 ⊕ R_2 ⊕ R_3, L_2 = P_2 ⊕ E ⊕ R_2, L_3 = P_3 ⊕ E ⊕ R_3, L_i = P_i (i ≥ 4).

As in B3a, R_2, R_3 and E lie in the radical of every quadric through the configuration, and q(L) = q_U(P). In U the dimensions are h, h, h, a_4, … with a_i < h for i ≥ 4, and the two largest add up to dim U. Theorem 7.2 gives q(L) = max(0, T(2h) − 3T(h) − Σ_{i≥4} T(a_i)). Writing m = 2h + e + z_2 + z_3, a_1 = h + z_2 + z_3, a_2 = h + e + z_2, a_3 = h + e + z_3 one checks

T(2h) − 3T(h) = h(h−1)/2 = T(m) − T(a_1) − T(a_2) − T(a_3) + T(z_12) + T(z_13) + T(z_23),

and T(t_123) = 0. So q(L) = max(0, Tr − Mx) and **w ≤ max(Mx, Tr)**.

### 8.4 Conclusion

Every tuple falls into exactly one of Case 0, Case 1, B1, B2, B3a, B3b, and in each the bound is at most max(0, Mx, St, Tr). With Lemma 5.2 this proves Theorem Q, together with the information which term is attained:

| Case | Condition (a_1 ≤ m−1, a_1+a_2 > m in the last four) | w |
|---|---|---|
| 0 | a_1 = m | Mx |
| 1 | s = 1 and a_1 ≤ m−1, or a_1 + a_2 ≤ m | max(0, Mx) |
| B1 | v ≥ a_1 | Mx |
| B2 | v ≤ 2a_1 − m | max(Mx, St) |
| B3a | 2a_1 − m < v < a_1, and τ ≥ 4 or (s ≥ 4 and a_1+a_2+a_3+a_4 ≥ 2m) | Mx |
| B3b | 2a_1 − m < v < a_1, τ = 3, and s = 3 or a_1+a_2+a_3+a_4 < 2m | max(Mx, Tr) |

### 8.5 Relation to Carlini–Catalisano–Geramita, Theorem 4.3

Their theorem is about a generic configuration Λ of linear spaces Λ_i ⊆ ℙ^n of dimensions m_1 ≥ … ≥ m_s and gives dim (I_Λ)_2. With n + 1 = m, m_i + 1 = a_i and q = dim (I_Λ)_2 their case list is the table above with w = Mx + q: q = 0 in cases 0, B1, B3a; q = max(0, −Mx) in case 1; q = max(0, St − Mx) in B2; q = max(0, Tr − Mx) in B3b. The uniform expression max(0, Mx, St, Tr) is our way of writing it. Block C3 of `verify_arithmetic.py` compares the transcription of their case list, the table above and the uniform expression on every tuple with m ≤ 12 and s ≤ 7.

Differences in the proofs: the inequality of Lemma 7.1 is proved here by a discrete concavity argument; the overlapping cases use explicit special configurations and the radical lemma, so no statement about the genericity of a projected configuration is needed; and the stratum dimensions come from Lemma 6.3.

## 9. Proofs of Theorems D and A and the corollaries

### 9.1 Theorem D

By Lemma S, dim Dep = max_J (w(J) − a(J)) for generic vectors, where by Theorem Q, applied to the parts in J sorted by size, w(J) = max(0, Mx(J), St(J), Tr(J)) with the star centred at a largest part c of J and the triangle on three largest parts of J. Here a_i = n_i, and T(a) − a = C(a,2).

*Upper bound.* Let J be nonempty. Then 0 − a(J) ≤ 0. Next, Mx(J) − a(J) = Σ_{i∈J} C(n_i,2) − T(m) ≤ μ. Next, St(J) − a(J) = Σ_{i∈J, i≠c} (T(z_ci) − n_i) − n_c ≤ σ_c. Finally, Tr(J) − a(J) ≤ θ_abc for the three largest parts a, b, c of J, because the other parts of J only subtract. So w(J) − a(J) ≤ δ.

*Lower bound.* J = ∅ gives 0. J = {1,…,k} gives at least Mx − a(J) = μ by Lemma 5.2. For a centre c let J = {c} ∪ { j : T(z_cj) > n_j }; Lemma 5.2 gives w(J) − a(J) ≥ St_c(J) − a(J) = σ_c. For a triple, J = {a,b,c} gives at least θ_abc. ∎

### 9.2 Theorem A, part 1, and Corollary B, part 1

Lemma G and Theorem D give the rank dN − C(d+1,2) − δ. K is d-rigid iff δ = 0.

### 9.3 The known cases

*A part above m.* Let n_1 > m, so the other parts have q = N − n_1 ≤ d vertices in total. At a vertex of the first part the at most d edge directions to generic points are independent, so a self-stress vanishes on all edges at that vertex. What remains is a self-stress on at most d generic points, which is zero. So the rank is |E|. Now count. Put x = d − q ≥ 0 and let e′ ≤ C(q,2) be the number of edges among the other parts, so |E| = n_1 q + e′. Then

(dN − C(d+1,2)) − |E| = n_1 x − T(x) + (C(q,2) − e′).

Since N ≥ d+2 we have n_1 ≥ x + 2, so n_1 x − T(x) ≥ x(x+3)/2. Hence |E| = dN − C(d+1,2) iff x = 0 and e′ = C(q,2), that is iff q = d and the other parts are singletons. This is the "small q" paragraph of multipartite-d-rigidity.

*N ≤ d+1.* Generic points are affinely independent and the complete graph on them has independent edges. So the rank is |E|, and K is rigid iff it is complete.

### 9.4 Corollary C

Let n_1 ≥ … ≥ n_k. Two monotonicity facts are needed.

*Stars.* Let n_L ≥ n_c and t = n_L − n_c. For j ∉ {L, c}, z_Lj = z_cj + t, so max(0, T(z_Lj) − n_j) ≥ max(0, T(z_cj) − n_j), and if the latter is positive then z_cj ≥ 1 and the difference is t·z_cj + T(t) ≥ t. For the pair itself, max(0, T(z_Lc) − n_c) ≥ max(0, T(z_Lc) − n_L), with difference exactly t if the latter is positive. So if the star at c has at least one positive term, σ_L − σ_c ≥ t − t = 0. If it has none, σ_c = −n_c < 0. Hence max(0, max_c σ_c) = max(0, σ_1).

*Triangles.* If z_ab ≤ 0 then t_abc ≤ 0 and θ_abc = (T(z_ca) − n_a) + (T(z_cb) − n_b) − n_c ≤ σ_c. Otherwise all three overlaps of the triple are ≥ 1. Let L be outside the triple with n_L ≥ n_a and t = n_L − n_a. Replacing a by L changes θ by

[T(z_ab+t) − T(z_ab)] + [T(z_ac+t) − T(z_ac)] − [T(t_abc+t) − T(t_abc)] − t.

The truncated T is convex, so x ↦ T(x+t) − T(x) is non-decreasing; as t_abc ≤ z_ac the third bracket is at most the second. The first bracket is t·z_ab + T(t) ≥ t. So θ does not decrease, and the overlaps do not decrease. Now repeat: while the triple is not {1, 2, 3}, replace a member of the triple outside {1, 2, 3} by a member of {1, 2, 3} outside the triple. The new part is at least as large, all three overlaps stay ≥ 1, and after at most three steps the triple is {1, 2, 3}. So θ_abc ≤ θ_123.

Together: δ = max(0, μ, σ_1, θ_123). ∎

## 10. What is prior and what is new

| Item | Source | Status here |
|---|---|---|
| Bipartite case: for both sides of size ≥ 2, the complete bipartite graph is d-rigid iff both sides have ≥ d+1 vertices and it has ≥ C(d+2,2) vertices | Bolker–Roth 1980; Whiteley 1984; Raymond 1984 (as cited in Jung–Lew, Theorem 1.3) | prior; Corollary B with k = 2 gives the same answer (block C11) |
| Open problem for k ≥ 3 | Jung–Lew, arXiv:2504.01181, §7 | the question |
| Gale transfer (3.1), Lemma G | jung-lew-3657, multipartite-d-rigidity | prior; proof repeated in §3 |
| Exact rank when a part has ≥ d+1 vertices; the case of a part above m | multipartite-d-rigidity, Theorem 1 and "small q" | prior; consistent with Theorem A (block C6) |
| Necessity of Maxwell, STAR, TRI | multipartite-d-rigidity, Theorem 2 | prior; Lemma 5.2 |
| Classification for 2 ≤ d ≤ 16, computer-assisted | multipartite-d-rigidity, Theorem 3; jung_lew_rigidity_d16 | prior |
| Subset-maximum formula (Lemma S) for any number of parts; criterion for at most three parts in every dimension | jung_lew_rigidity_d16 | prior; proof written out in §4 |
| Quadrics through a generic configuration of linear spaces | Carlini–Catalisano–Geramita 2012, Theorems 3.2 and 4.3 | prior (peer reviewed); Theorem Q is a restatement |
| A complete criterion "based on the Carlini–Catalisano–Geramita theorem" | announced by the author of issue 3657 on solved-conjectures; no text was available to the earlier studies or to this one | cannot be compared; **no priority is claimed** |
| Theorem A.1, Corollary B.1 and Theorem D for four or more parts in every dimension (Conjecture C of multipartite-d-rigidity) | this study | **new here, status claimed** |
| Corollary C: one star and one triangle suffice | this study | new here, elementary |
| Uniform form max(0, Mx, St, Tr) of the CCG theorem; proof of Lemma 7.1 by discrete concavity; explicit configurations of §8 | this study | new presentation of a known theorem |

The step from the earlier studies to Theorem A is short once seen: the study jung_lew_rigidity_d16 had the subset maximum for any number of parts and evaluated the kernel dimension directly only for three subspaces, while the theorem of Carlini–Catalisano–Geramita gives that dimension for any number of subspaces. §9.1 is the arithmetic that combines them.

Sources actually read for this study: the three studies in this repository; Carlini–Catalisano–Geramita in the arXiv version 0909.3802v2 (in full); Jung–Lew in the arXiv version 2504.01181v1 (Theorem 1.3 and §7). The journal version of the former was not compared with the arXiv version. A search also surfaced a preprint of Haslegrave, Michaeli and Nixon (arXiv:2609.05058) which, as far as its abstract shows, concerns parts of size at most two; it was not read in full and is not used. The literature check was a limited search and does not establish priority.

## 11. Finite controls

All programs use the Python standard library only, exact integer and modular arithmetic, no floating point. See [README.md](README.md) for how to run them and for the recorded outputs.

A rank computed modulo a prime at one integer point is a lower bound for the generic rank. The matching upper bound for each tuple is the easy half of the theorems (Lemma 5.2). So every agreement reported below settles that one tuple; it says nothing about tuples that were not computed.

| Program | What it computes | Default range |
|---|---|---|
| `verify_gale.py` | kernel dimension of Theorem Q and dim Dep of Theorem D by elimination modulo 2147483629, on the Gale side | Q: every tuple with m ≤ 8 whose proper prefix does not fill; D: every tuple with m ≤ 9, Maxwell excess ≤ 2; 60 tuples with 17 ≤ d ≤ 22, all parts in [2,d], k ≥ 4; deficiencies recorded by the earlier studies |
| `verify_primal.py` | rank of the rigidity matrix itself modulo 2^61−1; shares no code with the first | every partition of N ≤ 12 in every dimension d ≤ N+2; ranks printed by the earlier studies; 20 listed graphs with d = 17, 18, all parts in [2,d], k ≥ 4; Theorem Q from point evaluations for m ≤ 7 |
| `verify_arithmetic.py` | integer arithmetic of the proof: Lemma 7.1, (6.2) and its bound, the case table of §8, §9.1, Corollary C; agreement with Theorem 1 and with the dataset of multipartite-d-rigidity, and with the classical bipartite theorem for k = 2 | see the program header |
| `mutate_all_dimensions.py` | 53 wrong formulas and broken oracles, each of which the verifiers must reject | |

`--deep` extends the first two: Theorem Q to m ≤ 9, Theorem D to m ≤ 10, 160 tuples with 17 ≤ d ≤ 26, every partition of N ≤ 14, and primal ranks for 12 more graphs with d = 19, 20, 21.

The dataset of multipartite-d-rigidity lists, for d = 17 to 20, bases and exceptions found by its producer (one program, Gale side). Block C9 confirms that the closed form δ reproduces every recorded deficiency for d = 2 to 20 (6,769 exceptions, of which 288 have d ≥ 17, k ≥ 4 and all parts ≤ d) and gives δ = 0 on all 4,166 bases.

**What is not checked by machine.** The proofs in §3–§9 are written arguments. The algebraic-geometry input of Lemma 6.5 (dimensions of fibres, dimension of determinantal varieties) is standard and is not re-derived or formalised. The programs test consequences on finite ranges only.

## 12. What remains open

- **Independent review and formalisation** of the proof above. Until then the status of Theorem A.1 for k ≥ 4 is "claimed". The places most worth a second pair of eyes are the parameter count of Lemma 6.5 (in particular its equality case) and the bookkeeping of the special configurations in §8.
- The other problems of Jung and Lew are untouched: their Conjecture 7.1 on the d-dimensional algebraic connectivity a_d(K_{n_1,…,n_k}) and the exact value of a_d(K_{n,m}) (Conjecture 7.2 for K_{3,3}). Theorem A decides when a_d > 0 and gives no quantitative bound.
- Global rigidity of complete multipartite graphs is not addressed.
- The generic rank is now known, so the rigidity matroid restricted to complete multipartite graphs is determined on these graphs, but no description of the self-stress space beyond its dimension is given for k ≥ 4 (for example, explicit bases in the triangle case).

## References

- Y. Jung and A. Lew, *Stiffness matrices of graph blow-ups and the d-dimensional algebraic connectivity of complete bipartite graphs*, arXiv:2504.01181 (2025).
- E. D. Bolker and B. Roth, *When is a bipartite graph a rigid framework?*, Pacific J. Math. 90 (1980), 27–44.
- W. Whiteley, *Infinitesimal motions of a bipartite framework*, Pacific J. Math. 110 (1984), 233–255.
- J.-L. Raymond, *Generic rigidity of complete bipartite graphs in ℝ^d*, Structural Topology 10 (1984), 57–62.
- E. Carlini, M. V. Catalisano and A. V. Geramita, *Subspace arrangements, configurations of linear spaces and the quadrics containing them*, J. Algebra 362 (2012), 70–83; arXiv:0909.3802.
- This repository: `studies/jung-lew-3657`, `studies/multipartite-d-rigidity`, `studies/jung_lew_rigidity_d16`.
