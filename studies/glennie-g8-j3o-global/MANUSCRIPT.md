# The sharp global bound for Glennie's degree-eight obstruction on the Albert algebra

## Abstract

Let J = H₃(𝕆) be the 27-dimensional exceptional Euclidean Jordan algebra, let G₈ be Glennie's degree-eight identity, and put Q(A,B,C) = ⅓⟨G₈(A,B,C),C⟩. We prove that |Q(A,B,C)| ≤ 4/27 for all A, B, C with spectrum {1,0,−1}, and that the bound is attained. The proof rests on an exact factorisation of Q into two imaginary parts of 3×3 complex determinants.

We deduce a sharp inequality for arbitrary A, B, C, a sharp bound by spectral Vandermonde determinants, and a complete description of the equality case: the maximisers of |Q| form exactly two orbits of Aut(J), distinguished by the sign of Q, and Aut(J) acts simply transitively on each. All polynomial identities, ranks and inertias are certified in exact arithmetic by an accompanying program.

## 1. Conventions and results

**Octonions.** 𝕆 has basis 1 = e₀, e₁, …, e₇, with e_a e_b = e_c = −e_b e_a for (a,b,c) any cyclic rotation of
(1,2,3), (1,4,5), (2,4,6), (3,4,7), (1,7,6), (2,5,7), (3,6,5).
Conjugation is x̄, the inner product is ⟨x,y⟩ = Re(x ȳ), and |x|² = ⟨x,x⟩. "Unit" means |x| = 1 and "imaginary" means Re x = 0. We use the following standard facts.

- (1.1) |xy| = |x||y|. Hence left and right multiplication by a unit are isometries, and ⟨ax,y⟩ = ⟨x,āy⟩, ⟨xa,y⟩ = ⟨x,yā⟩.
- (1.2) x(ȳz) + y(x̄z) = 2⟨x,y⟩z = (zȳ)x + (zx̄)y.
- (1.3) Any two elements generate an associative subalgebra (Artin).
- (1.4) (ux)(yu) = u(xy)u (Moufang).
- (1.5) Re((xy)z) = Re(x(yz)) = Re((yz)x).

**The Jordan algebra.** Write X = (d₁,d₂,d₃ | x₁,x₂,x₃) for the Hermitian octonion matrix with diagonal d and x₁ = X₂₃, x₂ = X₃₁, x₃ = X₁₂. We call x₁, x₂, x₃ the *slots*. The product is X∘Y = ½(XY+YX), the trace form is ⟨X,Y⟩ = tr(X∘Y), and U_X Y = 2X∘(X∘Y) − X²∘Y. Then

(1.6) tr X² = Σd_i² + 2Σ|x_i|².

E₁, E₂, E₃ denote the diagonal idempotents, and G = Aut(J).

**The functional.** With {X,Y,Z} = 2((X∘Y)∘Z + (Z∘Y)∘X − (X∘Z)∘Y) and H₈(X,Y,Z) = {U_XU_YZ, Z, X∘Y} − U_XU_YU_Z(X∘Y), put G₈(X,Y,Z) = H₈(X,Y,Z) − H₈(Y,X,Z) and

(1.7) Q(A,B,C) = ⅓⟨G₈(A,B,C),C⟩ = ⟨C,(U_BU_A − U_AU_B)U_C(A∘B)⟩.

Q is homogeneous of degree 3 in each argument and invariant under the simultaneous action of G. The second equality in (1.7) follows from ⟨Z,{D,Z,W}⟩ = 2⟨D,U_ZW⟩ and the self-adjointness of U.

**Spin-1 elements.** X is *spin-1* if its spectrum is {1,0,−1}; equivalently tr X = 0, tr X² = 2, det X = 0. For a spectrum c put V(c) = (c₁−c₂)(c₂−c₃)(c₁−c₃). Thus V(1,0,−1) = 1·1·2 = 2. For X ∈ J, |V(X)| is the absolute Vandermonde of its spectrum.

> **Theorem A.** For spin-1 elements A, B, C of J, |Q(A,B,C)| ≤ 4/27, and equality occurs.

> **Theorem B.** For all A, B, C ∈ J, with X₀ = X − ⅓(tr X)I,
> |Q(A,B,C)| ≤ (4/27) ∏_{X=A,B,C} (tr X₀²/2)^{3/2}.
> Moreover Q is totally antisymmetric in its three arguments.

> **Theorem C.** For all A, B, C ∈ J, |Q(A,B,C)| ≤ |V(A)V(B)V(C)|/54. The constant is sharp.

> **Theorem D.** For ε = ±1 let 𝓜_ε be the set of spin-1 triples with Q = ε·4/27. Then G acts simply transitively on 𝓜₊ and on 𝓜₋: each is one orbit and every stabiliser is the trivial group. No element of G maps 𝓜₊ to 𝓜₋. The two sets are exchanged by (A,B,C) ↦ (A,−B,C) and by odd permutations of the arguments.

Hence the set of maximisers of |Q| has exactly two connected components, each diffeomorphic to the compact connected 52-dimensional group F₄.

The last sentence uses the standard fact that G is the compact connected group F₄ [1,2]. Nothing else in the paper uses it.

## 2. The automorphisms that are used

**Lemma 1.** G is compact and preserves tr and ⟨·,·⟩.

*Proof.* Let L_X be multiplication by X. On the basis one finds Tr(L_X) = 9 tr X. For g ∈ G we have L_{gX} = gL_Xg⁻¹, so tr(gX) = tr X, and therefore ⟨gX,gY⟩ = ⟨X,Y⟩. The trace form is positive definite by (1.6), so G is a closed subgroup of a compact orthogonal group. ∎

**Lemma 2.** The following linear maps are automorphisms of J.

- (a) X ↦ RXRᵀ for R ∈ O(3).
- (b) For a unit u ∈ 𝕆 and s ∈ {1,2,3} (indices mod 3), the map φ_{u,s} that fixes the diagonal and sends x_s ↦ u x_s, x_{s+1} ↦ x_{s+1}u, x_{s+2} ↦ ū x_{s+2} ū.
- (c) For θ ∈ Aut(𝕆), the map that fixes the diagonal and applies θ to each slot.

*Proof.* (a) Real scalars associate with everything. For (b) and (c), the trace form is nondegenerate and associative, so the product is determined by the symmetric trilinear form ⟨X∘Y,Z⟩, that is, by the cubic form

tr X³ = Σd_i³ + 3Σ_s|x_s|²(d_i+d_j) + 6 Re((x₁x₂)x₃),

where {i,j} are the two indices of slot s. A map that fixes the diagonal and acts on the slots by isometries is therefore an automorphism as soon as it preserves Re((x₁x₂)x₃). In case (c), θ is an isometry commuting with conjugation. In case (b), by (1.5) we may take s = 1. With y = x₁x₂, (1.4) and (1.1) give

Re(((ux₁)(x₂u))(ūx₃ū)) = Re((uyu)(ūx₃ū)) = ⟨uyu, u x̄₃ u⟩ = ⟨y,x̄₃⟩ = Re(yx₃). ∎

**Lemma 3 (basic triples).** Let p be an imaginary unit, q an imaginary unit orthogonal to p, and r a unit orthogonal to 1, p, q, pq. The linear map θ with

1, e₁, e₂, e₃, e₄, e₅, e₆, e₇ ↦ 1, p, q, pq, r, pr, qr, (pq)r

is an automorphism of 𝕆. Conversely, an automorphism of 𝕆 fixing e₁, e₂, e₄ is the identity.

*Proof.* By (1.2), pq = −qp. By (1.3), H = span(1,p,q,pq) is an associative algebra, isomorphic to ℍ by the evident map. For a,b ∈ H, ⟨ar,b⟩ = ⟨r,āb⟩ = 0, so Hr ⟂ H. Since r is imaginary and orthogonal to H, br = r b̄ for b ∈ H, and conj(ar) = −ar. We claim that

(2.1) a(br) = (ba)r, (ar)b = (ab̄)r, (ar)(br) = −b̄a.

- *First formula.* The first identity in (1.2) with x = a, y = r̄ = −r, z = b̄ gives a(rb̄) = r(āb̄), because ⟨a,r⟩ = 0. The left side is a(br) and the right side is r·conj(ba) = (ba)r.

- *Second formula.* conj((ar)b) = b̄·conj(ar) = −b̄(ar) = −(ab̄)r, and conjugating once more gives (ar)b = (ab̄)r.

- *Third formula.* The second identity in (1.2) with z = a, y = −r, x = br reads (ar)(br) + (a(br))r = −2⟨br,r⟩a = −2Re(b)a. Since (a(br))r = ((ba)r)r = −ba, we get (ar)(br) = ba − 2Re(b)a = −b̄a.

The formulas (2.1) do not depend on the triple. They hold in particular for (e₁,e₂,e₄), where e₃ = e₁e₂, e₅ = e₁e₄, e₆ = e₂e₄, e₇ = e₃e₄. So θ is multiplicative. It maps an orthonormal basis to an orthonormal set, hence is bijective. The converse holds because e₁, e₂, e₄ generate 𝕆. ∎

Such q and r exist for every p: choose q in the 6-dimensional space orthogonal to 1, p, and then r in the 4-dimensional space orthogonal to 1, p, q, pq. Hence **Aut(𝕆) is transitive on imaginary units**.

**Lemma 4.** Let g ∈ G fix E₁, E₂, E₃. Then g preserves each slot. If g also fixes the two vectors with entry 1 in slot 1 and in slot 2 respectively (all other coordinates 0), then g is the map of Lemma 2(c) for a unique θ ∈ Aut(𝕆).

*Proof.* The slot with indices {i,j} is {X : E_i∘X = E_j∘X = ½X}, so g acts on the slots by linear maps g₁, g₂, g₃. These are isometries by Lemma 1. Comparing the third slot of products gives g₁(x)g₂(y) = g₃′(xy), where g₃′(x) = conj(g₃(x̄)). If g₁(1) = g₂(1) = 1, then y = 1 gives g₁ = g₃′ and x = 1 gives g₂ = g₃′. So θ = g₃′ is multiplicative.

It is an isometry fixing 1, so it commutes with conjugation, and g₃ = θ as well. ∎

## 3. Reduction to a slice

**Proposition 5 (Step 1).** Every C ∈ J is in the G-orbit of a diagonal element, with the eigenvalues in any prescribed order.

*Proof.* By Lemma 1 the orbit G·C is compact, so Σd_i² attains its maximum on it at some C′. Suppose a slot x_s of C′, with indices {i,j}, is nonzero. Apply φ_{u,s} with u = x̄_s/|x_s|. This makes x_s = |x_s| real and fixes the diagonal. A rotation in the (i,j)-plane diagonalises the real symmetric matrix with rows (d_i,|x_s|), (|x_s|,d_j); this is possible also when d_i = d_j.

The sum of squares of the entries of this block is preserved and the third diagonal entry does not change, so Σd_i² increases by exactly 2|x_s|² > 0, a contradiction. Permutation matrices (Lemma 2(a)) reorder the diagonal. ∎

**Proposition 6 (Step 2).** Let A = (a₁,a₂,a₃ | x₁,x₂,x₃) ∈ J be arbitrary. There is g ∈ G fixing E₁, E₂, E₃, and hence every diagonal C, such that

gA = (a₁,a₂,a₃ | ρ₁, ρ₂, α+βe₁), ρ₁ = |x₁| ≥ 0, ρ₂ = |x₂| ≥ 0, α ∈ ℝ, β ≥ 0.

*Proof.* We compose three maps. Each is the identity when the quantity it treats vanishes, so no quotient by zero occurs. The current entries are again called x₁, x₂, x₃ after each step.

- **Step 2a.** If x₁ = 0, do nothing. Otherwise apply φ_{u,1} with u = x̄₁/|x₁|. Then x₁ becomes |x₁|.

- **Step 2b.** If x₂ = 0, do nothing. Otherwise let w = x₂/|x₂|. The imaginary octonions orthogonal to w form a space of dimension at least 6; choose a unit b in it. Then bw is a unit with Re(bw) = ⟨w,b̄⟩ = −⟨w,b⟩ = 0. So a := −bw is an imaginary unit, and a² = b² = −1. Apply φ_{b,2} and then φ_{a,2}.

  - The real entry x₁ = ρ₁ goes to ā(b̄ρ₁b̄)ā = ρ₁ā(b²)ā = −ρ₁a² = ρ₁, so it is unchanged. This includes ρ₁ = 0.

  - The entry x₂ goes to a(bx₂) = |x₂|·a(bw) = −|x₂|(bw)² = |x₂|.

  - The argument covers real w as well: w = 1 gives a = −b, and w = −1 gives a = b.

- **Step 2c.** If Im x₃ = 0, do nothing. Otherwise let p = Im x₃/|Im x₃|, extend p to a triple as in Lemma 3, and let θ be the resulting automorphism, so θ(e₁) = p. Apply θ⁻¹ to all slots (Lemma 2(c)). The real entries x₁, x₂ do not change, and x₃ becomes Re x₃ + |Im x₃|e₁.

All maps fix E₁, E₂, E₃. ∎

*Remark on stabilisers.* If x₁ or x₂ vanishes, the subgroup of G fixing E₁, E₂, E₃ and the *actual* entries x₁, x₂ is larger than Aut(𝕆). The proof never uses that subgroup. Step 2c uses only the group that fixes the two *unit slot vectors*. By Lemma 4 this group is always exactly Aut(𝕆), of dimension 14, whether or not entries vanish.

From now on ℂ = ℝ + ℝe₁ ⊂ 𝕆, with e₁ in the role of i. The *slice* consists of all triples with C diagonal, A ∈ H₃(ℂ) and B ∈ J arbitrary. By Propositions 5 and 6 every triple is G-equivalent to one in the slice.

## 4. The factorisation

Left multiplication by e₁ makes ℂ³ := ℂ^⊥ = span(e₂,…,e₇) a complex vector space. The element Σt_ke_k has complex coordinates (t₂+it₃, t₄+it₅, t₆−it₇); the minus sign reflects e₁e₆ = −e₇. For B ∈ J let z_i ∈ ℂ³ be the component of the i-th slot of B orthogonal to ℂ, and let M_B be the complex 3×3 matrix with rows z₁, z₂, z₃.

**Theorem 7 (Step 3).** On the slice, with C = diag(c) and A having slots x₁, x₂, x₃ ∈ ℂ,

Q(A,B,C) = 2V(c)·Im(x₁x₂x₃)·Im det M_B = Im det[A,C] · Im det M_B.

*Proof.* Both sides are polynomials with rational coefficients in 39 real variables: 3 for C, 9 for A and 27 for B. Exact expansion shows that they coincide coefficient by coefficient; 128Q has 576 monomials, each of degree 3 in every one of the three groups of variables. The intermediate identities are [z₁(z₂z₃)]_{e₁} = −Im det M_B and det[A,C] = 2i·V(c)·Im(x₁x₂x₃). ∎

No diagonal entry of A or B occurs, and V(c) is invariant under c ↦ c+γ(1,1,1). Since I is fixed by G, it follows for all A, B, C ∈ J that

(4.1) Q(A+αI, B+βI, C+γI) = Q(A,B,C).

**Antisymmetry.** Exact expansion also gives Q(C,B,A) = Q(B,A,C) = Q(A,C,B) = −Q(A,B,C) on the slice. Every triple is G-equivalent to one in the slice, and Q is G-invariant. So Q is totally antisymmetric on J.

## 5. The bounds

**Lemma 8.** If tr X = 0 and tr X² = 2, then V(X)² = 4 − 27(det X)² ≤ 4.

*Proof.* If the eigenvalues have sum 0, their discriminant is ½(tr X²)³ − 27(det X)². ∎

**Proof of Theorems A and B (Step 4).** By (4.1) we may replace each argument by its traceless part. If one of these is 0, then Q = 0 and there is nothing to prove. Otherwise, by homogeneity, we may assume tr X = 0 and tr X² = 2 for each argument, and by §3 that the triple is in the slice. By (1.1) and |z_i| ≤ |x_i(B)|,

|Im(x₁x₂x₃)| ≤ |x₁||x₂||x₃| and |Im det M_B| = |[z₁(z₂z₃)]_{e₁}| ≤ |z₁||z₂||z₃|.

By (1.6), Σ|x_i(A)|² ≤ 1 and Σ|z_i|² ≤ Σ|x_i(B)|² ≤ 1. The arithmetic-geometric mean inequality, with the certificate

2((p+q+r)³ − 27pqr) = (p+q+r)[(p−q)²+(q−r)²+(r−p)²] + 6[p(q−r)²+q(r−p)²+r(p−q)²],

bounds each product of three norms by 3^{−3/2}. With |V(c)| ≤ 2 from Lemma 8,

|Q| ≤ 2·2·3^{−3/2}·3^{−3/2} = 4/27.

Undoing the scaling gives Theorem B. For attainment put

(5.1) C₀ = diag(1,0,−1), A₀ = (0 | 1,1,e₁)/√3, B_ε = −ε(0 | e₂,e₄,e₇)/√3.

These are spin-1. Here Im(x₁x₂x₃) = 3^{−3/2}, and √3M_{B_ε} = −ε·diag(1,1,−i) has determinant −ε³·(−i) = iε. So Q(A₀,B_ε,C₀) = 4·3^{−3/2}·3^{−3/2}·ε = ε·4/27. ∎

**Proof of Theorem C.** By Proposition 5 we can write A = g₁diag(a), B = g₂diag(b), C = g₃diag(c) with g_i ∈ G. Fix g₁, g₂, g₃ and define

P(a,b,c) = Q(g₁diag(a), g₂diag(b), g₃diag(c)).

*Divisibility.* P is a real polynomial, homogeneous of degree 3 in each of a, b, c. If c_i = c_j for some i ≠ j, apply g₃⁻¹ to the triple and then Proposition 6 to its first element. This leaves diag(c) unchanged, so Theorem 7 gives P = 0 because V(c) = 0. By antisymmetry, P = 0 also when two a_i coincide or two b_i coincide.

So P is divisible by the nine linear forms a_i−a_j, b_i−b_j, c_i−c_j (i<j). These are pairwise non-proportional primes of ℝ[a,b,c], so their product V(a)V(b)V(c) divides P (up to sign). That product has degree 3 in each of a, b, c, the same as P. Hence

(5.2) P(a,b,c) = Φ·V(a)V(b)V(c), with Φ a real number depending only on g₁, g₂, g₃.

*The constant.* Evaluate (5.2) at a = b = c = (1,0,−1) **with the same g₁, g₂, g₃**. Each Vandermonde equals (1−0)(0−(−1))(1−(−1)) = 2, so P = 2·2·2·Φ = 8Φ. The three elements g_i diag(1,0,−1) are spin-1, so Theorem A gives |8Φ| ≤ 4/27. Therefore

|Φ| ≤ (4/27)/8 = 4/216 = 1/54, and |Q(A,B,C)| = |Φ||V(a)V(b)V(c)| ≤ |V(A)V(B)V(C)|/54.

This holds for every spectrum. If eigenvalues coincide, both sides vanish. A different choice of the g_i for a repeated eigenvalue is harmless, since no Vandermonde is ever divided by. If the frames come from a maximiser of Theorem A, then |Φ| = 1/54, and equality holds for *all* spectra in those frames. ∎

## 6. The equality case

**Lemma 9 (Hadamard with remainder).** For a complex matrix with rows z₁, z₂, z₃ let w_k be the cofactors with det = Σ_k z_{1k}w_k. Then

|z₁|²|z₂|²|z₃|² − |det|² = |z₁|²|⟨z₂,z₃⟩_ℂ|² + Σ_{j<k}|z_{1j}w̄_k − z_{1k}w̄_j|².

So |det| ≤ |z₁||z₂||z₃|, and for nonzero rows equality forces the rows to be pairwise Hermitian-orthogonal.

*Proof.* Combine two Lagrange identities: |w|² = |z₂|²|z₃|² − |⟨z₂,z₃⟩_ℂ|², and |z₁|²|w|² − |Σz_{1k}w_k|² = Σ_{j<k}|z_{1j}w̄_k − z_{1k}w̄_j|². Equality with z₁ ≠ 0 gives ⟨z₂,z₃⟩_ℂ = 0. Permuting the rows cyclically gives the other two relations. ∎

**Lemma 10.** Let K₁ = {θ ∈ Aut(𝕆) : θ(e₁) = e₁}. Restriction to ℂ³ is an isomorphism from K₁ onto SU(3).

*Proof.* The product on 𝕆 = ℂ ⊕ ℂ³ satisfies, for λ ∈ ℂ and x, y, z ∈ ℂ³:

- (6.1) λx is complex scalar multiplication, and xλ = λ̄x;
- (6.2) the ℂ-component of xy is −⟨x,y⟩ + ⟨e₁x,y⟩e₁;
- (6.3) the ℂ-component of x(yz) is −det(x,y,z).

*Into SU(3).* Let θ ∈ K₁. It fixes ℂ pointwise and preserves ℂ³. By (6.1) it is complex linear on ℂ³, and it is an isometry, so it is unitary. Applying θ to (6.3) gives det(θx,θy,θz) = det(x,y,z), so its determinant is 1.

*Onto.* Let T ∈ SU(3), extended by the identity on ℂ. Products with a factor in ℂ are respected by (6.1). For x, y ∈ ℂ³ the ℂ-component of xy is respected by (6.2), since T is unitary. For z ∈ ℂ³, ⟨xy,z⟩ = −Re((xy)z) = −Re(z(xy)) = Re det(z,x,y) by (6.3). Hence ⟨T(x)T(y),Tz⟩ = Re det(Tz,Tx,Ty) = Re det(z,x,y) = ⟨xy,z⟩, so the ℂ³-component is respected too. ∎

**Proof of Theorem D.**

*(a) Normal form.* Let (A,B,C) ∈ 𝓜_ε. By Proposition 5 we may assume C = C₀ = diag(1,0,−1), in this order. By Proposition 6 we may assume A = (d | ρ₁,ρ₂,α+βe₁) with ρ₁,ρ₂,β ≥ 0. Since V(1,0,−1) = 2, Theorem 7 reads

(6.4) Q = 4ρ₁ρ₂β·Im det M_B.

Consider the two chains

ρ₁ρ₂β ≤ ρ₁ρ₂|x₃| ≤ ((ρ₁²+ρ₂²+|x₃|²)/3)^{3/2} ≤ 3^{−3/2},
|Im det M_B| ≤ |det M_B| ≤ |z₁||z₂||z₃| ≤ ((Σ|z_i|²)/3)^{3/2} ≤ ((Σ|x_i(B)|²)/3)^{3/2} ≤ 3^{−3/2}.

Since |Q| = 4/27 = 4·3^{−3/2}·3^{−3/2}, every inequality is an equality.

- *First chain.* The last step gives d = 0 by (1.6). The middle step gives ρ₁ = ρ₂ = |x₃| = 1/√3. The first step gives α = 0 and β = 1/√3. So **A = A₀ exactly**; no sign or phase is left.
- *Second chain.* B has zero diagonal, its slots have no ℂ-component, and |z_i| = 1/√3. By Lemma 9 the rows are orthogonal, and Re det M_B = 0. So N := √3M_B is unitary with det N = ±i. By (6.4) and the sign of Q, **det N = iε**.

*(b) Transitivity.* An element θ ∈ K₁ ≅ SU(3), acting on all slots, fixes C₀ and A₀. If T is its matrix on ℂ³ (column vectors), it replaces each row z_i by z_iTᵀ, and so N by NTᵀ. Let N_ε = √3M_{B_ε}. Both N and N_ε are unitary with determinant iε, so N⁻¹N_ε is in SU(3), and choosing Tᵀ = N⁻¹N_ε moves B to B_ε. So every element of 𝓜_ε is G-equivalent to (A₀,B_ε,C₀).

*(c) Trivial stabiliser.* Let g ∈ G fix (A₀,B_ε,C₀).

- It fixes E₁ = ½(C₀²+C₀), E₃ = ½(C₀²−C₀) and E₂ = I − C₀². So it preserves the slots by Lemma 4.
- It fixes A₀, so it fixes the entry 1 in slots 1 and 2 and the entry e₁ in slot 3. By Lemma 4 it is given by some θ ∈ Aut(𝕆) with θ(e₁) = e₁.
- It fixes B_ε, so θ(e₂) = e₂ and θ(e₄) = e₄. By Lemma 3, θ = 1.

This determines the whole group, not only its Lie algebra: no finite subgroup remains. A second proof: A₀, B_ε, C₀ generate J as an algebra (checked exactly), and an automorphism that fixes a generating set is the identity.

*(d) Two orbits.* Q is G-invariant, so no g ∈ G maps 𝓜₊ into 𝓜₋. Q is odd in B and antisymmetric, so B ↦ −B and odd argument permutations exchange the two sets. By (b), (c) and Lemma 1, each 𝓜_ε is a compact orbit with trivial stabiliser, so g ↦ g·(A₀,B_ε,C₀) is a diffeomorphism G → 𝓜_ε. Since G ≅ F₄ is connected, each 𝓜_ε is connected.

The two sets are compact and disjoint, hence they are the two components of the set of maximisers. ∎

**Remark (permutations and signs).** The symmetries that might seem to produce further orbits, or finite stabilisers, are accounted for as follows.

- *Permutations of the eigenvalues of C.* The 24 signed permutation matrices modulo ±I act by automorphisms and realise all six orders of (1,0,−1). They preserve Q, although V(c) may change sign: both factors in Theorem 7 are recomputed after the permutation. An automorphism fixing C₀ fixes each E_i, so after C = C₀ is arranged no permutation is left.

- *Signs of slots.* The four diagonal matrices diag(±1,±1,±1) modulo ±I fix C₀ and change the signs of an even number of slots. Only the identity among them fixes A₀.

- *Orientation e₁ ↦ −e₁.* An automorphism θ with θ(e₁) = −e₁ is conjugate-linear on ℂ³. It changes the sign of Im(x₁x₂x₃) and of Im det M_B simultaneously, so it preserves Q. The requirement β ≥ 0 in Proposition 6 uses up this freedom.

## 7. Second variation at the maximisers

The spin-1 elements form a single G-orbit, of dimension 24, so the space of spin-1 triples has dimension 72. At the point

A* = (0 | 1,0,√2e₁)/√3, B* = (0 | 0,1,e₂)/√2, C* = (0 | 2e₄,e₂,1)/√6

one has Q = +4/27 exactly. The three spectral frames are pairwise mutually unbiased: all 27 inner products of their primitive idempotents equal 1/3. The gradient vanishes, and the Hessian relative to the trace metric has the exact spectrum

| Eigenvalue | −4/3 | −10/9 | −8/9 | −2/3 | −4/9 | 0 |
|---|---|---|---|---|---|---|
| Multiplicity | 1 | 3 | 6 | 7 | 3 | 52 |

Its inertia is (0,20,52), and its kernel is the tangent space of the G-orbit. By Theorem D, Q is therefore a Morse-Bott function near 𝓜₊, with 𝓜₊ a nondegenerate critical manifold. This section is not used in the proofs above.

## 8. What the factorisation says, and what it does not say

On the slice, Q is a product of two **imaginary parts of determinants**, in separate variables:

Q = Im det[A,C] · Im det M_B.

- **The factor from (A,C).** [A,C] is anti-Hermitian over ℂ, so its determinant is purely imaginary, equal to 2iV(c)Im(x₁x₂x₃). It vanishes exactly when C has a repeated eigenvalue or Im(x₁x₂x₃) = 0. If A and C commute the factor is 0, but the converse is false. For A = (0 | 1,1,1) and C = diag(1,0,−1), the commutator is nonzero but singular, and Q(A,B,C) = 0 for every B.

- **The factor from B.** Im det M_B is zero if z₁, z₂, z₃ are complex-linearly dependent. The converse is again false, because only the imaginary part of the determinant enters. The spin-1 element B = (0 | 1+e₂, 1+e₄, 1+e₆)/√6 has M_B = I/√6, which is invertible with real determinant. So Q(A,B,C) = 0 for all A, C in the slice.

Thus, on the slice, Q ≠ 0 if and only if C has three distinct eigenvalues, Im(x₁x₂x₃) ≠ 0 and Im det M_B ≠ 0. Noncommutativity of A and C, and complex independence of the transverse parts of B, are necessary but not sufficient. Q is one scalar component of G₈; we make no claim that Q = 0 implies G₈ = 0.

The value 4/27 is the product of 2|V| = 4 at the spectrum (1,0,−1) and of two arithmetic-geometric mean bounds 3^{−3/2}, one for the three slots of A and one for the three slots of B.

## 9. Exact verification

The program `verify_glennie_global_j3o.py` uses only the standard library and only integers, rationals, integer polynomials and the fields ℚ(√2), ℚ(√2,√3). It checks a fixed list of 102 named statements and stops with a nonzero exit code at the first one that fails, is missing, is repeated or is out of order. The parts of the paper correspond to its sections as follows.

| Part of the paper | Checks |
|---|---|
| Conventions, (1.1), (1.2), (1.7), Lemma 1 | `S1.*`, `S4.Q_direct…`, `S4.<G8…` |
| Lemmas 2 and 3 | `S3.phi_u…`, `S3.real_plane…`, `S3.cyclic…`, `S3.step2c…` |
| Propositions 5 and 6 | `S3.jacobi…`, `S3.step1…`, `S3.step2…` |
| Theorem 7, (4.1), antisymmetry | `S4.*` |
| Theorems A, B, C | `S5.*`, `S6.*`, `S9.*` |
| Lemmas 9 and 10, Theorem D | `S8.*` |
| Section 7 | `S2.*`, `S7.*` |
| Section 8 | `S4.nonzero_commutator_with_Q=0`, `S4.independent_transverse_rows_with_Q=0` |

Three points about the scope of these checks.

- Proposition 6 is also *executed* on 21 integer elements A: all eight patterns of vanishing slots, further dense elements, and boundary cases such as negative real entries and x₃ = −e₁. Exact execution needs the norms that occur to be rational, and the test elements were selected accordingly. The general real case is covered by the proof and by the symbolic identities.

- The full 27-component vector G₈, and not only its contraction Q, is compared on dense triples outside the slice with a second implementation. That implementation uses a separately defined octonion table and explicit octonion matrices.

- The program certifies identities, ranks and finite computations. The arguments that connect them are those written above; they have not been formalised in a proof assistant.

`mutate_glennie_global_j3o.py` applies 101 deliberate errors to the verifier, 73 in the mathematics and 28 in its completeness guards. It requires that each is detected by the specific check assigned to it. To reproduce everything:

    python3 -I -B run_r4.py
    sha256sum -c SHA256SUMS.txt

A separate floating-point search, `explore_f4_global.py`, was used only for exploration.

In 96 Riemannian and 400 quasi-Newton runs, all final values agree with 4/27 to within 10⁻⁹. This is a statement about values reached, not about convergence of the optimisers: 20 of the 96 Riemannian runs stopped with a gradient norm above the tolerance 10⁻¹¹, and 197 of the 2400 individual quasi-Newton calls ended without a success flag. No part of the proof depends on this search.

## References

1. J. C. Baez, The octonions, Bull. Amer. Math. Soc. 39 (2002), 145-205.
2. T. A. Springer, F. D. Veldkamp, *Octonions, Jordan Algebras and Exceptional Groups*, Springer, 2000.
3. C. M. Glennie, Some identities valid in special Jordan algebras but not valid in all Jordan algebras, Pacific J. Math. 16 (1966), 47-59.
4. K. McCrimmon, *A Taste of Jordan Algebras*, Springer, 2004.
