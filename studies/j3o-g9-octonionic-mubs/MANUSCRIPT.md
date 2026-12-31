# Thirteen mutually unbiased frames, Glennie's identity G₉ and a coordinate-free Q₈ on the Albert algebra

## 1. Results

J₃(𝕆) is the 27-dimensional algebra of Hermitian 3×3 octonion matrices with X∘Y = ½(XY+YX) and ⟨X,Y⟩ = tr(X∘Y). Its automorphism group is the compact group F₄. We study the F₄-invariant

Q₈(A,B,C) = ⟨C, [U_B,U_A] U_C(A∘B)⟩,  U_X Y = 2X∘(X∘Y) − X²∘Y,

which has degree 3 in each argument and vanishes on every special Jordan algebra. G₈ and G₉ are Glennie's identities in McCrimmon's normalisation ({x,y} = xy+yx), so that ⟨G₈,C⟩ = 6Q₈. Throughout, G₈ and G₉ keep McCrimmon's doubled convention ({x,y} = xy+yx = 2(X∘Y)). In the standard Jordan convention X∘Y = ½(XY+YX), used by the companion scalar study (PR #519) and its controls, the same identities hold with the G₈ and G₉ vectors halved: there ⟨G₈,C⟩ = 3Q₈ (not 6Q₈), G₈ = ∇_C Q₈ (not 2∇_C Q₈), and sup‖G₈‖² = 8/81 (not 32/81), that is one half in the vector and one quarter in the squared norm, and G₉ scales the same way. Every result below is stated in the McCrimmon scale and is unchanged by this note; the proved bound sup|Q₈| = 4/27, the 13 mutually unbiased frames and the G₉ identities are identical in either convention.

A *frame* is a set of three orthogonal primitive idempotents q₀, q₁, q₂ with sum I. Two frames are *unbiased* if all nine overlaps ⟨qᵢ,q′ⱼ⟩ equal 1/3. An element is *spin-1* if it has spectrum {1,0,−1}, that is, tr X = tr X³ = 0 and tr X² = 2. For labelled frames put X = q₀ − q₂ and **Φ₈ = Q₈(X_A,X_B,X_C)/8**. By Theorem 1, |Φ₈| ≤ 1/54. A triple is *maximal* if |Φ₈| = 1/54.

| Statement | Status |
|---|---|
| \|Q₈\| ≤ 4/27 when tr X = 0 and tr X² = 2 for each argument, with the equality case (§2) | Proved here |
| 13 pairwise unbiased frames over ℚ(√3) that contain a maximal triple; 13 is the maximum (§3) | Exact. The number 13 was already known (§8) |
| Determinant law: 54Φ₈(g,h,k) = det(g,h,k) mod 3 on all 286 triples (§3) | Exact |
| The stabiliser of a maximal triple has order 1, 27, 108 or 648, depending on what is labelled (§4) | Exact |
| Fourth frames unbiased to a fixed maximal triple form a smooth 12-manifold near four explicit solutions (§4) | Exact |
| Exactly four frames D make all four triples of {A,B,C,D} maximal; five frames with all ten triples maximal do not exist (§5) | Proved, with exact checks |
| G₈ = 2∇_C Q₈; the G₉ formula; ⟨G₉,I⟩ = 6Q₈, ⟨G₉,A⟩ = 4tr(A)Q₈, ⟨G₉,B⟩ = 4tr(B)Q₈, ⟨G₉,C⟩ = 0 (§6) | Exact |
| Q₈ is the only invariant of multidegree (3,3,3) that vanishes on quaternionic triples; false without a degree restriction (§6) | Proved in two independent ways |
| sup⟨G₉,I⟩ = 8/9 and sup‖G₈‖² = 32/81 (§6) | Proved |
| sup‖G₉‖² ≥ v = (50053 + 95489√2329)/6718464 ≈ 0.693362 (§6) | The bound is exact. **Equality is only a numerical conjecture** |
| Two-term coordinate-free formulas for Q₈ (§7) | Exact |

Letters in brackets, such as [R] or [M], name the group of checks in the accompanying program (§10).

## 2. The slice, the factorisation and the sharp bound

Write X = (d₁,d₂,d₃ | x₁,x₂,x₃) with x₁ = X₂₃, x₂ = X₃₁, x₃ = X₁₂ (the *slots*). Then tr X² = Σdᵢ² + 2Σ|xᵢ|². Let ℂ = ℝ+ℝe₁ and let ℂ³ = span(e₂,…,e₇), with coordinates (t₂+it₃, t₄+it₅, t₆−it₇). Every X splits into an H₃(ℂ)-part and a *colour part*: the complex 3×3 matrix M_X whose rows are the ℂ³-components of the slots.

The octonion units satisfy e₁e₂ = e₃, e₁e₄ = e₅, e₂e₄ = e₆, e₃e₄ = e₇.

**Automorphisms used [R].**

- (a) X ↦ RXRᵀ for a real rotation R. This includes cyclic permutations and sign changes of the slots.
- (b) For a unit octonion u, the map φ_u that fixes the diagonal and sends (x₁,x₂,x₃) to (ux₁, x₂u, ūx₃ū), and its cyclic versions. A map that fixes the diagonal and acts isometrically on the slots is an automorphism as soon as it preserves Re((x₁x₂)x₃). This is checked symbolically in u.
- (c) Aut(𝕆), acting on all slots. The derivation algebra of 𝕆 has dimension 14 and moves e₁ in 6 directions. So the orbit of e₁ is open and compact in S⁶, hence all of S⁶. The derivations that kill e₁ form an 8-dimensional algebra of traceless skew-Hermitian maps of ℂ³, which is su(3). So SU(3) acts on the rows of M_X by automorphisms that fix H₃(ℂ).

**Lemma 1.** Every triple is F₄-equivalent to one with C diagonal, with its eigenvalues in any prescribed order, and A = (d | s, t, u+ve₁) with s, t, v ≥ 0. We call the triples with C diagonal and A ∈ H₃(ℂ) the *slice*.

*Proof.*
- *C.* On the compact orbit of C choose the point that maximises Σdᵢ². If a slot were nonzero, (b) makes it real, and a rotation (a) then diagonalises that 2×2 block and increases Σdᵢ². So all slots vanish. Permutations order the eigenvalues.
- *First slot of A.* The maps in (b) fix all diagonal matrices. The map φ_u with u = x̄₁/|x₁| makes x₁ real. If x₁ = 0, do nothing.
- *Second slot of A.* If x₂ ≠ 0, let w = x₂/|x₂|, take an imaginary unit b orthogonal to w, and put a = −bw. Then Re(bw) = −⟨w,b⟩ = 0, so a is an imaginary unit. The versions of φ_b and then φ_a that act on slot 2 by left multiplication send x₂ to a(bx₂) = |x₂|, and send the real x₁ to ā(b̄x₁b̄)ā = x₁.
- *Third slot of A.* By (c), rotate Im x₃ to a non-negative multiple of e₁. The real slots do not change. ∎

**Theorem 1.** Let Δ(c) = (c₁−c₂)(c₁−c₃)(c₂−c₃).

- (i) On the slice, with a₁, a₂, a₃ the slots of A, **Q₈ = 2Δ(C)·Im(a₁a₂a₃)·Im det M_B**.
- (ii) Q₈ is alternating and does not change under A ↦ A+αI, B ↦ B+βI, C ↦ C+γI.
- (iii) If each argument has tr X = 0 and tr X² = 2, then |Q₈| ≤ 4/27.
- (iv) If C = diag(1,0,−1), A = (0 | 1,1,e₁)/√3 and tr B = 0, tr B² = 2, then |Q₈(A,B,C)| = 4/27 forces B to be purely of colour type: zero diagonal and zero H₃(ℂ)-part. Moreover √3M_B is unitary with determinant ±i.
- (v) For each sign, the triples with Q₈ = ±4/27 as in (iii) form a single F₄-orbit, with trivial stabiliser.

*Proof.* (i) and (ii) are polynomial identities in the 39 real coordinates of the slice [R]. They extend to all triples by Lemma 1.

(iii) By Lemma 1 we may work on the slice. If tr C = 0 and tr C² = 2, then Δ(C)² = 4 − 27(det C)² ≤ 4. Next, |Im(a₁a₂a₃)| ≤ |a₁||a₂||a₃|, and by Hadamard's inequality |Im det M_B| ≤ |z₁||z₂||z₃| for the rows zᵢ. The squared lengths in each product have sum at most 1, so each product is at most 3^(−3/2). Hence |Q₈| ≤ 2·2·(1/27) = 4/27.

(iv) Here |Q₈| = 4·3^(−3/2)·|Im det M_B|. So every step in the chain for B is an equality: Σ|zᵢ|² = 1 = ½tr B², the rows are orthogonal of equal length, and det M_B is imaginary.

(v) Apply Lemma 1. Equality in (iii) forces C = diag(1,0,−1), up to the order of the eigenvalues, and Im(a₁a₂a₃) = 3^(−3/2) with s = t = v = 1/√3 and u = d = 0. By (iv), √3M_B is unitary with determinant ±i, and the sign is fixed by the sign of Q₈. SU(3) acts simply transitively on such matrices. The stabiliser is trivial because A, B, C generate J₃(𝕆) [S]. ∎

The bound is attained by the **canonical triple**

C = diag(1,0,−1), A = (0 | 1, 1, e₁)/√3, B = −(0 | e₂, e₄, e₇)/√3, with Q₈ = +4/27.

**Labels.** For fixed frames, Q₈(Σaᵢpᵢ, Σbᵢqᵢ, Σcᵢrᵢ) is cubic in each of a, b, c. By (i) and (ii) it vanishes when two eigenvalues of the same argument coincide. So it equals Φ₈·Δ(a)Δ(b)Δ(c). Consequently Φ₈ does not change under cyclic relabelling of a frame, and it changes sign under a transposition.

## 3. Thirteen unbiased frames

**Upper bound.** The traceless part of the span of a frame is a 2-plane in the 26-dimensional space J₃(𝕆)₀. Two frames are unbiased exactly when these planes are orthogonal. So there are at most 26/2 = 13 pairwise unbiased frames.

**Construction, with phases [M].** Let ω = exp(2πi/3). To a labelled frame q assign u = q₀ + ωq₁ + ω²q₂ in ℂ⊗J₃(𝕆). Then u² = ū. Multiplying u by ω relabels the frame cyclically, and conjugating u reverses its orientation. Let u₁₀₀, u₀₁₀, u₀₀₁ belong to the canonical A, B, C. For g ∈ 𝔽₃³ define, **in this order**,

- u₀₀₀ = I and u₋g = ū_g on the three axes,
- u_(a,b,0) = −2 u_(a,0,0)∘u_(0,b,0) for a, b ≠ 0,
- u_(a,b,c) = −2 u_(a,b,0)∘u_(0,0,c) for c ≠ 0 and (a,b) ≠ (0,0).

With these choices, all 729 products are given by

> **−2 u_g∘u_h = ω^k(g,h) u_(g+h), k(g,h) = (g₁h₂ − g₂h₁)(h₃ − g₃) mod 3**, if g, h are linearly independent;
>
> **u_g∘u_h = u_(g+h)** if they are dependent.

Thus the rule u_(g+h) = −2u_g∘u_h without a phase is a recipe for the steps above, not a general multiplication law. Among the 624 ordered independent pairs the phase is 1, ω, ω² in 336, 144 and 144 cases. For example, −2u₁₀₀∘u₀₁₁ = ωu₁₁₁, but −2u₀₀₁∘u₁₁₀ = u₁₁₁. The phases affect only the cyclic labelling inside a frame, so they do not affect the frames as sets or the values of Φ₈.

The 27 elements are orthogonal of norm² 3. Each pair {g,−g} gives one frame, so the frames correspond to the 13 points of the projective plane PG(2,3). All 78·9 = 702 overlaps equal 1/3, and the 13 planes span J₃(𝕆)₀.

**Determinant law [T].** Orient each frame by the representative g whose first nonzero coordinate is 1. Then 54Φ₈(g,h,k) = det(g,h,k) mod 3, read as 0, +1 or −1, on all 286 triples: 52 collinear triples have value 0, 108 triangles have +1, and 126 have −1. Reversing the orientation of a frame changes the sign of every triple that contains it.

**The spin factor H₂(𝕆).** Its traceless part has dimension 9 and a frame is a line in it. So at most 9 frames are pairwise unbiased, and 9 are exhibited [M].

## 4. Stabilisers and moduli

Fix the canonical maximal triple of frames. What "the stabiliser" means depends on the labelling.

**Theorem 2 [S].**

| What must be preserved | Stabiliser in F₄ |
|---|---|
| Each of the nine idempotents | trivial |
| Each frame, with the cyclic order of its idempotents | ℤ₃³, order **27** |
| Each frame as a set; the frames A, B, C are distinguished | order **108**, with quotient ℤ₂² by ℤ₃³ |
| The set {A,B,C} of three unlabelled frames | order **648** |

The group of order 27 consists of the characters u_g ↦ χ(g)u_g of 𝔽₃³. It fixes each of the 13 frames as a set.

*Proof.* An automorphism that fixes all nine idempotents fixes A, B, C. These generate J₃(𝕆), so it is the identity. Hence an automorphism that permutes the idempotents inside the frames is determined by the permutation. On u_A, u_B, u_C such a permutation acts by u ↦ ωᵏu if it is even, and by u ↦ ωᵏū if it is odd. The construction in §3 leaves only one candidate for the images of all 27 elements, and the candidate is an automorphism exactly when it respects the 729 products and complex conjugation. This finite test was carried out for all 6³ = 216 permutations inside the frames, and for all 6·216 = 1296 when A, B, C may also be permuted. The survivors number 108 and 648. The 108 are exactly the permutations whose three signs have product +1, as the sign rule for Φ₈ requires. The 27 with all signs +1 are the characters. ∎

In particular, the cyclic permutation (A,B,C) ↦ (B,C,A) is induced by an automorphism, namely u₁₀₀ ↦ u₀₁₀ ↦ u₀₀₁ ↦ u₁₀₀.

**The space of fourth frames [V].** Now fix the three frames **with all nine idempotents labelled**, and let D range over labelled frames unbiased to them. In terms of u_D these are twelve real linear conditions, ⟨u_D,u_X⟩ = ⟨u_D,ū_X⟩ = 0 for X = A, B, C, on the 24-dimensional orbit of labelled frames.

- At the four points D = [1:±1:±1] the conditions have rank 12. Near each of them **the solution space is a smooth manifold of dimension 24 − 12 = 12**. It does not matter whether D is labelled, because the six labellings of D are isolated from each other.
- The stabiliser of the labelled base is trivial, and all labelled maximal triples of a given sign are equivalent. So this is also the local moduli space of quadruples that contain a labelled maximal base.
- At the six other grading frames, which lie on the sides of the triangle ABC, the rank is only 10. The linearised solution space has dimension 14 there, and we do not claim smoothness.
- Not every solution comes from the grading. An explicit frame D has 54Φ₈ = (0, 1, −1) on (ABD, ACD, BCD), and the reversed frame has (0, −1, 1).

**Unlabelled frames.** If the idempotents in the base are not labelled, one must divide the solution space by the group of order 108. This group permutes the four points [1:±1:±1] transitively, and each has isotropy ℤ₃³. On the 12-dimensional tangent space at [1:1:1], ℤ₃³ acts with the weights ±eᵢ and ±(eᵢ−eⱼ), i < j. The 26 nontrivial characters fix subspaces of codimension 6, 8 and 10, in 8, 6 and 12 cases. So the moduli space of unlabelled frames has nontrivial finite isotropy at these points: it is an orbifold there, and the smoothness statement above refers to the labelled base.

## 5. Rigidity of the maximal extension

**Theorem 3.** Let A, B, C be the canonical frames. If all four triples of {A,B,C,D} are maximal and D is unbiased to A, B, C, then D is one of the four unlabelled frames [1:±1:±1] of the grading. With labelled idempotents these are 24 frames.

*Proof.*

*Step 1. The plane of D lies in the span of the eight mixed degrees g ∈ {±1}³.* Label D as (p₀,p₁,p₂).

- Consider the triple (A,D,C). It is maximal, so |Q₈(A,X,C)| = 4/27 for X = p₀−p₂. Theorem 1(iv) applies, since A and C are the canonical elements, and shows that X lies in the colour part.
- A cyclic relabelling of D does not change Φ₈. So the same holds for X′ = p₁−p₀. The elements X and X′ span the traceless plane of D, hence the whole plane lies in the colour part.
- The colour part is the span of the u_g with nonzero B-exponent, and H₃(ℂ) is the span of the nine others [T]. So only degrees with **nonzero B-exponent** occur in D.
- Let σ be the automorphism with A ↦ B ↦ C ↦ A. It maps the pair (C,A) to (A,B) and permutes the exponents cyclically. The triple (A,B,D) is maximal, so (C,A,σ⁻¹D) is maximal, and by the previous points σ⁻¹D has only degrees with nonzero B-exponent. Applying σ, D has only degrees with **nonzero C-exponent**. The same argument with σ² and the triple (B,C,D) gives **nonzero A-exponent**.

*Step 2.* So u_D = Σ z_g u_g over the eight g ∈ {±1}³. Compare the components of degree −g in u_D² = ū_D. If h, k ∈ {±1}³ and h+k = −g, then h = k = g [T]. Since u_g² = u₋g and ū_g = u₋g, this gives z_g² = z̄_g. So z_g is 0 or a cube root of unity.

*Step 3.* From ‖u_D‖² = 3 = ‖u_g‖² we get Σ|z_g|² = 1. So exactly one z_g is nonzero, and u_D = ωᵏu_g. The eight degrees ±g give four unlabelled frames, and the cube root of unity together with the sign of g gives their six labellings. By the determinant law, all four occur. ∎

**Corollary.** At most **four** frames can be pairwise unbiased with every triple maximal. In a set of five, the fourth and the fifth would both be among the frames of Theorem 3. Any two of those are collinear with one of A, B, C, so the triple they form with it has Φ₈ = 0 [T]. As a combinatorial check, PG(2,3) has 234 four-point sets without a collinear triple and no such five-point set.

By §4 the four extensions are equivalent to each other under automorphisms that preserve each of the frames A, B, C.

## 6. Glennie's identities

G₉(x,y,z) = H₉(x,y,z) − H₉(y,x,z), where H₉ = {U_x z, U_(y,x)U_z y²} − U_xU_zU_(x,y)U_y z.

**Vanishing on special algebras [G].** In the free associative algebra, H₈ = xyzyxzxy + yxzxyzyx and H₉ = xzxxzyyzy + yzyyzxxzx. Both are symmetric in x and y, so G₈ = G₉ = 0 there, and therefore on every special Jordan algebra.

**Identities on J₃(𝕆) [G].** The following hold for all A, B, C:

- G₈ = 2∇_C Q₈.
- G₉(A,B,C) = A∘G₈(B,C,A) + B∘G₈(C,A,B) − C∘G₈(A,B,C) = 2(A∘∇_A + B∘∇_B − C∘∇_C)Q₈.
- ⟨G₉,I⟩ = 6Q₈, ⟨G₉,A⟩ = 4tr(A)Q₈, ⟨G₉,B⟩ = 4tr(B)Q₈, ⟨G₉,C⟩ = 0.

They are polynomial identities in the 39 coordinates of the slice, and extend by invariance. All of them were also checked on dense integer and rational triples off the slice with nonzero traces. We make no claim about the free Jordan algebra. For traceless arguments, only ⟨G₉,I⟩ is nonzero.

### Uniqueness of Q₈ in low degree

"Quaternionic triple" means a triple in H₃(ℍ′)³ for some quaternion subalgebra ℍ′ ⊂ 𝕆.

**Theorem 4.** Let f(A,B,C) be an F₄-invariant **multihomogeneous** polynomial that vanishes on all quaternionic triples.

- If f has multidegree (3,3,3), then f = βQ₈ with a constant β.
- If f has multidegree (4,3,3), then f = β·tr(A)·Q₈ with a constant β. The same holds for multidegrees (3,4,3) and (3,3,4), with tr(B) and tr(C).

So the four pairings of G₉ had to be multiples of Q₈ and tr(·)Q₈. Only the constants 6, 4, 4, 0 depend on the calculation.

**Remark (the degree restriction is necessary).** An invariant that is cubic in B and vanishes on quaternionic triples need not be of the form β(A,C)·Q₈. Take

f(A,B,C) = Q₈(A, [L_A,L_C]B, C), where L_X Y = X∘Y.

It is F₄-invariant of multidegree **(6,3,6)**: the bracket [L_A,L_C]B has multidegree (1,1,1) and Q₈ is cubic in its middle argument, giving (3+3, 3, 3+3) = (6,3,6). It vanishes on quaternionic triples, because H₃(ℍ′) is closed under the product. But for

A = (0 | 1,1,e₁), B = (0 | e₂,e₄,e₆), C = diag(1,0,−1)

one finds **Q₈(A,B,C) = 0 and f(A,B,C) = −1/4**, and the exact rational homogeneity f(2A,B,C) = 2⁶f = −16, f(A,2B,C) = 2³f = −2, f(A,B,2C) = 2⁶f = −16 confirms the multidegree (6,3,6) [U].

*Proof of Theorem 4.* By Lemma 1, f is determined by its values on the slice. Let C = diag(c), A ∈ H₃(ℂ), let w be the coordinates of the H₃(ℂ)-part of B, and let z₁, z₂, z₃ ∈ ℂ³ be the rows of M_B.

1. *Colour invariants.* f is SU(3)-invariant in the rows and has degree at most 3 in them. The spaces of invariants of degree 0, 1, 2, 3 have dimensions 1, 0, 9, 2. They are spanned by the constants, the real and imaginary parts of the Gram matrix ⟨zᵢ,zⱼ⟩, and Re det M_B and Im det M_B. So f = f₀(A,C,w) + Σ f_ij(A,C,w)·(Gram terms) + p(A,C)·Re det M_B + q(A,C)·Im det M_B.
2. *No Gram terms.* If all zᵢ are complex multiples of e₂, the triple lies in H₃(ℍ′) with ℍ′ = span(1,e₁,e₂,e₃). Then f = 0 and det M_B = 0. The matrix 0 and the rank-one Hermitian matrices (λᵢλ̄ⱼ) span all Gram terms, so f₀ = 0 and f_ij = 0. Hence f = p·Re det M_B + q·Im det M_B.
3. *Real A.* For real A and B = (0 | e₂,e₄,e₆), the triple is quaternionic for span(1,e₂,e₄,e₆), and det M_B = 1. So p(A,C) = 0.
4. *Reversal of e₁.* The automorphism of 𝕆 with e₁ ↦ −e₁, e₂ ↦ e₂, e₄ ↦ e₄ conjugates A and M_B. So p(Ā,C) = p(A,C) and q(Ā,C) = −q(A,C). In particular q(A,C) = 0 for real A. Hence f(A,·,C) = 0 whenever A is real.
5. *Divisibility by stv.* Let A = (d | s, t, u+ve₁). The diagonal phase maps φ_u with unit u ∈ ℂ, and their cyclic versions, preserve det M_B, a₁a₂a₃ and C. If s = 0 or t = 0, they make the two other slots real; if v = 0, A is real already. So p and q vanish in each case. Thus p and q are divisible by stv.
6. *Divisibility by Δ(C).* If cᵢ = cⱼ, then a map φ_u and a rotation in the (i,j)-plane fix C and make the (i,j) slot of A zero. After Lemma 1 is applied again, stv = 0. So p and q vanish and are divisible by cᵢ−cⱼ.
7. *Multidegree (3,3,3).* The product stvΔ(C) already has degree 3 in A and 3 in C. So p and q are constant multiples of it. By step 4, p is even in v, so p = 0. By Theorem 1(i), f is a multiple of Q₈.
8. *Multidegree (4,3,3).* Now p and q are stvΔ(C) times a linear form in d₁, d₂, d₃, s, t, u, v. Conjugation by diag(±1,±1,±1) multiplies the three slots by signs with product +1. It preserves stv, det M_B and C, and each slot can be given the sign −1. So the terms with s, t, u and v cannot occur. The remaining form Σβᵢdᵢ is even in v, so stvΔ(C)Σβᵢdᵢ is odd in v, and p = 0 by step 4. So q = stvΔ(C)·Σβᵢdᵢ, which by step 5 reads q = Im(a₁a₂a₃)Δ(C)Σβᵢdᵢ for general A ∈ H₃(ℂ). Cyclic permutation preserves det M_B, Im(a₁a₂a₃) and Δ(C), so β₁ = β₂ = β₃. Multidegrees (3,4,3) and (3,3,4) follow by permuting the arguments, since Q₈ is alternating. ∎

The ingredients of steps 1–8 are checked exactly [U].

**A second, independent proof by exact ranks [U, F].** Decompose f by the traces of its arguments. It is enough to consider invariants of J₃(𝕆)₀³ of each multidegree (a,b,c) ≤ (4,3,3), 80 cases in all.

- The dimension of each space of invariants is computed from F₄ characters, for example 77 at (3,3,3) and 126 at (4,3,3).
- In every case, products of the trace forms ⟨m₁,m₂⟩ of Jordan monomials attain this rank on 130 explicit integer triples. So they span all invariants.
- Their restrictions to 130 explicit integer triples in H₃(ℍ)₀³ have full rank in 79 cases, and rank 76 = 77 − 1 at (3,3,3).

So the kernel of the restriction to H₃(ℍ)₀³ is one-dimensional at (3,3,3), spanned by Q₈, and zero in the other 79 cases. For multidegree (4,3,3) on J₃(𝕆)³ this leaves exactly tr(A)Q₈. The ranks are computed modulo the prime 2⁶¹−1. A modular rank is a lower bound for the rational rank, and the character dimension, or the known kernel element Q₈, gives the matching upper bound. So the conclusion is rigorous.

### Suprema

In the first two rows the supremum is over all traceless arguments with tr X² = 2; it is attained at spin-1 elements. In the third row the arguments are spin-1.

| Quantity | Supremum | Basis |
|---|---|---|
| ⟨G₉,I⟩ = 6Q₈ | 8/9 | Theorem 1 |
| ‖G₈‖² = 4‖∇_C Q₈‖² | 32/81 | Theorem 1 and Banach's theorem; attained at the canonical triple |
| ‖G₉‖², spin-1 arguments | v ≤ sup ≤ 32/9 | Both ends proved; the upper one is crude. **sup = v is a numerical conjecture** |

*The bound for G₈.* Fix A and B. Then p(C) = Q₈(A,B,C) is a homogeneous cubic form on the Euclidean space J₃(𝕆)₀, and |p| ≤ M = (4/27)·2^(−3/2) on its unit sphere. By Banach's theorem [2,5], the symmetric trilinear form T with T(C,C,C) = p(C) has the same norm M. So ‖∇p(C)‖ = 3·sup_{|H|=1}|T(C,C,H)| ≤ 3M‖C‖² = 6M. Since Q₈ does not change under shifts by I, the gradient is traceless. Hence ‖G₈‖² ≤ 4·36M² = 32/81. For spin-1 elements the multiplication operator L_X has norm 1, because its eigenvalues are the numbers (dᵢ+dⱼ)/2. So the formula for G₉ gives ‖G₉‖² ≤ (3·√(32/81))² = 32/9.

**The lower bound v belongs to a different orbit [N].**

- At the canonical triple, G₉ = (4/9)(A²+B²−C²) and ‖G₉‖² = 160/243 ≈ 0.6584 < v.
- Put y = (123−√2329)/192, x = (1−y)/2, w = (50−√2329)/19, m = (1−10w²)/9, ℓ = √(1−w²), n = −w(1+m)/ℓ and k = √(1−m²−n²). All radicands are positive. Let R be the real matrix with rows √x(1,0,0), √y(w,ℓ,0), √x(m,n,k), and let

 C = diag(1,0,−1), A = (0 | √x, √y, √x·e₁), M_B = diag(1,1,i)·R, B with zero H₃(ℂ)-part.

- These are spin-1 elements. Direct evaluation of the definition of G₉ gives **‖G₉‖² = v** exactly. The value v is a root of 272097792v² − 4054293v − 128000000.
- The point solves the critical equations of a four-parameter family that contains it exactly.
- The frames of A and C are not unbiased, since ⟨(A²)₀,(C²)₀⟩ = y − 1/3 ≠ 0. Also Q₈ ≈ 0.1431 there, below 4/27 ≈ 0.1481.

## 7. Q₈ without coordinates

**Invariant dimensions [F].** These come from integer weight multiplicities and the Weyl group of order 1152.

| Space of F₄-invariants | Dimension |
|---|---|
| Degree (3,3,3) on (J₃(𝕆)₀)³ | 77 |
| Alternating ones, Inv Λ³S³(26) | **8** |
| Inv(273⊗273⊗273), all alternating | **2** |

Here Λ²(26) = 52 ⊕ 273 with both parts irreducible. For traceless A, the element A∧(A²)₀ lies in the 273, because L_A and L_(A²) commute. This is why two terms suffice below.

**Theorem 5 [C].** Let a = A₀ be the traceless part of A and a′ = (A₀²)₀, and define b, b′, c, c′ likewise. Let Alt be the signed sum of the 8 terms obtained from a↔a′, b↔b′, c↔c′. For all A, B, C ∈ J₃(𝕆), with arbitrary traces,

> **Q₈ = 2·Alt⟨(a∘b)∘(b′∘c), c′∘a′⟩ + ¾·Alt⟨a,b⟩⟨b′,c⟩⟨c′,a′⟩**
>
> **Q₈ = ⅛·Alt N(a×b, b′×c, c′×a′) + ½·Alt⟨a,b⟩⟨b′,c⟩⟨c′,a′⟩**

Here x×y = 2x∘y − tr(x)y − tr(y)x + (tr x tr y − ⟨x,y⟩)I and N(x,y,z) = ⟨x×y,z⟩.

Both are polynomial identities in the 39 coordinates of the slice. They were also checked on dense integer and rational triples off the slice with nonzero traces.

- The two invariants on the right are independent, and neither vanishes on H₃(ℂ). Q₈ is the only combination that does, up to scale.
- For unbiased frames the second term is zero.
- "Two terms" refers to a basis of the 2-dimensional space above. We did not prove that no shorter expression exists.

## 8. Relation to the literature

This section is based on a limited search, not on a full review.

- **Thirteen frames.** The existence of 13 unbiased frames in the octonionic projective plane and their maximality are due to Cohn, Kumar and Minton [4, Theorem 8.3]. They also show that such systems are not unique.
- **The grading.** The ℤ₃³-grading of the Albert algebra is known; see Draper and Martín [6].
- **Quaternionic bases.** Chterental and Đoković [3] proved that ℍⁿ has at most 2n+1 mutually unbiased bases, so at most 7 for n = 3. In Problem 6.3 they ask for **all maximal sets in ℍ³**, and they report a 3-parameter family of four bases that contains the complex one. For ℍ², where the bound 5 is attained, see also Buckley and Waldron [1].
- **Recent claim for ℍ³.** A preprint of MacGregor [8], version 1 dated 9 December 2026 and since revised, claims that **five bases do not exist in ℍ³, so that the maximum is four**, and reports a Lean 4 formalisation. The preprint states that its text and proofs were generated by AI. It is not peer reviewed as far as we know, and we did not check its proof or its Lean code. It says that the classification of the sets of four remains unsettled, so Problem 6.3 would not be completely solved even if the claim is correct. Our numerical search (§9) agrees with the claim but proves nothing.
- **Not found in our search:** the determinant law for Φ₈, the stabiliser table, the rigidity theorem and the limit of four frames, the 12-dimensional moduli, G₈ = 2∇_C Q₈, the G₉ formula, Theorem 4, Theorem 5 and the value v. The older literature on s-identities (McCrimmon, Thedy, Medvedev) was not searched systematically, so we make no claim of priority.

## 9. Numerical exploration (not part of any proof)

| Search | Result |
|---|---|
| Fourth frames with prescribed Φ₈ values (20 targets, 16 starts each) | All 320 runs solved, including (0,0,0). This suggests that every value in [−1/54, 1/54]³ occurs |
| The same with targets (±1,±1,±1) | Always one of the four frames of Theorem 3 |
| Unbiased sets in H₃(ℍ) | Sets of 4 are found. Searches for 5, 6 and 7 always stall, with best residuals 0.014, 0.077 and 0.168 |
| ‖G₉‖² over spin-1 and over general traceless triples | 48 of 48 starts reach v in both cases |
| Hessian of ‖G₉‖² at its maximiser, C fixed | 20 negative, 28 zero, 0 positive eigenvalues |

## 10. Exact verification

The program `verify_j3o_g9_mubs.py` uses only the Python standard library. Its arithmetic consists of integers, rationals, integer polynomials, the fields ℚ(√3,i) and ℚ(√2329) with square-root extensions, and residues modulo 2⁶¹−1 for the lower bounds on ranks in §6. It uses no floating-point numbers.

**Fixed table of checks.** The program contains a literal table of **116** named checks. For each one the table states how many items the check must visit, for example 286 triples, 702 overlaps or 39 slice coordinates. The run fails if a check is missing, extra, repeated, out of order or shortened, or if any check fails. The domains are also compared with independent enumerations: the 286 triples, the 39 coordinates and the ten grading frames outside the base. Each check additionally records the operands it actually evaluated — the 286 distinct triples, the 78 distinct frame pairs, the 27 distinct phase tuples, the ten distinct tangent frames, the 9 distinct derivative directions, the 27 distinct gradient components and E(k) directions, the 260 rank points and the 30 distinct multidegrees — and re-validates the slice domain on the exact arguments after construction, so a skipped, repeated or substituted evaluation fails the run. The command line is parsed strictly: unknown flags, unknown section names, repeated --only flags and missing option values exit with code 2, and a partial --only run is marked "partial_run": true and "full_certificate": false in its JSON report, so it can never masquerade as a full certificate.

**What the number 116 means.** It counts recorded predicates, not independent theorems. Five of them concern source hygiene and completeness, and five only confirm that a polynomial identity is tested on the whole slice.

| Group | Content |
|---|---|
| H, A | Source hygiene and completeness of the table; octonions and Jordan product |
| R | §2 |
| M, T | §3 and the combinatorics in §5 |
| S, V | §4 |
| G, N | §6: identities, suprema and the witness for v |
| U | Theorem 4, both proofs, and the counterexample |
| C, F | §7 and the dimensions used in §6 |

**Mutation test.** `mutate_j3o_g9_mubs.py` applies 180 single deliberate errors to the verifier plus 5 command-line regression cases (185 in all). 132 of them change an algebraic rule, a construction or a hypothesis (in one case, the direction of a comparison), and none merely replaces an expected number. The other 53 remove or shorten verification work, break source hygiene or probe the strict command line (unknown flags, repeated or unknown --only, a missing option value, an ignored input flag). Every named error uses a strictly unique textual replacement, enforced programmatically. Each error must be detected first by the check assigned to it, and every one of the 116 checks has at least one assigned error. Three sweeps in addition omit each of the 286 triples, each of the 39 slice coordinates and each of the 10 grading frames, one at a time (335 edits). All 185 errors and all 335 omissions are detected.

To reproduce everything:

    python3 -I -B run_r4.py
    sha256sum -c SHA256SUMS.txt

The first command runs both programs in three interpreter modes, requires byte-identical output, and records the SHA-256 digest of every file.

## 11. Limits

- The program certifies identities, ranks and finite computations. The arguments that connect them (Lemma 1, Theorems 1–4, the bound for G₈) are the written ones above. They have not been formalised in a proof assistant.
- Two standard results are quoted: Banach's theorem on symmetric multilinear forms, and that the dimension of the invariants can be computed from the characters of F₄.
- Open: the exact supremum of ‖G₉‖², the global shape of the 12-dimensional space of fourth frames, and an independent check of the maximum number of unbiased frames in H₃(ℍ).

## References

1. Z. Buckley, S. Waldron, Quaternionic MUBs in ℍ² and their reflection symmetries, [arXiv:2509.01859](https://arxiv.org/abs/2509.01859).
2. S. Banach, Über homogene Polynome in (L²), Studia Math. 7 (1938), 36–44.
3. O. Chterental, D. Ž. Đoković, On orthostochastic, unistochastic and qustochastic matrices, Linear Algebra Appl. 428 (2008), 1178–1201, [arXiv:0708.4051](https://arxiv.org/abs/0708.4051).
4. H. Cohn, A. Kumar, G. Minton, Optimal simplices and codes in projective spaces, Geom. Topol. 20 (2016), 1289–1357, [arXiv:1308.3188](https://arxiv.org/abs/1308.3188).
5. S. Friedland, L. Wang, Spectral norm of a symmetric tensor and its computation, [arXiv:1808.03864](https://arxiv.org/abs/1808.03864).
6. C. Draper, C. Martín, Gradings on the Albert algebra and on 𝔣₄, Rev. Mat. Iberoam. 25 (2009), 841–908, [arXiv:math/0703840](https://arxiv.org/abs/math/0703840).
7. K. McCrimmon, *A Taste of Jordan Algebras*, Springer, 2004.
8. R. R. MacGregor, At most four mutually unbiased bases in quaternionic dimension three, preprint, December 2026, [hexagon:2612.01010](https://hexagonmath.org/abs/2612.01010).
