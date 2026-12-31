# Sharp full-vector Glennie bounds and a reusable F₄ reduction on the Albert algebra

## 1. Results

J₃(𝕆) is the 27-dimensional algebra of Hermitian 3×3 octonion matrices with X∘Y = ½(XY+YX), ⟨X,Y⟩ = tr(X∘Y), ‖X‖² = tr X², and automorphism group F₄. X₀ = X − ⅓tr(X)I is the traceless part, L_X Y = X∘Y, and an element is *spin-1* if its spectrum is {1,0,−1}. G₈ and G₉ are Glennie's identities and Q₈ = ⅓⟨G₈(A,B,C),C⟩ (§2). Γ₂ and Γ₃ are the Gram matrices of (A₀,B₀) and (A₀,B₀,C₀).

| Statement | Tag | Status |
|---|---|---|
| **Theorem 1.** If A is diagonal and B is in normal form, ‖G₈(A,B,C)‖² is a product of three factors, one for each argument | N2_provisional | proved |
| **Theorem 2.** sup‖G₈‖² = 8/81 on spin-1 triples and on all traceless triples of squared norm 2 | value N0, proof N2_provisional | proved, sharp |
| **Theorem 3.** Equality: two F₄-orbits of spin-1 triples; a circle of orbits among all traceless normalised triples | N2_provisional | proved |
| **Theorem 4.** ‖G₈‖² ≤ det Γ₂·(det Γ₃)²/2592 and Q₈² ≤ (det Γ₃)³/23328 for *all* triples; both sharp | N2_provisional | proved |
| **Theorem 5.** The only positive critical values of ‖G₈‖² on the product of the three spheres are 2/27 and 8/81; every local maximum is global | N2_provisional | proved |
| **Theorem 6.** Reduction from 81 to 29 dimensions, complete on all strata | N0 in substance; strata tables and normal form N1 | proved |
| **Theorems 7-9.** Collision divisibility, multiplicities, residual factors, for nonzero polynomials | N1 | proved |
| **Counterexamples 1-2** | N1 | proved |
| **Theorem 10.** For traceless A,B,C, the pairing of G₉ with each unital Jordan word of degree ≤ 2 is an explicit scalar times Q₈. At squared norms 2 the sharp suprema are 8/9 for the words I, A², B² and 8/27 for C² | N1 | proved |
| **Theorem 11.** Sharp bound ‖[A,B,C]‖² ≤ ¼‖B₀‖²(‖A₀‖²‖C₀‖²−⟨A₀,C₀⟩²), hence 2 on spin-1 triples, with all equality cases | inequality N1 (it follows quickly from [8]); classification of equality N2_provisional | proved |

**Tags.** N0: known, or taken from an earlier study. N1: a routine extension. N2_provisional: not known to us. Only a limited check of the literature was made, so every such tag is provisional and no priority is claimed. Symmetry reduction as such is not claimed as new.

**Not proved.** The exact supremum of tr(A∘B∘C) on spin-1 triples (§6), the supremum of ‖G₉‖² for a general traceless C (§7), and the critical points of ‖G₈‖² restricted to spin-1 triples are open here.

Names in brackets, such as [P.vector_norm_product_formula], are checks in `verify_f4_glennie_reduction.py`.

## 2. Conventions and controls

Write X = (d₁,d₂,d₃ | x₁,x₂,x₃) with x₁ = X₂₃, x₂ = X₃₁, x₃ = X₁₂, so ‖X‖² = Σdᵢ²+2Σ|xᵢ|². The units satisfy e₁e₂ = e₃, e₁e₄ = e₅, e₂e₄ = e₆, e₃e₄ = e₇. Let ℂ = ℝ+ℝe₁ and 𝕆 = ℂ⊕ℂ³, with coordinates z = (t₂+it₃, t₄+it₅, t₆−it₇) on ℂ³. Then

(a,z)(b,w) = (ab − Σzₖw̄ₖ, aw + b̄z + conj(z×w)).  (2.1)

So SU(3) acts on ℂ³ by automorphisms of 𝕆 that fix ℂ. For X let X_ℂ ∈ H₃(ℂ) be its complex part and M_X the complex 3×3 matrix whose rows are the ℂ³-parts of the slots. SU(3) acts by M_X ↦ M_X U and fixes X_ℂ.

With U_XY = 2X∘(X∘Y)−X²∘Y, {X,Y,Z} = 2((X∘Y)∘Z+(Z∘Y)∘X−(X∘Z)∘Y) and its polarised form U_{X,Y}Z = U_{X+Y}Z−U_XZ−U_YZ = {X,Z,Y},

- H₈(X,Y,Z) = {U_XU_YZ, Z, X∘Y} − U_XU_YU_Z(X∘Y), G₈(A,B,C) = H₈(A,B,C) − H₈(B,A,C);
- H₉(X,Y,Z) = 2(U_XZ)∘(U_{Y,X}U_ZY²) − U_XU_ZU_{X,Y}U_YZ, G₉(A,B,C) = H₉(A,B,C) − H₉(B,A,C).

In the free associative ring H₈ = ½(xyzyxzxy+yxzxyzyx) and H₉ = xzxxzyyzy+yzyyzxxzx, so G₈ = G₉ = 0 on special algebras [N.free_ring_normalisation_and_vanishing].

**One scalar.** Three expressions for Q₈ agree: ⅓⟨G₈(A,B,C),C⟩, ⟨(U_AU_B−U_BU_A)C, U_C(A∘B)⟩, and ⟨C, (U_BU_A−U_AU_B)U_C(A∘B)⟩. The second and third are equal because each U_X is self-adjoint. The program implements the third, and compares it with the first as a polynomial identity on the slice and with the second on dense triples [R.G8_pairings…, O.polarised_U_and_three_forms_of_Q8].

In particular ⟨G₈,C⟩ = 3Q₈ here and 6Q₈ in the doubled scale below refer to the same fixed Q₈.

**Two scales for G₈.** Some work puts {x,y} = 2x∘y in the last slot of H₈. This gives 2G₈, the pairing 6Q₈ and the squared norm 32/81, with Q₈ unchanged. In this paper ⟨G₈,C⟩ = 3Q₈ and the squared norm is 8/81. G₉ is always in the scale above.

**Controls [N].** With C = diag(1,0,−1), A = (0 | 1,1,e₁):

| B | Q₈ | ‖G₈‖² | normalisation | Q₈ | ‖G₈‖² |
|---|---|---|---|---|---|
| (0 \| e₂,e₄,e₇) | −4 | 72 | A/√3, B/√3 | −4/27 | 8/81 |
| (0 \| 1+e₂,1+e₄,1+e₆) | 0 | 40 | A/√3, B/√6 | 0 | 5/729 |

These come from an evaluator that starts from the seven oriented Fano lines and multiplies honest 3×3 octonion matrices, in exact arithmetic over ℚ(√2,√3). It shares no algebra code with the main evaluator, which uses (2.1) and a component formula. The two agree on the 64 unit products, on all 378 basis products and on dense triples [O].

## 3. The reduction from 81 to 29 dimensions

### 3.1 Normal form

The *slice* 𝒮 is the set of triples (A,B,C) with

C = diag(λ₁,λ₂,λ₃), λ₁ ≥ λ₂ ≥ λ₃; A = (d | s, t, u+ve₁), s,t,v ≥ 0; B = (β | wᵢ+zᵢ), wᵢ ∈ ℂ, zᵢ ∈ ℂ³.

**Lemma 1.** Every triple is F₄-equivalent to one in 𝒮.

*Proof.* On the compact orbit of C choose the point that maximises the sum of squares of the diagonal. The maps (x₁,x₂,x₃) ↦ (ux₁, x₂u, ūx₃ū) with |u| = 1, and their cyclic versions, preserve the diagonal, the slot norms and Re((x₁x₂)x₃) [F.slot_twist_preserves_the_triple_form]. Hence they preserve norm, trace and determinant, and are automorphisms.

If a slot of the chosen point were nonzero, such a map would make it real, and a real rotation X ↦ RXRᵀ [F.real_rotation_is_an_automorphism] would diagonalise that 2×2 block and increase the sum. So all slots vanish; permutations order the λᵢ. The stabiliser of a diagonal element contains Spin(8), acting on the slots by its three 8-dimensional representations. Spin(8) is transitive on the unit sphere in slot 1.

The stabiliser Spin(7) of a point is transitive on the unit sphere in slot 2, with stabiliser G₂, and G₂ is transitive on the unit sphere of Im 𝕆 in slot 3. If one of the first two slots is zero, choose any unit vector there and use the same subgroups; this still gives a representative in 𝒮. ∎

### 3.2 The last quotient

For B put G = M_BM_B* (Hermitian, 9 real entries) and δ = det M_B.

**Lemma 2.** The map M ↦ (MM*, det M) induces a bijection from ℂ^{3×3}/SU(3) onto

𝓖 = {(G,δ) : G ⪰ 0, |δ|² = det G}.

*Proof.* The relation is [F.gram_syzygy_and_e2_as_cofactor_norm]. *Onto:* take M = √G·U with U ∈ U(3). If det G ≠ 0, choose det U to match δ; if det G = 0, then δ = 0. *One-to-one:* if MM* = M′M′*, then M′ = MU for some U ∈ U(3). If rank M = 3, then δ = δ′ gives det U = 1. **If rank M ≤ 2**, some unit vector n satisfies Mn = 0. Replace U by RU, where R fixes n^⊥ and multiplies n by the inverse of det U.

Then MRU = MU and det(RU) = 1. ∎

**The quotient is a homeomorphism.** The map M ↦ (MM*, det M) is continuous and SU(3)-invariant, and it is proper because ‖M‖² = tr G. A proper continuous bijection from ℂ^{3×3}/SU(3) onto the closed set 𝓖 is a homeomorphism. So a continuous SU(3)-invariant function of M is a continuous function of (G,δ). No continuous choice of √G·U is needed.

**Theorem 6.** Let 𝓡 be the set of (λ,d,s,t,u,v,β,w,G,δ) with λ₁ ≥ λ₂ ≥ λ₃, s,t,v ≥ 0 and (G,δ) ∈ 𝓖.

1. *Dimension.* dim 𝓡 = 3+3+4+3+6+(9+2−1) = 29 = 81−52.

2. *Completeness.* The natural map π: 𝓡 → J₃(𝕆)³/F₄ is continuous, proper and **surjective**. It is injective where λ₁ > λ₂ > λ₃ and s,t,v > 0. *Only the last quotient, by SU(3), is bijective at every rank*; π itself may identify points of 𝓡 on the other strata.

3. *Polynomials.* Every F₄-invariant polynomial restricts to a polynomial in the coordinates of 𝓡. This polynomial is unique modulo the single relation (Re δ)²+(Im δ)² = det G; equivalently, there is exactly one representative of degree ≤ 1 in Re δ.

4. *No hidden extremisers.* If K ⊂ J₃(𝕆)³ is compact and F₄-invariant and F is continuous and F₄-invariant, then max_K F = max F over the compact set π⁻¹(K/F₄). Every F₄-orbit of maximisers in K, on any stratum, has a representative in 𝓡.

*Proof.* (2) The orbit map 𝒮 → J₃(𝕆)³/F₄ is continuous and constant on SU(3)-orbits, so by the homeomorphism above it descends to a continuous map π. Surjectivity is Lemma 1 with Lemma 2. Norms are preserved and 𝓡 is closed, so π is proper. On the open set, C determines λ, and its stabiliser is exactly Spin(8). The numbers d, |a₁|, |a₂|, |a₃| and Re(a₁a₂a₃) determine d,s,t,u,v.

The stabiliser of A in Spin(8) is SU(3), and Lemma 2 applies. (3) The restriction to 𝒮 is SU(3)-invariant in three vectors of ℂ³. By the first fundamental theorem for SU(3) it is a polynomial in ⟨zᵢ,zⱼ⟩, det M and its conjugate, so in G, Re δ and Im δ. *Uniqueness:* let p be a polynomial that vanishes on 𝓡.

The relation is monic of degree 2 in Re δ, so division leaves p ≡ a + b·Re δ, where a and b do not contain Re δ. If G ≻ 0 and (Im δ)² < det G, both signs Re δ = ±(det G−(Im δ)²)^{1/2} ≠ 0 occur in 𝓖, with all other coordinates unchanged. Hence a = b = 0 at all these points. They form an open set in the space of the remaining coordinates, so a and b are the zero polynomials [F.both_signs_of_Re_det_on_an_open_set].

(4) π⁻¹(K/F₄) is compact because π is proper, and π is onto. ∎

Part (4) needs no injectivity: on degenerate strata π is still onto, and only some redundancy remains.

**Reconstruction.** Given (G,δ), M may be taken lower triangular with real M₁₁, M₂₂ ≥ 0. An invariant polynomial is rewritten in G and δ by successive elimination of leading monomials on this section. With mx > my > … > p, the leading monomials of g₁₁,g₂₂,g₃₃,g₂₁,g₃₁,g₃₂,δ are p², r², mx², p·q, p·x, r·y, p·r·m. The remainder must be exactly zero, otherwise the program rejects the input.

### 3.3 Strata

Dimensions of stabilisers in F₄, from the exact rational rank of 52 explicit derivations [L_X,L_Y] [F.stabilisers_…, F.alignment_…, F.rank_strata…]. Every row of the tables below is tested with at least one witness, both for the pair (C,A) and with a generic B. For a *generic* B the dimension of the stabiliser of the triple depends only on the stabiliser H of (C,A):

| H | F₄, 52 | Spin(9), 36 | Spin(8), 28 | Spin(7), 21 | G₂, 14 | SU(3), 8 |
|---|---|---|---|---|---|---|
| with generic B | 28 | 14 | 8 | 3 | 0 | 0 |

*C alone:* distinct eigenvalues, Spin(8); one repeated eigenvalue, Spin(9); scalar, F₄.

- **C with distinct eigenvalues.** The diagonal of A plays no role. The rows are disjoint.

| Slots of A | Stabiliser of (C,A) |
|---|---|
| three nonzero, normal form with v > 0 | SU(3) |
| three nonzero, normal form with v = 0 | G₂ |
| exactly two nonzero | G₂ |
| exactly one nonzero | Spin(7) |
| none | Spin(8) |

- **Repeated eigenvalue, C = diag(λ,λ,λ₃) with λ ≠ λ₃.** Under Spin(9) the pair V = ((d₁−d₂)/2, a₃) is a vector in Euclidean ℝ⁹ and S = (a₁,a₂) is a spinor in ℝ¹⁶; d₁+d₂ and d₃ are invariant. V acts on spinors by V·(ā₂,a₁) = (½(d₁−d₂)ā₂+a₃a₁, ā₃ā₂−½(d₁−d₂)a₁), with V·(V·S) = |V|²S. In the coordinates of 𝒮 put

  κ = v²(s²+t²)² + (st(d₁−d₂) − u(t²−s²))².

| Case (disjoint) | Stabiliser of (C,A) | with generic B |
|---|---|---|
| V = 0, S = 0 | Spin(9), 36 | 14 |
| V = 0, S ≠ 0 | Spin(7), 21 | 3 |
| V ≠ 0, S = 0 | Spin(8), 28 | 8 |
| V ≠ 0, S ≠ 0, κ = 0 (*aligned*) | Spin(7), 21 | 3 |
| V ≠ 0, S ≠ 0, κ ≠ 0 | G₂, 14 | 0 |

  *Proof.* Spin(9) is transitive on spheres in ℝ⁹ with stabiliser Spin(8), and on spheres in ℝ¹⁶ with stabiliser Spin(7). This settles the first three rows. Let V ≠ 0 and rotate it to the diagonal axis; this diagonalises the {1,2}-block. Its stabiliser Spin(8) preserves the two eigenspaces of V on ℝ¹⁶, and these are the two half-spin representations of dimension 8. Let S± be the projections of S.

  If exactly one is nonzero, the stabiliser is Spin(7); if both are nonzero, it is G₂, since Spin(7) is transitive on the unit sphere of the other half-spin space. Finally |S±|² = ½(|S|² ± ⟨S,V·S⟩/|V|), so 4|V|²|S₊|²|S₋|² = |V|²|S|⁴−⟨S,V·S⟩², and on 𝒮 this equals κ [F.alignment_criterion_identity_and_sweep]. ∎

  The number of nonzero slots of A *in the given coordinates* does not decide the case. For C = diag(2,2,−1) and A = ((1,4,7) | 2,1,a₃), the value a₃ = 2 gives κ = 0: the {1,2}-block has eigenvalues 5 and 0, the vector (1,2) of the third column is an eigenvector for 5, and the dimensions are (21, 3). For a₃ = 3 they are (14, 0) [F.alignment_witnesses_21_3_and_14_0].

  In every case one can make a₃ = 0 and then a₁,a₂ real. *So on a collision stratum A can always be taken real with a₃ = 0.*

- **C scalar.** The stabiliser of (C,A) is that of A: Spin(8), Spin(9) or F₄ if the *spectrum* of A is simple, has exactly one repeated eigenvalue, or is scalar. Distinct diagonal entries do not imply a simple spectrum: ((1,4,9) | 6,3,2) has eigenvalues 14,0,0. Diagonalise A; then B takes the role of A in the tables above. For a generic pair (A,B) the stabiliser is SU(3).

- **Real A.** Let the stabiliser of (C,A) be G₂, as in the rows named above. The colour rows are three vectors yᵢ in Im 𝕆 = ℝ⁷. Their G₂-invariants are the six inner products and φ = Re((y₁y₂)y₃), with φ² ≤ det(⟨yᵢ,yⱼ⟩). A normal form is y₁ = pe₁, y₂ = qe₁+re₂, y₃ = ae₁+be₂+ce₃+ρe₄. This stratum of the quotient has dimension 3+6+13 = 22.

- **Rank of M_B**, for (C,A) with stabiliser SU(3). For rank 0, 1, 2, 3 the stabiliser of the triple has dimension 8, 3, 0, 0 (SU(3), SU(2), trivial, trivial). G reaches the boundary of the positive cone at rank ≤ 2, and δ = 0 there. Lemma 2 covers these cases.

For ‖G₈‖² the collapsed strata can be bounded separately: in the gauge of §4 the function *vanishes* if A has a repeated eigenvalue, if stv = 0, or if rank M_C ≤ 1, and if rank M_C = 2, then

‖G₈‖² ≤ (2/27)·n_A³n_B³n_C², n_X = ½‖X₀‖²,

because e₂(G) ≤ ¼(tr G)² at rank 2 and the other two factors are bounded as in Theorem 2. *So the bound 2/27 needs squared norms 2.* Without this hypothesis it is false: A = diag(1,0,−1), B = (0 | 1,1,e₁), C = (0 | e₂,e₄,0) has rank 2 and ‖G₈‖² = 8 = (2/27)·1³·3³·2² [G.rank_two_bound_needs_the_norm_factor].

### 3.4 Benchmark

Exact monomial counts [B8, B8r, B9, B9r, B9b, BA]. "Slice" uses the 39 real coordinates after Lemma 1; "reduced" uses the coordinates of 𝓡 (30 coordinates with one relation).

| Objective, gauge | raw, 81 variables | slice | reduced | variables | degree |
|---|---|---|---|---|---|
| ‖G₈‖², C diagonal, B transverse | between 1 696 176 and 2.26·10¹⁶ | 1 696 176 | 34 830 | 30 | 16 → 14 |
| ‖G₈‖², A diagonal, C transverse | same function | 2 736 | **171, or one product (4.1)** | 15 | 16 → 14 |
| ‖G₉‖², C diagonal, B transverse | between 1 681 008 and 7.45·10¹⁷ | 1 681 008 | 34 482 | 30 | 18 → 16 |
| ‖G₉‖², the other two gauges | | not expanded | 34 482 each | 30 | 16 |
| 16‖[A,B,C]‖², B transverse | **902 064** | 463 | 243 | 24 | 6 |
| 16‖[A,C,B]‖², B transverse | | 1 019 | 469 | 28 | 6 |

The raw lower bound holds because setting variables to zero creates no monomials. The upper bounds C(32,6)²C(30,4) and C(32,6)³ count all monomials of the given multidegree. The exact raw counts of ‖G₈‖² and ‖G₉‖² were not computed.

*Proof size.* A general sum-of-squares certificate for ‖G₈‖² in raw coordinates, with the multigraded monomial basis of degree (3,3,2), has a Gram matrix of order C(29,3)²C(28,2) = 5 046 948 648. The proof in §4 uses 1 + 6 + 9 weighted real squares, in at most nine variables each.

*What matters.* The quotient by SU(3) shortens both Glennie norms by a factor of about 49. The decisive step for G₈ is the **choice of gauge**: the argument that is differentiated should be the transverse one.

## 4. The vector G₈

### 4.1 Factorisation

Let Δ(c) = (c₁−c₂)(c₁−c₃)(c₂−c₃) and let e₂(G) be the second elementary symmetric function of the eigenvalues of G.

**Lemma 3.**

- (i) If C = diag(c), A = (d | s,t,u+ve₁) and B is arbitrary, then Q₈(A,B,C) = 2Δ(c)·stv·Im det M_B.
- (ii) Q₈ is alternating, and Q₈(A,B+τA+σC+ρI,C) = Q₈(A,B,C).
- (iii) G₈(A,B,C) = ∇_C Q₈(A,B,C).

*Proof.* These are polynomial identities on 𝒮, and all objects are F₄-covariant [P.Q8_slice_factorisation, R.Q8_cyclic…, P.G8_is_the_gradient…]. In (iii) the variable argument is the transverse one, so the 27 partial derivatives exist on the slice. The shear in (ii) is also visible from (i), since it does not change M_B. ∎

Q₈ is therefore invariant under SL₃(ℝ) acting on (A,B,C) and under shifts of each argument by multiples of I. In particular ∇_CQ₈ is orthogonal to I, A and B.

**Theorem 1.** Let A = diag(a), B = (b | s,t,u+ve₁) and let C be arbitrary. Then

> **‖G₈(A,B,C)‖² = 2·Δ(a)²·(stv)²·e₂(M_CM_C*).**  (4.1)

*Proof.* By cyclicity Q₈(A,B,C) = 2Δ(a)·stv·Im det M_C. The metric is 2Σ|zᵢ|² on the colour part, so ‖∇Im det‖² is half the sum of the squared 2×2 minors of M_C, which is ½e₂(M_CM_C*). The identity (4.1) is also checked as a polynomial in 39 variables [P.vector_norm_product_formula]. ∎

By Lemma 1 every triple can be moved to this gauge, so (4.1) computes ‖G₈‖² everywhere.

### 4.2 The sharp bound

**Theorem 2.** For traceless A,B,C with ‖A‖² = ‖B‖² = ‖C‖² = 2, ‖G₈(A,B,C)‖² ≤ 8/81. The bound is attained on spin-1 triples, for example by the first normalised control.

*Proof.* Let n_X = ½‖X‖². Three certificates, all of them polynomial identities [G.certificate_*]:

- 4n_A³ − Δ(a)² = 27(a₁a₂a₃)² for a₁+a₂+a₃ = 0.
- With x = s², y = t², z = v², e = x+y+z: 2(e³−27xyz) = e[(x−y)²+(y−z)²+(z−x)²] + 6[x(y−z)²+y(z−x)²+z(x−y)²]. Moreover e ≤ n_B.
- 2((tr G)²−3e₂(G)) = Σ_{i<j}[(gᵢᵢ−gⱼⱼ)²+6|gᵢⱼ|²] for G = M_CM_C*. Moreover tr G ≤ n_C.

Write D = Δ(a)², P = (stv)², E = e₂(G). Then

(8/81)n_A³n_B³n_C² − 2DPE = 2(4n_A³−D)PE + (8/27)n_A³(n_B³−27P)E + (8/81)n_A³n_B³(n_C²−3E) ≥ 0. ∎  (4.2)

**Corollary (scalar bound).** |Q₈| ≤ 4/27 on the same set, because 3|Q₈| = |⟨G₈,C⟩| ≤ √(8/81)·√2. Thus the vector bound implies the scalar one and needs no determinant inequality.

*A second proof.* Conversely, for fixed A,B the cubic form Q₈(A,B,·) is at most M = (4/27)2^{−3/2} on the unit sphere, and Banach's theorem on symmetric multilinear forms gives ‖∇_CQ₈‖ ≤ 3M‖C‖², so ‖G₈‖² ≤ 36M² = 8/81 [G.scalar_bound…]. This is the argument of an earlier study [6, §6]. There it is stated in the doubled scale, where the value is 32/81. It does not give the equality cases directly.

### 4.3 Equality

For φ ∈ ℝ/2πℤ let T_φ be the triple A = diag(1,0,−1), B = (0 | 1,1,e₁)/√3, C with C_ℂ = 0 and √3M_C = diag(1,1,e^{iφ}).

**Theorem 3.**

- (i) Traceless A,B,C with squared norm 2 satisfy ‖G₈‖² = 8/81 if and only if (A,B,C) is F₄-equivalent to some T_φ. The angle φ is unique. Every stabiliser is trivial, so the equality set has dimension 53.

- (ii) On T_φ: Q₈ = (4/27)sin φ and tr C³ = −(2/√3)cos φ. A and B are always spin-1.

- (iii) **All three elements are spin-1 only for φ = ±π/2. So the equality cases among spin-1 triples are exactly two F₄-orbits**, distinguished by the sign of Q₈ = ±4/27. They are exchanged by C ↦ −C and also by A ↔ B. There G₈ = (3/2)Q₈·C.

*Proof.* Move the triple to the gauge of Theorem 1 with a₁ ≥ a₂ ≥ a₃. Equality in (4.2) forces Δ(a)² = 4, so a = (1,0,−1); s = t = v = 1/√3 and b = 0, u = 0; G = ⅓I with diagonal and C_ℂ equal to zero. So √3M_C is unitary, and SU(3) acts simply transitively on the unitary matrices with given determinant e^{iφ}. The stabiliser of (A,B) is SU(3), hence the stabiliser of the triple is trivial.

The formulas in (ii) are [G.equality_circle_of_orbits, G.colour_determinant…], and (Q₈, tr C³) separates the values of φ. For C traceless with ‖C‖² = 2, spin-1 means tr C³ = 0, that is cos φ = 0. Both exchanges change the sign of Q₈ and preserve ‖G₈‖. For |Q₈| = 4/27 equality holds in the Cauchy-Schwarz inequality of the corollary, so G₈ is a multiple of C. ∎

So the first control is a true global maximiser, and the scalar and vector extremisers agree **on spin-1 triples**. They do not agree on traceless triples: at φ = 0 the vector norm is maximal although Q₈ = 0 and C has the repeated eigenvalue of diag(1,1,−2)/√3.

### 4.4 A bound for all triples

**Theorem 4.** For all A,B,C ∈ J₃(𝕆)

> **‖G₈(A,B,C)‖² ≤ det Γ₂·(det Γ₃)²/2592, Q₈(A,B,C)² ≤ (det Γ₃)³/23328.**

Both are equalities for the first control, and for every shear of it by B ↦ B+τA+ρI, C ↦ C+αA+βB+γI.

*Proof.* **Allowed shears.** By Lemma 3(ii), Q₈ is unchanged by C ↦ C+αA+βB+γI. Differentiating the identities Q₈(A+τB+ρI,B,C) = Q₈(A,B,C) = Q₈(A,B+τA+ρI,C) with respect to C, where the shears do not involve C, shows that G₈ = ∇_CQ₈ is unchanged by A ↦ A+τB+ρI and B ↦ B+τA+ρI. Since ∇_CQ₈(A,B,·) is the gradient of a function invariant under the translations C ↦ C+αA+βB+γI, G₈ is unchanged by these as well.

The shear B ↦ B+τC preserves Q₈ but *not* G₈, and it is not used [G.G8_unchanged_by_allowed_shears_only].

**Singular case first.** If A₀ = 0, or B₀ is a multiple of A₀, an allowed shear makes A or B zero, so G₈ = 0 = Q₈. If A₀,B₀ are independent and Γ₃ is singular, then C₀ ∈ span(A₀,B₀), an allowed shear makes C zero, and again G₈ = 0 = Q₈. In all these cases det Γ₃ = 0 and both sides vanish [G.singular_gram_matrices].

**Regular case.** Now det Γ₂ > 0 and det Γ₃ > 0. Subtract traces, then replace B by B−τA and C by C−αA−βB so that the three elements are pairwise orthogonal. These are allowed shears, and they preserve det Γ₂ and det Γ₃. Then ‖B‖² = det Γ₂/‖A‖² and ‖C‖² = det Γ₃/det Γ₂. Homogeneity and Theorem 2 give ‖G₈‖² ≤ (8/81)·2⁻⁸·‖A‖⁶‖B‖⁶‖C‖⁴ = det Γ₂(det Γ₃)²/2592. The scalar bound is the same with (16/729)·2⁻⁹.

Exact tests: [G.gram_determinant_bounds]. ∎

### 4.5 Critical points

**Theorem 5.** On the product of the three spheres {tr X = 0, ‖X‖² = 2} the positive critical values of ‖G₈‖² are exactly 2/27 and 8/81. Points with value 2/27 are not local maxima. Hence every local maximum is a global one.

*Proof.* At a point with ‖G₈‖ ≠ 0, A has distinct eigenvalues and s,t,v ≠ 0. *The orbit directions and the slice span the tangent space at every such point.* Since A has distinct eigenvalues, the F₄-orbit of A has all 24 off-diagonal directions as tangent space. With A fixed there remains Spin(8).

It fills the 7 directions orthogonal to s in slot 1 of B; its subgroup Spin(7) that fixes slot 1 fills the 7 directions orthogonal to t in slot 2; and G₂ fills the 6 directions orthogonal to e₁ in the imaginary part of slot 3, because v ≠ 0. This triangular elimination leaves exactly the diagonals of A and B and the directions s,t,u,v, which lie in the slice.

The argument C is unrestricted in the slice, so it absorbs whatever the group does to C. Orbit directions are tangent to the three spheres, and the function is constant along them. A sample rank check is [F.slice_is_transverse…].

So a point of positive value is critical if and only if it is critical for the product (4.1) on the slice, and since the three factors have separate variables and are positive, for each factor on its own sphere.

- Δ(a)² = 4−27(a₁a₂a₃)² on a circle, where Δ = ±2cos 3θ: the only positive critical value is 4.

- (stv)² on the sphere ½Σbᵢ²+s²+t²+u²+v² = 1: the Lagrange equations give b = 0, u = 0, s² = t² = v², value 1/27.

- e₂(MM*) on ½‖diag‖²+Σ|wᵢ|²+tr MM* = 1: the diagonal and the wᵢ vanish, and (tr G − G)M = μM. Here μ ≠ 0 because e₂ is homogeneous and positive. So all nonzero eigenvalues of G are equal and e₂ ∈ {0, 1/4, 1/3} for rank 1, 2, 3.

The values are 2·4·(1/27)·(1/4) = 2/27 and 8/81. At a critical point of rank 2, write M = X·diag(1/√2, 1/√2, 0)·Y* with X,Y ∈ U(3). For small real r the path M_r = X·diag(((1−r²)/2)^{1/2}, ((1−r²)/2)^{1/2}, r)·Y* starts at M, is smooth, stays on the sphere tr MM* = 1, and with ε = r² has e₂ = ¼+ε/2−¾ε² > ¼ for small r ≠ 0 [G.second_critical_value…]. So these points are not local maxima.

A local maximum with value 0 would make the polynomial vanish on an open subset of the connected product of spheres, hence identically, which the first control excludes. ∎

This concerns the product of spheres. We do not classify the critical points of the restriction to spin-1 triples.

## 5. Spectral collisions

Fix a frame p = (p₁,p₂,p₃) of orthogonal primitive idempotents, C = Σcₖpₖ, and a **nonzero** F₄-invariant polynomial F(A,B,C), homogeneous of degree n in C. Put f(c) = F(A,B,Σcₖpₖ). Let **m(F)** be the largest m such that (cᵢ−cⱼ)^m divides f for all A,B and all frames. It does not depend on the pair {i,j}, because permutations of a frame are automorphisms.

The three linear forms are coprime, so **f = Δ(c)^m·h(c;A,B,p)** with a polynomial h. For F = 0 every power divides f, so m(F) is not a finite number and the statements below do not apply; one may set m(0) = ∞, without a parity.

### 5.1 When do invariants vanish, and to which order?

Let C₀ = c(p₁+p₂)+c₃p₃, let N be the 9-dimensional space of traceless elements in the {p₁,p₂}-block, and let Spin(9) be the stabiliser of p₃. It fixes C₀ and acts on N as SO(9), for all c and c₃.

- **If c ≠ c₃**, then Stab(C₀) = Spin(9), the collision set is a smooth manifold of dimension 16+2 = 18 near C₀, and N is its normal space.
- **If c = c₃**, then C₀ is scalar, Stab(C₀) = F₄, and the collision set is singular: it is cI plus a cone whose directions span the whole algebra, since the primitive idempotents do. Here N is just a fixed subspace, not a normal space [S.scalar_locus_continuation].

**Theorem 7.** Let F ≠ 0. Expand F(A,B,C₀+y) = Σ_k F_k(y) with F_k homogeneous of degree k in y ∈ N. The F_k are polynomials in (A,B,c,c₃,y) for *all* c, c₃, and m(F) is the smallest k with F_k ≢ 0 as a polynomial in these variables; it may be computed with c ≠ c₃. In particular:

- (i) m(F) ≥ 1 if and only if F vanishes at all elements C with a repeated eigenvalue, scalars included.

- (ii) **m(F) ≥ 2 if and only if, in addition, the N-component of ∇_CF vanishes at all C₀ with c ≠ c₃.** Then the whole gradient ∇_CF vanishes at every C with a repeated eigenvalue, scalars included.

- (iii) If F(A,B,Σc_kp_k) is alternating under permutations of the labels of C with A, B and the unlabelled frame fixed, then m(F) is odd; if it is symmetric, m(F) is even.

*Proof.* Spin(9) is transitive on spheres of N. So each y equals g(ε(p₁−p₂)) with g ∈ Spin(9) and ε = ±½‖y‖√2, and F(A,B,C₀+y) = F(g⁻¹A,g⁻¹B,C₀+ε(p₁−p₂)). Hence F_k = 0 for all A,B if and only if the coefficient of ε^k vanishes for all A,B. Since c₁−c₂ = 2ε, this is divisibility. A polynomial that vanishes for c ≠ c₃ vanishes for all c, c₃, so the condition for c ≠ c₃ already contains the scalar locus.

(i) and (ii) are the cases k = 0, 1: every scalar is a limit of elements with c ≠ c₃; if F vanishes on the smooth part of the collision set, its tangential derivatives vanish there too, and ∇_CF = 0 extends to scalars by continuity. (iii) Choose A, B and a frame for which f is divisible by (c₁−c₂)^m but not by a higher power.

Exchanging c₁ and c₂ multiplies (c₁−c₂)^m by (−1)^m and fixes the value of the cofactor on c₁ = c₂, which is not identically zero. ∎

*Order at a scalar point.* m(F) is a minimum over all parameters. At a single scalar point the order along N can be larger. If F is also invariant under C ↦ C+γI, then F(A,B,cI+y) = F(A,B,y) has order exactly n there (or vanishes), for example 3 for Q₈ although m(Q₈) = 1.

**Theorem 8 (representation form).** Split F = Σ_V F_V according to the F₄-types V of polynomials in C. Then F vanishes at all collisions if and only if every F_V with V = V(kω₄), k ≥ 0, does. *Types V ≠ V(kω₄) vanish there automatically.* For V = V(kω₄) let e_V be a unit vector fixed by Spin(9), and write F_V(A,B,C) = Σ_a⟨P_a(C),ψ_a(A,B)⟩ with equivariant polynomial maps P_a, ψ_a into V.

The condition is Σ_aχ_aψ_a = 0 for the "radial" polynomials χ_a(c,c₃) = ⟨P_a(c(p₁+p₂)+c₃p₃), e_V⟩.

*Proof.* For fixed A,B the function g ↦ F_V(A,B,gC₀) on F₄/Spin(9) lies in the V-isotypic part. Different types are linearly independent. By the Cartan-Helgason theorem, V has a Spin(9)-fixed vector only for V = V(kω₄), and then it is unique up to scale. An equivariant map sends C₀ to a vector fixed by Spin(9), so P_a(C₀) = χ_a(c,c₃)e_V and F_V(A,B,gC₀) = ⟨g·e_V, Σ_aχ_aψ_a(A,B)⟩.

The orbit {g·e_V} spans V, because its span is a nonzero invariant subspace of an irreducible representation. So the function of g is zero if and only if Σ_aχ_aψ_a(A,B) = 0. Cancellation between different a of the same type is allowed. At c = c₃ only V(0) can contribute. ∎

*An elementary sufficient condition.* Let F be homogeneous of degree n **≥ 1** in C, and suppose that F(A,B,C) = Φ(A,B,C₀∧(C²)₀) for some function Φ, with the subscript denoting traceless parts. Then F vanishes at collisions. Indeed C² is then a combination of C and I, so the wedge is zero and F(A,B,C) = Φ(A,B,0) = F(A,B,0) = 0.

Without homogeneity of positive degree one must require Φ(A,B,0) = 0: the constant F = 1 factors through the wedge and vanishes nowhere.

*This applies to Q₈.* The cubics on the 26-dimensional traceless space have dimension 3276.

Restricted to the orbit of p₃−⅓I they give the types V(kω₄), k ≤ 3, once each, of dimensions 1, 26, 324, 2652: only these spherical types can occur in degree ≤ 3, and each does, as the restriction of a highest weight power ℓ^k, which lifts to a cubic because the invariants tr C₀², tr C₀³ and the map C₀ ↦ (C₀²)₀ do not vanish there.

So the cubics that vanish on this orbit, and hence at all collisions, have dimension 3276−3003 = 273. On the other side, C₀∧(C²)₀ lies in the kernel of Λ²(26) → 𝔣₄, X∧Y ↦ [L_X,L_Y], which has dimension 325−52 = 273; this kernel is V(ω₃), as it contains the vector of weight 2ω₄−α₄ = ω₃ and dim V(ω₃) = 273. The coordinates of C₀∧(C²)₀ span a space of cubics of dimension 273 [L.dimensions…, L.wedge…].

So they are *all* traceless cubics that vanish at collisions, and Q₈, which is shift-invariant, cubic in C and zero at collisions, is a linear function of the wedge. V(ω₃) is not one of the V(kω₄). This argument does not use [6, §7], where the wedge appears first.

### 5.2 When does the residual factor depend only on the frames?

**Theorem 9.** Let F ≠ 0 and m = m(F). Then n ≥ 3m, and

- (i) h is independent of the eigenvalues **if and only if n = 3m**. Then F is invariant under C ↦ C+γI, and for traceless C with ‖C‖² = 2 one has |Δ| ≤ 2, with equality exactly for spin-1. *So in this case, for fixed frames, the spin-1 values bound the values for all spectra.*

- (ii) If n > 3m, then h is homogeneous of degree n−3m > 0 in c, so for given A,B,p it is zero or a non-constant function of the eigenvalues. It may split as κ(c)Φ(A,B,p), or not.

- (iii) *Gradients for n = 3m.* If n = m = 0, then F does not depend on C and ∇_CF = 0. If m ≥ 1, then f = Δ^mΦ, and ∇_CF has diagonal part ∇(Δ^m)Φ and {i,j}-slot [Δ^m/(cᵢ−cⱼ)]·Ψᵢⱼ, where Φ and Ψᵢⱼ depend only on A,B,p and the bracket is a **polynomial** in c. The formula holds for all c, collisions and scalars included.

  So ‖∇_CF‖² is divisible by (cᵢ−cⱼ)^{2m−2}, an exponent ≥ 0, and for m = 1 the gradient need not vanish at collisions.

*Proof.* (i), (ii): degrees, and 4−Δ² = 27(c₁c₂c₃)² on the traceless circle. (iii) Along the frame plane this is differentiation. For a vector x in the {i,j}-slot let D = 4[L_x,L_{pᵢ}]. Then DC = (cᵢ−cⱼ)x, and invariance gives (cᵢ−cⱼ)⟨∇_CF,x⟩ = −⟨∇_AF,DA⟩−⟨∇_BF,DB⟩ = Δ^m·(a function of A,B,p). For m ≥ 1 divide by cᵢ−cⱼ where the eigenvalues are distinct.

Both sides are polynomials in c, so the result continues to all c. ∎

| Invariant | degree in C | m | residual factor |
|---|---|---|---|
| Q₈ | 3 | 1 | 2stv·Im det M_B: frames only |
| R = Q₈(A,[L_A,L_C]B,C) | 6 | **2** | −(1/16)(stv)²·Re det M_B: frames only |
| disc(C) = ½(tr C₀²)³−3(tr C₀³)² | 6 | **2** | 1 |
| tr(C₀²)·Q₈ | 5 | 1 | splits as κ(c)Φ |
| −Tr([L_A,L_C]²)·Q₈ | 5 | 1 | **does not split** |
| ‖G₈(A,B,C)‖² | 4 | **0** | - |
| det C, tr(A∘B∘C) | 3, 1 | 0 | - |

The orders are checked with exact expansions along three directions of N, the closed forms as polynomial identities [S]. R and disc show that m = 2 occurs for invariants that are not squares of invariants. R takes both signs, because Re det M_B does. disc restricts to Δ² on the diagonal, whose only polynomial square roots are ±Δ; these are not symmetric in the cᵢ, so they do not come from invariants.

Together Q₈ and R recover the full complex number det M_B from F₄-invariants on the generic stratum.

*The case of G₈ in the standard gauge.* For C = diag(c), slot k of G₈ is (cₖ−cᵢ)(cₖ−cⱼ) times a vector independent of c, and the diagonal is ∇Δ(c)·2stv·Im det M_B [R.standard_gauge_eigenvalue_dependence]. At c₁ = c₂ the slots 1 and 2 vanish; slot 3 *may* survive, with the factor (c₃−c₁)², but its vector coefficient can be zero for special A,B.

## 6. Negative results on collisions and spectra

**Counterexample 1 (no vanishing at repeated eigenvalues).** Let A = diag(1,0,−1), B = (0 | 1,1,e₁), C = (0 | e₂,e₄,e₆). Then C²+C−2I = 0, so C has eigenvalues 1,1,−2, and Q₈(A,B,C) = 0. But after normalisation ‖G₈(A,B,C)‖² = 8/81, *the global maximum* [S.counterexample_a…]. So even the maximum of an invariant that is built from Q₈ can lie on a collision stratum.

**What spin-1 data determine.** Let g be a homogeneous polynomial of degree n on the traceless plane {c₁+c₂+c₃ = 0}. It vanishes at all spin-1 labels (the six permutations of (1,0,−1)) if and only if c₁c₂c₃ divides g, because these labels lie on the three lines cᵢ = 0. So spin-1 values determine an *arbitrary* form g exactly modulo the multiples of c₁c₂c₃, a space of dimension n−2 for n ≥ 3 [S.spin1_labels…].

For restrictions of invariants this dimension is an upper bound, as explained below. Compare the ideal (Δ) for collisions.

*With known divisibility the ambiguity is smaller.* Let m(F) ≥ m, so that f = Δ^m·h with h homogeneous of degree r = n−3m. On the traceless plane c₁c₂c₃ has no common factor with Δ.

So if h may be an **arbitrary binary form** of degree r, that is, if only homogeneity and divisibility are used, then h, and with it f, is determined by the spin-1 labels exactly modulo c₁c₂c₃·(binary forms of degree r−3), a space of dimension max(0, r−2) [S.residual_kernel_after_known_divisibility].

**For the restrictions of invariants at a specified pair (A,B) and frame, max(0, r−2) is only an upper bound**, because the stabiliser of (A,B) can impose further symmetry on f. Therefore:

- r = 0: f is determined, and the residual factor depends only on the frame (Theorem 9).

- **r = 1 or 2: f is still determined on the traceless plane**, although h depends on the eigenvalues. An example is n = 4, m = 1.

- r ≥ 3: homogeneity and divisibility alone do not determine f; they leave exactly r−2 parameters for an arbitrary form, and at most r−2 for invariants at a specified pair and frame. The ambiguity does occur for invariants: Q₈^m·det(C₀) has r = 3 and multiplicity m, is not zero, and vanishes at all spin-1 labels.

*The upper bound need not be attained.* The invariant F(A,B,C) = disc(C) + Q₈(A,B,C)·det(C₀), with disc as in §5.2, has degree n = 6 and exact global multiplicity m = 1: disc has order 2 at a collision, Q₈ has order 1, and det(C₀) ≠ 0 at a non-scalar collision. So r = 3, and the count for arbitrary forms is 1. But at A = B = 0 only disc(C) remains, and f = Δ².

There the whole group F₄ fixes the pair, so the restriction of *every* invariant is symmetric in c₁,c₂,c₃. A symmetric form of degree 6 on the traceless plane that is divisible by Δ is k·Δ², with the value 4k at each spin-1 label, so the kernel for invariants is 0 [S.invariant_restrictions_can_have_a_smaller_kernel]. The conclusions for r ≤ 2 are not affected, since there the upper bound is already 0.

For r ≥ 1 nothing is said about C with nonzero trace, unless F is also invariant under C ↦ C+γI.

**Counterexample 2 (spin-1 is not sufficient for general spectra).** Let τ(A,B,C) = tr((A∘B)∘C). Then

9/8 ≤ sup over spin-1 triples < 2/√3 = value at A = B = C = −diag(1,1,−2)/√3.

*Proof.* *Lower bound.* A = diag(1,−1,0), and B, C = p₁−q_±, with q_± the projections in the {2,3}-plane onto the lines at angles ±60° from the axis p₂. These are spin-1 and τ = 9/8. *Strictness.* Let C = diag(1,0,−1) and k = 1/√3. For traceless X = (x | X₁,X₂,X₃)

(2k−1)(k‖X‖²−⟨C∘X,X⟩) = ((2k−1)x₁+kx₃)² + (3k²−1)x₃² + (2k−1)[(2k+1)|X₁|²+2k|X₂|²+(2k−1)|X₃|²].

So ⟨C∘X,X⟩ ≤ k‖X‖², with equality only on one line of diagonal elements; the same holds for −C. For spin-1 A,B, polarisation gives τ = ¼(⟨C∘(A+B),A+B⟩−⟨C∘(A−B),A−B⟩) ≤ ¼k(‖A+B‖²+‖A−B‖²) = 2/√3. Equality would make A+B and A−B diagonal, hence A and B diagonal; but three diagonal spin-1 elements give τ ≤ 1. The set of spin-1 triples is compact, so the supremum is smaller than 2/√3 [S.counterexample_b…]. ∎

By Banach's theorem 2/√3 is the supremum of τ over all traceless triples of squared norm 2. *Exploratory only:* in a numerical search over real symmetric matrices all 8 spin-1 starts gave 1.125. We conjecture that the spin-1 supremum is 9/8; this is not proved.

## 7. Transfer test 1: G₉

**What transfers.** From Lemma 3 and [U.G9_from_gradients_of_Q8]

**G₉ = 2(A∘∇_A + B∘∇_B − C∘∇_C)Q₈.**  (7.1)

**Theorem 10.** Let A,B,C be traceless.

- (i) ⟨G₉,I⟩ = 6Q₈, ⟨G₉,A⟩ = ⟨G₉,B⟩ = ⟨G₉,C⟩ = 0, and

 ⟨G₉,A²⟩ = 3‖A‖²Q₈, ⟨G₉,B²⟩ = 3‖B‖²Q₈, ⟨G₉,C²⟩ = ‖C‖²Q₈,
 ⟨G₉,A∘B⟩ = 3⟨A,B⟩Q₈, ⟨G₉,A∘C⟩ = 2⟨A,C⟩Q₈, ⟨G₉,B∘C⟩ = 2⟨B,C⟩Q₈.

- (ii) On traceless triples of squared norm 2, and on spin-1 triples, the sharp suprema (with sign) are 8/9 for ⟨G₉,I⟩, ⟨G₉,A²⟩ and ⟨G₉,B²⟩, and 8/27 for ⟨G₉,C²⟩. All four are attained exactly on the single F₄-orbit Q₈ = 4/27 of Theorem 3.
- (iii) G₉ is invariant under SL₂(ℝ) acting on (A,B), **for every C**. It is not invariant under C ↦ C+τA; the defect is −4τ·A∘G₈(A,B,C).

*Proof.* (i) is a polynomial identity on the traceless part of the slice [U.G9_pairings…]. (ii) follows from Theorems 2 and 3, since Q₈ = 4/27 forces ‖G₈‖² = 8/81 and spin-1. (iii) A∘∇_A+B∘∇_B is invariant under GL₂ acting on (A,B). Replacing C by C+τA replaces ∇_A by ∇_A−τ∇_C, and (7.1) gives the defect [T.G9_is_SL2…]. ∎

The pairings of degree ≤ 1 were known [6, §6]. SL₂-invariance was known for spin-1 C [7, §3]. The suprema in (ii) concern only these four words, whose scalar factors 6, 3‖A‖², 3‖B‖², ‖C‖² are constant on the given set; for the mixed words the factor varies. If Q₈ = 0, then G₉ is orthogonal to all Jordan words of degree ≤ 2 in A,B,C.

**What does not transfer.** In the three gauges considered here, ‖G₉‖² has no factorisation of the type (4.1), with one factor for each argument. This does not exclude other algebraic factorisations or other changes of variables.

1. *Sign obstruction.* The combination of the three gradients with equal signs would be SL₃-invariant. The minus sign in (7.1) breaks this, as (iii) shows.

2. *Incompatible gauges.* Each single term X∘∇_XQ₈ factorises in the gauge where X is transverse, but the three gauges are different. In every one of them the reduced ‖G₉‖² has 34 482 monomials.

3. *No product with separated arguments in the three gauges.* For two normal forms and two transverse elements the 2×2 matrix of values of ‖G₉‖² has nonzero determinant in all three gauges. For ‖G₈‖² it is zero in the gauge of Theorem 1 [T.G9_norm_is_not_a_product…].

4. *Some zeros of Q₈ are not zeros of G₉.* The two have common zeros: G₉ vanishes on special subalgebras, for example on every simultaneously diagonal triple, such as A = B = C = diag(1,0,−1), which is spin-1. But Q₈ = 0 does not imply G₉ = 0 [T.common_zeros_and_separating_points…, T.G9_survives…]:

   | A | B | C | Q₈ | ‖G₉‖² |
   |---|---|---|---|---|
   | (0 \| 1,1,e₁) | (0 \| 1+e₂,1+e₄,1+e₆) | diag(1,0,−1) | 0 | 128 |
   | (0 \| 1,1,1) | (0 \| e₂,e₄,e₇) | diag(1,0,−1) | 0 | 96 |
   | (0 \| 1,1,e₁) | (0 \| e₂,e₄,e₇) | diag(1,1,−2) | 0 | 2592 |

   The first is the second control; normalised to a spin-1 triple it has ‖G₉‖² = 16/729. The second has real A, the third a repeated eigenvalue of C.

5. *Lossy triangle inequality.* For spin-1 X the eigenvalues of L_X are 1,0,−1 and the halves (λᵢ+λⱼ)/2, with multiplicity 8 each, on the Peirce spaces of its frame. So ‖X∘Y‖ ≤ ‖Y‖. By Theorem 2 and the cyclic symmetry of Q₈, on spin-1 triples each term in (7.1) has squared norm at most 4·8/81 = 32/81, and all three reach this value at the control [T.each_term…]. The sum of norms only gives ‖G₉‖² ≤ 9·32/81 = 32/9.

   The true supremum on spin-1 triples is v = (50053+95489√2329)/6718464 ≈ 0.69336 (earlier study [7, Theorem 1], N0, not reproved here). An explicit integer triple certifies 0.69336 < ‖G₉‖²/w³ ≤ v, w = ¼(‖A‖²‖B‖²−⟨A,B⟩²) [T.G9_rational_witness…]. By (iii) this is a value on normalised pairs.

   Since v is irrational, it is not a product of *rational* factor maxima, in contrast to 8/81 = 2·4·(1/27)·(1/3); products with irrational maxima are not excluded by this remark.

So for G₉ the reduction shortens the polynomial 49-fold but does not solve the optimisation problem. The supremum for general traceless C remains open; [7, Theorem 4] states that it lies between v and 3v, which is not reproved here.

## 8. Transfer test 2: the Jordan associator

Let [A,B,C] = (A∘B)∘C − A∘(B∘C) = [L_C,L_A]B.

**Theorem 11.** For all A,B,C ∈ J₃(𝕆)

> **‖[A,B,C]‖² ≤ ¼‖B₀‖²(‖A₀‖²‖C₀‖² − ⟨A₀,C₀⟩²).**

In particular ‖[A,B,C]‖² ≤ 2 for spin-1 triples and for all traceless triples of squared norm 2.

*Equality.* For traceless A,B,C of squared norm 2, ‖[A,B,C]‖² = 2 if and only if the triple is F₄-equivalent to

A = (0 | 0,1,0), C = diag(1,0,−1), B = cos φ·A + sin φ·C, φ ∈ ℝ/2πℤ.

All three elements are then spin-1. The angle φ is an invariant, each stabiliser is Spin(7), each orbit has dimension 31, and the equality set has dimension 32.

*Proof.* Both sides are unchanged by shifts with I. [L_C,L_A] is alternating in A,C, so A may be replaced by its component orthogonal to C₀, and it suffices to prove 4‖[A,B,C]‖² ≤ ‖A₀‖²‖B₀‖²‖C₀‖².

Take C = diag(c) and A in normal form. Then K = [A_ℂ,C] is a traceless skew-Hermitian complex matrix, and

**16‖[A,B,C]‖² = ‖[B_ℂ,K]‖² + 2‖K̄M_B‖², ‖K‖² = 2Σₖ|aₖ|²(cᵢ−cⱼ)²**  (8.1)

[A.associator_norm…, A.commutator_norm…]. Let h₁ ≥ h₂ ≥ h₃ be the eigenvalues of −iK, with sum 0. In an eigenbasis ‖[B_ℂ,K]‖² ≤ (h₁−h₃)²‖(B_ℂ)₀‖². Since h₁ ≥ 0 ≥ h₃, also ‖K̄M_B‖² ≤ max(h₁²,h₃²)‖M_B‖² ≤ (h₁−h₃)²‖M_B‖². So 16‖[A,B,C]‖² ≤ (h₁−h₃)²‖B₀‖². Next, 2Σhᵢ²−(h₁−h₃)² = 3h₂² gives (h₁−h₃)² ≤ 2‖K‖². The same identity for c₀ gives (cᵢ−cⱼ)² ≤ 2‖C₀‖², and Σ|aₖ|² ≤ ½‖A₀‖². Hence 2‖K‖² ≤ 4‖A₀‖²‖C₀‖².

*Equality* with squared norms 2 requires: the diagonal of A is zero, and only the slot of the pair {i,j} with (cᵢ−cⱼ)² = 4 occurs. So C = diag(1,0,−1) and A = (0 | 0,1,0). It also requires M_B = 0, because h₂ = 0 and max h² = ¼(h₁−h₃)², and B_ℂ must lie in the root space of h₁−h₃.

The Hermitian elements of this space and its conjugate form the real plane of traceless Hermitian matrices in the {1,3}-block that are orthogonal to the Hermitian matrix iK, that is span(A,C) [A.universal_equality_cases]. Conversely these triples give 2 [A.associator_equality_circle], and (⟨A,B⟩,⟨B,C⟩) = (2cos φ, 2sin φ) determines φ. The stabiliser is that of a nonzero vector in slot 2 under Spin(8). ∎

*Equality in the universal inequality.* The circle above concerns normalised traceless triples. For arbitrary A,B,C equality holds if and only if one of the following is true [A.universal_equality_cases]:

- B is scalar, or A₀ and C₀ are linearly dependent; then both sides are zero;
- otherwise, with A′ = A₀−(⟨A₀,C₀⟩/‖C₀‖²)C₀, the elements A′, B₀, C₀, rescaled to squared norm 2, form a triple of the circle.

This holds because both sides are unchanged by shifts with I and by A ↦ A+τC, and have the same degrees in each argument.

**Corollary (operator commutator).** −Tr([L_A,L_C]²) = (3/2)Σₖ|aₖ|²(cᵢ−cⱼ)² ≤ (3/2)(‖A₀‖²‖C₀‖²−⟨A₀,C₀⟩²), so at most 6 for spin-1 pairs, with equality in the same cases for (A,C) [A.commutator_norm_and_killing_trace].

**Earlier work, and a second proof.** Put S(X,Y) = ⟨X²,Y²⟩−‖X∘Y‖². Fox [8, Theorem 6.3, equation (6.11), p. 18 of the preprint] proves for Hermitian matrices over every real Hurwitz algebra, with n = 3 for 𝕆, that S(X,Y) divided by the Gram determinant of (X,Y) lies between 0 and n/2 in the metric (1/n)tr, and describes the planes with equality. For n = 3 and our metric tr this is the sharp bound

S(X,Y) ≤ ½(‖X‖²‖Y‖²−⟨X,Y⟩²).  (8.2)

Since S is unchanged by shifts with I, X₀ and Y₀ may be used on the right. For a derivation T one has Tr(T[L_X,L_Y]) = 3⟨TX,Y⟩ [C.trace_form…]. With T = [L_X,L_Y] this gives −Tr([L_X,L_Y]²) = 3S(X,Y), so **the corollary is equivalent to Fox's bound and is not new**. With T = [L_C,L_A] and the commutator [L_B,L_Z], the Cauchy-Schwarz inequality for the trace form gives

⟨[A,B,C],Z⟩² ≤ S(C,A)·S(B,Z).

Apply (8.2) to both factors and take the maximum over ‖Z‖ = 1: this is the inequality of Theorem 11 [C.sectional_form…]. So the inequality is a short consequence of [8]. We have not found the inequality for triples or its equality cases stated for the Albert algebra, but the check of the literature was limited.

For complex matrices [A,B,C] is a double commutator, and the factor 2 in (h₁−h₃)² ≤ 2‖K‖² is the constant of the Böttcher-Wenzel inequality ‖[X,Y]‖² ≤ 2‖X‖²‖Y‖² [3].

**Where the reduction does not simplify the optimisation.**

- The reduced polynomial does not contain det M_B and is *affine* in the Gram matrix [A.maximiser_sits…]. So the syzygy carries no information. In the joint optimisation over all variables the maximum is at the vertex G = 0 of the cone. There the derivatives with respect to G need not vanish, although the triple is of course a critical point on the product of spheres.

  (For fixed B_ℂ the norm fixes tr G, so the statement is about the joint problem only.)

- The maximisers lie on the most degenerate stratum with [A,C] ≠ 0: s = u = v = 0 and M_B = 0, with stabiliser of dimension 21. The normal form is far from unique there, and critical equations in the interior of 𝓡 do not see the optimum.

- The reduction from 463 to 243 monomials is not what solves the problem. The useful variables are the three eigenvalues of K, which are not among the 29 coordinates.

- Here the maximisers already lie in the special subalgebra H₃(ℂ). The exceptional part of the algebra only has to be shown not to matter.

## 9. Verification

`verify_f4_glennie_reduction.py` uses the Python standard library only: integers, rationals, ℚ(√2,√3), and sparse integer polynomials. It has no floating-point number, no true division and no assert statement.

| Group | Content |
|---|---|
| O, N | framework guards, polynomial arithmetic, two independent evaluators, normalisation, controls |
| F | automorphisms, every row of the stabiliser tables, alignment criterion, syzygy, uniqueness, transversality |
| P, R, G | Lemma 3, Theorems 1-5, certificates |
| B8, B8r, B9, B9r, B9b, BA | monomial counts, with evaluation of each reduced polynomial at random points |
| S | §§5-6 |
| U, T | Theorem 10 and the obstructions |
| A, C | Theorem 11, the trace form of derivations, the second proof |
| L | dimensions and the wedge of §5.1 |

The 83 checks visit 2682 items; both numbers are pinned. Stabiliser dimensions are exact ranks over ℚ; only the rank 273 in group L and the ranks in two auxiliary checks are computed modulo 2⁶¹−1, where the rank is a lower bound and the opposite bound is proved in the text. `mutate_f4_glennie_reduction.py` applies 162 single errors in memory.

Attribution is local to a group: the group of the mutant is run, its assigned check must be the first one to fail, and it must fail by a stated condition and not by another exception. Every check has at least one mutant. `run_r4.py` applies a source gate and runs both programs in three interpreter modes.

    python3 -I -B run_r4.py --check
    sha256sum -c SHA256SUMS.txt

**What is computed and what is argued.** The program certifies polynomial identities, ranks, counts and finite evaluations. Sample evaluations (dense random triples) support, but do not prove, statements such as Theorem 4; the proofs are the written ones. These written arguments have not been formalised or externally reviewed.

**Numerical exploration.** Floating-point searches were used only to find conjectures (9/8 in §6, the value 2 in §8, a starting point for the integer triple in §7). None enters a proof.

## 10. Limits

- Standard facts used without proof: transitivity and stabilisers of Spin(8), Spin(7), G₂ and Spin(9) on spheres; Spin(8), Spin(9) as stabilisers of elements with three, two distinct eigenvalues; the first fundamental theorem for SU(3); the Cartan-Helgason theorem and Weyl's dimension formula (Theorem 8 and the remark after it only); Banach's theorem (only for the second proof in §4.2 and a remark in §6).

- The original study of the scalar bound was not available. The scalar bound and all facts used about Q₈ are therefore proved here.

- The value v and the bound 3v in §7 are quoted from [7].

- References [1]-[5] are cited from memory. [8] was read in the preprint version named below; the theorem number may differ in the journal. No systematic literature search was made, so all statements about novelty are provisional.

- [6] and [7] are unpublished manuscripts. They are identified by the first twelve digits of the SHA-256 digest of the version used.

## References

1. S. Banach, Über homogene Polynome in (L²), Studia Math. 7 (1938), 36-44.

2. J. Baez, The octonions, Bull. Amer. Math. Soc. 39 (2002), 145-205.

3. A. Böttcher, D. Wenzel, The Frobenius norm and the commutator, Linear Algebra Appl. 429 (2008), 1864-1885.

4. C. M. Glennie, Some identities valid in special Jordan algebras but not valid in all Jordan algebras, Pacific J. Math. 16 (1966), 47-59.

5. K. McCrimmon, *A Taste of Jordan Algebras*, Springer, 2004.

6. Companion study: thirteen mutually unbiased frames, Glennie's identity G₉ and a coordinate-free Q₈ on the Albert algebra (unpublished manuscript, version c5f70d128f64). Used here: §6 (gradient bound, pairings of degree ≤ 1), §7 (wedge).

7. Companion study: the supremum of ‖G₉‖² on spin-1 triples of the Albert algebra (unpublished manuscript, version 2a222a7da97c). Used here: Theorems 1 and 4, §3 (SL₂-invariance).

8. D. J. F. Fox, Sectional nonassociativity of metrized algebras, Ann. Mat. Pura Appl. (2023), doi:10.1007/s10231-023-01372-5; preprint arXiv:2211.01073v3.
