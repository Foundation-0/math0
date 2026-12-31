# The effective cone of an Albert cubic: a K-trivial threefold with the cubic form of J₃(𝕆) has no fibration

**Status.** Conditional structure theorems about a hypothetical object, with complete proofs from classical surface theory, plus exact finite checks of the Jordan-algebra facts the proofs quote. No smooth projective threefold with the cubic form of the Albert algebra is known. This manuscript does **not** prove that none exists, and it has no bearing on the truth of the Hodge conjecture or of the standard conjectures. What it does is replace the hypothesis "Nef(X) is the whole closed positive cone" of the earlier nef-cone obstruction by "Nef(X) contains one semiample class on the boundary of the positive cone", and it identifies exactly what is left.

Novelty labels follow the companion studies. **N0**: known, restated for use. **N1_prov**: not found in a short literature search made through search-engine snippets only; no priority is claimed. Section 9 says which sources could and could not be read.

## 0. Results in one page

Let K be ℝ, ℂ, ℍ or 𝕆, a = dim K ∈ {1, 2, 4, 8}, J = J₃(K) the Jordan algebra of 3 × 3 Hermitian matrices over K, N its cubic norm, Ω its open cone of positive definite elements. A smooth projective threefold X *has the cubic form of J* if there is a real linear isomorphism N¹(X)_ℝ ≅ J under which D³ = c·N(D) for a constant c ≠ 0.

| | Statement | Hypotheses | Label |
|---|---|---|---|
| **A** | Every prime divisor of X has class in Ω̄ ∖ {0}. So Nef(X) ⊆ Mov̄(X) ⊆ Eff̄(X) ⊆ Ω̄, every birational morphism from X is small, and every surface in X has a resolution of Picard number ≥ 2 + a. | any algebraically closed field, any K, no condition on K_X | N1_prov |
| **B** | A fibration of X onto a curve has only irreducible fibres, and its general fibre F has q(F) > 0 and ρ(F) ≥ 2 + a. If K_X ≡ 0 and a ≥ 4 there is no such fibration. | ℂ | N1_prov |
| **C** | If K_X ≡ 0 and a ≥ 4 there is no fibration of X onto a surface. | ℂ | N1_prov |
| **D** | If K_X ≡ 0 and a ≥ 4: every semiample class on X is zero or big, so Nef(X) ∩ ∂Ω contains no nonzero semiample class. With the semiampleness theorem used in #531, every rational class in Nef(X) ∩ ∂Ω has c₂ · D = 0. Theorem 4 of #531 is the special case Nef(X) = Ω̄. | ℂ; second sentence uses one cited result | N1_prov |
| **E** | The analogues of B, C, D are false for K = ℝ, ℂ (E × E × E), and for K = ℍ in characteristic p (supersingular E³). A lattice, cubic, c₂ and rational polyhedral cone inside Ω pass every numerical test, and by Wall's theorem are carried by a smooth simply connected 6-manifold. | | N0 examples, new use |
| **F–H** | What the Albert cubic and Glennie's identity say about self-adjoint endomorphisms of polarized motives: three precise statements, sorted into known theorem, conditional statement and finite example (Section 8). | | N0 and finite checks |

The method is one observation. For a prime divisor A in a threefold, the quadratic form D ↦ A·D² is the pull-back of the intersection form of a resolution of A, so by the Hodge index theorem for surfaces it has at most one positive square. For the cubic norm of J₃(K) the inertia of X ↦ T(E, X^#) can be computed for every E, and it has at most one positive square exactly when E ∈ Ω̄. Everything else is the classification of surfaces applied to fibres.

**What stays open** (Section 7). After Theorem D a threefold X with K_X ≡ 0 and the Albert cubic exists if and only if one of two cells is nonempty: Nef(X) ∖ {0} ⊂ Ω (then Nef(X) is rational polyhedral and every wall is a flop), or Nef(X) meets ∂Ω only in non-semiample classes. The minimal open lemma is stated there. No numerical argument on (lattice, cubic, c₂, cone) can close the first cell, by Theorem E.

## 1. Setting and conventions

**Jordan algebra.** Coordinates are those of #531: X = (d₁, d₂, d₃ | x₁, x₂, x₃) with dᵢ ∈ ℝ, xᵢ ∈ K, X₂₃ = x₁, X₃₁ = x₂, X₁₂ = x₃, and

- N(X) = d₁d₂d₃ − Σ dᵢ|xᵢ|² + 2 Re((x₁x₂)x₃),
- T(X, Y) = Σ dᵢeᵢ + 2 Σ ⟨xᵢ, yᵢ⟩,
- X^# = (d₂d₃ − |x₁|², d₃d₁ − |x₂|², d₁d₂ − |x₃|² | conj(x₂x₃) − d₁x₁, conj(x₃x₁) − d₂x₂, conj(x₁x₂) − d₃x₃),
- X × Y = (X + Y)^# − X^# − Y^#.

Then (X^#)^# = N(X)·X, T(X^#, X) = 3N(X), and T(X × Y, Z) is symmetric in the three arguments with T(X × X, X) = 6N(X). Eᵢ are the diagonal idempotents. Ω is the set of X all of whose eigenvalues are positive, equivalently tr X > 0, tr X^# > 0, N(X) > 0; its closure Ω̄ is the set with all three ≥ 0. The *rank* of X ∈ Ω̄ is its number of nonzero eigenvalues; rank ≤ 1 means X^# = 0, rank ≤ 2 means N(X) = 0. Classical facts used (Freudenthal; Faraut–Korányi, Chapters III–IV): every X is conjugate under Aut(J) to a diagonal element; Aut(J) preserves N, T, #; it is transitive on primitive idempotents; Ω is self-dual for T, so T(u, v) > 0 for u ∈ Ω, v ∈ Ω̄ ∖ {0}; if X ∈ Ω then X^# ∈ Ω; if X ∈ Ω̄ then X^# ∈ Ω̄, and the diagonal entries of an element of Ω̄ are ≥ 0.

**Geometry.** Varieties are projective over an algebraically closed field k; from Section 3 on, k = ℂ. N¹(X) is the group of Cartier divisors modulo numerical equivalence, ρ(X) its rank. A *fibration* is a surjective morphism with connected fibres onto a normal projective variety of dimension strictly between 0 and dim X. For a class E on a threefold X write b_E for the symmetric bilinear form b_E(D, D′) = E·D·D′ on N¹(X)_ℝ.

**The hypothesis.** X is a smooth projective threefold with an isomorphism ι: N¹(X)_ℝ → J₃(K) and c ≠ 0 with D³ = c·N(ιD). Replacing ι by −ι we take c > 0. Polarising,

  D·D′·D″ = (c/6)·T(ιD × ιD′, ιD″),  b_E(D, D) = (c/3)·T(ιE, (ιD)^#).

No compatibility of ι with the ample cone or with the lattice N¹(X) is assumed; Theorem A proves the first. From now on ι is suppressed. Any composite of ι with an element of Aut(J) is again such an isomorphism, so a given class may be moved to diagonal form.

## 2. Theorem A: the effective cone lies in the positive cone

**Lemma 2.1 (Hodge index for a surface in a threefold; N0).** Let A be a prime divisor in a smooth projective threefold X, ν: Ã → A a resolution of singularities and j: Ã → X the composite. Then b_A(D, D′) = (j\*D · j\*D′)_Ã. Consequently:

1. b_A has at most one positive square;
2. the radical of b_A is the kernel of j\*: N¹(X)_ℝ → N¹(Ã)_ℝ, and rank b_A = dim j\*N¹(X)_ℝ ≤ ρ(Ã).

*Proof.* j_\*[Ã] = [A], so the projection formula gives the displayed identity. The intersection form of the smooth projective surface Ã has signature (1, ρ(Ã) − 1), and a pull-back of such a form under a linear map has at most one positive square. Let I = j\*N¹(X)_ℝ. If H is ample on X then j\*H ∈ I has positive square, because j is generically finite onto A. If n ∈ I is orthogonal to I then n·j\*H = 0 and n² = 0, so n ≡ 0 by the Hodge index theorem. So the form is nondegenerate on I, which gives 2. ∎

**Lemma 2.2 (inertia of the derivative forms of N; completes #531, Theorem 2(a); verified exactly).** Let E ∈ J₃(K) have P positive, Q negative and Z zero eigenvalues, E ≠ 0. The quadratic form q_E(X) = T(E, X^#) on J₃(K) has

- p = aQ + δ₊ positive squares, n = aP + δ₋ negative squares, and aZ + δ₀ zeros, where (δ₊, δ₋, δ₀) = (1, 2, 0) if Z = 0 and Q is even, (2, 1, 0) if Z = 0 and Q is odd, and (1, 1, 1) if Z ≥ 1.

In particular q_E has at most one positive square if and only if E ∈ Ω̄. For E ∈ Ω̄ of rank 1, 2, 3 the rank of q_E is 2 + a, 2 + 2a, 3 + 3a.

*Proof.* Aut(J) preserves T and #, so q_{gE}(gX) = q_E(X) and we may take E = diag(λ₁, λ₂, λ₃). Then

  q_E(X) = (λ₁d₂d₃ + λ₂d₃d₁ + λ₃d₁d₂) − λ₁|x₁|² − λ₂|x₂|² − λ₃|x₃|².

Each λᵢ ≠ 0 gives a squares of sign −sign(λᵢ) from xᵢ. The ternary form in (d₁, d₂, d₃) has trace 0 and determinant λ₁λ₂λ₃/4, so if no λᵢ vanishes its signature is (1, 2) when the product is positive and (2, 1) when it is negative; if some λᵢ vanishes it is a hyperbolic plane plus a zero. Adding up gives the table. The number p is ≤ 1 exactly when Q = 0. ∎

The displayed formula, the three ranks, and the inertia for N(E) > 0 are in #531, Theorem 2(a). What is added is the inertia on the strata N(E) ≤ 0, and the resulting criterion, which is needed because the class of a prime divisor may be singular or, a priori, indefinite.

The verifier recomputes the inertia for all 26 diagonal sign patterns, for unequal eigenvalues, and for several hundred non-diagonal rational E of every rank and every a, where the eigenvalue signs are read off exactly from the characteristic cubic t³ − (tr E)t² + (tr E^#)t − N(E).

| eigenvalue signs of E | (+,+,+) | (+,+,0) | (+,0,0) | (+,+,−) | (+,−,0) | (−,0,0) | (+,−,−) | (−,−,0) | (−,−,−) |
|---|---|---|---|---|---|---|---|---|---|
| positive squares of q_E | 1 | 1 | 1 | a + 2 | a + 1 | a + 1 | 2a + 1 | 2a + 1 | 3a + 2 |

**Theorem A (N1_prov).** Let X be a smooth projective threefold over an algebraically closed field with the cubic form of J₃(K). Then:

1. the class of every prime divisor lies in Ω̄ ∖ {0};
2. Amp(X) ⊆ Ω and Nef(X) ⊆ Mov̄(X) ⊆ Eff̄(X) ⊆ Ω̄, Big(X) ⊆ Ω;
3. for every prime divisor A and resolution Ã, ρ(Ã) ≥ rank b_A ∈ {2 + a, 2 + 2a, 3 + 3a};
4. D²·A > 0 for every prime divisor A and every nef and big class D; hence every birational morphism from X onto a normal projective variety is an isomorphism in codimension one;
5. A²·Z ≥ 0 for every prime divisor A and every Z ∈ Ω̄, in particular for every nef Z.

*Proof.* 1. By Lemma 2.1, b_A = (c/3)·q_A has at most one positive square, so A ∈ Ω̄ by Lemma 2.2; A ≠ 0 because A·H² > 0 for H ample.

2. Eff̄(X) is the closed convex cone spanned by prime divisors and Ω̄ is closed and convex. A multiple of an ample class h is the class of an irreducible very ample divisor, so h ∈ Ω̄; and N(h) = h³/c > 0, so h ∈ Ω. Big(X) is the interior of Eff̄(X).

3. Lemma 2.1(2) and the ranks in Lemma 2.2.

4. D is nef, so D ∈ Ω̄, and N(D) > 0, so D ∈ Ω and D^# ∈ Ω. Then D²·A = (c/3)T(D^#, A) > 0 by self-duality. If ψ: X → Y is birational and contracts a prime divisor A, take D = ψ\*(ample); then D|_A is pulled back from a variety of dimension ≤ 1 and D²·A = 0, a contradiction.

5. A^# ∈ Ω̄, so A²·Z = (c/3)T(A^#, Z) ≥ 0. ∎

**Remarks.** (i) For K = 𝕆 item 3 says that X contains no surface whose resolution has Picard number below 10: no plane, no quadric, no del Pezzo surface, no ruled surface whose smooth model is fewer than eight blow-ups away from a ℙ¹-bundle, no abelian surface. (ii) Item 4 gives, without any case analysis, the statement recorded in #533, Theorem 6, that no facet of a candidate nef cone can be a divisorial wall: there are no divisorial contractions at all. (iii) #531, Theorem 3, proves Amp(X) ⊆ Ω by applying the Hodge index theorem to ample classes, and that K_X is nef. Theorem A applies the same idea to every effective surface, through Lemma 2.1, and this is what controls the effective cone and the fibres of all fibrations. (iv) Lemma 2.1 is certainly classical; the nearest literature found is Wilson's index cone (Section 9). (v) The cone criterion is special to J₃(K): for the reducible Jordan cubic s·Q(x) of ℝ ⊕ Γ(1, n) the class (0, t) with Q(t) < 0 has exactly one positive square though it lies outside the closed cone (verifier control). This is what happens on the Enriques Calabi–Yau threefold, where pull-backs of (−2)-curves are prime divisors.

## 3. Theorem B: no pencil of surfaces

From here on k = ℂ.

**Theorem B (N1_prov).** Let X be a smooth complex projective threefold with the cubic form of J₃(K) and π: X → B a fibration onto a smooth curve, with general fibre F. Then:

1. g = [F] has rank one in Ω̄, and every prime divisor contained in a fibre has class in ℝ₊g;
2. every fibre of π is irreducible;
3. the image of N¹(X)_ℚ → N¹(F)_ℚ has dimension 2 + a, so ρ(F) ≥ 2 + a, and its kernel has dimension 1 + 2a;
4. q(F) > 0.

If moreover K_X ≡ 0 and a ≥ 4, no such π exists.

*Proof.* 1. F·F·D = 0 for all D, so T(g^#, ·) = 0 and g^# = 0; g ∈ Ω̄ ∖ {0} by Theorem A. So g is a positive multiple of a primitive idempotent, and after an automorphism g = tE₁. Then b_g(X, X) = (ct/3)(d₂d₃ − |x₁|²), with radical V = {d₂ = d₃ = 0, x₁ = 0} of dimension 1 + 2a and rank 2 + a. A prime divisor G in a fibre is disjoint from F, so G ∈ V; also G ∈ Ω̄. For X = (d₁, 0, 0 | 0, x₂, x₃) ∈ V the diagonal of X^# is (0, −|x₂|², −|x₃|²), which must be ≥ 0. So V ∩ Ω̄ = ℝ₊E₁.

2. If a fibre had two components G₁ ≠ G₂, connectedness would give two that meet, and then G₁·G₂ is a nonzero effective 1-cycle, so G₁·G₂·H > 0 for H ample. But G₁·G₂ ≡ t₁t₂ g² ≡ 0.

3. Lemma 2.1(2) with A = F smooth.

4. Suppose q(F) = 0 for the general fibre. V is the radical of a rational form, so it is a rational subspace. Let L be a line bundle with class in V. Then L|_F ≡ 0 for every smooth fibre F; as q(F) = 0, Pic(F) = NS(F) ⊂ H²(F, ℤ), so L|_F is torsion of order dividing the exponent m of H²(F, ℤ)_tors, which is the same for all smooth fibres. Thus L^m is trivial on every smooth fibre, π_\*(L^m) is a line bundle 𝔐, and π\*𝔐 → L^m is an isomorphism over the smooth fibres. Hence L^m ≅ π\*𝔐 ⊗ 𝒪(W) with W supported on singular fibres, and by item 1 the class of L lies in ℚg. So V = ℝg, against dim V = 1 + 2a ≥ 3.

Last sentence: F is smooth with K_F = (K_X + F)|_F ≡ 0, hence a K3, Enriques, abelian or bielliptic surface. The first two have q = 0. An abelian surface over ℂ has ρ ≤ 4 and a bielliptic surface has ρ = 2, while item 3 demands ρ(F) ≥ 2 + a ≥ 6. ∎

Item 3 is sharp for every a for which an example is known (Section 6): on E × E × E the fibre E × E has Picard number exactly 2 + a.

## 4. Theorem C: no elliptic fibration

**Theorem C (N1_prov).** Let X be a smooth complex projective threefold with K_X ≡ 0 and the cubic form of J₃(K), K ∈ {ℍ, 𝕆}. Then X admits no fibration onto a surface.

Throughout the proof φ: X → S is such a fibration, A is ample on S, D = φ\*A, C is a general fibre. C is a smooth curve with trivial normal bundle and deg K_C = K_X·C = 0, so φ is an elliptic fibration.

**Step 0 (fundamental group).** *π₁(X) is finite, and the universal cover X̃ has H⁰(X̃, T_X̃) = 0.* By the Beauville–Bogomolov decomposition a finite étale cover Y → X is an abelian threefold, a product K3 × (elliptic curve), or a simply connected threefold with trivial canonical bundle. N¹(X)_ℝ embeds in N¹(Y)_ℝ compatibly with cubic forms up to the degree. An abelian threefold has ρ ≤ 9 < 3 + 3a. On K3 × E the cubic form is 3t·Q, a product of a linear and a quadratic form, and so is its restriction to any subspace, whereas N is irreducible (its restriction to J₃(ℝ) is the determinant of the generic symmetric matrix). So Y = X̃ is simply connected with K_X̃ ≅ 𝒪, h¹(𝒪) = 0, hence h²(𝒪) = 0 by Serre duality, and H⁰(T_X̃) ≅ H⁰(Ω²_X̃) = 0. (This is Step 1 of #531, Theorem 4.)

**Step 1 (normal form).** D is nef with D³ = 0 and D² ≢ 0, so D ∈ Ω̄ has rank two, and after an automorphism D = diag(λ₁, λ₂, 0) with λ₁, λ₂ > 0. Put e = E₁ + E₂ and J₂(e) = {d₃ = 0, x₁ = x₂ = 0} ≅ J₂(K), of dimension 2 + a; for Y ∈ J₂(e) write det Y = d₁d₂ − |x₃|², so that Y^# = det(Y)·E₃. Since D^# = λ₁λ₂E₃ and D² ≡ (A²)·C,

  C·L = γ·T(E₃, L) for all L, with γ > 0.

*(E1) U := φ\*N¹(S)_ℝ ⊆ J₂(e), and φ\* multiplies the intersection form of S by a positive constant times det.* For Y ∈ U and |t| small, D + tY is the pull-back of an ample class, so lies in Ω̄. Its third diagonal entry t·y₃ is ≥ 0 for both signs of t, so y₃ = 0; then the first two diagonal entries of (D + tY)^# are −t²|u₁|² and −t²|u₂|², so u₁ = u₂ = 0. The second claim is φ\*B·φ\*B′ ≡ (B·B′)C and Y × Y′ ∈ ℝE₃ on J₂(e). So ρ(S) ≤ 2 + a and N¹(S) is Lorentzian.

**Step 2 (equidimensionality).** *(E2) No prime divisor of X maps to a point.* If G does, then G·D ≡ 0 as a 1-cycle, so G × D = 0. Computing with D = diag(λ₁, λ₂, 0) and G = (g₁, g₂, g₃ | u₁, u₂, u₃), this means g₃ = 0, u₁ = u₂ = 0 and λ₁g₂ + λ₂g₁ = 0. As G ∈ Ω̄ has g₁, g₂ ≥ 0, we get g₁ = g₂ = 0 and then u₃ = 0, so G = 0, which is absurd.

*S is ℚ-factorial.* A general member T of a sufficiently ample linear system on X is a smooth surface containing no component of any fibre (the fibre components form a two-parameter family and containing one of them imposes at least three conditions). So T → S is finite and surjective, and a normal variety that is the image of a ℚ-factorial one under a finite morphism is ℚ-factorial (take norms of local equations).

**Step 3 (vertical divisors).** *(E3) For every irreducible curve Γ ⊂ S, G_Γ := φ⁻¹(Γ)_red is irreducible; write φ\*Γ = m_Γ·G_Γ. Every prime divisor of X not dominating S is some G_Γ. Every curve on S has Γ² ≥ 0, and Nef(S) = Eff̄(S) is the closed positive cone Pos̄(S).*

Let G be a prime divisor with φ(G) = Γ a curve. Then G·φ\*B·φ\*B′ = 0, so T(G, E₃) = 0; with G ∈ Ω̄ this forces u₁ = u₂ = 0, so G ∈ J₂(e) ∩ Ω̄ and G^# = det(G)·E₃. Since T(E₃, ·) vanishes on J₂(e) ⊇ U, we get G·G·φ\*B = 0 for every B. Let B be a general smooth member of a very ample system |kA|, lying in the smooth locus of S; X_B = φ⁻¹(B) is a smooth surface, elliptically fibred over B. The divisor G|_{X_B} is supported on the fibres over Γ ∩ B and has self-intersection G·G·X_B = 0, so by Zariski's lemma it is a rational combination of full fibres. Hence G contains φ⁻¹(p) for general p ∈ Γ. Every component of φ⁻¹(Γ) is a divisor, and by (E2) it dominates Γ; so it equals G. Finally Γ² is a positive multiple of det(φ\*Γ) = m_Γ² det(G_Γ) ≥ 0. Then every curve is nef, so Eff̄(S) ⊆ Nef(S) ⊆ Pos̄(S) ⊆ Eff̄(S).

So the ℚ-span of the prime divisors that do not dominate S is U_ℚ := φ\*N¹(S)_ℚ.

**Step 4 (canonical class of S).** *For a general smooth N ∈ |kA|, k ≫ 0,*

  −K_S·N = c₂(X)·φ\*N / 12 + Σ_Γ (1 − 1/m_Γ)(Γ·N),  and c₂(X)·φ\*N = e(X_N) = 12·χ(𝒪_{X_N}) ≥ 0.

X_N → N is a relatively minimal elliptic surface, because K_{X_N} = (K_X + X_N)|_{X_N} is numerically (N²) times a fibre. So K²= 0 and Noether's formula gives e(X_N) = 12χ(𝒪_{X_N}). From the tangent sequence, c₂(X)·X_N = e(X_N) − K_{X_N}·X_N|_{X_N} = e(X_N). Its multiple fibres lie over the points of N ∩ Γ with m_Γ ≥ 2 and have multiplicity m_Γ. Kodaira's canonical bundle formula gives K_{X_N} ≡ (2g(N) − 2 + χ(𝒪_{X_N}) + Σ(1 − 1/mᵢ))·(fibre), and adjunction on S gives 2g(N) − 2 = N² + K_S·N. Comparing the two expressions for K_{X_N} gives the formula.

**Step 5 (the case c₂·D = 0).** Let 𝔉 ⊂ T_X be the kernel of dφ over the smooth locus of S, extended as a line bundle; it is saturated. The quotient maps injectively to φ\*T_S, and the determinant of that map vanishes exactly on the G_Γ with m_Γ ≥ 2, to order m_Γ − 1: at a general point of G_Γ there are coordinates (w, t, z) with φ = (w^m, t). There is no other divisorial contribution by (E2) and (E3). Hence, numerically,

  c₁(𝔉) ≡ −K_X + φ\*K_S + Σ(m_Γ − 1)G_Γ ≡ φ\*Ξ, Ξ = K_S + Σ(1 − 1/m_Γ)Γ, and Ξ·N = −c₂(X)·φ\*N/12 by Step 4.

The linear form N ↦ c₂(X)·φ\*N is ≥ 0 on ample classes of S. If it vanishes at the ample class A it vanishes identically, so Ξ ≡ 0 and 𝔉 is numerically trivial. Its pull-back to X̃ is then a trivial rank-one subsheaf of T_X̃, that is a nonzero vector field (Pic(X̃) is torsion-free and equals N¹(X̃)), which contradicts Step 0. **So c₂(X)·D > 0.**

**Step 6 (the case c₂·D > 0: ρ(S) = 2 + a).** The hyperplane C^⊥ = {l₃ = 0} is rational, and on it the rational quadratic form L ↦ L·L·D equals −(c/3)(λ₁|u₁|² + λ₂|u₂|²). Its radical is J₂(e), which is therefore a *rational* subspace of dimension 2 + a. We show J₂(e) ∩ N¹(X)_ℚ ⊆ U_ℚ.

Let L be a line bundle with class in J₂(e), and B general as in Step 3. On X_B the class ℓ = L|_{X_B} satisfies ℓ·F = L·C = 0 and ℓ² = L·L·φ\*B = 0, where F is a fibre. By the Hodge index theorem ℓ ≡ tF with t ∈ ℚ. As χ(𝒪_{X_B}) = c₂·φ\*B/12 > 0, the sheaf R¹f_\*𝒪 has negative degree and q(X_B) = g(B), so Pic⁰(X_B) = f\*Pic⁰(B). Therefore a power ℓ^n is a pull-back from B, and L^n is trivial on every smooth fibre over B. The sets Z_n = {s : L^n|_{X_s} ≅ 𝒪} are closed in the open set S° over which φ is smooth, and the general curves B cover S minus finitely many points, so by Baire Z_n = S° for some n. Then L^n is trivial on the generic fibre, L^n ≅ 𝒪(W) with W supported on divisors not dominating S, and [L] ∈ U_ℚ by Step 3.

With (E1): U = J₂(e), ρ(S) = 2 + a, and the intersection form of S is a rational form of signature (1, 1 + a).

**Step 7 (a pencil on S).** Since 2 + a ≥ 5, the indefinite rational form on N¹(S)_ℚ is isotropic by Meyer's theorem. If n₀ is a rational isotropic vector, so is (v·v)n₀ − 2(n₀·v)v for every rational v, and these span. By Step 4, −K_S·N ≥ c₂·φ\*N/12 > 0, so K_S ≢ 0 and −K_S is ≥ 0 on Nef(S). Choose a rational isotropic n with K_S·n ≠ 0 and n·A > 0. Then n is nef by Step 3 and −K_S·n > 0.

Let 𝒩 be a line bundle on S with class a positive multiple of n. Riemann–Roch on the normal surface S (via a resolution) gives χ(𝒩^m) = (m/2)(−K_S·𝒩) + χ(𝒪_S), and h²(𝒩^m) = h⁰(ω_S ⊗ 𝒩^{−m}) = 0 for m ≫ 0. So some |𝒩^m| contains two distinct divisors D₁ = G + M₁, D₂ = G + M₂ with M₁, M₂ effective, nonzero, without common component. All curves on S are nef and D₁² = D₁·D₂ = 0, so any two components of D₁ + D₂ have intersection number 0; distinct ones are therefore disjoint. So M₁ and M₂ are disjoint and linearly equivalent, and the rational function with divisor M₁ − M₂ is a nonconstant morphism S → ℙ¹.

Composing with φ and taking the Stein factorisation gives a fibration of X onto a curve, which Theorem B forbids. ∎

**Remarks.** (i) Step 5 is the only place where finiteness of π₁ enters, and it is the step that fails on E × E × E → E × E. (ii) In Step 6 the classes L ∈ C^⊥ outside J₂(e) restrict to non-torsion points of Pic⁰ of the generic fibre, and −φ_\*(L²) is, up to a positive constant, the null vector (|u₂|², |u₁|² | conj(u₁u₂)) of J₂(e): the divisor-valued height pairing would be the octonionic Hopf map 𝕆² → ∂Pos̄(S). This is the structure predicted for F-theory on a hypothetical elliptic "exceptional" threefold (nine tensor multiplets, sixteen abelian vectors; see Section 9). Step 7 shows it cannot occur: the base would carry a pencil. (iii) Meyer's theorem needs 2 + a ≥ 5 and Theorem B needs 2 + a > 4; both fail for a ≤ 2, as they must.

## 5. Theorem D: what this means for the nef cone

**Theorem D (N1_prov).** Let X be a smooth complex projective threefold with K_X ≡ 0 and the cubic form of J₃(K), K ∈ {ℍ, 𝕆}.

1. Every morphism from X to a projective variety is constant or generically finite onto its image. Every semiample class on X is zero or big.
2. Nef(X) ∩ ∂Ω contains no nonzero semiample class.
3. Assume the semiampleness theorem (S) below. Then every rational class D ∈ Nef(X) ∩ ∂Ω satisfies c₂(X)·D = 0.
4. Assume log abundance for threefolds (Keel–Matsuki–McKernan). Then no nonzero rational class in Nef(X) ∩ ∂Ω has an effective multiple.
5. If c₂(X), as a linear form on J, is positive on Ω̄ ∖ {0} (for instance c₂ = 12·tr, the choice studied in #533 and #540), then under (S) the cone Nef(X) contains no nonzero rational point of ∂Ω.

**(S)** (Lazić–Oguiso–Peternell, Proposition 2.2(ii), going back to Oguiso and Wilson; quoted from the quotation in #531, not re-read here): *on a Calabi–Yau threefold Y, a nef Cartier divisor L that is not semiample has L³ = 0 and L·c₂(Y) = 0.* It is applied only to the universal cover X̃, which is simply connected with trivial canonical bundle and so is a Calabi–Yau threefold under every usual definition.

*Proof.* 1. A non-constant morphism that is not generically finite has, by Stein factorisation, a fibration onto a curve or a surface; Theorems B and C exclude both. A semiample class is the pull-back of an ample class by such a morphism.

2. A nonzero class in Nef(X) ∩ ∂Ω has N = 0, so is not big.

3. Let X̃ → X be the universal cover, Galois with finite group Γ (Step 0 of Theorem C). If c₂(X)·D ≠ 0 then c₂(X̃)·π\*D ≠ 0, so π\*D is semiample by (S). For a point x of X choose a section s of a multiple of π\*D that vanishes nowhere on the finite set π⁻¹(x); its norm Π_{σ∈Γ} σ\*s is Γ-invariant, descends to a section of a multiple of D, and does not vanish at x. So D is semiample, against 2.

4. If mD ∼ D′ ≥ 0, the pair (X, εD′) is klt for small ε and K_X + εD′ ≡ εmD is nef, hence semiample; K_X is torsion, so D is semiample, against 2.

5. Immediate from 3. ∎

**Corollary 5.1 (the earlier obstruction).** Theorem 4 of #531 — no K-trivial threefold with the Albert cubic has Nef(X) = Ω̄ — follows from Theorem D(3): by Steps 2–3 of that proof Ω̄ contains a rational rank-one class with c₂ ≠ 0. The new proof uses the same cited input (S) but neither the lattice-divisibility argument along a nef arc nor the K3 count c₂·F = 24, and its hypothesis is weaker in three independent ways:

- *one class instead of a cone*: it suffices that Nef(X) contain a single rational point D of ∂Ω with c₂·D ≠ 0, of rank one or two;
- *no input beyond surfaces if the class is semiample*: if a boundary class is known to be semiample, nothing is cited at all;
- *the quaternionic case*: the same holds for J₃(ℍ), ρ = 15.

**Corollary 5.2 (the numerical cones of #533).** The rays singled out in #533, Theorem 6 — rational rank-one rays g with c₂(g) = 24/r, at most 51 on the coordinate lattice and 723 on the Coxeter order — are exactly the classes that would be fibre classes of K3 fibrations. Let X be a K-trivial threefold whose lattice, cubic and c₂ are those of that theorem. By Theorem B none of these rays is semiample on X, and by Theorem D(3), which uses (S), none of them is nef. So neither their positive hull nor any cone containing one of them is the nef cone of X. The fibre test c₂(g) = 24/r selects candidates for a fibration that cannot exist.

**Corollary 5.3 (the open item of #540).** For "a K-trivial Albert threefold with a smaller nef cone" (OPEN 3 of #540): such an X has no fibration, no divisorial contraction, no surface of Picard number below 10 in it, and under (S) its nef cone meets ∂Ω only in rational classes killed by c₂ or in irrational classes. Section 7 lists what remains.

## 6. Theorem E: which hypotheses are essential

**Proposition E1 (the associative cases; N0, recorded in #531, Theorem 3, Remark 2).** Let E be an elliptic curve and X = E × E × E.

- If End(E) = ℤ then N¹(X)_ℚ ≅ J₃(ℚ) (symmetric matrices), ρ = 6.
- If E has complex multiplication by an order in an imaginary quadratic field F then N¹(X)_ℚ ≅ Herm₃(F), ρ = 9, and N¹(X)_ℝ ≅ J₃(ℂ).
- If E is supersingular in characteristic p then N¹(X)_ℚ ≅ Herm₃(B) for the quaternion algebra B ramified at p and ∞, ρ = 15, and N¹(X)_ℝ ≅ J₃(ℍ).

In each case D³ = 6·det(D), and Amp(X) = Ω, Nef(X) = Eff̄(X) = Ω̄.

*Proof.* NS(E³)_ℚ is the space of Rosati-symmetric elements of End⁰(E³) = M₃(End⁰E), and for the product polarisation the Rosati involution is conjugate transpose. Riemann–Roch gives χ(L)² = deg φ_L. The degree is a polynomial function of degree 6 on End⁰(E³): the square of det on M₃(ℚ), the norm of det on M₃(F), the reduced norm on M₃(B). On Hermitian matrices each of these is the square of the determinant; so D³/6 = χ = det. A class is ample iff the Hermitian matrix is positive definite, and on an abelian variety nef and pseudo-effective coincide. ∎

So K_X ≡ 0 threefolds with the cubic form of J₃(K) and Nef(X) = Ω̄ exist for K = ℝ and ℂ, and for K = ℍ in positive characteristic. They have fibrations onto curves (with fibre E × E of Picard number 3, 4, 6 = 2 + a, so Theorem B(3) is sharp) and onto surfaces (with c₂·D = 0 and infinite π₁, so Step 5 of Theorem C is sharp). Therefore:

- **"Nef(X) = Ω̄" was never the essential hypothesis** of the nef-cone obstruction; for a ≤ 2 the statement with that hypothesis is false.
- **What is essential is 2 + a > 4** (the Picard number of an abelian surface over ℂ) together with **characteristic 0** when a = 4. For a = 8 the inequality 10 > 6 leaves room even in characteristic p, but the proofs of Theorems B and C above use characteristic 0 in other places (generic smoothness, Kodaira's formula, Beauville–Bogomolov) and nothing is claimed there.
- **K_X ≡ 0 is used** to classify the fibres in Theorem B and throughout Theorem C. Without it Theorem A and items 1–4 of Theorem B stand.

**Proposition E2 (a numerical counter-model; exact check and one cited theorem).** Let Λ = ℤ²⁷ be the coordinate lattice in J₃(𝕆), μ(x, y, z) = T(x × y, z), so μ(x, x, x) = 6N(x), and c₂ = 12·tr. Let 𝒦 be the cone spanned by the 54 lattice vectors 2·1 ± eᵢ, where eᵢ runs over the coordinate basis. Then:

1. μ is integral, μ(x, x, y) ≡ μ(x, y, y) mod 2, and x³/6 + c₂·x/12 ∈ ℤ for all x ∈ Λ;
2. 𝒦 is a 27-dimensional rational polyhedral cone with 𝒦 ∖ {0} ⊂ Ω, b_h has index (1, 26) for h ∈ 𝒦 ∖ {0}, and c₂ > 0 on 𝒦 ∖ {0};
3. no statement of Theorems A–D is violated by declaring 𝒦 to be the nef cone;
4. (Wall 1966, quoted from memory) the congruences in 1, read as p₁(x) ≡ 4μ(x, x, x) mod 24 with p₁ = −2c₂, are exactly the conditions under which (Λ, μ, p₁) is realised by a closed, smooth, simply connected 6-manifold with torsion-free homology and w₂ = 0. So such a manifold M exists, with H²(M) = Λ, cup cubic 6N and, for any almost complex structure with c₁ = 0, c₂ = 12·tr.

*Proof.* 1 and 2 are finite checks (verifier group "model"); positivity of the index and of c₂ on all of 𝒦 ∖ {0} follows from 𝒦 ∖ {0} ⊂ Ω and Lemma 2.2. For 3: Theorem A restricts Eff̄, which is not prescribed; Theorems B–D concern classes on ∂Ω, and 𝒦 has none. Both congruences in 4 are necessary for any spin 6-manifold (Wu's formula on a surface dual to y, and Rokhlin-type congruence σ ≡ x² mod 8 on a surface dual to x with σ = (p₁·x − x³)/3); sufficiency is Wall's theorem. ∎

So the obstruction of Theorem D cannot be extended to *all* proper subcones by any argument that sees only (Λ, μ, c₂, Nef): the model with a cone inside Ω is consistent with every such test and is realised differentiably. Whether M carries a complex structure with trivial canonical bundle is the open problem.

## 7. Obstruction map and the minimal open lemma

Let X be a smooth complex projective threefold with K_X ≡ 0 and the cubic form of J₃(𝕆) (or J₃(ℍ)). The cells R0 and R0′ are empty, and X lies in exactly one of R1, R2, R3.

| Cell | Description | What is proved | What would close it |
|---|---|---|---|
| **R0** | Nef(X) ∩ ∂Ω contains a nonzero semiample class | **Empty** (Theorem D(2)); unconditional | — |
| **R0′** | Nef(X) ∩ ∂Ω contains a rational D with c₂·D ≠ 0 | **Empty** given (S) (Theorem D(3)) | — |
| **R1** | Nef(X) ∖ {0} ⊂ Ω | Then Nef(X) is a rational polyhedral cone (Kawamata: the nef cone is locally rational polyhedral in the big cone), every facet is a flopping contraction (Theorem A(4)), Aut(X) is finite, X has no fibration, Eff̄(X) ⊆ Ω̄ | A geometric input; not closable numerically (Proposition E2) |
| **R2** | Nef(X) ∩ ∂Ω has a nonzero rational point, and every such point D has c₂·D = 0 | Each such D is not semiample and (given log abundance) has κ(D) = −∞ | The c₂·D = 0 case of the semiampleness conjecture for nef line bundles on Calabi–Yau threefolds |
| **R3** | Nef(X) ∩ ∂Ω ≠ {0} but contains no rational point | Nothing beyond Theorem A | Rationality of the boundary of the nef cone at ∂Ω; implied by neither cone conjecture nor numerics as far as checked here |

**Minimal open lemma.** *Let X be a smooth complex projective threefold with K_X ≡ 0 and the cubic form of J₃(𝕆). Then Nef(X) contains a nonzero rational class D with D³ = 0 and c₂(X)·D ≠ 0.*

By Theorem D(3) this lemma, with (S), is equivalent to the non-existence of X. It is the conjunction of (a) Nef(X) reaches the rational points of the cubic cone {N = 0}, a statement of the type studied by Wilson and Heath-Brown–Wilson for threefolds of large Picard number, and (b) it does so off the hyperplane c₂^⊥. When c₂ is positive on Ω̄ ∖ {0}, part (b) is automatic. Nothing in this manuscript proves (a), and Proposition E2 shows that (a) is not a consequence of integrality, Riemann–Roch, the Hodge index theorem or the Miyaoka–Yau inequalities.

What is *not* claimed: that no such X exists; that the cells R1–R3 are empty; any statement in positive characteristic beyond Theorem A and Proposition E1; any statement about quantum-corrected or mirror cubic forms.

## 8. Self-adjoint endomorphisms of polarized motives: what the Albert cubic and Glennie's identity do and do not imply

Let (A, †) be a finite-dimensional ℚ-algebra with involution and H(A, †) = {f : f† = f} with the product f∘g = (fg + gf)/2. The cases of interest: A = End(M) for a polarizable pure ℚ-Hodge structure M with † the adjoint for a polarization; A = End(M) for a homological or numerical motive with a motivic polarization.

**Proposition F (speciality and positivity; N0).**

1. H(A, †) is a special Jordan algebra. Every identity valid in all special Jordan algebras holds in it, in particular Glennie's G₈ and G₉. An Albert algebra over ℚ is not a subalgebra of H(A, †), nor a quotient of a subalgebra; every Jordan homomorphism from an Albert algebra to H(A, †) is zero.
2. If † is positive (tr(f f†) > 0 for f ≠ 0) then A_ℝ ≅ Π M_{nᵢ}(Kᵢ) with Kᵢ ∈ {ℝ, ℂ, ℍ} and † conjugate transpose, so H(A, †)_ℝ ≅ Π Herm_{nᵢ}(Kᵢ). The Peirce multiplicities are 1, 2, 4; a simple factor of rank two has dimension 3, 4 or 6.
3. Statement 2 is not a consequence of statement 1. The ten-dimensional spin factor Herm₂(𝕆) is special (it embeds in Herm₁₆(ℝ) by the real spinor representation of the Clifford algebra of ℝ⁹), so no s-identity detects it; it can be a subalgebra of H(A, †) but, by 2, never a simple factor.

*Proof.* 1. H(A, †) ⊂ A⁺. An Albert algebra is simple, so a homomorphism from it is zero or injective, and an injective one would make it special. That it is not is Albert's theorem; a self-contained witness is the triple (A, B, C) of #531 with G₈(A, B, C) ≠ 0 (recomputed here: T(G₈, C)/3 = −4, T(G₈, G₈) = 72), together with the fact that G₈ vanishes in the free associative algebra (#531, verifier). Identities pass to subalgebras and quotients. 2 is the classification of real semisimple algebras with positive involution (Albert; Weil). 3 is a dimension count. ∎

*Where positivity is known.* For polarizable Hodge structures: always (f† is the adjoint for the positive definite form ψ(C·, ·̄)). For homological motives in characteristic 0 whose polarization is algebraic: by faithfulness of the Hodge realisation. For numerical motives in characteristic p: this is the Hodge standard conjecture, known for abelian varieties in weight one (Rosati), for surfaces, and in a few further cases. So in characteristic p statement 2 is **conditional**, statement 1 is not.

**Proposition G (the multiplication operators; exact finite check).** Let J = J₃(𝕆), L_x(y) = x∘y. Then:

1. L_x is self-adjoint for the positive definite form T, and x ↦ L_x is injective and linear;
2. [L_a, L_{a²}] = 0 and 2L_a³ − 3L_{a²}L_a + L_{a³} = 0, but L is not a Jordan homomorphism: L_a² ≠ L_{a²}; on diag(λ) the operator L has eigenvalues (λᵢ + λⱼ)/2 and these square to (λᵢ² + λⱼ²)/2 only if λᵢ = λⱼ;
3. the 378 operators L_a∘L_b (a ≤ b in a basis) are linearly independent, so the Jordan algebra generated by L(J) is the whole of H(End(J), T) ≅ Herm₂₇(ℝ), of dimension 378;
4. for the exceptional triple, G₈(L_A, L_B, L_C) = 0 as a 27 × 27 matrix while L_{G₈(A,B,C)} ≠ 0.

*Meaning.* Let X have the Albert cubic and let h be a rational class in Ω. The isotope of J with unit h and its trace form T_h are defined over ℚ by (N, h), and T_h is positive definite. The motive N¹(X) ⊗ 𝕃 is 27 copies of the Lefschetz motive, every ℚ-linear endomorphism of N¹(X)_ℚ is motivic, and H(End, †_{T_h}) = Sym₂₇(ℚ). The operators L_x are rational points of it. They span a 27-dimensional subspace carrying the cubic N, but the Jordan algebra they generate is everything, it is of the type Herm_n(ℝ) allowed by Proposition F, and Glennie's identity holds in it. **The Albert structure on a space of Hodge classes is visible in the self-adjoint endomorphism algebra only as a linear subspace with a cubic form, never as a Jordan subalgebra.** Glennie's identity is precisely the degree-8 measure of the failure of L to be a homomorphism (item 4).

**Proposition H (rigidity of Albert actions; consequence of a cited theorem).** Let 𝒞 be a pseudo-abelian ℚ-linear category, M an object, J_ℚ an Albert algebra over ℚ, and ρ: J_ℚ → End(M) a ℚ-linear map with ρ(1) = id that is a multiplication specialization in Jacobson's sense, that is, it makes M a unital Jordan bimodule (the two relations of Proposition G(2) are consequences of this). Then M ≅ M₀^{⊕27} for an object M₀, and ρ(a) = L_a ⊗ id.

*Proof.* By definition ρ factors through the unital universal multiplication envelope U₁(J_ℚ). By Jacobson's theorem (1954; confirmed here only through a secondary statement, see Section 9) U₁ of an Albert algebra over an algebraically closed field is the full matrix algebra of degree 27, acting on J by the regular representation. Universal envelopes commute with base change, so the regular representation U₁(J_ℚ) → End_ℚ(J_ℚ) is a homomorphism between algebras of dimension 729 that becomes an isomorphism over ℚ̄; hence U₁(J_ℚ) ≅ M₂₇(ℚ). A unital homomorphism M₂₇(ℚ) → End(M) splits M as 27 copies of the image of a rank-one idempotent. ∎

So an Albert algebra can act on a polarized motive as a unital Jordan bimodule only in the trivial way, on 27 copies of an arbitrary motive M₀, and the action carries no information about M₀. Conversely such an action exists on M₀^{⊕27} for every M₀. There is no obstruction and no content.

**Status table.**

| Statement | Status |
|---|---|
| H(End M, †) is special; G₈, G₉ vanish; no Albert subalgebra, quotient or homomorphism | **General theorem** (Albert 1934, Glennie 1966, Zelmanov for the list of exceptional simple algebras); needs only an involution |
| H(End M, †)_ℝ is a product of Herm_n(ℝ, ℂ, ℍ) | **General theorem** for Hodge structures and for motives with algebraic polarization in characteristic 0; **conditional** on the Hodge standard conjecture in characteristic p |
| The multiplication operators of an Albert cubic on Hodge classes generate Sym₂₇; L is not a Jordan homomorphism; G₈(L_A, L_B, L_C) = 0 ≠ L_{G₈} | **Finite example** (exact), valid for J₃(𝕆) itself; applies to a threefold only if one with the Albert cubic exists |
| An Albert bimodule action on a motive is 27 copies of the regular one | **Consequence of a cited theorem** (Jacobson) |
| The 20-number blindness and the conditional bound for Q₈ in terms of Hodge–Riemann data | #531, Theorem 5; finite and conditional as stated there, not improved here |
| The Jordan product is recovered from Lefschetz operators as a triple commutator; the Néron–Severi Lie algebra would be of type E₇ | Known (Looijenga–Lunts; #531, Theorem 1); cup-product operators commute, so G₈ of them is trivially 0 |
| Exceptional *Lie* groups do occur as motivic Galois groups (Dettweiler–Reiter for G₂, Yun for E₇, E₈, G₂) | Known, quoted from memory. There is no Lie-theoretic analogue of Glennie's obstruction: the exceptional structure can live in the Tannakian group but not in the Jordan algebra of self-adjoint endomorphisms |
| A threefold with the Albert cubic exists | **Open**; restricted by Theorems A–D |

**The link with Part I.** Lemma 2.2 says that the set of E ∈ J for which the derivative form X ↦ T(E, X^#) satisfies the Hodge index inequality is exactly Ω̄. The Hodge–Riemann relations for ample classes (#531, Theorem 2) identify Ω; the Hodge index theorem on every *effective* surface identifies Ω̄ as an upper bound for the effective cone. In the language of hyperbolic polynomials, N is hyperbolic with hyperbolicity cone Ω (Gårding), the forms q_E for E ∈ Ω̄ are the Lorentzian ones, and Lemma 2.2 computes the inertia on every other stratum. The exceptional algebra enters Theorems B and C only through the single number 2 + a = 10, the dimension of J₂(𝕆): it is the Picard number forced on every fibre and on every base, and it is too large for an abelian surface and large enough for Meyer's theorem. Glennie's identity plays no role in Part I, and by Proposition G it could not: the endomorphism algebra does not see it.

## 9. Literature comparison and access statement

**Access.** In this session the hosts of arXiv, of the journals and of the standard bibliographic services were not reachable; only a web search returning snippets was available. No primary source was re-read. Every citation below is therefore one of: (q) quoted from the quotation in a merged companion manuscript; (s) confirmed at the level of a search snippet; (m) from memory. Readers should treat (m) items as pointers, not as verified statements. The proofs of Theorems A–C use only textbook surface theory (Hodge index theorem, Zariski's lemma, the Enriques–Kodaira classification, Kodaira's canonical bundle formula, Noether's formula, Riemann–Roch on a normal surface), the Beauville–Bogomolov decomposition, and Meyer's theorem.

**Jordan algebras.** Jordan–von Neumann–Wigner (1934) and Albert (1934) for the classification of formally real algebras and the exceptionality of J₃(𝕆) (m). Glennie (1966) for G₈, G₉ (q, #531 and #533). Jacobson, *Structure of alternative and Jordan bimodules*, Osaka Math. J. 6 (1954) 1–71, for bimodules (m); the statement used in Proposition H — the unital universal envelope of the Albert algebra is M₂₇ and the only irreducible unital bimodule is the regular one — was confirmed only through the abstract-level text of arXiv:2404.11966 (s). Zelmanov and McCrimmon for the absence of other exceptional simple algebras (m). Faraut–Korányi, *Analysis on Symmetric Cones* (m, q in #533) and Freudenthal for the spectral theorem and self-duality of Ω. Garibaldi–Petersson–Racine and Albert–Jacobson for reducedness over ℚ (q, #531). Compared with these, Lemma 2.2 is an elementary computation; no source for the full inertia table was found (N1_prov), though the interior case is in #531 and the Lorentzian property on Ω̄ is an instance of Gårding's theory.

**Hodge–Riemann.** The Hodge index theorem and its use for a surface inside a threefold (Lemma 2.1) are classical. The nearest literature found: Wilson's *index cone* {L : L³ > 0, D ↦ L·D² of index (1, ρ − 1)} and his treatment of rigid non-movable surfaces (arXiv:1706.01268, arXiv:2011.12876) (s), and Kanazawa–Wilson on signatures of residual quadratic forms (arXiv:1201.3266) (s). No statement of the form "for a Jordan cubic the effective cone lies in the closed symmetric cone" was found (N1_prov). Looijenga–Lunts (alg-geom/9604014) raise the question of a threefold with Néron–Severi Lie algebra of type E₇ (q, s); the search found it still described as open. Gårding (1959) and Brändén–Huh (2020) for hyperbolic and Lorentzian polynomials (m).

**Calabi–Yau geometry.** Beauville (1983) and Bogomolov for the decomposition theorem (m). Miyaoka (1987) and Yau for c₂ (q). Oguiso, Int. J. Math. 4 (1993), and Wilson (1989–1994) for fibre space structures from nef classes with c₂·D > 0; Lazić–Oguiso–Peternell, *Nef line bundles on Calabi–Yau threefolds, I*, IMRN 2020, arXiv:1601.01273, Propositions 2.1 and 2.2(ii) (q, s): this is input (S), used only in Theorem D(3) and (5). Diverio–Ferretti, arXiv:1107.3337, attribute the same statement to Oguiso (s). Keel–Matsuki–McKernan (1994) for log abundance (m), used only in Theorem D(4). Kawamata (1988) for local rational polyhedrality of the nef cone in the big cone (m), used only in the description of cell R1. Kollár's conjecture on elliptic fibrations and nef classes of numerical dimension two, and the Kawamata–Morrison cone conjecture (m, s): not used. Wall, Invent. Math. 1 (1966) 355–374 (s for the bibliographic data and the invariants; m for the congruences, whose necessity is rederived in Proposition E2). Mumford, *Abelian Varieties*, §§16, 20, 21 for Proposition E1 (m). Barth–Hulek–Peters–Van de Ven, Chapters III and V, for elliptic surfaces (m). Kollár–Mori, Lemma 5.16, for ℚ-factoriality under finite maps (m). Meyer's theorem: Serre, *A Course in Arithmetic*, Chapter IV (m).

**Physics literature on the "exceptional" threefold.** Günaydin–Sierra–Townsend for magical supergravities (m). Günaydin–Samtleben–Sezgin, arXiv:1012.1818 (s): the snippet states that if an exceptional Calabi–Yau threefold exists and is elliptically fibred, F-theory on it should give the six-dimensional octonionic magical supergravity, and that existence is open. Bianchi–Ferrara, arXiv:0712.2976; Günaydin–Kidambi, arXiv:2209.05004; Günaydin's review arXiv:2507.17938 (s): none reports an example. For the *classical* cubic form on a *smooth projective* threefold, Theorem C answers the fibred case negatively: there is no elliptic fibration, with or without section, and no K3 or abelian fibration. This does not address non-geometric or quantum-corrected realisations.

**Motives.** Kleiman's standard conjectures, Jannsen's semisimplicity theorem, André's book for polarizations and positivity (m). Yun, Dettweiler–Reiter, Patrikis for exceptional motivic Galois groups (m).

**Companion studies** (read in full in this session): #531 `hodge-motives-corpus-bridge`, #533 `grothendieck-bridge-exceptional-jordan`, #536 `langlands-shtuka-hodge-grothendieck`, #540 `hodge_grothendieck_frontier`, #544 `hodge_grothendieck_three_vector_obstructions`. Imported from them: the coordinates of Section 1; Step 0 of Theorem C (reproved); the quotation of (S); the Glennie triple; the lattice lock c₂ ∈ 12Λ^∨ used in Proposition E2.

## 10. Verification bundle

`verify_albert_no_fibration.py` (standard library, integers and `Fraction` only, under two seconds) checks, for a = 1, 2, 4, 8 unless noted:

- the identities of Section 1 and agreement of the Jordan product with the matrix product;
- Lemma 2.2: all 26 diagonal sign patterns, unequal eigenvalues, and non-diagonal rational elements of every rank, against the exact eigenvalue signs; the ranks 2 + a, 2 + 2a, 3 + 3a;
- Theorem B: the radical of b_{E₁}, its dimension and its intersection with Ω̄;
- Theorem C: D^# = λ₁λ₂E₃; the kernel of G ↦ G × D and its intersection with Ω̄ (Step 2); the neighbourhood argument of (E1); the radical J₂(e) of the form L ↦ L·L·D on C^⊥ (Step 6); Y^# = det(Y)E₃ and the signature (1, 1 + a) of det on J₂(e); the Hopf null vectors of Remark (ii);
- Proposition E2: integrality, the two congruences, the 54 generators, index (1, 26) at sampled generators, dimension 27;
- Proposition G: self-adjointness, the bimodule relations, L_a² ≠ L_{a²}, the spectrum of L_{diag(1,0,−1)}, the rank 378 (computed modulo the prime 2³¹ − 1 on an integer matrix, which is a rigorous lower bound, and 378 is the dimension of the ambient space), the Glennie triple and G₈ on operators;
- five negative controls: two indefinite classes with 10 and 17 positive squares; the reducible cubic s·Q; a corrupted octonion table; the threshold 2 + a > 4.

The output is stored in `albert_no_fibration_certificates.json`; running the script without arguments recomputes everything and compares. The script certifies algebra only. The geometric steps — Lemma 2.1, and every step of Theorems B and C that mentions a fibre, a section or a cohomology group — are proved in the text and are not machine-checked.

## References

Sources are listed with the access codes of Section 9.

- A. A. Albert, *On a certain algebra of quantum mechanics*, Ann. of Math. 35 (1934). (m)
- W. Barth, K. Hulek, C. Peters, A. Van de Ven, *Compact Complex Surfaces*, 2nd ed., Springer 2004. (m)
- A. Beauville, *Variétés kähleriennes dont la première classe de Chern est nulle*, J. Differential Geom. 18 (1983). (m)
- M. Bianchi, S. Ferrara, *Enriques and octonionic magic supergravity models*, arXiv:0712.2976. (s)
- P. Brändén, J. Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020). (m)
- J. Faraut, A. Korányi, *Analysis on Symmetric Cones*, Oxford 1994. (m)
- L. Gårding, *An inequality for hyperbolic polynomials*, J. Math. Mech. 8 (1959). (m)
- C. M. Glennie, *Some identities valid in special Jordan algebras but not valid in all Jordan algebras*, Pacific J. Math. 16 (1966). (q)
- M. Günaydin, H. Samtleben, E. Sezgin, *On the magical supergravities in six dimensions*, arXiv:1012.1818. (s)
- M. Günaydin, A. Kidambi, *Octonionic magical supergravity, Niemeier lattices, and exceptional and Hilbert modular forms*, arXiv:2209.05004. (s)
- N. Jacobson, *Structure of alternative and Jordan bimodules*, Osaka Math. J. 6 (1954) 1–71. (m); *Structure and Representations of Jordan Algebras*, AMS 1968. (m)
- arXiv:2404.11966, *A δ-first Whitehead lemma for Jordan algebras* (s; authors not checked here; cited only for its statement about the universal envelope of the Albert algebra).
- A. Kanazawa, P. M. H. Wilson, *Trilinear forms and Chern classes of Calabi–Yau threefolds*, arXiv:1201.3266. (s)
- Y. Kawamata, *Crepant blowing-ups of 3-dimensional canonical singularities and its application to degenerations of surface singularities*, Ann. of Math. 127 (1988). (m)
- S. Keel, K. Matsuki, J. McKernan, *Log abundance theorem for threefolds*, Duke Math. J. 75 (1994). (m)
- J. Kollár, S. Mori, *Birational Geometry of Algebraic Varieties*, Cambridge 1998. (m)
- V. Lazić, K. Oguiso, T. Peternell, *Nef line bundles on Calabi–Yau threefolds, I*, IMRN 2020, arXiv:1601.01273. (q, s)
- E. Looijenga, V. Lunts, *A Lie algebra attached to a projective variety*, Invent. Math. 129 (1997), alg-geom/9604014. (q, s)
- Y. Miyaoka, *The Chern classes and Kodaira dimension of a minimal variety*, Adv. Stud. Pure Math. 10 (1987). (q)
- D. Mumford, *Abelian Varieties*, Oxford 1970. (m)
- K. Oguiso, *On algebraic fiber space structures on a Calabi–Yau 3-fold*, Int. J. Math. 4 (1993). (q)
- J.-P. Serre, *A Course in Arithmetic*, Springer 1973. (m)
- C. T. C. Wall, *Classification problems in differential topology V: On certain 6-manifolds*, Invent. Math. 1 (1966) 355–374. (s, m)
- P. M. H. Wilson, *Calabi–Yau manifolds with large Picard number*, Invent. Math. 98 (1989) (m); *Boundedness questions for Calabi–Yau threefolds*, arXiv:1706.01268 (s); *Calabi–Yau threefolds with Picard number three*, arXiv:2011.12876 (s).
- Z. Yun, *Motives with exceptional Galois groups and the inverse Galois problem*, Invent. Math. 196 (2014). (m)
- Companion manuscripts in this repository: `studies/hodge-motives-corpus-bridge`, `studies/grothendieck-bridge-exceptional-jordan`, `studies/langlands-shtuka-hodge-grothendieck`, `studies/hodge_grothendieck_frontier`, `studies/hodge_grothendieck_three_vector_obstructions`.
