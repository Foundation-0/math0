# Cubic norms, the Hodge index theorem and relative position: exact bridges and obstructions

## 1. Results

J = J₃(𝕆) is the 27-dimensional Albert algebra with product X∘Y = ½(XY+YX), trace form T(X,Y) = tr(X∘Y), cubic norm N = det and adjoint X ↦ X^#. Ω is its open cone of positive elements. J₃(K) is the same with K = ℝ, ℂ, ℍ, 𝕆, and a = dim K. A smooth projective threefold X *has the cubic form of J₃(K)* if a linear isomorphism N¹(X)_ℝ ≅ J₃(K) carries D³ to c·N with c ≠ 0. Changing the sign of the isomorphism we always take c > 0. This orients the cubic form: the index statements below refer to the side N > 0.

| Statement | Status | Tag |
|---|---|---|
| **Theorem 1.** The Jordan product is the cup product corrected by the inverse Lefschetz map | PROVED_EXACT_BRIDGE | KNOWN_SYNTHESIS (N0), explicit formula |
| **Theorem 2.** Real Albert algebras: Hodge index at the unit ⇔ f₅ ≠ 0 | PROVED_EXACT_BRIDGE | KNOWN_SYNTHESIS (N0) |
| **Theorem 3.** A smooth projective threefold with the cubic form of J₃(K) has nef canonical class, and ν(K_X) is a Jordan rank | PROVED_EXACT_BRIDGE | NEW_EXACT_BRIDGE (N1_prov) |
| **Theorem 4.** No smooth complex projective threefold with K_X ≡ 0 has the cubic form of J₃(𝕆) and nef cone equal to the full cone Ω̄ | OBSTRUCTION conditional on cited geometric results | N1_prov |
| **Theorem 5.** Self-adjoint endomorphisms of a polarised motive satisfy Glennie's identity; the 20 intersection numbers of 1, A, B, C cannot see its failure; the sharp Glennie bound holds for every E in the positive cone of the algebraic Albert model | bridge and obstruction; (c) conditional on an imported inequality | (a) N0, (b) witness and (c) comparison N1_prov |
| **Theorem 6.** The Hodge index inequality on Eᵈ is the relative bound for equiangular lines, and equals the optimum of the sign-symmetrised three-point programme in all degrees | PROVED_EXACT_BRIDGE | model comparison; classical bound and prior SDP equality report, priority not established |
| **Theorem A.** Upper bounds at cosine 1/7 in dimensions 14 to 40, below ⌊R⌋ in 16 of them | PROVED, self-contained | known methods and corpus arguments, credited in Appendix A |
| **Theorem 7.** `pos` and Hodge numbers: one matrix, and what it loses | bridge and obstruction | N0; comparison (d) N1_prov |
| **Theorem 8.** On the E₇ domain `pos` gives the correct Hodge numbers and is blind to whether the fixed form ±S polarises | bridge and obstruction | N0; the comparison with `pos` N1_prov |
| **Proposition 9.** Cayley plane, Rost polynomial, and why g₃ is invisible over ℝ and ℚ | PROVED_EXACT_BRIDGE / CERTIFIED_OBSTRUCTION | KNOWN_SYNTHESIS (N0) |

N1_prov means: not found in a short, non-systematic literature search. No priority is claimed. Nothing here has been refereed.

**What is imported from the corpus.** One theorem and one definition. Nothing else in the proofs rests on another study.

| Item | Exact statement used | Where used | Status |
|---|---|---|---|
| Unit Glennie inequality for J₃(𝕆) | ‖G₈(A,B,C)‖² ≤ det Γ₂·(det Γ₃)²/2592 for all A, B, C, with Γ₂, Γ₃ the Gram matrices of the traceless parts | Theorem 5(c) only | **Imported, not reproved here.** [Theorem 4 of the merged study #530](https://github.com/Foundation-0/math0/blob/323051c19e1fa3bce2f65d9a3a5390bc61948aab/studies/j3o-f4-reduction-g8-vector/MANUSCRIPT.md) (issue `math0#523`). Not independently reproved here or refereed. Theorem 5(c) is conditional on it |
| Upper bounds for equiangular lines at cosine 1/7, and the three-point optimum | Theorem 6(c), Theorem A | Theorem 6(c), (d) | **Internal.** Proved here in full. Earlier versions of the arguments are in `math0#524` and `math0#527` |
| Classification of `ShtukaCondition` (door 5, Theorem 4.1) | none | – | **Not used.** Theorem 7(d) is proved from the definition, which is quoted there (`constantterm/gln@9924a35`, `Results/Clauses/Shtukas/Defs.lean`) |
| Sharpness or attainment of the F₄-reduced bounds for G₈ and Q₈ | none | – | **Not used.** Equality in Theorem 5(c) is an explicit triple, checked here |

From the literature we use the results cited by name in the proofs.

**What is checked by machine.** `verify_hodge_motives_bridge.py` runs 140 checks in integers and fractions. Names in brackets, such as [glennie], are its groups. Each check is the target of at least one of 200 mutants. The checks cover the finite algebra. They do not check the cited theorems of algebraic geometry. A dense sample tests an identity without proving it. The statements proved by computation are the finite ones: basis identities, explicit witnesses, the polynomial certificates of Theorem 6(c) and the spectra of Appendix A.

## 2. Matrix: corpus against Hodge theory and motives

| Corpus object (on disk) | Hodge or motivic object | Exact operator, or reason for failure | Verdict | Tag |
|---|---|---|---|---|
| N = det on J₃(𝕆) (`math0#521`, `#523`) | cup cube on H^{1,1}, Hodge index | X·Y·Z = T(X×Y,Z), index (1,26) on Ω | PROVED_EXACT_BRIDGE, Thm 1, 2 | N0 |
| Peirce rank 1, 2, 3 | numerical dimension of K_X; boundary types of the E₇ domain | rank of X ↦ E·X | PROVED_EXACT_BRIDGE, Thm 3, 8 | N1_prov / N0 |
| J₃(𝕆) as a Néron–Severi algebra | abelian threefolds; Calabi–Yau threefolds with full nef cone | ρ ≤ b₂ = 15; classes f₁+mw+m²qf₂ | CERTIFIED_OBSTRUCTION, Thm 4, 5 | N1_prov |
| Glennie G₈ ≠ 0 | Rosati-symmetric correspondences | composition is associative, so the symmetrised product is special | CERTIFIED_OBSTRUCTION, Thm 5(a) | N0 |
| Bound ‖G₈‖² ≤ det Γ₂(det Γ₃)²/2592 | Hodge–Riemann form on primitive classes | Γ = minus the form, for E in the positive cone of the algebraic model | PROVED_EXACT_BRIDGE, Thm 5(c), conditional on the unit inequality | N1_prov |
| Q₈ of a triple | triple intersection numbers | equal numbers, Q₈ = −4 and 0 | CERTIFIED_OBSTRUCTION, Thm 5(b) | N1_prov |
| Three-point optimum R = d(a²−1)/(a²−d) (`math0#527`) | Hodge index on NS(Eᵈ) | L, F = Σxᵢxᵢᵗ | PROVED_EXACT_BRIDGE, Thm 6 | N1_prov |
| N_{1/7}(30) ≤ 74 | the same index inequality | gives 75; the proof of 74 uses congruences of the Seidel matrix | CERTIFIED_OBSTRUCTION, Thm 6(d), A | N1_prov |
| NS(E×E) lattice (`math0#285`) | Hodge index, primitive lattice | the case d = 2 of Theorem 6 | PROVED_EXACT_BRIDGE | N0 |
| `pos(P,Q)`, `m_ij` (door 7) | Hodge–Deligne numbers | m_ij = dim gr_P^i gr_Q^j | PROVED_EXACT_BRIDGE, Thm 7 | N0 |
| `ShtukaCondition` legs | Griffiths transversality, continuous period maps | infinitesimal against finite; continuity and bounded support force T = 0 | CERTIFIED_OBSTRUCTION, Thm 7(c),(d) | N1_prov |
| leg types λᵢ | polarisation by the fixed form ±S | `pos` is equal at polarised and unpolarised points | CERTIFIED_OBSTRUCTION, Thm 8(b) | N1_prov |
| `ShtukaOf`: Frobenius shortness | weights, purity | no map from (F, W) to the heights in the axiom is defined; factor q alone does not force weights, Thm 7(f) | OPEN_CONJECTURE_TARGET | – |
| F₄-orbit 𝕆P² = F₄/Spin(9) | Chow motive of E₆/P₁ and F₄/P₄ | [E₆/P₁]−[F₄/P₄] = 𝕃⁸(1+𝕃⁴+𝕃⁸) | PROVED_EXACT_BRIDGE, Prop 9 | N0 |
| Albert algebras over ℝ or ℚ | Rost invariant g₃ | H³(F,ℤ/3) = 0 | CERTIFIED_OBSTRUCTION, Prop 9(e) | N0 |
| Discrete Hodge decompositions of graphs and meshes (`math0/certs`, several studies) | Hodge structures | ker Δ of a real cochain complex has no (p,q) grading and no Lefschetz class | REJECTED_VOCAB_SMUGGLING | – |
| Lorentzian Gram matrices of hyperbolic simplices (`math0/certs`) | Hodge index | same signature, but only a quadratic form: no cup product of which it is a polarised part | REJECTED_VOCAB_SMUGGLING | – |
| `incentre-lattices` rigidity counts | toric Hodge–Riemann relations | self-stresses match a Lefschetz module only for simplicial polytopes or spheres; the periodic framework there is neither | REJECTED_VOCAB_SMUGGLING as it stands; see strike 5 | – |
| `bayt-al-hikma`, `continuum`: "cut", "valuation" | K₀(Var), scissors congruence, Dehn invariant | a search of the Markdown files found no dissection, Dehn invariant or motivic class. The hits are p-adic valuations and similar uses | REJECTED_VOCAB_SMUGGLING | – |

Four bare-operator queries to the corpus index (Hessian signature on a cone; second differences of ranks; cubic norm; idempotent correspondences) matched no pillar. A fifth (cutting and reassembly) matched `bayt-al-hikma` only through the word "polyhedra". So no bridge to scissors congruence is claimed.

## 3. The Jordan product as cup product and inverse Lefschetz map

Write X·Y·Z = T(X×Y,Z) with X×Y = (X+Y)^#−X^#−Y^#, so X³ = 6N(X). Let H = ℝ ⊕ J ⊕ J\* ⊕ ℝ, in degrees 0 to 3, with this product. J\* is identified with J by T. For E with N(E) ≠ 0 let L_E : J → J\*, Y ↦ E×Y.

**Theorem 1.** L_E is invertible, with L_E^{-1}Z = T(Z,E)E/(2N(E)) − U_E Z/N(E). Put t(X) = 3(E²X)/E³. Then

> X ∘_E Y = ½[t(X)Y + t(Y)X − L_E^{-1}(X·Y)] − (3/2)·(E·X·Y / E³)·E

is the Jordan product with unit E (the isotope of J). For E = 1 it is X∘Y.

*Proof.* At E = 1 one has t = tr, 1×Y = tr(Y)1 − Y, and L₁^{-1}Z = ½tr(Z)1 − Z. The classical identity X×Y = 2X∘Y − tr(X)Y − tr(Y)X + (tr X tr Y − T(X,Y))1 gives tr(X×Y) = tr X tr Y − T(X,Y) = 1·X·Y, so L₁^{-1}(X·Y) = −2X∘Y + tr(X)Y + tr(Y)X − ½(1·X·Y)1. Substitute. The formula uses only N and E, so it is carried along by every linear map that multiplies N by a constant. U_P is such a map, with factor N(P)², and takes 1 to P². Such E contain the open set Ω, and both sides are rational in E. ∎ [cubic: all 378 pairs of basis elements at E = 1, and a second E]

So on a polarised threefold with such a cubic form, the product is defined by cup product, integration and the inverse L_E^{-1} : N² → N¹ of the Lefschetz map on divisor classes. This product on classes is not a composition of correspondences: it is a different operation from the symmetrised composition ½(fg+gf) of Theorem 5(a), even when L_E^{-1} is itself induced by a correspondence. Looijenga and Lunts treat the general mechanism (commuting lowering operators give a Jordan structure on NS). They already list (E₇,E₆) with dim J = 27. The reconstruction of ∘ from (N,1) is Springer's.

**Theorem 2.** (a) If E ∈ J₃(K) has eigenvalues λ₁,λ₂,λ₃, then in a frame that diagonalises E, X = (d | x) satisfies

> E·X·X = 2Σλᵢ(dⱼd_k − |xᵢ|²).

Its rank is 2+a, 2+2a, 3+3a for E of rank 1, 2, 3. Its inertia is (1, 2+3a) on Ω and (1+2a, 2+a) if N(E) > 0 and E ∉ Ω. Replacing E by −E exchanges the two entries.

(b) On {N ≠ 0} put g_E := −D²log|N|(E) = Σdᵢ²/λᵢ² + 2Σ|xᵢ|²/(λⱼλ_k). It is positive definite exactly for E ∈ Ω ∪ −Ω. Otherwise its inertia for K = 𝕆 is (11,16). Hence, *if N(E) > 0*, the three conditions E ∈ Ω, g_E > 0 and "E·X·X has inertia (1, 2+3a)" are equivalent. On −Ω the metric is still positive, but the cup form has the reversed inertia (2+3a, 1).

(c) The three real Albert algebras have (f₃,f₅) = (0,0), (1,0), (1,1). At their units the form 1·X·X has inertia (13,14), (17,10), (1,26). So the Hodge index condition at the unit holds exactly when f₅ ≠ 0. If f₃ ≠ 0, then f₅ ≠ 0 says that the unit lies in ±Ω, for the unit normalised by N = 1.

*Proof.* (a) is 2T(E,X^#) in coordinates. For rank 1 the form λ₁(d₂d₃−|x₁|²) has rank 2+a. For rank 2 the diagonal part is d₃(λ₁d₂+λ₂d₁), of rank 2, and two slots remain. For rank 3 the diagonal part has determinant 2λ₁λ₂λ₃ up to a power of 2, and three slots remain. The signs are read off. (b) Differentiate log|N|, or pull back T by U_P^{-1}. (c) The algebras are J₃(𝕆_split), J₃(𝕆;1,−1,1) and J₃(𝕆). The first form has three slots with norm of signature (4,4). The second is the isotope of J₃(𝕆) at an element with signs (+,−,−). By classification f₃ is the class of the octonion algebra, and f₅ distinguishes the last two. ∎ [index]

## 4. Threefolds with a Jordan cubic form

**Lemma 1.** Let X be a smooth projective threefold over an algebraically closed field with ρ ≥ 2. If K_X is not nef, there is e ≠ 0 in N¹(X)_ℝ such that the form (D,D′) ↦ e·D·D′ has rank ≤ 2.

*Proof.* By Mori in characteristic 0, and by Kollár (Main Theorem 1.1) in every characteristic, there is a contraction φ : X → Y of a K_X-negative extremal ray. It is divisorial or has dim Y ≤ 2, and H = φ\*N¹(Y)_ℝ is a hyperplane in N¹(X)_ℝ. If φ is divisorial with exceptional divisor E, then dim φ(E) ≤ 1, so φ_\*E = 0. The projection formula gives E·φ\*A·φ\*A′ = 0. Take e = [E], which is nonzero because E is negative on the contracted curves. If dim Y ≤ 2, three classes pulled back from Y have product 0. Take any e ≠ 0 in H, which exists because ρ ≥ 2. In both cases the form of e vanishes on H×H, and H has codimension 1, so its rank is at most 2. ∎

**Theorem 3.** Let X be a smooth projective threefold, over an algebraically closed field, with the cubic form of J₃(K). Then K_X is nef. The ample cone lies in Ω, K_X lies in Ω̄, and the numerical dimension ν(K_X) is the Jordan rank of K_X. In characteristic 0, ν(K_X) is the Kodaira dimension, so X is not uniruled.

*Proof.* By Theorem 2(a) every nonzero E has a form of rank at least a+2 ≥ 3, so Lemma 1 applies. An ample class has E³ > 0 and index (1,ρ−1) by the Hodge index theorem, so it lies in Ω by Theorem 2(a). Hence nef classes lie in Ω̄. For E ∈ Ω̄, E² ≡ 0 means E^# = 0, that is rank ≤ 1, and E³ = 0 means rank ≤ 2. The last sentence is abundance for threefolds (Miyaoka, Kawamata). ∎ [minimal]

*Remarks.* (1) The number 3 is sharp: (ℙ¹)³ has D³ = 6xyz, minimal rank 2, and K not nef. (2) The theorem is not empty. For an elliptic curve E one has NS(E³)_ℝ = J₃(K) with D³ = 6N, where K = End(E)⊗ℝ = ℝ, ℂ, or ℍ (supersingular, characteristic p), with ρ = 6, 9, 15. These examples all have K_X ≡ 0 and do not exhibit ν = 1, 2 or 3. The fourth case would need ρ = 27 > b₂ = 15. (3) "Rank" in Lemma 1 is the rank of the bilinear form of e. In Theorem 3 it is at least a+2, while ν(K_X) is the Jordan rank of K_X. (4) Low-rank points of cubic forms and exceptional divisors are studied by Cascini–Tasin and by Bisi–Cascini–Tasin. The conclusion "no class of rank ≤ 2 implies K nef" was not found in the parts of these two papers that were consulted.

**Theorem 4 (using the cited semiampleness result).** There is no smooth complex projective threefold X with K_X ≡ 0, with the cubic form of J₃(𝕆), and with nef cone equal to Ω̄.

*Proof.* Suppose X exists.

*Step 1: covering.* By Beauville–Bogomolov X has a finite étale cover π : X̃ → X, again projective, that is an abelian threefold, a product of a K3 surface and an elliptic curve, or a simply connected Calabi–Yau threefold. The map π\* is injective on N¹ and multiplies the cubic form by deg π. The first case is excluded because an abelian threefold has ρ ≤ 9 < 27. In the second case the K3 surface has no H¹, so N¹(X̃) is the sum of the two factors and the cubic form of X̃ is 3t·q, with t the degree on the elliptic factor and q the form of the K3 surface. Restrict it to π\*N¹(X), of dimension 27. At a nonzero class with t = 0 the second derivative of 3tq has rank ≤ 2, against Theorem 2(a). So X̃ is a simply connected Calabi–Yau threefold. We fix it.

*Step 2: rational classes of rank one.* Choose an ample integral class y. Then y ∈ Ω and N_ℚ(D) = D³/y³ is a rational cubic form with N_ℚ(y) = 1. The matrix −D²log N_ℚ(y) is rational and nonsingular. It is the trace form, and with dN_ℚ it gives the adjoint and, by polarisation, the Jordan product with unit y. Over ℝ this is the isotope of J₃(𝕆) at y, so (N¹(X)_ℚ, N_ℚ, y) is an Albert algebra over ℚ. Since H³(ℚ,ℤ/3) = 0, every Albert algebra over ℚ is reduced (Garibaldi–Petersson–Racine, Remark 12.5), that is, of the form Her₃(C,Γ) with C an octonion algebra over ℚ. Its diagonal idempotents Eᵢ have rank one. So do the elements Eᵢ + x_{ij} + γn(x)Eⱼ, with x ∈ C in the slot ij and a constant γ ∈ ℚ\* depending on Γ. Subtracting the diagonal terms gives every off-diagonal element, so these rank-one elements span N¹(X)_ℚ. Rank one is the condition D^# = 0, D ≠ 0, that is D² ≡ 0, so it does not depend on the unit. A real element of rank one has one nonzero eigenvalue, so it lies in Ω̄ or in −Ω̄. After changing signs, Ω̄ contains rational classes of rank one that span N¹(X), and by hypothesis they are nef.

*Step 3: a class with c₂ > 0.* By Lazić–Oguiso–Peternell, Proposition 2.1 (Miyaoka, Yau), c₂(X̃) is a nonzero element of the closed cone of curves of X̃. So it is positive on ample classes, and nonnegative on nef ones. Let H be ample on X. Then π\*H is ample, because π is finite, so c₂(X̃)·π\*H > 0. Hence D ↦ c₂(X̃)·π\*D is not zero on N¹(X), and by Step 2 there is a rational f₂ ∈ Ω̄ of rank one with c₂(X̃)·π\*f₂ ≠ 0. As π\*f₂ is nef, this number is positive. Nothing is claimed for the other rank-one classes, where it may be 0. Let f₁ ∈ Ω̄ be another rational class of rank one, not proportional to f₂.

*Step 4: a family.* First we normalise f₁ and f₂. By the spectral theorem we may take f₁ = λE₁, λ > 0. Then u = f₁+f₂ ∈ Ω̄ has u³ = 0, since f₁² ≡ f₂² ≡ 0, and u² ≡ 2f₁f₂ is not 0: otherwise u would have rank one, and rank-one elements of Ω̄ with a rank-one sum are proportional. So u has rank two. It is positive in the Peirce algebra J₂(e) of an idempotent e of rank two. Apply U_p with p = u_e^{−1/2} + (1−e), where the inverse square root is taken in J₂(e). It is an automorphism of the cone that multiplies N by a constant, and it takes u to e. The images of f₁, f₂ are rank-one elements of the closed cone with sum e, so they are complementary idempotents. A frame change makes them E₁, E₂. Hence some isomorphism preserving Ω and N up to a factor takes f₁, f₂ to αE₁, βE₂ with α, β > 0.

Let W = {w ∈ N¹(X)_ℚ : f₁·w ≡ 0, f₂·w ≡ 0}, a rational subspace. In these coordinates E₁×w = 0 and E₂×w = 0 leave exactly the slot x₃, so W⊗ℝ has dimension 8. For w ∈ W we get w² ≡ −2q(w) f₁·f₂ with q(w) = |x₃|²/(αβ), positive definite. Comparing one nonzero coordinate of the rational curve classes w² and f₁f₂ shows that q(w) is rational for rational w. Replace f₁, f₂ by integral multiples. Then multiply a nonzero rational w by an integer so that w is integral and q = q(w) is a positive integer. For m ∈ ℤ put

> f(m) = f₁ + m w + m²q f₂.

Then f(m)² ≡ 2m²q f₁f₂ + m²w² ≡ 0. In the coordinates above f(m) is the block with diagonal (α, m²qβ), determinant 0 and positive trace. So f(m) is a nonzero integral class of rank one in Ω̄, and it is nef by hypothesis.

*Step 5: contradiction.* Write b(D) = c₂(X̃)·π\*D. For every m > 0 we have b(f(m)) + b(f(−m)) = 2b(f₁) + 2m²q b(f₂) with b(f₁) ≥ 0. Let σ = σ(m) be the sign with the larger value. Then b(f(σm)) ≥ m²q b(f₂) > 0. Only these selected divisors are used from now on.

By Lazić–Oguiso–Peternell, [arXiv:1601.01273v3](https://arxiv.org/html/1601.01273v3), Proposition 2.2(ii) (an external geometric input, not a finite check here), a nef Cartier divisor L on X̃ that is *not* semiample has L³ = 0 and L·c₂(X̃) = 0. So L = π\*f(σm) is semiample. As L² ≡ 0 and L is not 0, a multiple defines a fibration X̃ → B onto a curve with connected fibres. A general fibre F is smooth with K_F = 0 and trivial normal bundle, so c₂(X̃)·F = e(F) is 24 (K3 surface) or 0 (abelian surface). L is numerically a positive multiple of F and b(f(σm)) > 0, hence F is a K3 surface and c₂(X̃)·F = 24.

Let g be the primitive generator of the ray of F in the lattice N¹(X̃)_ℤ of integral divisor classes modulo numerical equivalence. Then F = r g and L = κ g with positive integers r, κ, and c₂(X̃)·g = 24/r ≤ 24. So b(f(σm)) = 24κ/r ≤ 24κ. The classes π\*f₁, π\*f₂, π\*w are linearly independent. Choose one integral linear form ℓ on N¹(X̃)_ℤ, independent of m, with ℓ(π\*f₁) ≠ 0 and ℓ(π\*f₂) = ℓ(π\*w) = 0. Then κ divides ℓ(L) = ℓ(π\*f₁). Therefore

> m²q b(f₂) ≤ b(f(σm)) ≤ 24|ℓ(π\*f₁)| for every m > 0,

which is absurd for large m. ∎ [fibres: Step 4, the identity for ℓ and the growth]

**What this settles, and what it does not.** Looijenga and Lunts (alg-geom/9604014, (4.10), p. 29) ask whether there is a Calabi–Yau threefold with Picard number 27 whose Néron–Severi Lie algebra has type E₇. Günaydin and Kidambi discuss the version in which the ample cone is the positive cone. Theorem 4 excludes that version. We found no earlier exact statement of Theorem 3 or 4 in the sources listed in §11. The search was short, and no priority is claimed. The bound 24 holds for the K3 fibre and for the primitive generator of its ray, not for arbitrary nef divisors: 2F has c₂-degree 48. The proof uses only that f(m) or f(−m), whichever has the larger c₂-degree, is nef for infinitely many m > 0. So a Calabi–Yau threefold with this cubic form must have a nef cone strictly smaller than Ω̄, and that nef cone cannot contain such an infinite family. Whether one exists remains **open**. For K = ℝ, ℂ the threefolds E³ satisfy all hypotheses and have c₂ = 0. This shows which step must fail for them.

## 5. Glennie's identity, motives and polarisations

**Conventions.** The basis of 𝕆 is 1, e₁,…,e₇ with e_ie_j = e_k = −e_je_i for the oriented triples (i,j,k) = (1,2,3), (1,4,5), (1,7,6), (2,4,6), (2,5,7), (3,4,7), (3,6,5) and their cyclic shifts, and eᵢ² = −1. Equivalently, 𝕆 = ℍ⊕ℍ with (a,b)(c,d) = (ac−d̄b, da+bc̄), where 1, e₁, e₂, e₃ are (1,0), (i,0), (j,0), (k,0) and e₄, e₅, e₆, e₇ are (0,1), (0,i), (0,j), (0,k). The element (d₁,d₂,d₃ | x₁,x₂,x₃) is the Hermitian matrix with diagonal d and entries X₂₃ = x₁, X₃₁ = x₂, X₁₂ = x₃, the others being the conjugates. With these slots N = d₁d₂d₃ − Σdᵢ|xᵢ|² + 2Re((x₁x₂)x₃). A diagonal 0 is written (0 | x₁,x₂,x₃). [cubic: the two octonion tables agree, and all 378 products of basis elements agree with the matrix product]

**Glennie's polynomials.** U_XY = 2X∘(X∘Y) − X²∘Y and {X,Y,Z} = 2((X∘Y)∘Z+(Z∘Y)∘X−(X∘Z)∘Y). Then

- H₈(X,Y,Z) = {U_XU_YZ, Z, X∘Y} − U_XU_YU_Z(X∘Y), G₈(A,B,C) = H₈(A,B,C) − H₈(B,A,C), and 3Q₈ = T(G₈,C);
- H₉(X,Y,Z) = 2(U_XZ)∘{Y, U_ZY², X} − U_XU_Z{X, U_YZ, Y}, G₉(A,B,C) = H₉(A,B,C) − H₉(B,A,C).

They are the identities of degree 8 and 9 of Glennie (Pacific J. Math. 16, 1966). In the free associative ring U_XY = XYX and {X,Y,Z} = XYZ+ZYX, and one finds H₈ = ½(xyzyxzxy + yxzxyzyx) and H₉ = xzxxzyyzy + yzyyzxxzx. Both are symmetric in x, y. So G₈ = G₉ = 0 in every associative algebra. [glennie]

**Theorem 5.** (a) *Motives give special algebras.* Let M be an object of a ℚ-linear rigid symmetric monoidal category, for instance pure motives for any adequate equivalence. Let L be an invertible object on which the symmetry of L⊗L is +1, for instance a Tate object 𝟙(−k), and ψ : M⊗M → L a perfect pairing that is symmetric or alternating. Perfect means that the induced map M → M^∨⊗L is an isomorphism. Then the ψ-self-adjoint elements of End(M) form a special Jordan algebra under ½(fg+gf), and G₈ = G₉ = 0 on them. So no Albert algebra embeds in them, over any extension field. The product here is the symmetrised composition of endomorphisms, not the product on divisor classes of Theorem 1.

(b) *The restricted cubic form is blind to G₈.* Let C = diag(1,0,−1) and

| | A | B | Q₈ | ‖G₈‖² |
|---|---|---|---|---|
| exceptional triple | (0 \| 1,1,e₁) | (0 \| e₂,e₄,e₇) | −4 | 72 |
| triple in J₃(ℍ) | (0 \| 1,1,e₃) | (0 \| e₁,e₂,−e₁) | 0 | 0 |

All 20 numbers V_iV_jV_k with V = (1,A,B,C), i ≤ j ≤ k, agree. The nonzero ones are 1³ = 6 and 1AA = 1BB = −6, 1CC = −2. Hence no function of these 20 numbers equals Q₈, |Q₈| or ‖G₈‖, or decides whether G₈ = 0. In particular no Hodge–Riemann, Lorentzian or mixed-volume inequality on the span of the four classes separates the two triples.

(c) *The sharp bound holds for every positive E in the algebraic Albert model, conditional on the unit case.* No smooth projective variety with the Albert cubic form is constructed here. Assume the unit Glennie inequality of §1. For E ∈ Ω and classes X₁,…,X_r let

> Γ^E_ij = (2/3)t(Xᵢ)t(Xⱼ) − 6(E·Xᵢ·Xⱼ)/E³, t(X) = 3(E²X)/E³.

This is minus the normalised Hodge–Riemann form on the E-primitive parts Xᵢ − ⅓t(Xᵢ)E. Let G₈^E be computed with the product ∘_E of Theorem 1, and let g_E be as in Theorem 2. Then for all A,B,C ∈ J

> g_E(G₈^E, G₈^E) ≤ det Γ^E(A,B) · (det Γ^E(A,B,C))² / 2592,

and for every E ∈ Ω there are triples with equality and nonzero value. The equality statement does not need the assumption.

*Proof.* (a) Since ψ is perfect, there is a unique f† with ψ(f⊗1) = ψ(1⊗f†), and (fg)† = g†f†. Since ψ is symmetric or alternating, f†† = f. So † is an anti-involution of the associative algebra End(M). Its fixed points are closed under ½(fg+gf), and G₈, G₉ vanish identically in associative rings. J₃(𝕆) has G₈ ≢ 0. All Albert algebras of characteristic 0 become isomorphic over an algebraic closure, and a polynomial identity over an infinite field survives field extension. So G₈ ≢ 0 on every one of them. (b) is a finite computation. On the span the norm depends on the diagonal, on the |xᵢ|² and on Re(x₁x₂x₃). In both cases |xᵢ|² = α²+β² for the slots of αA+βB, and Re(x₁x₂x₃) = 0 identically. (c) At E = 1, Γ is the Gram matrix of the traceless parts, and the inequality is the imported one, with equality for the exceptional triple: 36·72²/2592 = 72. For E = P² with P ∈ Ω, U_P is an isomorphism from (J,∘) to (J,∘_E), and it multiplies N by N(P)². So it carries G₈, g and Γ to G₈^E, g_E and Γ^E. ∎ [glennie]

*Meaning.* Part (a) is elementary, and it is the exact reason why the ladder of Remark (2) in §4 stops at ℍ. It concerns the Jordan product on endomorphisms. It does not exclude J₃(𝕆) as a *representation*: a motive with a cubic form Sym³M → 𝟙 and group E₆ has no such restriction. By (c) the right side of the Glennie bound is a function of the 20 restricted numbers, and by (b) the left side is not. Part (b) says no more than this. The cubic form on all of J does determine G₈, through the inverse Lefschetz map of Theorem 1. What is lost is the information outside the span of the four classes.

## 6. The Hodge index theorem and equiangular lines

Let E be an elliptic curve without complex multiplication. Then NS(Eᵈ)_ℝ = Sym_d(ℝ), Dᵈ = d!·det D, L = 1 is a polarisation, and the nef cone is the cone of positive semidefinite matrices. For x ∈ ℝᵈ let f_x = xxᵗ, a nef class with f_x² = 0. For unit vectors

> Lᵈ = d!, f_x L^{d−1} = (d−1)!, f_x f_y L^{d−2} = (d−2)!(1−⟨x,y⟩²), f_xf_yf_zf_w L^{d−4} = (d−4)!·det Gram(x,y,z,w).

**Theorem 6.** Let x₁,…,x_n ∈ ℝᵈ (d ≥ 2) be **unit vectors** spanning distinct lines, with |⟨xᵢ,xⱼ⟩| = 1/a for i ≠ j, a > 1, and F = Σf_{xᵢ}.

(a) For d < a², the Hodge index inequality (F·L^{d−1})² ≥ (F²·L^{d−2})(Lᵈ) is equivalent to n ≤ R := d(a²−1)/(a²−d). Equality holds iff F is numerically proportional to L.

(b) The classes f_{xᵢ} are linearly independent, so n ≤ ρ(Eᵈ) = d(d+1)/2.

(c) For real a ≥ 5 and integers a ≤ d ≤ a²−2, the sign-symmetrised three-point programme P(d,a) defined below, with continuous equivariant positive semidefinite kernels of all harmonic degrees, has optimum R, counted in lines. So no inequality obtained by averaging such a kernel improves the Hodge index bound. This includes the degree-one Hodge–Riemann relation for every polarisation L_z = 1+s·zzᵗ, s ≥ 0.

(d) At a = 7 and d = 14,…,40 the number of lines is at most

> U(d) = 18 21 23 25 27 29 32 36 38 41 45 50 53 58 64 68 74 81 89 98 108 120 131 148 164 186 212.

U(d) = ⌊R⌋−1 in the 16 dimensions 14, 19, 20, 22, 23, 24, 26, 29, 30, 31, 32, 33, 36, 38, 39, 40, and U(d) = ⌊R⌋ in the other 11. So ⌊R⌋ exceeds the true maximum in at least 16 of these 27 dimensions. For d = 30, R = 1440/19, ⌊R⌋ = 75 and U = 74.

*The normalisation matters.* Three planar unit vectors at 120°, rescaled by √(2/5), have |⟨xᵢ,xⱼ⟩| = 1/5 and F proportional to L, but n = 3 > 48/23 = R(2,5). They are not unit vectors, and 1/5 is not the cosine of their angle.

*Proof.* (a) Dividing by ((d−2)!)² the inequality reads n²(d−1)² ≥ n(n−1)(1−a^{−2})·d(d−1), which is n(a²−d) ≤ d(a²−1). Equality in the index theorem means that the L-primitive part of F is zero. (b) The matrix (f_{xᵢ}f_{xⱼ}L^{d−2}) is a positive multiple of J−I, which is nonsingular for n ≥ 2; for n = 1 there is nothing to prove. (c) is proved below. (d) For d with U(d) = ⌊R⌋ use (a). The other 16 are Theorem A of the appendix. ∎ [lines; the 28 lines at a = 3 in ℝ⁷ attain both (a) and (b)]

### The three-point programme

**Kernels.** An *admissible kernel* is a continuous function (z,x,y) ↦ K_z(x,y) on (S^{d−1})³ such that every K_z is symmetric and positive semidefinite and K_{gz}(gx,gy) = K_z(x,y) for all g ∈ O(d). Kernels that do not depend on z are allowed, so ordinary two-point tests are included.

**Averaging.** Let n lines as in Theorem 6 be given by unit vectors xᵢ. For signs ε ∈ {±1}ⁿ the sum of K_{εᵢxᵢ}(εⱼxⱼ, ε_kx_k) over j, k is ≥ 0. Sum over i, average over all ε and divide by n. By equivariance under −1 we may take εᵢ = 1 in each term. The result depends only on n and on the signs of the triple products ⟨xᵢ,xⱼ⟩⟨xⱼ,x_k⟩⟨x_k,xᵢ⟩, i, j, k distinct. Put m = n−1, and let mp and mq be the average number, per pole i, of ordered pairs (j,k) with positive and with negative triple product, so p+q = m−1. Fix a pole z and x, y_+, y_− with inner product 1/a with z and ⟨x,y_±⟩ = ±1/a. Then the average is

> Φ_K(m,p,q) = K_z(z,z) + 2m·E K_z(z,εx) + m·E K_z(εx,εx) + mp·E K_z(εx,ε′y_+) + mq·E K_z(εx,ε′y_−) ≥ 0,

where E is the mean over independent signs ε, ε′. The programme **P(d,a)** maximises n = 1+m over real m ≥ 1, p, q ≥ 0 with p+q = m−1, subject to Φ_K(m,p,q) ≥ 0 for every admissible K. Every configuration of n ≥ 2 lines gives a feasible point.

**Upper bound.** Let P_k^h be the zonal polynomial of degree k on S^{h−1}, P_k^h(1) = 1. For K_z(x,y) = P₂^d(⟨x,y⟩), with P₂^d(t) = (dt²−1)/(d−1), one gets Φ_K = (1+m)(1+m·P₂^d(1/a)). This is ≥ 0 iff m ≤ a²(d−1)/(a²−d) = R−1. The kernel (f_xL^{d−1})(f_yL^{d−1}) − (f_xf_yL^{d−2})(Lᵈ) of the index inequality is (d−2)!(d−1)!·(d⟨x,y⟩²−1), a positive multiple of P₂^d. So the best two-point test is the index inequality itself.

**Feasibility at R.** Let m = R−1 and

> p = (m−a)(a+1)/(2a), q = (m+a)(a−1)/(2a).

Then p+q = m−1 and q > 0. Also m−a = a(a+1)(d−a)/(a²−d) ≥ 0, so p ≥ 0. We show that (m,p,q) is feasible.

**Expansion.** Fix K and the pole z. On z and the two latitudes {⟨x,z⟩ = s}, s = ±1/a, write x = sz+√(1−s²)ξ with ξ in the unit sphere S^{d−2} of z^⊥. The kernel K_z is invariant under the stabiliser O(d−1), and d−1 ≥ 4. For a *continuous* invariant positive semidefinite kernel the matrix form of Schoenberg's theorem gives

> K_z(x,y) = Σ_{k≥0} F_k(s,t)·P_k^{d−1}(⟨ξ,η⟩), F_k positive semidefinite,

where F₀ has the three indices z, 1/a, −1/a and F_k, k ≥ 1, has the two indices ±1/a (Bachoc–Vallentin, §3; Kuryatnikova–Vera, Theorem 2 with r = 1). For s = t the coefficients are ≥ 0 and their sum is at most K_z(x,x), by Abel summation at ξ = η. As |F_k(s,t)|² ≤ F_k(s,s)F_k(t,t), the series converges absolutely and uniformly.

Continuity is needed here. The diagonal kernel K(x,y) = 1 if x = y and 0 otherwise is positive semidefinite and invariant under every isometry. It is not continuous, and it has no such expansion, because a series with nonnegative summable coefficients is continuous. So invariance under the stabiliser alone does not suffice, and (c) makes no claim about such kernels.

**Reduction to one sequence.** The transverse directions of x and y_± have inner product (±1/a−1/a²)/(1−1/a²), that is 1/(a+1) and −1/(a−1). Replacing εx by x changes ⟨ξ,η⟩ by the sign ε, and P_k(−t) = (−1)^kP_k(t). So for k ≥ 0 the signs enter through

> c_k = ¼Σ_{ε,ε′}(εε′)^k F_k(ε/a,ε′/a) ≥ 0, c′_k = ¼Σ_{ε,ε′}(εε′)^{k+1} F_k(ε/a,ε′/a) ≥ 0,

which are values of the form F_k at the vectors ½(1,(±1)^k) and ½(1,−(±1)^k). One has ½Σ_ε F_k(ε/a,ε/a) = c_k+c′_k. Inserting the expansion and p+q = m−1,

> Φ_K = wᵗF₀w + m·Σ_{k≥0} c′_k + m·Σ_{k≥1} c_k·B_k, w = (1, m/2, m/2),
> B_k = 1 + p·P_k^{d−1}(1/(a+1)) + q·P_k^{d−1}(−1/(a−1)).

So Φ_K ≥ 0 for all admissible K as soon as B_k ≥ 0 for all k ≥ 1.

**Lemma 2.** Let a ≥ 5 and a ≤ d ≤ a²−2 be real, m = R−1 and p, q as above. Then B₁ = B₂ = 0 and B_k ≥ 0 for all k ≥ 3.

*Proof.* Here h = d−1 ≥ 4 need not be an integer. For real h > 2 let P_k^h = C_k^{(λ)}/C_k^{(λ)}(1) be the normalised Gegenbauer polynomial with parameter λ = (h−2)/2, and let V be a random variable on [−1,1] with density proportional to (1−v²)^{(h−4)/2}. Then for |t| ≤ 1

> P_k^h(t) = E(t+i√(1−t²)V)^k, E V^{2j} = (2j−1)!!/∏_{l=0}^{j−1}(h−1+2l), odd moments 0.

The first formula is DLMF 18.10.4 with v = cos φ. The second holds because V² has the Beta distribution with parameters ½ and (h−2)/2. For an integer h ≥ 3, P_k^h is the zonal polynomial on S^{h−1} used above, and V is a coordinate of a uniform point of the unit sphere of ℝ^{h−1}. The argument below uses only the two formulas, so it holds for all real d in the lemma.

Since t²+(1−t²)V² ≤ 1, this gives |P_k^h(t)| ≤ M^h(t) := E(t²+(1−t²)V²)³ for every k ≥ 6. So it is enough to show B_k ≥ 0 for k ≤ 5 and

> B_∞ := 1 − p·M^{d−1}(1/(a+1)) − q·M^{d−1}(1/(a−1)) ≥ 0,

since B_k ≥ B_∞ for k ≥ 6. Put a = 5+x and d = (a+z(a²−2))/(1+z). For x, z ≥ 0 this covers all a ≥ 5 and a ≤ d < a²−2. Multiply B_k by the positive factor

> 2a(a²−d)(1+z)·((a+1)(a−1))^k·∏_{0≤l<⌊k/2⌋}(d−2+2l)(1+z),

with k = 6 for B_∞. The result is a polynomial in x and z with integer coefficients. For k = 1, 2 it is zero. For k = 3, 4, 5 and for B_∞ it has 23, 45, 67 and 102 terms, and every coefficient is positive. The endpoint d = a²−2 follows by continuity. ∎ [feasible: the expansion is done in exact integer arithmetic, and compared with the three-term recurrence at 7 pairs (d,a)]

This proves (c). The two-point tests need no separate treatment, since a kernel independent of z is admissible. As a check, the program also verifies them directly: 1+½m(P_k^d(1/a)+P_k^d(−1/a)) and the corresponding bound for k ≥ 6 have polynomials with 8, 0, 30, 42, 63 and 97 terms, all with positive coefficients. The kernel K_z(x,y) = (f_xL_z^{d−1})(f_yL_z^{d−1}) − (f_xf_yL_z^{d−2})(L_zᵈ) is a polynomial, it is equivariant, and it is positive semidefinite by the index theorem for the ample class L_z. So it is admissible. ∎

The bounds in (a) and (b) are classical (Lemmens–Seidel, Gerzon). The relationship with the three-point SDP has prior art. Barg–Yu, [arXiv:1311.3219](https://arxiv.org/html/1311.3219), §2 and Remark 3.3, apply the SDP and identify the relative bound with the LP; the SDP is at least as strong. Yu, [arXiv:1609.01036](https://arxiv.org/html/1609.01036), Theorems 1.1 and 2.6, proves the plateau upper bound (a²−2)(a²−1)/2 for a²−2 ≤ d ≤ 3a²−16 (our inverse-angle notation). At d = a²−2 it equals R by substitution. De Laat–Machado–de Oliveira Filho–Vallentin, [arXiv:1812.06045v2](https://arxiv.org/html/1812.06045v2), §5.1.2, following their Theorem 5.5, already explicitly report that the SDP gives the relative bound for d ≤ a²−2; §5.2 discusses the three-point and higher-point numerical comparisons. This is prior reporting of the equality, not a new numerical observation here. We have not established whether a separate all-parameter proof for exactly the continuous all-degree sign-symmetrised formulation P(d,a) is implicit in their work. The contribution asserted in (c) is a self-contained certificate for the specified P(d,a) and its interpretation in terms of Hodge index on Eᵈ, not priority for the SDP equality or the relative bound. The improvements in (d) use congruences. We do not claim that only congruences can improve the bound: (c) is a statement about one relaxation. The first Hodge–Riemann relation not covered by (c) is the one in degree 2. By the last displayed formula it is a four-point condition.

## 7. Relative position and Hodge numbers

All filtrations are finite, exhaustive and separated, and P, Q, F are decreasing. For two decreasing filtrations P, Q of a finite-dimensional space V let d_ij = dim(Pⁱ∩Qʲ), m_ij = d_ij − d_{i+1,j} − d_{i,j+1} + d_{i+1,j+1}, and let `pos`(P,Q) be the multiset of the numbers j−i with multiplicity m_ij. An increasing weight filtration W is made decreasing by Wʲ := W_{−j}, so gr_W^j = gr^W_{−j}. Then `pos`(F,W) is the multiset of the numbers −k−p, over the Hodge types with p+q = k. (The program uses W_{6−j}, which adds 6 to every value.)

**Theorem 7.** (a) m_ij = dim gr_Pⁱ gr_Qʲ ≥ 0. There is a basis splitting both filtrations, and `pos` is the multiset of differences of weights. The pair (P,Q) is determined up to GL(V) by the matrix m. In general it is not determined by the multiset `pos`(P,Q).

(b) If (W,F) is a mixed Hodge structure, h^{p,q} is the same second difference of dim(Fᵖ∩W_k), at k = p+q. Two filtrations F, F̄ are k-opposed iff m_pq = 0 for p+q ≠ k. Then h^{p,q} = m_pq, and `pos`(F,F̄) together with k determines the Hodge numbers: the value δ = q−p gives p = (k−δ)/2 and q = (k+δ)/2. But `pos`(F,W) does not. The pure structure of weight 3 with types (0,3), (3,0) and the split mixed structure with types (1,1), (2,2), of weights 2 and 4, both have `pos`(F,W) = {−3,−6}.

(c) min `pos`(P,Q) ≥ −r iff P^{j+r} ⊂ Qʲ for all j. In a basis splitting both filtrations, with weights w_P and w_Q, both say w_Q(e) ≥ w_P(e)−r for every basis vector e. Now let F_t be a holomorphic family of filtrations in a flat trivialisation. *If for every t₀ there is a neighbourhood of t₀ with min `pos`(F_t,F_{t₀}) ≥ −1 for all t in it*, that is F_tᵖ ⊂ F_{t₀}^{p−1} for all p, then Griffiths transversality ∇Fᵖ ⊂ F^{p−1} holds. The condition at a single pair (t,t₀) gives no constraint on the derivative. The converse fails: for Sym² of the standard variation, with NFᵖ ⊂ F^{p−1}, one has `pos`(F,e^{zN}F) = {−2,0,2} for all z ≠ 0. So the finite condition is strictly stronger.

(d) Let 𝒯 ≤ ℝ_{>0} be a subgroup, T a map from ℝ_{>0} to the decreasing filtrations of ℂⁿ, a₁ < … < a_m the legs and l₁,…,l_m their types. `ShtukaCondition` says: 𝒯 is dense; T(μ) = 0 outside a compact interval, where 0 is the trivial filtration with W⁰ = V, W¹ = 0; every μ has a ν < μ with T constant on (ν,μ]; no lᵢ is {0,…,0}; and for some ε > 0 and every t ∈ 𝒯 with 1 < t < 1+ε, T(μ/t) = T(μ) if μ lies in no window (aᵢ,taᵢ], and `pos`(T(μ/t),T(μ)) = lᵢ if μ ∈ (aᵢ,taᵢ]. *If T satisfies this condition and is continuous into the disjoint union of flag varieties, then T = 0 and there are no legs.* So a nonzero continuous period map is never such a T. The base value matters: without the condition T = 0 outside a compact interval, every constant T satisfies the rest with m = 0. Also `pos`(F,F̄) is symmetric under negation for every real structure. So the leg type (1,0,…,0), n ≥ 2, is not of this form.

(e) For V = ℚ², W₋₂ = ⟨e₁⟩, W₀ = V, F⁰ = ⟨e₂+te₁⟩, all three pairwise positions of (W,F,F̄) are constant on the nonreal family t ∈ ℂ∖ℝ. The isomorphism classes of these extensions of ℚ(0) by ℚ(1) over ℚ are uncountable. (Classical: this is Carlson's description of extensions of mixed Hodge structures.)

(f) Let q > 0, let S be a nondegenerate real bilinear form, and let φ ∈ GL(V_ℝ) satisfy **S(φx,φy) = qS(x,y)** for all x, y. If, in addition, either S is symmetric and definite, or φ preserves a real Hodge structure polarised by S, then every eigenvalue of φ has |x|² = q. The similitude hypothesis is needed in both cases: the identity preserves every Hodge structure, and it scales S by 1. The additional hypothesis is needed too: for q ≠ 1, φ = diag(1,q) on the hyperbolic plane S(x,y) = x₁y₂+x₂y₁ is a similitude of factor q with eigenvalues 1 and q.

*Proof.* (a) Zassenhaus' lemma, and the Bruhat decomposition for two flags. (b) The first claims restate definitions (Deligne). In the example the values of −k−p are −3−0 and −3−3, and −2−1 and −4−2. (c) The equivalence is read off in a splitting basis. If s(t) is a holomorphic section of Fᵖ, then s(t) ∈ F_{t₀}^{p−1} for all t near t₀. This is a fixed subspace, so s′(t₀) ∈ F_{t₀}^{p−1}. For Sym², e^{zN}x² = x²+2zxy+z²y². A nonzero translate of a full flag on the conic is opposite to it.

(d) *Step 1: T is constant near every c > 0.* It is constant on some (ν,c]. Choose δ < ε so small that (c, c(1+δ)) contains no leg. Let μ < μ′ lie in (c, c(1+δ)). T is constant on some (ν′,μ], and we may take ν′ ≥ c. As 𝒯 is dense, there is t ∈ 𝒯, t > 1, with μ′/t ∈ (ν′,μ]. Then t < 1+δ < 1+ε, and no leg lies in [μ′/t,μ′), so μ′ is in no window. Hence T(μ′) = T(μ′/t) = T(μ). So T is constant on (c,c(1+δ)). The flag varieties are Hausdorff, so continuity at c makes this constant equal to T(c). *Step 2.* ℝ_{>0} is connected, so T is constant, and it is 0 outside a compact interval. Hence T = 0. If there were a leg aᵢ, take t ∈ 𝒯 with 1 < t < 1+ε and μ = taᵢ, which lies in the window (aᵢ,taᵢ]. Then lᵢ = `pos`(0,0) = {0,…,0}, which is excluded. Conjugation exchanges F and F̄, and `pos`(Q,P) = −`pos`(P,Q), which gives the last claim.

(e) dim(F⁰∩F̄⁰) = 0 for t ∉ ℝ, and the other two positions do not involve t. An isomorphism over ℚ preserving W changes t to αt+β with α ∈ ℚ\*, β ∈ ℚ, and these orbits are countable. (f) For S definite, φ/√q is orthogonal. If φ preserves the Hodge structure, it commutes with the Weil operator C, so it scales the positive definite Hermitian form S(Cx,ȳ) by q (Serre's argument). ∎ [pos]

**Theorem 8.** Let H = ℝ⊕J⊕J\*⊕ℝ as in §3, S(x,y) = Σ(−1)^k x_k y_{3−k}, F₀ᵖ = classes of degree ≤ 3−p, and F_B = e^{iB}F₀ for B ∈ J. All structures are real. Let N_E be multiplication by E and W(N_E) its weight filtration, centred at 3.

(a) If N(B) ≠ 0, F_B defines a Hodge structure of weight 3 with Hodge numbers (1,27,27,1). For u = e^{iB}v the form −iS(u,ū) is 8N(B) on H^{3,0} and −2N(B)·g_B on H^{2,1}, where v is the coordinate vector of the class. So one of the two forms ±S polarises F_B iff B ∈ Ω ∪ −Ω.

(b) `pos`(F_B, F̄_B) = {±3, (±1)²⁷} for *every* B with N(B) ≠ 0. At B = 1 the form in (a) on F² has inertia (1,27). At B = diag(1,−1,−1) it is (17,11). So `pos`(F,F̄) does not decide whether the fixed form ±S polarises F. (The point diag(1,−1,−1) lies outside the tube domain. We do not claim that no other alternating form polarises it.)

(c) For real E ∈ Ω̄ of rank r ≥ 1 and B ∈ Ω, (W(N_E), F_B) is a real mixed Hodge structure (rational if E is rational for a rational form of J) with

| r | ranks of N, N², N³ | nonzero h^{p,q} |
|---|---|---|
| 1 | 12, 0, 0 | weight 4: 1,10,1; weight 3: 16,16; weight 2: 1,10,1 |
| 2 | 20, 2, 0 | weight 5: 1,1; weight 4: 16; weight 3: 10,10; weight 2: 16; weight 1: 1,1 |
| 3 | 29, 2, 1 | h^{3,3} = 1, h^{2,2} = 27, h^{1,1} = 27, h^{0,0} = 1 |

(d) `pos`(F_B, W(N_E)), and even the matrix m, does not depend on B. For r = 1 it is the same at B = 0, where (W,F) is not a mixed Hodge structure.

*Proof.* (a) S(N_Bu,v) = −S(u,N_Bv), so S(e^{iB}v, conj(e^{iB}v′)) = S(e^{2iB}v,v̄′). Expanding on v ∈ ℂ⊕J_ℂ gives −iS = 8N(B) on the class 1, cross terms ±4iN(B;Y), and 2(B·X·Y) on J. The Schur complement is 2[D²N(B)(X,Y) − DN(B)X·DN(B)Y/N(B)] = −2N(B)g_B(X,Y). It is nondegenerate by Theorem 2(b), so F²∩F̄² = 0. Also F³∩F̄¹ = 0 since N(B) ≠ 0, which gives opposition. Definiteness is Theorem 2(b). (b) follows from (a) and Theorem 7(b). (c) B+yE ∈ Ω for y ≥ 0, so e^{zN_E}F_B is a nilpotent orbit, and Schmid's theorem applies. The numbers were computed exactly for one E of each rank. The group preserving N up to scalars acts transitively on elements of Ω̄ of each rank, and by (d) B is irrelevant. (d) e^{iB} commutes with N_E, so it preserves W(N_E). Thus dim(F_Bᵖ∩W_k) = dim(F₀ᵖ∩W_k). ∎ [opposed, metric, cuspalg, cusp1, cusp2, cusp3]

This is the canonical variation of Calabi–Yau type on E₇₍₋₂₅₎/(E₆×U(1)) (Gross). Its boundary types are known. That opposed filtrations need not be polarised is standard in the theory of period domains, and Friedman and Laza study this variation. The point of (b) and (d) is the comparison with `pos`: it sees Hodge numbers, and it sees neither the sign in g_B nor the difference between F₀ and F_B.

## 8. The Cayley plane

**Proposition 9.** (a) E₆/P₁ ⊂ ℙ(J_ℂ) is {X^# = 0}. Its Poincaré polynomial, with t in codimension 1, is (1+t⁴+t⁸)(1+t+…+t⁸), its degree is 78, and its primitive classes lie in degrees 0, 4, 8, one in each. All these degrees are even, so every form a·h^{16−2k}·b on H^{2k}, 0 ≤ k ≤ 8, is positive definite.

(b) The section tr X = 0 is F₄/P₄, with polynomial (1+t⁴+t⁸)(1+…+t⁷). The complement is the complexification F₄/Spin(9) of 𝕆P², and P(E₆/P₁) − t·P(F₄/P₄) = 1+t⁴+t⁸.

(c) In K₀(Var), [E₆/P₁]−[F₄/P₄] = 𝕃⁸(1+𝕃⁴+𝕃⁸) for the split forms. Over 𝔽₂ a direct count of rank-one elements of the split algebra gives 69888 = 2⁸·273 of trace 1 and 139503 in all.

(d) *Relation to Rost motives.* Let X be an anisotropic variety over a field k that becomes isomorphic, over a cubic extension of k, to G/P with G split of type F₄ and P the maximal parabolic subgroup of the last or the first three vertices (F₄/P₄ or F₄/P₁). Then the integral Chow motive of X is ⊕_{i=0}^{7} R(i) with R indecomposable, and over the cubic extension R becomes ℤ⊕ℤ(4)⊕ℤ(8) (Nikolenko–Semenov–Zainoulline, Theorem 1.1). So 1+t⁴+t⁸ is the Poincaré polynomial of R over the cubic extension. For the split variety itself the corresponding statement is only the factorisation in (b).

(e) *What the corpus fields see.* Over ℝ and over number fields H³(F,ℤ/3) = 0, so the invariant g₃ of every Albert algebra vanishes there (the twist by μ₃^{⊗2} changes nothing). No variety as in (d) exists over these fields. Its Albert algebra would be split over an extension of degree 3, so its mod 2 invariants f₃, f₅ vanish, and a reduced algebra with f₃ = f₅ = 0 is split. Hence no statement of the corpus over ℝ or ℚ can detect g₃. The converse direction gives nothing: g₃ = 0 does not imply an integral decomposition as in (d) for other forms. For example, the variety of the compact real form has no real point, so it has no zero-cycle of odd degree, while an integral summand ℤ would give one of degree 1. The vanishing of g₃ says nothing about the 2-primary invariants f₃, f₅. Finally, G₈ ≢ 0 on every Albert algebra of characteristic 0, so the condition G₈ ≡ 0 does not distinguish values of (f₃,f₅,g₃).

*Proof.* (a), (b): Schubert classes are indexed by the 27 weights of the minuscule representation, and multiplication by h is given by the covering relations with coefficient 1. The Lefschetz theorem and duality give the section. (c) Both varieties are cellular, so their classes are P(𝕃). The count also matches |F₄(q)|/|Spin₉(q)| = q⁸(q⁸+q⁴+1). (e) For number fields use H³(F,ℤ/3) = ⊕_{real v}H³(F_v,ℤ/3) = 0. For the last claim see the proof of Theorem 5(a). ∎ [cayley, count]

## 9. Recursive "why" peel

**Future-back.** Suppose the open question of §4 is settled and the corpus invariants have a Hodge-theoretic home. Which assumption had to go? This one: *that a positivity certificate also carries the algebra that produced it.* Each layer below asks why the previous one fails. The sieve is T1 (is it an artefact of tools or examples?), T2 (of basis, metric or normalisation?), T3 (does it vanish under a dual, a quotient or an inversion?), T4 (is there a theorem or an exact witness?).

| Layer | Why? | T1 | T2 | T3 | T4 |
|---|---|---|---|---|---|
| 1 | Why does the Hodge index theorem on ⟨1,A,B,C⟩ not see G₈? It reads only the 20 triple numbers of these classes | No: two exact triples, not a failed search | No: invariant under all changes of basis of the span | Adding the inverse Lefschetz map on all divisor classes removes it, so what is missing is data outside the span | Thm 5(b), 1 |
| 2 | Why not use endomorphisms of a motive instead of classes? That is a different product: the symmetrised composition ½(fg+gf), which is special. (An operator Λ given by a correspondence still acts on classes, and the product of Theorem 1 built from it is not a composition) | No: any rigid category | No: any polarisation ψ | Passing to the opposite algebra changes nothing | Thm 5(a) |
| 3 | Why not realise only the cubic form, without endomorphisms? The canonical class must be nef. If K_X ≡ 0 and the nef cone is full, the larger-degree classes f(σm) are nef of unbounded c₂-degree, while c₂ of such a divisor is at most 24 times a bounded divisibility | No: the obstruction is proved, not a database gap | No: divisibility is measured in the lattice N¹(X̃)_ℤ of the étale cover | Mirror duality moves the question to the E₇ variation, still open. **FALSE_BEDROCK_SUSPECT** for smaller nef cones | Thm 3, 4 for K_X ≡ 0 and the full cone |
| 4 | Why does the period side not decide it by linear algebra? Relative position takes the same value at points where ±S polarises and where it does not, and on the whole nonreal family of extensions of ℚ(0) by ℚ(1) | No: exact ranks | No: the matrix m is the complete GL(V)-invariant of a pair, and `pos` is read off from it | Replacing (F,F̄) by (F,W) loses more | Thm 7(e), 8(b), (d) |
| 5 | Why is the sign not enough for equiangular lines? In the range of Theorem 6(c) the programme P(d,a) has the index bound as its optimum. At a = 7 congruences improve the integer bound in 16 dimensions | No: exact optimum with all degrees imposed | No: unit vectors, and cosines are intrinsic | Other relaxations (four points, §10) are not excluded | Thm 6(c), (d) |

**Bedrock.** Three kinds of certificate occur: a *sign* (the index (1,ρ−1), equivalent to g_E > 0 when N(E) > 0), a *Jordan identity* (G₈ = 0, which holds in every special Jordan algebra; it is not a test for associativity of the Jordan product, which already fails for symmetric real matrices), and *congruences* of integral matrices. We do not claim that these are independent in general. What is proved are three specific separations:

- The exceptional triple of §5 lies in J₃(𝕆), where the unit has index (1,26), and G₈ ≠ 0 there. So the sign does not imply the identity.
- J₃(ℝ) satisfies G₈ ≡ 0, and E = diag(1,−1,−1) has N(E) > 0 and index (3,3). So the identity does not imply the sign.
- For (n,d) = (75,30) at cosine 1/7 the index inequality holds, and no configuration exists. So the index inequality does not imply existence, and here a congruence shows it.

Positivity in degree one is a statement about one real component of {N ≠ 0}, and a relative position is a statement about dimensions. The algebra and the lattice are additional data. The peel stops here because each line is a theorem or an exact example. The only layer not at bedrock is the T3 entry of layer 3.

## 10. Next strikes, ranked

1. **`math0`: Calabi–Yau threefolds with the Albert cubic form and a smaller nef cone.** *Operator:* (N, c₂) on a lattice in J₃(𝕆), with the following test on the full lattice N¹(X)_ℤ of integral divisor classes modulo numerical equivalence, X simply connected: if g ∈ N¹(X)_ℤ is *primitive*, nef, g^# = 0 and c₂·g > 0, then c₂·g = 24/r for an integer r ≥ 1. A multiple κg has c₂-degree 24κ/r, so the test must not be applied to imprimitive classes (twice a K3 fibre has degree 48) or to a proper sublattice. *Target:* show that every rational cone allowed by Riemann–Roch (D³/6 + c₂·D/12 ∈ ℤ), by the contraction types of Wilson and by Theorem 4 is empty, or list the survivors. *Kill gate:* one triple (lattice, integral c₂, rational polyhedral cone in Ω̄) that passes all these tests. Then numerical methods cannot finish. *Scope:* N2 if closed, N1 for a list.
2. **`math0`: the second Hodge–Riemann relation as a four-point bound.** *Operator:* the form (f_if_j, f_kf_l) ↦ det Gram(xᵢ,xⱼ,x_k,x_l), definite on L-primitive classes in degree 2 of Eᵈ. *Target:* a = 7, d = 30, n = 75. *Kill gate:* an exact feasible averaged four-point distribution at n = 75. *Scope:* N1; N2 only if it beats known four-point programs.
3. **`math0#523`: how much of the inverse Lefschetz map is needed to see Q₈.** *Operator:* the triple numbers of 1,A,B,C and of A⋆B, B⋆C, C⋆A with X⋆Y = L₁^{-1}(X·Y). *Target:* decide whether they determine Q₈². *Kill gate:* two exact triples with equal numbers and different Q₈². *Scope:* N1.
4. **`continuum`: formal proof that relative position is blind to signature.** *Operator:* `pos` on the 14-dimensional space ℝ⊕J⊕J\*⊕ℝ with J = J₃(ℝ), at B = 1 and B = diag(1,−1,−1), where g_B has inertia (6,0) and (4,2). (The 8-dimensional case N = xyz does not work: there g_B is definite for all signs.) *Target:* a Lean statement over ℚ(i) with the definition of `pos` used in door 7. *Kill gate:* the definitions there do not specialise to ℚ(i) without new axioms. *Scope:* N0 mathematics, new formalisation.
5. **`incentre-lattices`: self-stress and Lefschetz modules.** *Operator:* for a simplicial polytope, affine 2-stresses ≅ primitive classes of degree 2 (Lee, McMullen). *Target:* decide whether the self-stress space of a finite quotient of the bridged cross-polytope framework is the degree-2 primitive part of a Lefschetz module. *Kill gate:* its dimension differs from h₂−h₁ of every simplicial sphere with the same vertex and edge numbers. *Scope:* N0 or N1. A negative answer is the likely result.

`bayt-al-hikma` gets no strike: no artefact there carries a scissors-congruence operator. A Dehn-invariant checker would need a primary text with an actual polyhedral dissection first.

## 11. References

- Looijenga, Lunts, *A Lie algebra attached to a projective variety*, alg-geom/9604014 (Jordan–Lefschetz modules; the case (E₇,E₆); the Calabi–Yau question in (4.10), p. 29).
- Günaydin, Kidambi, *Octonionic magical supergravity, Niemeier lattices, and exceptional and Hilbert modular forms*, arXiv:2209.05004, §13 (ample cone equal to the positive cone).
- Garibaldi, Petersson, Racine, *Albert algebras over ℤ and other rings*, Forum Math. Sigma 11 (2023), Remark 12.5 (reducedness over global fields).
- Lazić, Oguiso, Peternell, *Nef line bundles on Calabi–Yau threefolds, I*, arXiv:1601.01273v3, Propositions 2.1 and 2.2(ii). Oguiso, *On algebraic fiber space structures on a Calabi–Yau 3-fold*, Int. J. Math. 4 (1993); cited through the former and not read directly.
- Mori, *Threefolds whose canonical bundles are not numerically effective*, 1982. Kollár, *Extremal rays on smooth threefolds*, Ann. Sci. ENS 24 (1991), Main Theorem 1.1 (all characteristics).
- Cascini, Tasin, *On the Chern numbers of a smooth threefold*, arXiv:1412.1686. Bisi, Cascini, Tasin, *Forms and complex manifolds*, arXiv:2511.06484. Wilson, *The topology of Calabi–Yau threefolds with Picard number three*, arXiv:2202.05202. All read in part.
- Glennie, *Some identities valid in special Jordan algebras but not valid in all Jordan algebras*, Pacific J. Math. 16 (1966).
- Bachoc, Vallentin, *New upper bounds for kissing numbers from semidefinite programming*, math/0608426, §3. Kuryatnikova, Vera, *Generalizations of Schoenberg's theorem on positive definite kernels*, arXiv:1904.02538, Theorem 2.
- NIST Digital Library of Mathematical Functions, https://dlmf.nist.gov, formula 18.10.4 (integral representation of Gegenbauer polynomials).
- Barg and Yu, *New bounds for equiangular lines*, arXiv:1311.3219; Yu, *New bounds for equiangular lines and spherical two-distance sets*, arXiv:1609.01036; de Laat, Machado, de Oliveira Filho and Vallentin, *k-point semidefinite programming bounds for equiangular lines*, arXiv:1812.06045v2.
- Lemmens, Seidel, *Equiangular lines*, J. Algebra 24 (1973). Greaves, Koolen, Munemasa, Szöllősi, *Equiangular lines in Euclidean spaces*, arXiv:1403.2155. Greaves, *Equiangular line systems and switching classes containing regular graphs*, arXiv:1612.03644. Greaves, Syatriadi, Yatsyna, *Equiangular lines in low dimensional Euclidean spaces*, arXiv:2002.08085. Djaljapayan, Liao, Yu, *Extremal equiangular lines in fixed dimension and at a prescribed angle*, arXiv:2611.34855.
- Nikolenko, Semenov, Zainoulline, *Motivic decomposition of anisotropic varieties of type F₄ into generalized Rost motives*, math/0502382, Theorem 1.1.
- Friedman, Laza, *Semi-algebraic horizontal subvarieties of Calabi–Yau type*, arXiv:1109.5632.
- Standard sources, cited from memory: Springer (cubic forms and Jordan algebras); Serre, Rost (f₃, f₅, g₃); Mumford (NS of abelian varieties); Kleiman (standard conjectures); Deligne (Théorie de Hodge II); Carlson (extensions of mixed Hodge structures); Schmid (nilpotent orbits); Gross (tube domains); Schoenberg; Beauville; Miyaoka; Yau; Kawamata; Lee; McMullen; Adiprasito–Huh–Katz and Brändén–Huh for the Lorentzian point of view.

## Appendix A. The upper table at cosine 1/7

**Theorem A.** Let 14 ≤ d ≤ 40 and R_d = 48d/(49−d). There are at most ⌊R_d⌋ equiangular lines at cosine 1/7 in ℝᵈ. In the 16 dimensions listed below there are at most ⌊R_d⌋−1.

The first statement is Theorem 6(a). It gives the entries for d = 15, 16, 17, 18, 21, 25, 27, 28, 34, 35, 37. It is attained for d = 21, 25, 28, 35 (36, 50, 64 and 120 lines; the program constructs these systems). For d = 15, 16, 17, 18, 27, 34, 37 we do not decide whether it is attained. So ⌊R_d⌋ exceeds the true maximum in at least 16 and at most 23 of the 27 dimensions. The other statement is proved below. The method, a Seidel matrix with a few exceptional eigenvalues and congruences mod 4 and 8, goes back to Lemmens–Seidel and Greaves–Koolen–Munemasa–Szöllősi. Earlier versions of the arguments are in `math0#524` and `math0#527`. No novelty is claimed for the individual bounds.

| d | n = ⌊R_d⌋ | m | c | δ | spectra | route | U(d) |
|---|---|---|---|---|---|---|---|
| 14 | 19 | 4 | 1 | −1/4 | 1 | trace | 18 |
| 19 | 30 | 5 | 3 | 0 | 1 | rank | 29 |
| 20 | 33 | 5 | 3 | −9/4 | 0 | defect | 32 |
| 22 | 39 | 6 | 5 | −9/4 | 0 | defect | 38 |
| 23 | 42 | 6 | 5 | 0 | 1 | rank | 41 |
| 24 | 46 | 6 | 5 | −4 | 0 | defect | 45 |
| 26 | 54 | 7 | 7 | −2 | 0 | defect | 53 |
| 29 | 69 | 8 | 9 | 3/4 | 2 | trace | 68 |
| 30 | 75 | 8 | 9 | 15/4 | 32 | subset | 74 |
| 31 | 82 | 9 | 11 | 2 | 3 | zero set | 81 |
| 32 | 90 | 9 | 11 | 0 | 1 | rank | 89 |
| 33 | 99 | 10 | 13 | −33/4 | 0 | defect | 98 |
| 36 | 132 | 12 | 17 | 6 | 44 | unit | 131 |
| 38 | 165 | 15 | 23 | 15/4 | 32 | residue | 164 |
| 39 | 187 | 16 | 25 | −17/4 | 0 | defect | 186 |
| 40 | 213 | 18 | 29 | −21/4 | 0 | defect | 212 |

**Setup.** Suppose there are n = ⌊R_d⌋ such lines in ℝᵈ, d in the table. Choose unit vectors. Their Gram matrix is (S+7)/7 with S a Seidel matrix: symmetric, diagonal 0, off-diagonal entries ±1. (A number in a matrix expression means that multiple of the identity.) As n > R_{d−1}, the lines span ℝᵈ, so N = (S+7)/2 is positive semidefinite of rank d. Let ν run through its d positive eigenvalues. From tr S = 0 and tr S² = n(n−1), Σν = 7n/2 and Σν² = n(n+48)/4. Put

> m = ⌊7n/(2d)⌋, c = 2m−7, x = ν−m, y = x(x−1), δ = Σy = n(n+48)/4 − (2m+1)·7n/2 + dm(m+1).

Call an eigenvalue ν > 0 *exceptional* if x ≠ 0, 1. Let g be the number of exceptional ones, with multiplicity.

**Proposition A.1 (finitely many spectra).** Let l = 1 for even n and l = 2 for odd n. Then p(X) = l∏(X−x), over the exceptional x, has integer coefficients. Moreover g ≤ δ for even n and g < δ+7/5 for odd n. For odd n the sum of the exceptional x is an integer plus ½, so g ≥ 1.

*Proof.* Write S = J−1−2A with J the all-one matrix and A symmetric with entries 0, 1. Then N = C+½J with C = 3−A integral, and χ_N(X) = χ_C(X) − ½·1ᵗadj(X−C)1. As adj(X−C) is symmetric, 1ᵗadj(X−C)1 ≡ tr adj(X−C) = χ_C′(X) mod 2. So 2χ_N is integral. Modulo 2, A has zero diagonal, so its odd principal minors vanish. If n is even, χ_A(X) is therefore a polynomial in X² mod 2, χ_C(X) ≡ χ_A(X+1), and χ_C′ ≡ 0. So χ_N is integral for even n. Dividing lχ_N by the monic integral factors X, X−m, X−m−1 leaves an integral polynomial with leading coefficient l, and this is p(X−m). For odd n, Σν = 7n/2 is not an integer and the other ν are integers.

For real y ≥ −1/4, y ≠ 0, we have y ≥ 1+ln|y|. (For y > 0 this is standard; for y < 0 the right side is at most 1−ln 4 < −1/4.) Sum over the exceptional x: δ ≥ g+ln∏|x(x−1)| = g+ln(|p(0)p(1)|/l²) ≥ g−2 ln l, since p(0), p(1) are nonzero integers. Finally ln 4 < 7/5, because the first six terms of the series of e^{7/5} exceed 4. ∎

The list of possible p is finite and is computed exactly. Let t = Σx over the exceptional x. Then Σx² = δ+t > 0 and Σ(x−1)² = δ−t+g > 0, so −δ < t < g+δ. The first two coefficients are given by t and δ. For j ≥ 3 Maclaurin's inequality gives |e_j| ≤ C(g,j)((δ+t)/g)^{j/2}. All roots are real, and so are those of the derivatives, which removes most partial choices. Given p, the multiplicities of x = 1 and x = 0 follow from Σx = 7n/2−dm and the count d. A *spectrum* is p with these multiplicities, both ≥ 0. The program finds the numbers in the table. [parity, table]

**Defect.** For d = 24, 26 (n even) and d = 20, 22, 33, 39, 40 (n odd) Proposition A.1 leaves nothing: g = 0 requires δ = 0 and n even, and g ≥ 1 requires δ ≥ 1, or δ > −2/5 for odd n.

**The three matrices.** Let

> M₀ = (S+7)(S−c), M₁ = (S+7)(c+2−S), Q = (S+7)(S−c)(S−c−2).

They commute with S. They vanish on the kernel of N, and on the eigenvectors with ν > 0 they have the values 4νx, 4ν(1−x), 8νx(x−1). As S² has diagonal n−1, M₀ and M₁ have constant diagonals κ₀ = n−1−7c and κ₁ = 14−κ₀. We may replace S by DSD with D diagonal with entries ±1 (*switching*).

**Proposition A.2 (congruences).** Let dᵢ be the number of entries −1 in row i of S.

(a) *n odd.* After switching, all dᵢ are even. Then M₀ ≡ κ₀J and M₁ ≡ κ₁J mod 4. All entries of Q are odd, and its diagonal entries are all congruent to n·tr Q mod 8.

(b) *n even.* F₀ = M₀/2 and F₁ = M₁/2 are integral with constant diagonals κ₀/2 and κ₁/2 = 7−κ₀/2. Divide the indices into two classes by the parity of dᵢ. Both classes have even size. An entry of F_j has the parity of its diagonal inside the classes and the opposite parity between them. H = Q/4 has an integral diagonal, and Hᵢᵢ+dᵢ has constant parity.

*Proof.* From S = J−1−2A, (S²)ᵢⱼ ≡ n−2−2(dᵢ+dⱼ) mod 4 for i ≠ j. As 7−c is even, (7−c)Sᵢⱼ ≡ 7−c mod 4. So (M₀)ᵢⱼ ≡ n+5−c+2(dᵢ+dⱼ) mod 4, and n+5−c ≡ κ₀ mod 4 because c is odd. This gives (a) and (b) for M₀. For M₁ use M₁ = 2(S+7)−M₀. For odd n one switches the indices with dᵢ odd: their number is even because Σdᵢ is even, so afterwards every dᵢ is even. For even n the class with dᵢ odd is even for the same reason, and hence so is the other. Modulo 2 all three factors of Q are J, and J³ = n²J. Finally

> Qᵢᵢ = (S³)ᵢᵢ + (5−2c)(n−1) + 7c(c+2), (S³)ᵢᵢ = (n−1)(n−2) − 4tᵢ,

where tᵢ counts the pairs {j,k} with SᵢⱼSⱼₖSₖᵢ = −1. Counting entries −1 mod 2, tᵢ ≡ e+(n−3)dᵢ with e = ½Σdⱼ. For odd n, tᵢ is constant mod 2, so Qᵢᵢ is constant mod 8, say ≡ q₀. Then tr Q ≡ nq₀ and q₀ ≡ n·tr Q, as n² ≡ 1. For even n, (n−1)(n+3−2c)+7c(c+2) ≡ −1+1 = 0 mod 4, so Q has diagonal divisible by 4, and Hᵢᵢ ≡ const+dᵢ mod 2. ∎ [parity: checked on random Seidel matrices of order 5 to 10]

**Proposition A.3 (the other routes, d ≠ 30).**

*Trace, d = 14, 29.* n is odd. In the three spectra the only exceptional x are ½, and −½ or 3/2. So Q has exactly one nonzero eigenvalue, and Q or −Q is positive semidefinite. Its diagonal entries are odd, hence nonzero, so |tr Q| ≥ n. But tr Q = −9 for n = 19, and 45 or 57 for n = 69.

*Rank, d = 19, 23, 32.* Here δ = 0, n ≡ 2 mod 4 and there is no exceptional x. So F₀ and F₁ are multiples of projections. As κ₀/2+κ₁/2 = 7, exactly one of them, F, has odd diagonal γ. Let ρ be its rank. Then F² = ΘF with ρΘ = tr F = nγ, and each row satisfies Σⱼ Fᵢⱼ² = Θγ. Suppose both classes are nonempty, of sizes α and n−α. Odd squares are 1 and even squares 0 mod 4, so Θγ ≡ α ≡ n−α mod 4. Then 2α ≡ n ≡ 2 mod 4 and α is odd, against Proposition A.2(b). So all entries are odd, Θγ ≥ γ²+n−1, that is ρ(n+γ²−1) ≤ γ²n. With (n,γ,ρ) = (30,3,9), (42,3,9), (90,1,5) this reads 342 ≤ 270, 450 ≤ 378, 450 ≤ 90. (For the 50 lines in dimension 25 it is an equality, 2450 = 2450.)

*Unit, d = 36.* F₁ has diagonal 1, so its entries inside the classes are odd. With class sizes α, β, tr F₁² ≥ α²+β² ≥ n²/2 = 8712. The largest value of tr F₁² = Σ4ν²(1−x)² over the 44 spectra is 8208.

*Zero set, d = 31.* n = 82, F₀ has diagonal 2, and F₀ = 20 on the eigenvectors with x = 1. The three factors p are X+1, X−2 and X²−X−1. In all of them y > 0, so Q ⪰ 0 and Hᵢᵢ ≥ 0. The numbers τ = tr H and the multiplicities ρ of x = 1 are (32,9), (44,6), (38,7). Let Z = {i : Hᵢᵢ = 0}. As τ < 82, Z is not empty. By Proposition A.2(b) it lies in one class. Let q be the size of the other class, where Hᵢᵢ is odd. For i ∈ Z, Qe_i = 0.
 - Since F₀²−20F₀ = ½Q(N+1), the i-th row of F₀ has Σ_{j≠i}(F₀)ᵢⱼ² = 40−4 = 36. Let w be the part of this sum from the class of i, where the entries are even, so 4 | w. The part from the other class is 36−w, a sum of q odd squares, so 36−w ≥ q and 36−w ≡ q mod 8.
 - Since (S−c−2)M₀e_i = 0, Σ_{j≠i}Sᵢⱼ(F₀)ᵢⱼ = (c+2)·2 = 26. As |f| ≤ f² for odd f and |f| ≤ f²/2 for even f, 2(36−w)+w ≥ 52.
 - Counting diagonal entries, τ ≥ q+2(82−q−|Z|), so 2|Z| ≥ 164−q−τ.
 - The vectors e_i, i ∈ Z, lie in the kernel of Q, where F₀ is 20 times the projection to x = 1. So the principal submatrix F_Z of F₀ has rank at most ρ and trace 2|Z|, and 4|Z|²/ρ ≤ tr F_Z² ≤ |Z|(4+w), with w taken for the i ∈ Z where it is largest. So |Z| ≤ ρ(1+w/4).

Hence 164−q−τ ≤ 2ρ(1+w/4) for an admissible pair (q,w), q even. There are 24 such pairs, and the left side minus the right side is at least 8, 32 and 26 in the three cases, a contradiction.

*Residue, d = 38.* n = 165 is odd and κ₀ = 3. After switching, all entries z of M₀ are ≡ 3 mod 4, so (z−3)(z+1) ≥ 0. Summing over all entries, tr M₀² ≥ 3n²+2·1ᵗM₀1 ≥ 3n²+2nλ, with λ ≤ 0 the smallest eigenvalue of M₀. Put s = (3n²−tr M₀²)/(2n). For all 32 spectra s ≥ 14869/165 and s+4νx > 0 at every root of p. So λ > −s, which contradicts the inequality. ∎ [table]

**Proposition A.4 (d = 30).** There are no 75 equiangular lines at cosine 1/7 in ℝ³⁰.

*Proof.* Now n = 75, m = 8, c = 9, κ₀ = 11, κ₁ = 3, and there are 32 spectra. Switch as in Proposition A.2(a). Write G = S+7 = 2N, X = N−8, t = tr Q, and let k be the number of exceptional x with 0 < x < 1, which is the number of negative eigenvalues of Q. The diagonal of Q is ≡ r mod 8 with r ≡ 3t.

*A lower bound.* Q+G = G(2X−1)² ⪰ 0, and G has diagonal 7, so Qᵢᵢ ≥ −7. Equality would give G(2X−1)²e_i = 0, hence G(2X−1)e_i = G(G−17)e_i = 0 and (G²)ᵢᵢ = 17·7 = 119. But (G²)ᵢᵢ = 74+49 = 123. So Qᵢᵢ > −7.

*The spectra.* In all of them r is 1 or 5:

| r | k | spectra | largest t | least margin |
|---|---|---|---|---|
| 5 | 0 | 4 | 303 | 72 |
| 5 | 1 | 10 | 303 | 32 |
| 5 | 2 | 4 | 327 | 8 |
| 1 | 0 | 8 | 315 | 630 |
| 1 | 1 | 6 | 291 | 318/5 |

*Case r = 5.* Then Qᵢᵢ ≥ −3. Let T = {i : Qᵢᵢ = −3} and Q = Q₊−Q₋ with Q₊, Q₋ ⪰ 0 and Q₊Q₋ = 0. A negative eigenvalue 8νx(x−1) has 0 < x < 1, so ν < 9 and its absolute value is less than 18. If k ≥ 1, then 3|T| ≤ Σ_{i∈T}(Q₋)ᵢᵢ ≤ tr Q₋ < 18k, so |T| ≤ 6k−1. If k = 0, T is empty. The other diagonal entries are ≥ 5, so t ≥ 375−8·max(0,6k−1). The margin in the table is t's distance below this bound. It is positive for all spectra but one. The exception has t = 327, k = 2 and p = (2X−1)(X²−3X+1). For it let K = Q(4X²−12X+4). K vanishes for x = 0, 1 and at the roots of X²−3X+1, and for x = ½ its value is (−17)(−1) = 17. So K ⪰ 0 and tr K = 17. With Y = 2X = G−16, which is integral and ≡ J mod 2, K = Q(Y²−6Y+4) ≡ J·J² ≡ J mod 2. So K has odd diagonal entries, all ≥ 1, and tr K ≥ 75, a contradiction. (The margin in the table for this spectrum is 75−17 = 58.)

*Case r = 1.* Then Qᵢᵢ ≥ 1. Let W = {i : Qᵢᵢ = 1} and ℓ = |W|. The other entries are ≥ 9, so t ≥ 675−8ℓ, that is ℓ ≥ (675−t)/8. For a matrix B write tr_W B = Σ_{i∈W}Bᵢᵢ, and put D = tr_W Q₊ = ℓ+tr_W Q₋ ≤ ℓ+18k. Let M = M₁. Its diagonal is 3 and its entries are ≡ 3 mod 4.
 - *Upper bound.* M² = 32M+(14+2X)Q. In all 14 spectra of this case x ≤ 5/2, so XQ ⪯ (5/2)Q₊: where Q > 0 use x ≤ 5/2, and where Q < 0 we have x > 0. Hence tr_W M² = 96ℓ+14ℓ+2tr_W(XQ) ≤ 110ℓ+5D.
 - *Lower bound.* For i ∈ W the 75−ℓ entries Mᵢⱼ with j ∉ W have square ≥ 1. For j ∈ W use z² ≥ 2z+3. So tr_W M² ≥ ℓ(75−ℓ)+3ℓ²+2·1_WᵗM1_W. In these spectra no x lies in (1,5/4), so M ⪰ −(2/5)Q₊: M < 0 only for x > 1, and there 4ν(x−1) ≤ (2/5)·8νx(x−1) as x ≥ 5/4. The largest eigenvalue of the W-block of Q₊ is at most its trace D, so 1_WᵗM1_W ≥ −(2/5)ℓD.

Together 75ℓ+2ℓ²−(4/5)ℓD ≤ 110ℓ+5D. Insert D ≤ ℓ+18k: (6/5)ℓ²−(40+72k/5)ℓ−90k ≤ 0. The margin in the table is the least value of the left side over all integers ℓ from (675−t)/8 to 75 and all spectra of the row. It is positive, a contradiction. ∎ [table: the 32 spectra, the two root conditions, the identities and all margins]
