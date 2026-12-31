# Arithmetic Tensor Curve: Operator Index and Finite Shadows

**Family:** `The-arithmetic-tensor-curve-December-30-2026` (upstream: `openai/math`)
**Source root:** `sparse_repo/preprints/The-arithmetic-tensor-curve-December-30-2026/`
**Guide text:** `text/Arithmetic-Tensor-Curve-Guide.txt`
**Scope:** 29 numbered papers (I through XXIX) + 10 lettered companions + Guide = 40 manuscripts.

---

## Transfer-Potential Legend

| Tag | Meaning |
|-----|---------|
| `HIGH_EXACT_SHADOW` | Bare finite-dimensional operator extractable verbatim; direct exact `int`/`Fraction` toy model possible; maps to existing `Foundation-0` work. |
| `PARTIAL_BRIDGE` | Core operator identifiable but requires infinite-dimensional or analytic infrastructure for full statement; finite shadow partial. |
| `INF_DIM_OBSTRUCTED` | Statement inherently infinite-dimensional / analytic; no forced finite exact shadow. |
| `NO_FORCED_LINK` | No clear algebraic/combinatorial operator extractable; content is geometric/structural. |

**Existing-work anchors:**
- `F0-def`: `Foundation-0/definition`: `AdelicModel`, `PlaceLattices`
- `F0-math0`: `Foundation-0/math0`: `Shtuka`, `KdV`, `Motives`, `s_12`
- `F0-phys0`: `Foundation-0/physics0`

---

## Core-Target Legend

| Code | Target |
|------|--------|
| `TC-LB` | Arithmetic tensor complexity lower bound |
| `FRANK-OBS` | Finite-rank / lattice-modification obstruction |
| `SHTUKA-FR` | Shtuka leg / Frobenius transport / height-vs-shortness bound |
| `TR-DUAL` | Trace-duality / spectral-flow identity |
| `QUARTIC-L` | Quartic / L-function / Hilbert-Pólya finite shadow |

---

# PART I: The arithmetic tensor curve and the zeros of Euler products

- **File:** `I/paper.tex`
- **Title (line 102):** `The arithmetic tensor curve\\and the zeros of Euler products`
- **Main theorem (line 472, `thm:main`):** "For each admissible rational Euclidean price there exists an arithmetic tensor curve with compatible field covers as above. The group of motions maps onto the global Weil group W_Q with compact kernel. … At every finite place of every field the first return on isomorphism classes of the marked orbit has time log q_v."
- **Key spectral theorem (line 16549, `thm:energy`):** "Spectral formula for section cost": `h_w(P) = (w-μ(P))ν(P) + E(F_P)` where `2E(F_P) = Σ_ρ …` and `N_ρ` is a positive Radon measure with `m_ρ(t) = N_ρ{t}`, `m_ρ̄(-t) = m_ρ(t)`. "Every nonzero mass is at least one. For a representation of real type at frequency zero every nonzero mass is at least two."

### Bare operator (Stage A → B)
**A:** Rational tensor `T` on `≥2` sites with Euclidean price `H(T) = w(S)·log φ_S(T)` (Strassen asymptotic spectrum, line 1077-1090).
**B:** Arithmetic tensor curve `C_F` with `R`-flow; prime `v` of norm `q_v` gives closed orbit of period `log q_v`; spectral measure `N_ρ` on `R` whose atoms `m_ρ(t)` count harmonic multiplicities.

### Core targets found
- **TC-LB** (line 338): Cost of separating matrix indices = `‖u-v‖·log rank M`. "It adds under tensor product and cannot increase under a linear map at either site." (line 1077): `1 ≤ φ_S(T) ≤ rank T`.
- **TR-DUAL** (line 16549): `m_ρ̄(-t) = m_ρ(t)`: spectral symmetry / trace duality of the return measure.
- **QUARTIC-L** (line 472): Zeros of Euler product on `Re s = 1/2` via degrees of section spaces.

### Transfer potential: `HIGH_EXACT_SHADOW`
**Anchor:** `F0-def/PlaceLattices` (lattice of sections), `F0-math0/Motives` (tensor category of coefficients).
**Finite shadow:** Strassen spectral points `φ_S` on small tensors; matrix rank as tensor complexity; the symmetry `m_ρ̄(-t)=m_ρ(t)` as a finite multiset pairing.

---

# PART II: Harmonic forms and Hilbert-Pólya operators for Hecke L-functions

- **File:** `II/paper.tex`
- **Title (line 103):** `Harmonic forms and Hilbert-Pólya operators\\for Hecke \(L\)-functions`
- **Main theorem (line 220, `thm:intro-hecke`):** "The completed Hecke L-function has divisor `div Λ_F(s,χ) = Σ_t m_X(t)[1/2+i(t-u)] - ind_{χ_0=1}([-iu]+[1-iu])`. In particular all its zeros lie on Re s = 1/2."
- **Key operator (line 178, `thm:intro-forms`):** Self-adjoint operator `D_χ` on harmonic one-forms; eigenvalues of `½ + iD_χ` are exactly the zeros of the completed L-function.

### Bare operator (Stage A → B)
**A:** Unitary Hecke character `χ` of number field `F`; induced representation `X = Ind_{K_F}^K(χ̄_0 ∘ b_F|_{K_F})`.
**B:** Self-adjoint Hilbert-Pólya operator `D_χ` on `H^1_F(χ)`; spectral measure `m_X(t) = Σ_ρ m_ρ(t)·dim Hom_K(X,V_ρ)`; divisor of `Λ_F(s,χ)` reads off from `m_X`.

### Core targets found
- **QUARTIC-L** (line 220): Explicit divisor formula `div Λ_F(s,χ) = Σ_t m_X(t)[1/2+i(t-u)]`: Hilbert-Pólya finite shadow: zeros = eigenvalues of `½+iD_χ`.
- **TR-DUAL** (line 220): The divisor formula is a trace-duality identity linking spectral measure `m_X` to L-function zeros.

### Transfer potential: `HIGH_EXACT_SHADOW`
**Anchor:** `F0-phys0` (self-adjoint spectral operators), `F0-math0/s_12` (spectral zeta functions).
**Finite shadow:** Finite-dimensional self-adjoint matrix `D` with eigenvalues `λ_j`; divisor `Σ_j [1/2+iλ_j]`; verify `det(s - D)` matches a finite Euler product toy model.

---

# PART III: Local Weil groups and ramification on the arithmetic tensor curve

- **File:** `III/paper.tex`
- **Title (line 103):** `Local Weil groups and ramification\\on the arithmetic tensor curve`
- **Main theorem (line 154, `thm:main`):** "Stabilizers on the curve": stabilizer of a marked point is the local Weil group at infinity and local Weil group × SU(2) at a finite place.
- **Key theorem (line 247, `thm:return`):** "Finite returns": averages of traces at positive times give Euler factors; jumps at time zero give an operator whose spectral projections recover upper ramification groups.

### Bare operator (Stage A → B)
**A:** Local Weil group `W_{F_v}` at place `v`; elliptic curve with split multiplicative reduction at `p` giving compact coordinate.
**B:** Return-time measure on the curve; trace averages `→` Euler factors; jump operator at `t=0` whose spectral projections `→` upper ramification groups `G^v`.

### Core targets found
- **SHTUKA-FR** (line 247): Frobenius transport via return times `log q_v`; ramification groups from spectral projections of the jump operator.
- **TR-DUAL** (line 247): Trace averages at positive times = Euler factors (trace-duality between dynamics and L-factors).

### Transfer potential: `PARTIAL_BRIDGE`
**Anchor:** `F0-math0/Shtuka` (Frobenius legs), `F0-def/AdelicModel` (local Weil groups).
**Finite shadow:** Finite group `G` with filtration `G = G^{-1} ⊇ G^0 ⊇ G^1 ⊇ …`; jump operator as projection onto graded pieces; verify trace formula on finite quotient.

---

# PART IV: Spectral determinants and the zeros of completed L-functions

- **File:** `IV/paper.tex`
- **Title (line 103):** `Spectral determinants\\and the zeros of completed \(L\)-functions`
- **Main theorem (line 154, `thm:divisor`):** "`ord_s Λ(V,·) = dim H^1_F(V^∨)_s - dim H^0_F(V^∨)_s - dim H^2_F(V^∨)_s`. All zeros have real part 1/2. … `Λ(V,s) = ε(V)Λ(V^∨,1-s)`."
- **Determinant formula (line 154):** `Λ(V,s) = Q(V)^{s/2}·2^{[F:Q]·dim V/2}·Π_{j=0}^2 det_ζ((s-Θ_j)/(2π))^{(-1)^{j+1}}`
- **Trace formula (line 2533, `reflection:wave`):** "The full trace formula": `⟨W_V,f⟩ = (1/2π)∫ f̂(t)(log Q(V) + 2Re G'/G(V,1/2+it))dt - Σ_v Σ_j (log q_v)q_v^{-j/2}(b_v(V,j)f(j log q_v) + conj…)`

### Bare operator (Stage A → B)
**A:** Unitary coefficient `V` on arithmetic tensor curve; harmonic forms `H^j_F(V^∨)` in degrees 0,1,2; time generator `Θ_j` in each degree.
**B:** Zeta-regularized determinant `det_ζ((s-Θ_j)/(2π))`; completed L-function `Λ(V,s)` as alternating product of determinants; functional equation `Λ(V,s) = ε(V)Λ(V^∨,1-s)`.

### Core targets found
- **QUARTIC-L** (line 154): `Λ(V,s)` expressed as product of spectral determinants: Hilbert-Pólya via `det_ζ`.
- **TR-DUAL** (line 2533): Full trace formula `⟨W_V,f⟩` = archimedean integral + finite-place sum: explicit trace-duality identity.
- **TR-DUAL** (line 154): Functional equation `Λ(V,s) = ε(V)Λ(V^∨,1-s)`: spectral symmetry.

### Transfer potential: `HIGH_EXACT_SHADOW`
**Anchor:** `F0-math0/s_12` (spectral zeta/determinant), `F0-phys0` (trace formulas).
**Finite shadow:** Finite-dim operators `Θ_0, Θ_1, Θ_2` on graded vector space; compute `det(s-Θ_j)` exactly with `Fraction`; verify alternating product formula and functional equation on toy model.

---

# PART V: Weight-monodromy and Frobenius semisimplicity from one coefficient prime

- **File:** `V/paper.tex`
- **Title (line 103):** `Weight--monodromy and Frobenius semisimplicity from one coefficient prime`
- **Main theorem (line 175, `thm:weight`):** "Weight-monodromy": from a single coefficient prime, weight-monodromy conjecture at every finite place.
- **Key theorem (line 192, `thm:semisimple`):** "Frobenius semisimplicity": "If V is semisimple, then at every finite v the representation r_v of W_{F_v} is semisimple, and each operator r_v(g) is semisimple."
- **Integrality bounds (line 208, `thm:bounds`):** "Two integrality bounds": "Suppose all labels of V lie in [a,b]. For every v and positive-degree g and every eigenvalue λ on D_v, both `Q_g^{-a}λ` and `Q_g^b/λ` are algebraic integers. If the simple factors have one weight w, a nonzero grade satisfies `|j| ≤ min{w-2a, 2b-w}`."

### Bare operator (Stage A → B)
**A:** Semisimple geometric Galois representation `V` of `G_F`; Weil-Deligne representation `(r_v, N_v)` at finite place `v`.
**B:** Frobenius operator `r_v(Frob_v)` acts semisimply; eigenvalues `λ` satisfy integrality bounds `Q_g^{-a}λ`, `Q_g^b/λ` ∈ algebraic integers; monodromy grades bounded by `|j| ≤ min{w-2a, 2b-w}`.

### Core targets found
- **SHTUKA-FR** (line 192): Frobenius semisimplicity at every finite place: Frobenius transport.
- **TC-LB** (line 208): Sharp integrality bounds on eigenvalues: arithmetic complexity lower bound via `Q_g^{-a}λ` and `Q_g^b/λ` being algebraic integers; grade bound `|j| ≤ min{w-2a, 2b-w}`.
- **FRANK-OBS** (line 208): "The two bounds apply to arbitrary extensions and are sharp on the endpoint powers of χ_ℓ."

### Transfer potential: `HIGH_EXACT_SHADOW`
**Anchor:** `F0-math0/Shtuka` (Frobenius semisimplicity), `F0-math0/Motives` (weight filtration).
**Finite shadow:** Finite-dim Weil-Deligne representation `(r, N)` over `F_q`; compute eigenvalues of `r(Frob)` exactly; verify `q^{-a}λ` and `q^b/λ` are algebraic integers (check minimal polynomials over `Z`); verify grade bound `|j| ≤ min{w-2a, 2b-w}` on monodromy operator `N`.

---

# PART VI: Geometric Galois representations and their companions on the arithmetic tensor curve

- **File:** `VI/paper.tex`
- **Title (line 104):** `Geometric Galois representations and their companions on the arithmetic tensor curve`
- **Main theorem (line 181, `thm:reciprocity`):** "Geometric reciprocity": bijection between semisimple geometric representations of `G_F` and algebraic coefficients of `Z_F`, preserving "simple multiplicities, dimensions, weights, sums, tensors, duals and Schur functors, as well as field transport, restriction, induction and tensor induction."
- **Key theorem (line 291, `thm:analytic`):** "The completed divisor": for weight `w`, zeros on `Re s = (1+w)/2`.

### Bare operator (Stage A → B)
**A:** Semisimple geometric Galois representation `V` of `G_F` with `ℓ`-adic coefficient system.
**B:** Algebraic coefficient `R_F(V) = e^{wx/2}P_F(V)` on arithmetic tensor curve; Weil-Deligne pair at each `v` matches `ι WD_v(V)`; completed L-function zeros on `Re s = (1+w)/2`.

### Core targets found
- **SHTUKA-FR** (line 181): Correspondence preserves Frobenius and monodromy operators at every place: Frobenius transport.
- **QUARTIC-L** (line 291): Zeros on `Re s = (1+w)/2` with multiplicities from harmonic forms: L-function finite shadow.
- **TR-DUAL** (line 181): Tensor equivalence preserving duals, Schur functors: categorical trace duality.

### Transfer potential: `PARTIAL_BRIDGE`
**Anchor:** `F0-math0/Motives` (tensor category of motives), `F0-math0/Shtuka` (companion correspondences).

---

# PART VII: The grand Riemann hypothesis and the generalized Ramanujan conjecture

- **File:** `VII/paper.tex`
- **Title (line 112):** `The grand Riemann hypothesis and the generalized Ramanujan conjecture`
- **Main theorem (line 191, `thm:cusps`):** "The grand Riemann hypothesis": "Let F be any number field, n ≥ 1, and π any unitary cuspidal automorphic representation of GL_n(A_F). All zeros of Λ_π have real part 1/2. For every t ∈ R, `ord_{s=1/2+it} Λ_π(s) = dim H^1_F(V_π^∨)_{1/2+it}`."
- **Key theorem (line 204, `thm:tempered`):** "The generalized Ramanujan conjecture": "π_v is tempered at every place v."

### Bare operator (Stage A → B)
**A:** Unitary cuspidal automorphic representation `π` of `GL_n(A_F)`; Hecke action constructs coefficient `V_π` on arithmetic tensor curve.
**B:** Harmonic one-forms `H^1_F(V_π^∨)`; zero order at `1/2+it` equals dimension of time-eigenspace; local components `π_v` tempered (Satake eigenvalues bounded by `q_v^{1/2}`).

### Core targets found
- **QUARTIC-L** (line 191): Grand RH: all zeros on critical line; explicit multiplicity formula `ord = dim H^1`.
- **TC-LB** (line 204): Generalized Ramanujan: temperedness bound `|tr A_v^j| ≤ n` at spherical places.
- **TR-DUAL** (line 191): Zero order = harmonic multiplicity: spectral-trace duality.

### Transfer potential: `HIGH_EXACT_SHADOW`
**Anchor:** `F0-math0/s_12` (L-function zeros), `F0-phys0` (spectral operators on harmonic forms).
**Finite shadow:** Finite-dim unitary representation of compact group `K`; Hecke operator as finite matrix; verify eigenvalue bound `|λ| ≤ √q` (Ramanujan/Petersson) on toy Satake matrix.

---

# PART VII.A: Lattice modifications and spaces of sections on the arithmetic tensor curve

- **File:** `VII.A/paper.tex`
- **Title (line 113):** `Lattice modifications and spaces of sections on the arithmetic tensor curve`
- **Main theorem (line 298, `aintro:sections`):** "Sections at independent positions": construct spaces of sections for chains of lattice modifications; "the limiting value of `|E_A|/d_A` is `(σ/d!) ∫ L_A^d`"; "For a partition into disjoint subwords A=BC the product `E_B ⊗ E_C → E_A` is surjective."
- **Lattice modification definition (line 146):** "An elementary shrinking step at a prime p replaces M by a lattice N such that `pM ⊂ N ⊂ M` and `M/N` is a line. In rank two the choices form a projective line. … In rank n a chain of n such steps ending at pM records a complete flag in M/pM."

### Bare operator (Stage A → B)
**A:** Lattice `M` at marked position; elementary shrinking step `pM ⊂ N ⊂ M` with `M/N` a line; gallery = sequence of shrinking/expanding steps.
**B:** Space of sections `E_A` for chain `A` of modifications; limiting normalized rank `|E_A|/d_A → (σ/d!)∫ L_A^d` (top self-intersection of polarization); product maps `E_B ⊗ E_C → E_A` surjective for disjoint partitions.

### Core targets found
- **FRANK-OBS** (line 146): Lattice modification `pM ⊂ N ⊂ M` with `M/N` a line: finite-rank lattice obstruction; chains record complete flags in `M/pM` (Smith-normal-form-like jumps).
- **TC-LB** (line 298): Limiting normalized rank formula `(σ/d!)∫ L_A^d`: arithmetic complexity bound via top self-intersection.
- **SHTUKA-FR** (line 161): "On going round a period the lattice is identified by Frobenius.": Frobenius transport on lattices.

### Transfer potential: `HIGH_EXACT_SHADOW`
**Anchor:** `F0-def/PlaceLattices` (direct match), `F0-math0/Shtuka` (Frobenius on lattices).
**Finite shadow:** Lattice `M = Z^n`; enumerate all `N` with `pM ⊂ N ⊂ M` and `M/N ≅ F_p` (projective space `P^{n-1}(F_p)`); compute Smith normal form of inclusion `N ↪ M`; verify flag variety structure.

---

# PART VII.B: Specialization of section maps on the arithmetic tensor curve

- **File:** `VII.B/paper.tex`
- **Title (line 112):** `Specialization of section maps on the arithmetic tensor curve`
- **Main theorem (line 262):** "Specialization of weighted section maps": two ways to replace weighted intersection maps by ordinary ones while preserving limiting weighted measurements.

### Bare operator (Stage A → B)
**A:** Weighted intersection on arithmetic tensor curve producing section maps at a measured prime.
**B:** Ordinary section maps preserving limiting measurements; matrix relations and cone cuts preserved at continuity points.

### Core targets found
- **FRANK-OBS** (line 262): Specialization of section maps: finite-rank obstruction to replacing weighted maps by ordinary ones.

### Transfer potential: `PARTIAL_BRIDGE`
**Anchor:** `F0-def/PlaceLattices` (section spaces over lattices).

---

# PART VIII: Langlands reciprocity and functoriality for general linear groups over number fields

- **File:** `VIII/paper.tex`
- **Title (line 113):** `Langlands reciprocity and functoriality for general linear groups over number fields`
- **Main theorem (line 231, `thm:reciprocity`):** "Global reciprocity": "the map `π ↦ P_π` is a bijection on isomorphism classes between the unitary cuspidal representations of GL_n(A_F) and the irreducible unitary representations of Z_F of dimension n."
- **Key theorem (line 311, `thm:functoriality`):** "Functoriality": algebraic operations, base change, ordinary induction and tensor induction; strong Artin conjecture.

### Bare operator (Stage A → B)
**A:** Unitary cuspidal representation `π` of `GL_n(A_F)`.
**B:** Irreducible unitary representation `P_π` of global Langlands group `Z_F` of dimension `n`; local reciprocity `rec_v(Π_F(P)_v) ≃ D_v(P)` at every place; `Λ_{Π_F(P)}(s) = Λ(P^∨,s)`.

### Core targets found
- **TR-DUAL** (line 231): Bijection `π ↔ P_π` with `Λ_{Π_F(P)}(s) = Λ(P^∨,s)`: trace-duality between automorphic and Galois sides.
- **QUARTIC-L** (line 231): L-function equality under reciprocity.

### Transfer potential: `PARTIAL_BRIDGE`
**Anchor:** `F0-math0/Motives` (Langlands correspondence as tensor functor), `F0-def/AdelicModel` (adelic groups).

---

# PART IX: Higgs bundles, logarithmic connections, and orders of vanishing

- **File:** `IX/paper.tex`
- **Title (line 113):** `Higgs bundles, logarithmic connections, and orders of vanishing`
- **Main theorem (line 338, `thm:extensions`):** "Extensions": Tannakian category `C_{F,S}` with group `U_S ⋊ H_F`; `Ext^1_{C_{F,S}}(V_1,V_2) ≃ Z_S(V_1^∨ ⊗ V_2)`.
- **Order formula (line 338):** `ord_{s=0} L^S(M^∨ ⊗ T, s) = dim Ext^1_S(1, M) - dim Hom_{C_F}(1, M)`.

### Bare operator (Stage A → B)
**A:** Nilpotent Higgs field on graded coefficient bundle; logarithmic connection `M` with quadratic correction at infinity.
**B:** Tannakian category of connections; extension space `Ext^1_S(1,M)`; order of vanishing of finite L-function equals `dim Ext^1 - dim Hom`.

### Core targets found
- **QUARTIC-L** (line 338): Order-of-vanishing formula `ord_{s=0} L^S = dim Ext^1 - dim Hom`: Bloch-Kato finite shadow.
- **TR-DUAL** (line 338): `Ext^1(V_1,V_2) ≃ Z_S(V_1^∨ ⊗ V_2)`: tensor-Hom duality.

### Transfer potential: `HIGH_EXACT_SHADOW`
**Anchor:** `F0-math0/Motives` (Tannakian categories, extension groups), `F0-math0/s_12` (order of vanishing).
**Finite shadow:** Finite-dim representations `V_1, V_2` of finite group; compute `dim Ext^1` via group cohomology `H^1(G, V_1^∨⊗V_2)`; verify `dim Ext^1 - dim Hom` matches order of vanishing of toy L-function.

---

# PART X: The canonical Langlands group and its local maps

- **File:** `X/paper.tex`
- **Title (line 115):** `The canonical Langlands group and its local maps`
- **Main theorem (line 197, `thm:global`):** "The canonical group": any two marked arithmetic tensor curves realizing unitary cuspidal reciprocity give isomorphic groups over Weil; isomorphism unique up to conjugation by Weil kernel.
- **Key theorem (line 252, `thm:splitting`):** "Splitting over Weil": projection to Weil splits, yet Frobenius lifts fail to be conjugate on a set of primes of density one.

### Bare operator (Stage A → B)
**A:** Two marked arithmetic tensor curves `Z_1, Z_2` with cuspidal reciprocity for GL_n.
**B:** Canonical isomorphism `f: Z_1 → Z_2` over Weil group; ambiguity exactly `Z(D_2)^{W_F}`; splitting over Weil with Frobenius lift obstruction.

### Core targets found
- **SHTUKA-FR** (line 252): "Frobenius lifts fail to be conjugate to the marked ones on a set of primes of natural density one": Frobenius transport obstruction.
- **FRANK-OBS** (line 197): Uniqueness up to conjugation by Weil kernel: finite-rank obstruction to canonical identification.

### Transfer potential: `PARTIAL_BRIDGE`
**Anchor:** `F0-def/AdelicModel` (Weil groups), `F0-math0/Shtuka` (Frobenius lifts).

---

# PART X.A: Simple connectivity of the Weil kernel of the arithmetic tensor curve

- **File:** `X.A/paper.tex`
- **Title (line 115):** `Simple connectivity of the Weil kernel of the arithmetic tensor curve`
- **Main theorem (line 194, `thm:kernel`):** "The Weil kernel": `D ≃ Π_λ D_λ` where each `D_λ` is a simply connected compact simple Lie group.
- **Key theorem (line 229, `thm:descent`):** "Descent of covers": finite cover of compact symmetry group descends to absolute Galois group precisely when circles at infinity lift.

### Bare operator (Stage A → B)
**A:** Weil kernel `D` of arithmetic tensor curve; compact symmetry group `K_F`.
**B:** Product decomposition `D = Π D_λ` into simply connected compact simple Lie groups; descent criterion via archimedean circle lifts.

### Core targets found
- **FRANK-OBS** (line 194): Simple connectivity of Weil kernel: topological obstruction to descent.
- **SHTUKA-FR** (line 229): Descent of covers via Frobenius/circle lifts at infinity.

### Transfer potential: `PARTIAL_BRIDGE`
**Anchor:** `F0-def/AdelicModel` (Weil group extensions), `F0-phys0` (compact Lie groups).

---

# PART XI: Selmer groups and the multiplicity of a central zero

- **File:** `XI/paper.tex`
- **Title (line 147):** `Selmer groups and the multiplicity of a central zero`
- **Main theorem (line 219, `thm:selmer`):** "Arithmetic extensions and the central order": "For every geometric D of weight -1, `dim_E H^1_f(F,D) ≤ m(D) := ord_{z=0} L_fin(D,z)`. If `L_fin(D,0) ≠ 0`, every such extension splits."

### Bare operator (Stage A → B)
**A:** Geometric Galois representation `D` of weight `-1`; Bloch-Kato Selmer group `H^1_f(F,D)`.
**B:** Central order `m(D) = ord_{z=0} L_fin(D,z)`; inequality `dim H^1_f ≤ m(D)`; nonzero central value forces Selmer vanishing.

### Core targets found
- **QUARTIC-L** (line 219): `dim H^1_f(F,D) ≤ ord_{z=0} L_fin(D,z)`: Bloch-Kato upper bound (finite shadow of L-function order).
- **TR-DUAL** (line 219): "unchanged on replacing D by its Tate dual D^! = D^∨(1)": Tate duality symmetry.
- **SHTUKA-FR** (line 219): "compare fixed points of affine Frobenius actions": Frobenius transport for detecting extension classes.

### Transfer potential: `HIGH_EXACT_SHADOW`
**Anchor:** `F0-math0/Motives` (Selmer groups, Bloch-Kato), `F0-math0/s_12` (L-function order).
**Finite shadow:** Finite group `G` with representation `D`; compute `dim H^1(G,D)` via group cohomology; compute order of vanishing of toy L-function; verify inequality.

---

# PART XII: Central orders and Bloch-Kato Selmer groups

- **File:** `XII/paper.tex`
- **Title (line 151):** `Central orders and Bloch--Kato Selmer groups`
- **Main theorem (line 209, `thm:order`):** "Central order formula": "For every semisimple geometric E-representation D of Γ_F of weight -1, `dim_E H^1_f(F,D) = ord_{z=0} L_fin(D,z)`."

### Bare operator (Stage A → B)
**A:** Semisimple geometric representation `D` of weight `-1`; local Weil-Deligne pairs `(r_v, N_v)`.
**B:** Equality `dim H^1_f(F,D) = ord_{z=0} L_fin(D,z)`; local factor `det(1 - q_v^{-z} ι r_v(Frob_v) | ι(ker N_v)^{I_v})^{-1}`.

### Core targets found
- **QUARTIC-L** (line 209): Exact Bloch-Kato equality `dim H^1_f = ord_{z=0} L_fin`: the central finite shadow.
- **SHTUKA-FR** (line 209): Local Euler factor uses geometric Frobenius on inertia invariants in monodromy kernel: Frobenius transport.
- **TR-DUAL** (line 209): "order is unchanged on replacing D by its Tate dual D^!": Tate duality.

### Transfer potential: `HIGH_EXACT_SHADOW`
**Anchor:** `F0-math0/Motives` (Bloch-Kato), `F0-math0/s_12` (L-function orders), `F0-math0/Shtuka` (Frobenius on inertia invariants).
**Finite shadow:** Finite group `G` acting on `D` through finite quotient; compute `dim H^1_f` via local conditions; compute `ord_{z=0}` of finite Euler product; verify equality on toy model.

---

# PART XIII: Mixed reciprocity and the Bloch-Kato conjecture

- **File:** `XIII/paper.tex`
- **Title (line 151):** `Mixed reciprocity and the Bloch--Kato conjecture`
- **Main theorem (line 251, `thm:order`):** "Mixed order formula": "For every geometric X and every S, `ord_{s=0} L^S(X^!,s) = dim_E H^1_{g,S}(F,X) - dim_E X^{Γ_F}`."
- **Key theorem (line 327, `thm:mixed`):** "Mixed reciprocity": tensor equivalence with logarithmic connections preserving full unfiltered Weil-Deligne functors.

### Bare operator (Stage A → B)
**A:** Geometric Galois representation `X` with weight filtration; Tate dual `X^! = X^∨(1)`; set `S` of omitted places.
**B:** Order formula `ord_{s=0} L^S(X^!,s) = dim H^1_{g,S}(F,X) - dim X^{Γ_F}`; tensor equivalence to logarithmic connections on arithmetic tensor curve.

### Core targets found
- **QUARTIC-L** (line 251): Full Bloch-Kato order formula with Galois invariants term: finite L-function shadow.
- **TR-DUAL** (line 251): Tate dual `X^!` appears in order formula: duality symmetry.
- **SHTUKA-FR** (line 327): Weil-Deligne functors preserved at finite places: Frobenius/monodromy transport.

### Transfer potential: `HIGH_EXACT_SHADOW`
**Anchor:** `F0-math0/Motives` (mixed motives, weight filtration), `F0-math0/s_12` (L-function orders).
**Finite shadow:** Filtered finite-dim representation with weight grading; compute `dim H^1_g` and `dim X^G`; verify order formula on toy mixed motive.

---

# PART XIV: Selmer heights as cup products on the arithmetic tensor curve

- **File:** `XIV/paper.tex`
- **Title (line 151):** `Selmer heights as cup products on the arithmetic tensor curve`
- **Main theorem (line 247, `thm:reg`):** "Harmonic regulator": natural isomorphisms `R_{F,R}: E_F(R) → Z_F(R)` for pure arithmetic coefficients of weight `-1`; "`deg_F ⟨R_{F,R}x ⌣ R_{F,R^!}y⟩ = i h_F(x,y)`": cup product recovers arithmetic height.

### Bare operator (Stage A → B)
**A:** Pure geometric coefficient of weight `-1`; Selmer classes in `E_F(R)`.
**B:** Stationary harmonic forms `Z_F(R)`; regulator isomorphism `R_{F,R}`; cup product `⟨·⌣·⟩` recovers height pairing `h_F(x,y)` up to factor `i`.

### Core targets found
- **TR-DUAL** (line 247): Cup product `⟨Rx ⌣ Ry⟩ = i·h_F(x,y)`: height-as-cup-product duality (Neron-Tate pairing recovered).
- **QUARTIC-L** (line 247): Height pairing from harmonic forms: spectral shadow of arithmetic heights.

### Transfer potential: `HIGH_EXACT_SHADOW`
**Anchor:** `F0-math0/Motives` (height pairings, cup products), `F0-phys0` (harmonic forms).
**Finite shadow:** Finite-dim vector space `V` with bilinear form `B`; cup product on `H^1` computed via group cohomology; verify `⟨x⌣y⟩ = B(x,y)` on toy Selmer group.

---

# PART XV: Leading terms and arithmetic volumes for abelian varieties

- **File:** `XV/paper.tex`
- **Title (line 156):** `Leading terms and arithmetic volumes for abelian varieties`
- **Main theorem (line 212, `thm:volume`):** "The volume measured by time": "`D_A^*(0) = vol G_2 / vol G_1 = (2π)^{r-ng} · L^{(r)}(A/F,1) / r!`." (BSD formula.)

### Bare operator (Stage A → B)
**A:** Abelian variety `A/F`; regularized determinant `D_A^*(0)` on nonstationary forms.
**B:** Volume ratio `vol G_2/vol G_1` of point lattices; equality with leading L-term `(2π)^{r-ng} L^{(r)}(A/F,1)/r!` (numerical BSD).

### Core targets found
- **QUARTIC-L** (line 212): `D_A^*(0) = (2π)^{r-ng} L^{(r)}(A/F,1)/r!`: BSD leading-term formula as spectral determinant.
- **TR-DUAL** (line 212): Volume ratio = L-value: geometric/analytic duality.

### Transfer potential: `HIGH_EXACT_SHADOW`
**Anchor:** `F0-math0/Motives` (BSD, abelian varieties), `F0-math0/s_12` (leading terms).
**Finite shadow:** Toy abelian variety (e.g., elliptic curve rank 0 or 1); compute regulator determinant exactly with `Fraction`; verify volume ratio formula on finite point lattice.

---

# PART XV.A: Signed special values of Artin L-functions

- **File:** `XV.A/paper.tex`
- **Title (line 157):** `Signed special values of Artin \(L\)-functions`
- **Main theorem (line 234, `thm:vector`):** "Signed Artin values": unique `z(V,h) ∈ D(V,h)` such that `ρ_{∞,a}(z(V,h)) = L^*(V_a,h)` for all embeddings `a: E ↪ C`; integral compact determinant generation at every `λ | p`.

### Bare operator (Stage A → B)
**A:** Artin representation `V` over number field with coefficient field `E`; integer `h`.
**B:** Canonical vector `z(V,h)` in determinant space; evaluations at all embeddings give signed leading coefficients `L^*(V_a,h)`; integral orientation realizes these in compactly supported Galois cohomology.

### Core targets found
- **QUARTIC-L** (line 234): Signed leading terms of Artin L-functions as evaluations of one vector: L-function finite shadow.
- **FRANK-OBS** (line 234): Integral determinant bases at each prime: finite-rank lattice obstruction.

### Transfer potential: `PARTIAL_BRIDGE`
**Anchor:** `F0-math0/Motives` (Artin L-functions, determinants), `F0-def/PlaceLattices` (integral lattices).

---

# PART XV.B: Periods and signed leading terms of algebraic Hecke L-functions

- **File:** `XV.B/paper.tex`
- **Title (line 165):** `Periods and signed leading terms of algebraic Hecke \(L\)-functions`
- **Main theorem (line 257, `thm:periods`):** "Individual leading terms": unique `E`-basis `z_V` of `D_E(V)` such that `e_σ(z_V) = L_σ^*(V,0)` for all `σ: E ↪ C`.

### Bare operator (Stage A → B)
**A:** Pure potentially abelian coefficient `V` over `K` with coefficients in `E`; integer `j`.
**B:** Canonical basis vector `z_V`; evaluations give leading terms `L_σ^*(V,j)` at every complex embedding; integral orientation fixed by Artin representations.

### Core targets found
- **QUARTIC-L** (line 257): Leading terms of Hecke L-functions as period evaluations: L-function finite shadow.

### Transfer potential: `PARTIAL_BRIDGE`
**Anchor:** `F0-math0/Motives` (periods, Hecke L-functions).

---

# PART XVI: Abel-Jacobi images and the support of Selmer classes

- **File:** `XVI/paper.tex`
- **Title (line 155):** `Abel--Jacobi images and the support of Selmer classes`
- **Main theorem (line 225, `thm:support`):** "Support on X_E": for sufficiently large `p`, each discrete Selmer class in degree `2m-1` and twist `m` has absolute representative supported in codimension `≥ m-1`; support in codimension `≥ m` singles out Abel-Jacobi image.

### Bare operator (Stage A → B)
**A:** Smooth projective variety `X/K`; discrete Selmer class in degree `2m-1`, twist `m`.
**B:** Absolute representative on `X_E` supported in codimension `≥ m-1`; codimension `≥ m` iff in `Q_p`-span of Abel-Jacobi classes; short exact sequence `0 → R_E/A_E → S_1/S_0 → Sha(E,T) → 0`.

### Core targets found
- **FRANK-OBS** (line 225): Support codimension bound `≥ m-1` vs `≥ m`: finite-rank obstruction distinguishing Selmer classes from Abel-Jacobi images.
- **TR-DUAL** (line 225): Short exact sequence relating Selmer quotient to Sha: duality structure.

### Transfer potential: `PARTIAL_BRIDGE`
**Anchor:** `F0-math0/Motives` (higher Chow groups, Abel-Jacobi), `F0-math0/Shtuka` (support conditions).

---

# PART XVI.A: The least higher Chow degree of an extension

- **File:** `XVI.A/paper.tex`
- **Title (line 163):** `The least higher Chow degree of an extension`
- **Main theorem (line 226, `thm:minimum`):** "Least degree": determines minimal higher Chow degree of a cycle whose Abel-Jacobi class pushes out to a given extension; "It is d-1 if the smallest supporting subobject has lowest weight -d."

### Bare operator (Stage A → B)
**A:** Nonzero extension of unit by coefficient of strictly negative weights; supporting subobject with lowest weight `-d`.
**B:** Least higher Chow degree `r = d-1`; simultaneous minima attainable by one smooth rational affine cubic.

### Core targets found
- **TC-LB** (line 226): Least degree formula `r = d-1`: arithmetic complexity lower bound for cycle degree.
- **FRANK-OBS** (line 226): "All three minima can differ for a single class": finite-rank obstruction.

### Transfer potential: `HIGH_EXACT_SHADOW`
**Anchor:** `F0-math0/Motives` (higher Chow groups, extensions).
**Finite shadow:** Filtered vector space with weight grading; compute minimal degree `d-1` from lowest weight; verify on toy extension.

---

# PART XVI.B: Galois density at one prime and extensions by positive twists

- **File:** `XVI.B/paper.tex`
- **Title (line 169):** `Galois density at one prime and extensions by positive twists`
- **Main theorem (line 249):** "For simultaneous realizations of algebraic pairs over a number field, the global Galois image in any one ℓ-adic realization is Zariski dense in the Betti tensor group over Q_ℓ."
- **Key theorem (line 507):** "One prime detects the simultaneous group."

### Bare operator (Stage A → B)
**A:** Algebraic pairs over number field; `ℓ`-adic realization at one prime `ℓ`.
**B:** Zariski density of global Galois image in Betti tensor group; all geometric extensions of unit by positive twists come by extension of scalars from one rational space.

### Core targets found
- **SHTUKA-FR** (line 249): Galois density at one prime: Frobenius transport detecting full group.
- **FRANK-OBS** (line 507): One prime detects the simultaneous group: finite-rank sufficiency.

### Transfer potential: `PARTIAL_BRIDGE`
**Anchor:** `F0-math0/Motives` (Galois representations, tensor groups), `F0-math0/Shtuka` (density at one prime).

---

# PART XVI.C: Surjectivity of the higher regulator on products of elliptic curves over the rationals

- **File:** `XVI.C/paper.tex`
- **Title (line 169):** `Surjectivity of the higher regulator on products of elliptic curves over the rationals`
- **Main theorem (line 233, `payoff:surface`):** "One surface for every class": regulator from `CH^2(X,1) ⊗ Q_ℓ` to `H^1_g(Q, H^2(X_Q̄, Q_ℓ)(2))` is surjective for `X = E × E'` product of elliptic curves over `Q`.

### Bare operator (Stage A → B)
**A:** Product `X = E × E'` of elliptic curves over `Q`; higher Chow group `CH^2(X,1)`.
**B:** Regulator map to `H^1_g(Q, H^2(X)(2))` is surjective for every prime `ℓ`; Abel-Jacobi classes realize every extension of unit by `H_1(E) ⊗ H_1(E')`.

### Core targets found
- **TR-DUAL** (line 233): Regulator surjectivity: duality between higher Chow and Galois cohomology.
- **QUARTIC-L** (line 233): `H^1_g` Selmer condition in regulator target: Bloch-Kato finite shadow.

### Transfer potential: `PARTIAL_BRIDGE`
**Anchor:** `F0-math0/Motives` (higher regulators, elliptic curves).

---

# PART XVI.D: Geometric origin of iterated elliptic extensions

- **File:** `XVI.D/paper.tex`
- **Title (line 169):** `Geometric origin of iterated elliptic extensions`
- **Main theorem (line 213, `intro:planes`):** "Iterated elliptic extensions": realize `V` (with simple constituents Tate twists of elliptic curve homologies) by subquotient of rational system generated by cohomologies of algebraic pairs and Tate twists.

### Bare operator (Stage A → B)
**A:** Continuous `L`-representation `V` of `G_Q`, unramified outside finitely many primes, de Rham at `ℓ`; simple constituents are Tate twists of `H_1` of elliptic curves.
**B:** Realization of `V` as subquotient of rational system from algebraic pairs; criterion for when untwisted homology/cohomology suffices.

### Core targets found
- **SHTUKA-FR** (line 213): Geometric origin via Tate twists of elliptic homologies: Frobenius transport through Tate twists.
- **FRANK-OBS** (line 213): "Determine exactly when untwisted homology or cohomology suffices": finite-rank obstruction.

### Transfer potential: `PARTIAL_BRIDGE`
**Anchor:** `F0-math0/Motives` (Tate twists, elliptic curves), `F0-math0/Shtuka` (geometric origin).

---

# PART XVII: The Fontaine-Mazur conjecture in Hodge-Tate weights zero and one

- **File:** `XVII/paper.tex`
- **Title (line 169):** `The Fontaine--Mazur conjecture in Hodge--Tate weights zero and one`
- **Main theorem (line 211, `intro:tate`):** "Tate modules over the given field": "Suppose V is irreducible and geometric and `⋃_τ HT_τ(V) = {0,1}`. There is an abelian variety A, simple over F, for which V is a direct summand of `V_ℓA ⊗_{Q_ℓ} k` as a representation of G_F. All such simple varieties are isogenous over F."

### Bare operator (Stage A → B)
**A:** Irreducible geometric `ℓ`-adic representation `V` of `G_F` with Hodge-Tate weights `{0,1}`.
**B:** Simple abelian variety `A/F` unique up to isogeny; `V` is direct summand of rational Tate module `V_ℓA ⊗ k`.

### Core targets found
- **SHTUKA-FR** (line 211): Hodge-Tate weights `{0,1}` force abelian variety origin: height-vs-shortness bound via weight condition.
- **FRANK-OBS** (line 211): Uniqueness up to isogeny: finite-rank obstruction via Faltings homomorphism theorem.
- **TC-LB** (line 211): Weight condition `{0,1}` as complexity bound on representation.

### Transfer potential: `HIGH_EXACT_SHADOW`
**Anchor:** `F0-math0/Motives` (Fontaine-Mazur, abelian varieties, Tate modules), `F0-math0/Shtuka` (Hodge-Tate weights).
**Finite shadow:** 2-dim representation of finite group with Hodge-Tate weights `{0,1}`; verify it comes from toy "abelian variety"; check isogeny uniqueness on small example.

---

# PART XVIII: Arithmetic spectral flow and the heights of rational points

- **File:** `XVIII/paper.tex`
- **Title (line 169):** `Arithmetic spectral flow and the heights of rational points`
- **Main theorem (line 219, `intro:point`):** "The point and the branches of the zero": "There is an endomorphism `D_1` of E defined over R, skew for S, with simple eigenvalues `λ_1,…,λ_r`. The Euler factors of J can be varied at good primes so that the zeros of L(u,s) near the origin are exactly `s_j(u) = u·λ_j`. … `Σ_{j=1}^r ‖P_j‖^2 = 2 ĥ_[0](P)`. For every nontorsion P, each term is strictly positive."

### Bare operator (Stage A → B)
**A:** Elliptic curve `E/Q` of rank `r` without CM; endomorphism `D_1` skew for polarization `S` with simple eigenvalues `λ_j`.
**B:** Spectral flow: vary Euler factors at good primes; zeros of `L(u,s)` move as `s_j(u) = u·λ_j`; Kummer class of point `P` decomposes into `r` orthogonal branch components `P_j`; `Σ ‖P_j‖^2 = 2·ĥ(P)` (canonical height).

### Core targets found
- **TR-DUAL** (line 219): **Spectral-flow identity**: `Σ ‖P_j‖^2 = 2ĥ(P)` linking spectral decomposition to canonical height; zeros move as `s_j(u) = u·λ_j`.
- **QUARTIC-L** (line 219): Zeros of L-function near origin controlled by eigenvalues of `D_1`: Hilbert-Pólya finite shadow.
- **SHTUKA-FR** (line 219): "Euler factors of J can be varied at good primes": Frobenius transport via Euler factor variation.
- **TC-LB** (line 219): "For r ≥ 3 the share on any one branch determines the rational line of the point": complexity lower bound.

### Transfer potential: `HIGH_EXACT_SHADOW`
**Anchor:** `F0-phys0` (spectral flow, self-adjoint/skew operators), `F0-math0/s_12` (L-function zeros, heights), `F0-math0/Motives` (elliptic curves, canonical height).
**Finite shadow:** Finite-dim real vector space `E` with skew-symmetric `D_1` and positive-definite `S`; compute eigenvalues `λ_j` exactly; verify `Σ ‖P_j‖^2 = 2ĥ(P)` on toy height pairing; verify spectral flow `s_j(u) = u·λ_j` on finite-dim operator pencil.

---

# PART XIX: Nonlinear Poisson summation and transfer on automorphic forms

- **File:** `XIX/paper.tex`
- **Title (line 169):** `Nonlinear Poisson summation and transfer on automorphic forms`
- **Main theorem (line 283, `intro:poisson`):** "Nonlinear Poisson summation": "`P_V(f) := Σ_{x∈Ḡ_V(F)} e_x^V(f) = Σ_{y∈Ḡ_{V^∨}(F)} e_y^{V^∨}(F_{V,ψ} f)`." (Braverman-Kazhdan Poisson summation.)
- **Key theorem (line 360, `intro:transfer`):** "Transfer on one form": construct transfer operators to split general linear groups.

### Bare operator (Stage A → B)
**A:** Positively graded data `V` on products of general linear groups; test function `f ∈ S(V)`; Fourier transform `F_{V,ψ}`.
**B:** Poisson summation `Σ_x e_x^V(f) = Σ_y e_y^{V^∨}(F f)`; transfer operators to split GL_n; entire target standard module from one nonzero smooth vector.

### Core targets found
- **TR-DUAL** (line 283): Poisson summation `P_V(f) = P_{V^∨}(F f)`: trace-duality / spectral-flow identity between `V` and `V^∨` sides.
- **QUARTIC-L** (line 283): "At zero the evaluation is `γ_E - log(4π) + log c`": special value shadow.

### Transfer potential: `PARTIAL_BRIDGE`
**Anchor:** `F0-math0/s_12` (Poisson summation, spectral identities), `F0-def/AdelicModel` (adelic test functions).
**Finite shadow:** Finite abelian group `G` with Poisson summation `Σ_{x∈G} f(x) = (1/|G|) Σ_{χ∈Ĝ} f̂(χ)`; verify on toy finite group.

---

# PART XX: All cuspidal L-functions of bounded rank in one quartic point count

- **File:** `XX/paper.tex`
- **Title (line 171):** `All cuspidal \(L\)-functions of bounded rank in one quartic point count`
- **Main theorem (line 206, `intro:count`):** "Cuspidal zeros from an unweighted count": "For each integer N ≥ 1 there is a smooth quartic hypersurface S over Z, isomorphic over Z to affine space, and there are integers D > 0, b ≥ 2 with the following property. Count all positive integral points of S with height H(z) = max_i z_i. Then the shifted height zeta function `Z_S(D+s) = Σ_{z∈S(Z)_{>0}} H(z)^{-D-s}` continues meromorphically to Re s > 1/2. … For each zero `1/2+iy` of the completed standard function of π_j, include the two poles `1/2 + 1/(4j) + i(y+1)` and `1/2 + 1/(4j) - i(y+1)`."
- **Key theorem (line 546, `graph:count`):** "An integral quartic graph": `Z_S(D+s) = ζ(s-b) + Σ_{m≥1} c_m m^{-s} + E(s)` with `E` holomorphic on `Re s > 1-A`.

### Bare operator (Stage A → B)
**A:** Smooth quartic hypersurface `S/Z` (isomorphic to affine space over `Z`); height function `H(z) = max_i z_i` on positive integral points.
**B:** Height zeta function `Z_S(D+s)`; poles at `1/2 ± 1/(4j) ± i(y+1)` encode zeros `1/2+iy` of all cuspidal L-functions of rank `≤ N`; pole lines determine representations and zero multiplicities.

### Core targets found
- **QUARTIC-L** (line 206): **CRITICAL CORE TARGET**: quartic hypersurface point count encodes ALL cuspidal L-function zeros of bounded rank; explicit pole formula `1/2 + 1/(4j) ± i(y+1)`; "The line Re s = 1/2 is a natural boundary."
- **TC-LB** (line 206): Point count `Z_S(D+s)` as arithmetic complexity measure; pole positions give lower bounds on zero locations.
- **TR-DUAL** (line 546): Decomposition `Z_S(D+s) = ζ(s-b) + Σ c_m m^{-s} + E(s)`: trace-duality between point count and L-functions.

### Transfer potential: `HIGH_EXACT_SHADOW`
**Anchor:** `F0-math0/s_12` (L-function zeros, height zeta functions), `F0-def/PlaceLattices` (integral points on varieties).
**Finite shadow:** Toy quartic surface; enumerate positive integral points up to height `H`; compute `Z_S(D+s)` as finite Dirichlet series with `Fraction` exponents; verify pole structure matches toy "L-function" zeros; verify the `1/(4j)` shift formula on finite analog.

---

# PART XXI: Ramanujan for reductive groups

- **File:** `XXI/paper.tex`
- **Title (line 173):** `Ramanujan for reductive groups`
- **Main theorem (line 229, `intro:spherical`):** "One spherical place": "The following are equivalent: (1) At some spherical v, q_v is not an eigenvalue of Ad(s_v) on Lie D. (2) At some spherical v, π_v is tempered. (3) At every spherical v, π_v is tempered."

### Bare operator (Stage A → B)
**A:** Irreducible unitary automorphic representation `π` of connected reductive group, weakly contained in automorphic `L^2`; Satake parameter `s_v` at spherical place `v`.
**B:** Temperedness criterion: `q_v` not an eigenvalue of `Ad(s_v)` on `Lie D` iff `π_v` tempered; one-place test suffices for all places; Satake eigenvalue moduli `q_v^b` on grade `b`.

### Core targets found
- **TC-LB** (line 229): Temperedness bound: Satake eigenvalues have modulus `≤ q_v^{1/2}` (Ramanujan bound); "On the space of grade b every Satake eigenvalue has modulus q_v^b."
- **TR-DUAL** (line 229): One-place temperedness implies all-place: spectral propagation identity.

### Transfer potential: `HIGH_EXACT_SHADOW`
**Anchor:** `F0-math0/s_12` (Satake parameters, Ramanujan bounds), `F0-def/AdelicModel` (reductive groups).
**Finite shadow:** Finite-dim representation of reductive group over finite field; compute Satake matrix; verify eigenvalue modulus bound `|λ| ≤ √q`; verify one-place-implies-all on toy Satake parameters.

---

# PART XXII: Strict transfer and the arithmetic multiplicity formula

- **File:** `XXII/paper.tex`
- **Title (line 174):** `Strict transfer and the arithmetic multiplicity formula`
- **Main theorem (line 227, `intro:strict`):** "Strict transfer": for every finite extension `E/F`, strict transfer of automorphic subquotients under admissible L-homomorphisms to quasi-split groups of types A-D and G_2.
- **Key theorem (line 320, `intro:count`):** "Individual multiplicity": "`m_disc(π) = Σ_{[p]∈I(T,ω)} (1/|S^+(p)|) Σ_{s∈S^+(p)} ε_p(s) w(p,s) tr(s | M_p(π))`." Classical/G_2 case: `m_disc(π) = Σ dim Hom_{S^+(p)}(ε_p, M_p(π))`.

### Bare operator (Stage A → B)
**A:** Automorphic subquotient `π`; admissible L-homomorphism `f`; local Langlands parameters at all places.
**B:** Strict transfer realizing prescribed local parameters; discrete multiplicity formula `m_disc(π)` as weighted sum of traces `tr(s | M_p(π))` over packet indices.

### Core targets found
- **TC-LB** (line 320): Multiplicity formula `m_disc(π) = Σ (1/|S^+(p)|) Σ ε_p(s) w(p,s) tr(s|M_p(π))`: arithmetic complexity formula for discrete multiplicity.
- **TR-DUAL** (line 320): Trace formula `tr(s | M_p(π))`: spectral trace identity.
- **FRANK-OBS** (line 227): Strict transfer with full local parameters: finite-rank obstruction to lifting.

### Transfer potential: `PARTIAL_BRIDGE`
**Anchor:** `F0-math0/s_12` (multiplicity formulas, trace formulas), `F0-def/AdelicModel` (L-groups, transfer).

---

# PART XXIII: Universal cuspidal transfer and sharp base change

- **File:** `XXIII/paper.tex`
- **Title (line 174):** `Universal cuspidal transfer and sharp base change`
- **Main theorem (line 249, `intro:criterion`):** "Universal cuspidal transfer": characterizes L-homomorphisms into classical-type groups that transfer every cuspidal representation to a cuspidal representation with full local parameters over every finite extension; 5 explicit conditions including degree-of-normal-closure coprimality table.

### Bare operator (Stage A → B)
**A:** L-homomorphism `f` from `H` to `G` (classical type); cuspidal representation of `H_E` over extension `E/F`.
**B:** Strict cuspidal lift to `G_E` preserving full local parameters; criterion involves: relative compactness, surjectivity on simple factors, degree coprimality (table: `A_{n-1}` trivial → `n`, nontrivial → `2n`; `B,C,D` → `2`; `D_4` triality → `6`), Tits index matching, parity condition for `D_n` odd.

### Core targets found
- **FRANK-OBS** (line 249): 5-condition criterion for universal cuspidal transfer: finite-rank obstruction table.
- **TC-LB** (line 336): Weighted lower bound for cuspidal multiplicity after base change: arithmetic complexity bound.
- **TR-DUAL** (line 249): Local parameters preserved under transfer: duality of source/target.

### Transfer potential: `PARTIAL_BRIDGE`
**Anchor:** `F0-def/AdelicModel` (L-groups, base change), `F0-math0/s_12` (multiplicity bounds).

---

# PART XXIV: Strict transfer reduced to two tests for split E₈

- **File:** `XXIV/paper.tex`
- **Title (line 175):** `Strict transfer reduced to two tests for split \(E_8\)`
- **Main theorem (line 219, `intro:main`):** "Strict transfer for every k,A,B,f,π is equivalent to the conjunction of two assertions: (A) Embeddings: For split simple B of type E_8, strict transfer holds for every bounded admissible embedding f. (B) Base change: For A split simple of type E_8, for every finite nonnormal extension F/k with no strict intermediate field, there is one irreducible automorphic subquotient σ on A(A_F) with `φ_{σ_w} ~_Â φ_{π_v}|_{W'_w}` for every prolongation w of every place v."

### Bare operator (Stage A → B)
**A:** General strict transfer problem for quasi-split groups over number fields.
**B:** Reduction to two E_8 tests: (A) bounded admissible embeddings of L-groups; (B) base change along primitive nonnormal extensions. Both need only be tested on globally generic, everywhere tempered cuspidal representations.

### Core targets found
- **FRANK-OBS** (line 219): Reduction of universal transfer to two E_8 tests: finite-rank obstruction concentration.
- **TC-LB** (line 219): "The rank of Â, including its center, is at most eight": explicit rank bound.

### Transfer potential: `PARTIAL_BRIDGE`
**Anchor:** `F0-def/AdelicModel` (E_8, L-groups), `F0-math0/s_12` (transfer obstructions).

---

# PART XXV: Integral packets in the p-adic local Langlands correspondence

- **File:** `XXV/paper.tex`
- **Title (line 182):** `Integral packets in the \(p\)-adic local Langlands correspondence`
- **Main theorem (line 265, `intro:smooth`):** "Smooth comparison": fully faithful derived transform of smooth p-power torsion representations of a marked inner form over a p-adic field.
- **Key theorem (line 414, `intro:packet`):** "Recovery and lifting": coherent sheaf and endomorphism order describe integral packets; torsion in ordinary fibers controls lifting of packet functionals.

### Bare operator (Stage A → B)
**A:** Smooth `p`-power torsion representation of marked inner form over `p`-adic field; residual profile.
**B:** Coherent sheaf on parameter stack with endomorphism order; integral packets described by sheaf cohomology; torsion controls lifting; locally analytic transform fully faithful on identified quotient.

### Core targets found
- **FRANK-OBS** (line 414): "Torsion in the ordinary fibers of the sheaf controls the lifting of packet functionals": finite-rank/lattice obstruction via torsion.
- **TC-LB** (line 466): Packet order as complexity measure.

### Transfer potential: `INF_DIM_OBSTRUCTED`
**Anchor:** `F0-def/PlaceLattices` (integral packets, torsion), `F0-def/AdelicModel` (p-adic LLC).

---

# PART XXVI: Integral Hecke actions and reciprocity over number fields

- **File:** `XXVI/paper.tex`
- **Title (line 172):** `Integral Hecke actions and reciprocity over number fields`
- **Main theorem (line 319):** "All residual tests for a character": describe integral cochains of arithmetic quotients of GL_n with Hecke operators and boundary maps in terms of Galois parameters.
- **Key theorem (line 5835, `joint:simple`):** "The first degree at a prescribed level": for absolutely irreducible balanced parameter mod p, determine first Hecke eigenspace at any prescribed level.

### Bare operator (Stage A → B)
**A:** Arithmetic quotient of GL_n over number field; integral cochains with Hecke operators; absolutely irreducible balanced parameter mod p.
**B:** First Hecke eigenspace at prescribed level; every system of eigenvalues of commuting Hecke operators in higher degrees already occurs in that eigenspace; recovery of absolute Galois group from cochains + wild inertia operators.

### Core targets found
- **FRANK-OBS** (line 5835): First Hecke eigenspace determines all higher-degree eigenvalue systems: finite-rank sufficiency/obstruction.
- **SHTUKA-FR** (line 9443): Recovery of Galois group from Hecke cochains + wild inertia: Frobenius transport inverse problem.
- **TC-LB** (line 319): Integral relation modules: arithmetic complexity of Hecke actions.

### Transfer potential: `PARTIAL_BRIDGE`
**Anchor:** `F0-def/PlaceLattices` (integral Hecke modules), `F0-math0/Shtuka` (Galois recovery from Hecke actions).

---

# PART XXVI.A: Multiplicity weights for exceptional groups and transfer to split F₄

- **File:** `XXVI.A/paper.tex`
- **Title (line 175):** `Multiplicity weights for exceptional groups and transfer to split \(F_4\)`
- **Main theorem (line 278):** "The ordinary Weil weight in type F_4": for regular root-integral elliptic Weil parameters of bounded image, the ordinary multiplicity weight in type F_4 is one; same for E_6, E_7, E_8 under explicit integral Hecke identities.

### Bare operator (Stage A → B)
**A:** Regular root-integral elliptic Weil parameter of bounded image; exceptional group type F_4 (or E_6, E_7, E_8).
**B:** Ordinary multiplicity weight = 1; integral Hecke identities; transfer criterion for split F_4 with signed Euler rank comparison at prime 2 only under specified Zariski closure conditions.

### Core targets found
- **TC-LB** (line 278): Multiplicity weight = 1: exact arithmetic complexity value for exceptional groups.
- **FRANK-OBS** (line 5680): Transfer criterion with "separate comparison of signed Euler ranks at the prime 2 only if…": finite-rank obstruction at prime 2.
- **TR-DUAL** (line 278): Integral Hecke identities: spectral identities for exceptional groups.

### Transfer potential: `PARTIAL_BRIDGE`
**Anchor:** `F0-math0/s_12` (multiplicity weights, exceptional groups), `F0-def/AdelicModel` (F_4, E_8).

---

# PART XXVII: Local packets and the dimensions of ordered eigenvarieties

- **File:** `XXVII/paper.tex`
- **Title (line 172):** `Local packets and the dimensions of ordered eigenvarieties`
- **Main theorem (line 669, `pkt:comparison`):** "Ordinary comparison on the chosen block": derived isomorphism `C_{S,s} ≃ RHom_{X_S}(⊗^L Res_v^* P_v^#, W)` over `O/ϖ^s`.
- **Key theorem (line 742, `pkt:main`):** "Completed degrees and packet jets": determine action of group at p on lowest-degree Hecke eigenspace; Hansen's dimension formula for every branch.

### Bare operator (Stage A → B)
**A:** GL_n over number field; absolutely irreducible p-adic Galois representation; completed cohomology.
**B:** Action of group at p on lowest-degree Hecke eigenspace; ordered characters at finite slope; Hansen's dimension formula for eigenvariety branches.

### Core targets found
- **FRANK-OBS** (line 742): Lowest-degree Hecke eigenspace determines ordered characters: finite-rank obstruction.
- **TC-LB** (line 742): Hansen's dimension formula: arithmetic complexity bound on eigenvariety dimensions.
- **TR-DUAL** (line 669): Derived RHom pairing: spectral duality on parameter stack.

### Transfer potential: `INF_DIM_OBSTRUCTED`
**Anchor:** `F0-def/AdelicModel` (eigenvarieties, p-adic families), `F0-def/PlaceLattices` (integral packets).

---

# PART XXVIII: Hecke actions on Shimura towers and their integral cohomology

- **File:** `XXVIII/paper.tex`
- **Title (line 174):** `Hecke actions on Shimura towers and their integral cohomology`
- **Main theorem (line 1342, `test:level`):** "Testing a comparison": `RΓ_c(Y_{J,Ē}, V_{M^∨})[m](m) ≃ RHom_C(ΨP_{J,M}, N)` intertwining entire associative algebra `REnd_L(P_{J,M})`.
- **Key theorem (line 5870, `pr:main`):** "Generic rank from definite tests": obstruction to lifting derived endomorphism algebra on Hilbert modular surface.

### Bare operator (Stage A → B)
**A:** Pure Shimura datum; prime p; compactly supported cochains mod p; neat level varying at finite set of primes.
**B:** Pairing on stack of Galois parameters computes cochains; Galois and derived Hecke actions; obstruction: mod-p Hecke system outside middle degree or on integral torsion forces proper parabolic normalization; E_7^sc weight-one multiplicity; Hilbert modular surface lifting obstruction.

### Core targets found
- **FRANK-OBS** (line 5870): "On a Hilbert modular surface we exhibit an obstruction to lifting the derived endomorphism algebra to any bounded-below local realization with Galois support": finite-rank/lattice obstruction.
- **TC-LB** (line 5870): "bounded ordinary parameters in E_7^sc(C) with Zariski-dense image and principal infinitesimal character have weight one in the discrete multiplicity formula": exact multiplicity weight.
- **SHTUKA-FR** (line 4396): Galois parameters on stack compute Hecke actions: Frobenius transport via Galois stack.

### Transfer potential: `PARTIAL_BRIDGE`
**Anchor:** `F0-def/PlaceLattices` (integral cohomology, Shimura towers), `F0-math0/Shtuka` (Galois parameters).

---

# PART XXIX: Periods, special values, and the choice of arithmetic tensor curve

- **File:** `XXIX/paper.tex`
- **Title (line 175):** `Periods, special values, and the choice of arithmetic tensor curve`
- **Main theorem (line 376, `intro:shared`):** "Periods shared across prices": for any family of admissible prices, one rational tensor comparison preserves entire period matrices and Galois actions at every place on systems supplying asymptotically all independent mixed period coordinates; "at step d, at least a fraction `1-O(d^{-3})` of the mixed coordinates can be taken from systems of geometric origin."
- **Key theorem (line 689, `intro:periods`):** "Higher periods": Euler's constant and log(2π) are algebraically independent over the field of all mixed periods; Euler's constant is not a period (Kontsevich-Zagier conjecture).

### Bare operator (Stage A → B)
**A:** Family of admissible tensor prices; mixed period coordinates on systems of geometric origin.
**B:** Rational tensor comparison preserving period matrices and Galois actions; growth criterion `1-O(d^{-3})` for agreement; algebraic independence of `γ_E` and `log(2π)` over period field; signed central values force p-adic L-function coefficients.

### Core targets found
- **QUARTIC-L** (line 564): Signed central values on rank-zero summands force higher logarithmic coefficients of p-adic Artin L-functions: L-function finite shadow.
- **TC-LB** (line 376): Growth criterion `1-O(d^{-3})`: arithmetic complexity bound on period coordinate agreement.
- **TR-DUAL** (line 376): Period matrix preservation under tensor comparison: duality of period structures.
- **FRANK-OBS** (line 689): Euler's constant not a period: obstruction to period representation.

### Transfer potential: `HIGH_EXACT_SHADOW`
**Anchor:** `F0-math0/Motives` (periods, Kontsevich-Zagier), `F0-math0/s_12` (p-adic L-functions, special values).
**Finite shadow:** Toy period matrix (finite-dim integral matrix); verify comparison preserves determinant (period); compute `1-O(d^{-3})` fraction on finite exhaustion.

---

# GUIDE: The arithmetic tensor curve: A guide to Papers I-XXIX

- **File:** `guide/guide.tex`
- **Title (line 72):** `The arithmetic tensor curve. A guide to Papers I-XXIX`
- **Content:** Expository guide tracing the construction through reciprocity and its local/integral forms. Key sections: Overview (line 88), function field analogy (line 270), elliptic families (line 314), height pairing (line 341), counting forms (line 392), local parameters and divisor (line 504), Frobenius convention (line 607), cusp forms to Langlands parameters (line 720), weight-monodromy (line 991), mixed weights (line 1149), nonabelian Hodge (line 1190), Deninger height pairing (line 1254), one point in multiple zero (line 1327), cuspidal L-functions from one point count (line 1750), strict transfer (line 1838).

### Bare operator (Stage A → B)
**A:** Function-field curve `C/F_q` with Frobenius `Fr` on geometric points; closed point of degree `f` gives orbit of length `f·log q`.
**B:** Arithmetic tensor curve `C_F` for number field `F`; prime `v` of norm `q_v` gives closed orbit of period `log q_v`; time flow `R`-action; harmonic forms give L-function zeros.

### Core targets found
- **SHTUKA-FR** (line 88, 270): Function-field analogy: Frobenius transport from geometry to arithmetic.
- **QUARTIC-L** (line 1750): Summary of Paper XX quartic point count encoding all cuspidal L-functions.
- **TR-DUAL** (line 1254): Deninger's proposal and height pairing: spectral-height duality.

### Transfer potential: `HIGH_EXACT_SHADOW`
**Anchor:** All of `F0-def`, `F0-math0`, `F0-phys0`: the guide is the master reference.
**Finite shadow:** The function-field analogy itself is a finite shadow: `C/F_q` with `q`-power Frobenius; orbit lengths `f·log q`; zeta function `Z(C,s) = Π_v (1-q_v^{-s})^{-1}`.

---

# Top 5 Open Operator Frontiers

Ranked by finite-shadow extractability, novelty of operator, and connection to existing `Foundation-0` work:

## 1. PART XX: Quartic point count encoding all cuspidal L-functions (`HIGH_EXACT_SHADOW`)
**Why:** The most concrete, finite, combinatorial core target in the entire family. A smooth quartic hypersurface `S/Z` whose positive integral point count `Z_S(D+s)` has poles at `1/2 + 1/(4j) ± i(y+1)` encoding ALL zeros of ALL cuspidal L-functions of rank `≤ N`. This is a direct arithmetic-complexity lower bound: point-counting on a quartic is `#P`-hard in general, yet the pole structure is rigidly determined by L-function zeros. **Finite shadow:** enumerate points on a toy quartic, compute height zeta function exactly with `Fraction`, verify pole formula. **Anchor:** `F0-math0/s_12`, `F0-def/PlaceLattices`.

## 2. PART XVIII: Arithmetic spectral flow and height decomposition (`HIGH_EXACT_SHADOW`)
**Why:** Clean finite-dimensional linear algebra: skew endomorphism `D_1` with simple eigenvalues `λ_j`; spectral flow `s_j(u) = u·λ_j`; orthogonal decomposition `Σ ‖P_j‖^2 = 2ĥ(P)`. This is a trace-duality / spectral-flow identity that maps directly onto `F0-phys0` (spectral operators) and `F0-math0/s_12` (heights, L-zeros). **Finite shadow:** finite-dim skew-symmetric matrix, exact eigenvalue computation with `Fraction`, verify height-sum identity. **Anchor:** `F0-phys0`, `F0-math0/s_12`.

## 3. PART VII.A: Lattice modifications and section spaces (`HIGH_EXACT_SHADOW`)
**Why:** Direct match to `F0-def/PlaceLattices`. Elementary shrinking step `pM ⊂ N ⊂ M` with `M/N` a line; chains record complete flags in `M/pM`; limiting normalized rank `(σ/d!)∫ L_A^d`; product surjectivity `E_B ⊗ E_C → E_A`. This is a finite-rank/lattice-modification obstruction with Smith-normal-form structure. **Finite shadow:** enumerate lattices between `pM` and `M`, compute Smith normal forms, verify flag variety `P^{n-1}(F_p)` structure, compute intersection numbers. **Anchor:** `F0-def/PlaceLattices`, `F0-math0/Shtuka`.

## 4. PART V: Frobenius semisimplicity + integrality bounds (`HIGH_EXACT_SHADOW`)
**Why:** Sharp, exact, finite-dimensional statements: Frobenius acts semisimply; eigenvalues `λ` satisfy `Q_g^{-a}λ` and `Q_g^b/λ` are algebraic integers; monodromy grade bound `|j| ≤ min{w-2a, 2b-w}`. These are arithmetic tensor complexity lower bounds with direct finite shadows. **Finite shadow:** finite-dim Weil-Deligne representation over `F_q`; compute Frobenius eigenvalues exactly; verify integrality via minimal polynomials over `Z`; verify grade bound on monodromy operator. **Anchor:** `F0-math0/Shtuka`, `F0-math0/Motives`.

## 5. PART XII/XIII: Bloch-Kato central order formula (`HIGH_EXACT_SHADOW`)
**Why:** The equality `dim H^1_f(F,D) = ord_{z=0} L_fin(D,z)` (Paper XII) and `ord_{s=0} L^S(X^!,s) = dim H^1_{g,S}(F,X) - dim X^{Γ_F}` (Paper XIII) are the central L-function finite shadows of the entire series. Direct connection to `F0-math0/Motives` (Selmer groups) and `F0-math0/s_12` (L-function orders). **Finite shadow:** finite group `G` with representation `D`; compute group cohomology `H^1` exactly; compute order of vanishing of finite Euler product; verify equality on toy model (e.g., cyclotomic character). **Anchor:** `F0-math0/Motives`, `F0-math0/s_12`, `F0-math0/Shtuka`.

---

## Honorable mentions (strong `PARTIAL_BRIDGE` candidates)

- **Part I** (`thm:energy`): Spectral formula `h_w(P) = (w-μ)ν + E(F_P)` with symmetry `m_ρ̄(-t) = m_ρ(t)`: Strassen tensor spectrum + spectral symmetry.
- **Part IV** (`reflection:wave`): Full trace formula: explicit formula relating archimedean integral to finite-place sum.
- **Part XIV** (`thm:reg`): Cup product recovers height pairing `deg⟨Rx⌣Ry⟩ = i·h_F(x,y)`: Neron-Tate via harmonic forms.
- **Part XXI** (`intro:spherical`): One-place temperedness implies all-place: Ramanujan propagation.
- **Part XVII** (`intro:tate`): Hodge-Tate weights `{0,1}` force abelian variety origin: Fontaine-Mazur finite shadow.

---

*End of index. 40 manuscripts enumerated (29 numbered + 10 lettered + 1 guide).*
