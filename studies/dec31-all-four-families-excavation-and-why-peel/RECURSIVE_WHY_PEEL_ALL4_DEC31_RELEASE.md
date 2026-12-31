# What the four December 31 families actually share

Companions are `DEC31_FAMILIES_389_390_391_EXCAVATION.md` for statement scope, `verify_dec31_cross_family_operators.py` for the exact examples and `DEC31_GOLD_VEINS_AND_UNLOCKS.md` for follow-up questions. Line numbers refer to the staged `openai/math` edition at `a2bbc6fd`. For 388, 390 and 391 the numbered volume's `main.tex` is in `build/`. For 389 use the paper or guide directory. For 391 the order is thresholds, symplectic approximation, tidal observation, computation, semiclassical escape.

## 1. Scope and verdicts

The three dynamics families reach different conclusions. A scalar predictor in 388 is an exact specialisation of the full-history schematic controller in 390 on consistent, noiseless histories. The Newton potential occurs in both 388 and 391. The finite permutation in 391 retains distinctions that an ideal reset erases. Family 389 shares some linear algebra with these systems, including an exact comparison of what Hankel measurements lose. None of these identities transfers an existence theorem.

| Test | What has to survive |
|---|---|
| T1 · Prototype | Replace the name by the actual map, domain and quantifiers. Separate a model from its physical implementation. |
| T2 · Coordinates | Change basis, metric, scale or regularity. Identify which data are part of the assertion. |
| T3 · Inversion | Reverse an implication, project away a variable, change the order of limits or remove a hypothesis. |
| T4 · Certificate | Give the proof or its source. An unresolved inference is marked `OPEN` or `FALSE_BEDROCK_SUSPECT`. |

`DERIVED` denotes the argument given here. `CHECKED` denotes a specified exact finite witness. `STATED` denotes a manuscript assertion whose proof is outside this audit. `NO_FORCED_LINK` rules out an inference from the listed evidence, leaving other possible constructions open. The statement files are placeholders for proposed theorems. The static inspection in the excavation does not certify their proofs.

| Candidate | Exact domain of agreement | Limit |
|---|---|---|
| 388 ↔ 390 | Finite predictor with a specified observation history | `NO_FORCED_LINK` between the nonlinear stability estimates |
| 388 ↔ 391 | Componentwise exterior Newton potential in three dimensions | `NO_FORCED_LINK` between source synthesis and inverse recovery |
| 389 ↔ 391 | Hankel systems with a common Smith precision law after integral specialisation | `NO_FORCED_LINK` between arithmetic precision and physical noise |
| 389 ↔ 390 ↔ 391 | Alternating-form identity on particular spaces | `NO_FORCED_LINK` between positivity, ray dynamics and escape |
| 388 ↔ 389 | Spectrum and integral invariants can miss norm gain | `NO_FORCED_LINK` between a viscous return and normalised unitary time |
| 390 ↔ 391 | Either can lose information under projection | `NO_FORCED_LINK` between global visibility and observability of a finite list of sources |
| All four | No common stabilising mechanism established | `NO_FORCED_LINK` |

## 2. Is active correction the common mechanism?

### Theorem 1. Exact predictor specialisation

`STATED` The scalar example in `388-IV/main.tex:387-401` is

    x_{i+1} = A x_i + b_i + f_{i+1},   y_i = x_{i−1},   b_i = −A(A y_i + b_{i−1}).

Substitution leaves `x_{i+1}=A f_i+f_{i+1}` from the second step. The fluid also has inexact readings, memory on both paths and instantaneous return. The comparison system on the retained modes in `390-IV/main.tex:571-592` is

    x_{j+1} = T(x_j+B u_j),   y_j = C x_j + Σ_{i<j} D_{j−i}u_i,
    u_j = −B⁻C⁻(y_j−Σ_{i<j} D_{j−i}u_i),   BB⁻=I,   C⁻C=I.

`DERIVED` For `A≠0`, set `T=A, B=1, C=1/A, D₁=−1, D_k=0` for `k≥2`, and `b=A u`. On a consistent noiseless history `x_i/A−u_{i−1}=x_{i−1}`. The second controller gives `u_i=−A(y_i+u_{i−1})`, exactly the first after multiplication by `A`. With a disturbance the proposed reading becomes `x_{i−1}+f_i/A`. This is the precise failure of the identification.

For the full-past matrix formula, `T(I−BB⁻C⁻C)=0` on the retained block. The implemented triangular controller works inside one long period and has a tail to estimate. B1-B3 test finite identities, including an invisible growing mode, loss of emission and reappearance of error when the past term is ignored. For a model gain `m=A+ε` at delay `d`, the polynomial on the delay registers is

    z^d [z^{d+1} + ε Σ_{k=0}^d m^k z^{d−k}].

Section 5 of the follow-up report proves the formula and distinguishes the necessary product test from a sufficient sum test. At `d=1, m=2, A=7/3` the product is below one yet a root equals one. `NO_FORCED_LINK` from an exact cancellation or tolerance in this model to PDE error margins.

### Theorem 2. A permutation cannot realise a reset on the full state

For the ideal map in `391-III/main.tex:110-146`,

    P(b,k,ξ) = (b, π_{A(b)}(k), ξ),

the output base supplies the inverse permutation. The realised passage gets the index right on its success set under the paper's hypotheses. Base and offset have errors of order `L^{−P₀}` for prescribed accuracy exponent `P₀>0`. Physical time passes even when a command is inverted (`391-III/main.tex:269-279`, `391-III/main.tex:1005-1024`).

`DERIVED` If a map `F` merges two distinct inputs, no injection `h` can satisfy `hF=Ph` with `P` injective. Apply both sides to the merged pair. This applies to the ideal reset on a nontrivial error space. It makes no claim that the full PDE evolution or its augmented controller state merges histories.

**Lemma 3.** If a bijection of finite `X×A` sends `X×{a₀}` into `{x₀}×A`, then `|A|≥|X|` by counting. A swap attains equality. A symplectic rotation of two canonical pairs can contract the first by `3/5` when the second starts blank. The missing squared amplitude fraction `16/25` goes into the second pair (C3-C5). Invertibility therefore permits correction of a projection. Conversely the injective contraction `x↦x/2` and the rank-deficient map `diag(2,0)` disprove any classification of stability by rank alone.

| Test | Result |
|---|---|
| T1 | The source equations coincide only after specifying the history and zero disturbance. The ideal cell action and its approximant are separate. |
| T2 | Injectivity survives bijective coordinate changes. A gain bound needs a norm. |
| T3 | The permutation inverts on the full state. Forgetting the base, past or archive can merge states. |
| T4 | Theorems 1-2 and Lemma 3 are `DERIVED`. B1-B3 and C3-C5 are `CHECKED`. Universal active correction is `NO_FORCED_LINK`. |

## 3. Does successful repetition require an open attractor?

**388.** The stable first-singularity statement gives balls in solenoidal `H³` and `L^∞`, with a separate critical `L³` result and a small-time correction. Compact support and the prescribed vanishing moments belong to the centre (`388-IV/main.tex:53-88`). Paper V studies a particular class of ancient solutions returning up to rotation, in an `L⁴` zoom. Translation and clock generators have expanding moduli `e^D` and `e^{2D}` per return of scale time `D` (`388-V/main.tex:237-269`, `388-V/main.tex:2075-2094`).

Let `N₊,N` count multipliers of modulus greater than one and at least one with algebraic multiplicities, and `b` be the pose dimension. The source sets

    p=N₊−4,    q=N−4−b,    0≤p≤q.

For its tracking basins in `H³_σ`, `q=0` gives openness and `q>0` gives meagreness. Every basin is nonempty by the setting theorem. Moving stable classes have `b=4,N₊=4,N=8` (`388-V/main.tex:273-291`, `388-V/main.tex:2266-2277`). Counting just the expanding directions misses a neutral transverse direction. The definitions of class and tracking are essential.

**A finite witness.** B4 uses

    e⁺ = −e/8 + es/2 + s²/4,    s⁺ = s/2 + e²/2,    ℓ⁺ = ℓ(1+e/2)/4.

On the closed square of radius `1/4` in the sup norm, the derivative row sums are convex and their largest corner value is `3/4`. The origin is fixed, so the open square is invariant. The length factor lies in `[7/32,9/32]`. At unit initial length, `Σℓ_i² ≤ 1024/943` while `1/ℓ_i` grows by at least `32/9` per step. Adding `1/64` to the first coordinate leaves a contraction into the square with a nonzero fixed point. B5 checks illustrative counts and relative clock error. `NO_FORCED_LINK` from this square to either physical return.

**390.** Paper I states relative openness among smooth constraint data in a finite weighted Sobolev topology for its global visibility and extension result (`390-I/main.tex:232-237`, `390-I/main.tex:253-306`). Paper V's reduced linear threshold is a different statement. Above `j_c=½+1/κ_*` the evolution contracts exponentially. At or below it no compact additive change can produce exponential stability of the unrestricted reduced return, although each smooth pair decays (`390-V/main.tex:27314-27340`, `390-V/main.tex:27448-27466`). Paper IV's example `Q(x)=(x₁x₂,0)` gives obstruction `mQ(x)` after `m` echoes. Independent coordinate axes can each repeat to second order while their sum cannot (`390-IV/main.tex:309-339`). Unit multipliers alone cannot decide this.

**391.** The threshold theorem gives positive volume of forward escape for six or more bodies in dimensions two and three. Interior of global failure remains open (`391-I/main.tex:129-147`, `391-I/main.tex:166-168`). At regular joint levels the authors select fluxes near a common positive constant out of a growing supply. With injective flux preservation the omitted output satisfies `e_o=Φ_o−Φ_i+e_i`. Pullback bounds the sum of absolute losses by `CΣ L_j^{−c}` (`391-I/main.tex:434-459`, C6). A missed target gives future ordinary motion at a changed late cut. The small displacement in virtual coordinates has no demonstrated small inverse image at launch (`391-I/main.tex:5792-5817`, `391-I/main.tex:5820-5834`).

| Family | Scale and clock | What is uniform |
|---|---|---|
| 388 | Approximately `ℓ→ℓ/n`, time comparable to `ℓ²` (`388-IV/main.tex:281-300`) | A neighbourhood chosen before the number of transfers |
| 390 | One echo scales model metric by `e^{−2P}`. Emitter time remaining has asymptotic ratio `e^{−(2−κ_*)P}` (`390-IV/main.tex:143-152`, `390-V/main.tex:260-269`) | Alignment and attraction on the stated basin |
| 391 | Six spatial bodies, `L=V^{14/5}`, time of order `V^{−1/5}`, available flux of order `V^{1/5}` (`391-I/main.tex:1374-1445`, C1) | A surviving positive-flux set along the selected itinerary |

The quantifier distinction is `∃S ∀n` versus `∀n ∃S_n`. The latter permits shrinking intervals with a singleton intersection. No common summable **error** norm has been identified. Complete superlinear flights have an infinite clock. The table addresses only finite-time accumulation.

| Test | Result |
|---|---|
| T1 | Balls, relative openness and positive flux concern different spaces and measures. |
| T2 | Pose alignment changes what counts as transverse. Regularity changes operator-norm stability in 390. |
| T3 | Prescribing time, site and pose costs `4+b` dimensions in 388-V. A late miss in 391 must be pulled back. |
| T4 | The physical statements are `STATED`. Both a general symmetry-count rule and empty interior in 391 are `FALSE_BEDROCK_SUSPECT`. The clock comparison is `NO_FORCED_LINK`. |

## 4. Which transfer kernels coincide?

For sources separated from a ball in ℝ³ define `Nμ(x)=∫ |x−y|^{−1} dμ(y)` inside the ball. The scalar kernel is harmonic there. Up to normalisation, the decaying Biot-Savart field is `∇×Nω`, with the potential acting componentwise on vorticity `ω`. In 388-II the prescribed flow is a harmonic gradient on each disjoint ball. The finite-energy Euler solution has exterior vorticity and arbitrarily small exterior force in the specified norms. Its energy and support diameter can grow with accuracy (`388-II/main.tex:82-110`, `388-II/main.tex:118-122`).

In 391-III the exterior measure is a sum of positive point masses. The gradient gives acceleration. Planar measurements restrict the three-dimensional kernel, which would not be the planar Laplace fundamental solution. With one orientation, set `b_i=(X_{i1}−iX_{i2})/‖X_i‖²` and `w_i=β_i/‖X_i‖`. The coefficient of `ρ^m e^{imθ}` is

    4^{−m} binom(2m,m) Σ_i w_i b_i^m.

Only the mth power of the linear term can reach frequency m at order m. Subtracting uniform acceleration leaves the terms with `m≥2`. For known count and distinct nonzero nodes, values and first derivatives suffice in the plane. Spatial recovery adds second derivatives and transverse motion, leaving independent reflections. Radial motion can defeat every derivative (`391-III/main.tex:382-421`, `391-III/main.tex:468-534`, C2). Synthesis and observation use different source classes. There is no specified adjoint pair.

In 390-IV a **retarded** delay kernel has a logarithmic singularity. Two derivatives at each focus give `∂₁²∂₂² log|b|=6cos(4φ)/|b|⁴` for nonzero separation. Rotation by `π/4` changes its sign. Three foci and two near misses balance as `(δ^{8/3})³(δ^{−4})²=1` in order of magnitude (`390-IV/main.tex:498-515`, `390-IV/main.tex:562-569`, B6). Neither the delay nor the observation spaces match the Newton map.

A smaller common operation is extraction of a low frequency from a quadratic product. In `388-II/main.tex:126-139` the product `2cos θ cos(θ+z+φ)` has slow part `cos(z+φ)` with reversible sign (B7). The shear feedback instead uses a stress balance `l²τ²e^Λ=1` (`388-III/main.tex:393-404`). In the plane-wave example `a_N″+cos²(Nu)a_N=0` the mean coefficient is positive `1/2` (`390-III/main.tex:258-282`). At a stabilising focus, angular power is sensitive to relative delays first at fourth order, with derivative of order `K a⁴` and power of order `a²`. Taking `a=K^{−1/4}` separates the scales (`390-IV/main.tex:119-139`). The quadratic identity does not explain that fourth-order response.

| Test | Result |
|---|---|
| T1 | The scalar Newton kernel is common. The differentiated outputs and admissible inputs differ. |
| T2 | Rotations and translations preserve the kernel, dilation gives degree −1. Reflection ambiguities depend on the chosen plane. |
| T3 | Even perfect synthesis says nothing about inverse uniqueness on arbitrary sources. The radial counterexample survives all top-harmonic derivatives. |
| T4 | The factorisation and coefficient are `DERIVED`. C2, B6 and B7 are finite witnesses. `NO_FORCED_LINK` between the inverse, synthesis and retarded problems. |

## 5. Does dissipation explain gain?

**388, physical input.** In the imposed ideal motion alone the closed map cancels. For the two signed displacements the spatial winding has the same orientation. Averaging a pulled-back one-form gives `λk/(2π) ∫_{B_r} ψ→ψ/2` at `λkr²=1`. A fast oscillation would cancel the two contributions on immediate return. Diffusion during the pause selectively damps it (`388-I/main.tex:127-153`, `388-I/main.tex:155-190`). The full equation also contains induced velocity. In the A3 analogue let `Ns=Kw, Nw=αz, Nz=0`. Since `N³=0`,

    exp(−N) diag(1,δ,1) exp(N)s = s − (1−δ)K w + (1−δ)Kα z.

This impulse is exact for the model. It is not a formula for the physical gain at viscosity ν. The whole interval in the simultaneous preparation theorem is bounded away from zero (`388-I/main.tex:224-258`).

### One fixed damping

`DERIVED` Fix an invertible real frame `U`, a symmetric `0≤D≤I`, `R=U^{-1}DU` and `H=(UUᵀ)^{-1}`. Multiplication gives

    R−I = U^{-1}(D−I)U,       I−RᵀR = Uᵀ(H−DHD)U.

The first expression detects a change. Only a negative direction of the second detects strict Euclidean amplification. Commutation of `D` with `UUᵀ` is sufficient for no gain, since `H−DHD=H(I−D²)≥0` then. It is equivalent to self-adjointness of `R`, a stronger property than contraction. In the norm `‖Ux‖₂` every such `R` contracts weakly. Strict damping implies `R^n→0`. Alternating frames `U,U^{−ᵀ}` instead gives `RᵀR` per pair, with spectral radius `‖R‖₂²` (A7).

For an upper unit shear of size `s` and `D=diag(r,t)`, the upper entry is `s(r−t)`. The squared singular values have product `(rt)²≤1`, so strict gain is equivalent to

    s²(r−t)² > (1−r²)(1−t²).

Equality means norm one. At `r=3/5,t=1/5` the Gram determinant is `(384−100s²)/625`. At `s=1` both relevant commutators are nonzero and there is no gain. At `s=3`, the squared norm ratio on `(1,2)` is `229/125`. For every integral shear, `5R` has characteristic polynomial `(z−3)(z−1)` and integral Smith factors `(1,3)` by the unit entry and determinant. Neither invariant sees the sign change. Even symmetric positive `U` can amplify (A1-A2, A7).

### Three uniform criteria for all diagonal dampings

`DERIVED` Write the rows of a real invertible two-dimensional frame as `(a,b),(c,d)`, put `Δ=ad−bc`, and define

    g=bc/Δ,     L=a²(c²+d²)/Δ²,     W=d²(a²+b²)/Δ²,     M=RD.

| Requirement for every `0<r,t≤1` | Exact criterion |
|---|---|
| One-pass norm `‖R‖₂≤1` | `ac+bd=0` |
| Two-pass norm `‖M‖₂≤1` | `L≤1` and `W≤1` |
| Two-pass spectral radius `ρ(M)≤1` | `−2≤g≤0` |

*Proof.* By continuity include the two coordinate projections. In one pass their conjugates must be contractive idempotents. For any image vector `x` and kernel vector `y`, `‖x‖≤‖x+sy‖` for every real `s` forces orthogonality. Thus `H` is diagonal, equivalently the rows are orthogonal. The fixed metric test gives sufficiency. This argument extends to all coordinate projections in any dimension.

For two passes the squared norms at `(1,0),(0,1)` are `L,W`. Expanding gives

    det M = r²t²,     tr M = r²+t²+g(r−t)²,
    det(I−MᵀM) = (1−r⁴)(1−t⁴) − (r−t)²[(L−1)r² + 2grt + (W−1)t²].

Since `(1+g)²≤min(L,W)`, the norm bounds imply `g≤0`. The Gram determinant is nonnegative and the singular value product is at most one. For the spectral test the first corner has eigenvalues `1+g,0`. Conversely `−2≤g≤0` bounds the trace between `−r²−t²+4rt` and `r²+t²`, hence in `[−1−det M,1+det M]`. With determinant in `[0,1]` this puts both roots in the closed disk by evaluating the quadratic at `±1` for real roots and using the product for a conjugate pair. ∎

A6 compares coefficients of the trace and Gram polynomials and checks both corners for all 496 invertible frames with entries in `{−2,…,2}`. The three counts are 80, 248 and 456 respectively. The proof provides the universal quantifier. The distinct counts prove both inclusions strict on the sample.

**391, reversible comparison.** For every invertible `S`, `S^{-1}IS=I`. Symplecticity additionally gives determinant one and reciprocal eigenvalue pairing. A symplectic shear can have norm above one (A4-A5). Exact reversal with no middle action is a control experiment. The scattering in 391 involves drift, flux restrictions and finite-accuracy approximation (`391-II/main.tex:98-126`, `391-III/main.tex:269-279`).

| Test | Result |
|---|---|
| T1 | One pause, two passes, repeated cycles and an imposed closed motion are distinct operations. |
| T2 | Changing to the pulled-back metric removes Euclidean gain. The spectrum and vanishing of the return defect survive the change. |
| T3 | Removing the pause kills the model impulse. Reversibility alone permits large one-pass gain. |
| T4 | A1-A7 and the three proofs certify finite claims. `NO_FORCED_LINK` to an inviscid limit, a universal growth rate or the mechanism of 391. |

## 6. Does arithmetic rigidity transfer?

### Theorem 4. Pairing and positivity are distinct

For a linear action `F` and a nondegenerate alternating form `J₀`, suppose `FᵀJ₀F=cJ₀` with `c>0`. Then eigenvectors can pair nontrivially only if their eigenvalues multiply to `c`. In finite dimension `F` is similar to `c F^{−ᵀ}`, giving multiplicity pairing too. If the invertible action also scales a positive definite inner product by `c`, then `c^{−1/2}F` is unitary in that metric. Its spectrum lies on the unit circle. Both claims follow by substitution.

* **389.** The harmonic Hilbert space has `ω(v,w)=(v,J^{-1}w)` for a commuting antiunitary `J` with `J²=−1`. Pullback scales the squared norm and this bilinear form by `e^x` (`389-II/paper.tex:174-198`). The height pairing uses independent factors, quotient by its null space and completion (`389-guide/guide.tex:343-356`). The divisor comparison separately imports Dedekind zero locations and Artin holomorphy (`389-II/paper.tex:275-286`). Unitarity does not count zeros.
* **391.** Newtonian similarity sends `(x,u)→(a²x,u/a)` (`391-I/main.tex:872-883`). The mass-weighted canonical form scales by `a`. At length factor `σ=a²≠1` the normalised matrix is `diag(σ^{3/4}I,σ^{−3/4}I)`. Invariance of a real symmetric form forces both diagonal blocks to vanish. The off-diagonal block is arbitrary. In one pair this leaves multiples of `x u`. No positive definite form survives. E4's contracting similitude concerns only the matrix identity. An actual repetition by Newtonian similarity scales time by `a³` and diameter by `a²`, so their ratios cannot straddle one.
* **390.** On the **contact plane** of the marked ray, slow and fast lines pair with product equal to the contact multiplier `m` (`390-IV/main.tex:12096-12106`). A separate Green pairing compares opposite evolutions on **one chamber**. It obeys

      G(u,N_ex v) = e^{−2P} G(M_sh u,v).

  On finite paired blocks with pairing matrix `G`, this means `N_ex=e^{−2P}G^{-1}M_shᵀG`. The spectral statement in the source uses reducing gauges and rate cutoffs of at least 1.08 for shrinking and −0.92 for supported expanding modes, with `0≤j≤0.01S` and the listed auxiliary margins (`390-IV/main.tex:1771-1810`). This is a **scaled transpose**. An inverse transpose fails E3. Neither a symplectic form on all solution data nor a count of information exported to radiation follows.
* **388.** Strict damping alone decides neither inclusion nor exclusion. E5 shows unequal factors on the three coordinate two-forms in three dimensions. Yet in four dimensions `diag(1/2,1/3,1/6,1/4)` multiplies the canonical form by `1/12`. No corresponding identity for the full fluid evolution has been supplied.

D7 separates positivity from the alternating pairing in rank two. A companion matrix of determinant 5 and trace 5 scales the area form by 5, yet `m²+5mn+5n²` is negative at `(−2,1)`. Its real eigenvalues have unequal moduli. Point counts for `y²=x³−x` at 5 and 13 instead give traces −2 and 6 with negative discriminant. E1-E3 and D7 verify examples. The theorem is linear algebra.

| Test | Result |
|---|---|
| T1 | Geometric time, contact multiplier, Green transpose and phase similarity act on different spaces. |
| T2 | The pairing identity is intrinsic. A positive form with the matching factor is extra data. |
| T3 | Removing positivity destroys the implication, as the companion matrix shows. A dual transpose relates eigenvalues by a ratio, a similitude by a product. |
| T4 | Theorem 4 is `DERIVED`. Source applications are `STATED`. `NO_FORCED_LINK` to a common spectral theorem. |

### A second comparison that survives the tests

For a rank-`n` Hankel observation `M_{ij}=s_{J+i+j}` a monic recurrence of order `n` gives `M c=−(s_{J+n+i})_i`. In 389-V the sequence extracts the top coefficient of powers modulo the minimal polynomial (`389-V/paper.tex:24192-24211`, `389-V/paper.tex:24337-24362`). In 391-III it is the power-moment sequence of projected sites with `J=2` (`391-III/main.tex:436-466`). The shared operation is recovery of recurrence coefficients. For the moments the polynomial vanishes at the distinct nodes. A sequence encoding a minimal polynomial may also detect repeated roots and Jordan lengths.

Over a discrete valuation ring with residue size `q`, Smith exponents `e_i` give kernel size `q^{Σmin(e_i,w)}` at precision `w`, by diagonalisation. The worst loss for an integral solution is the largest exponent when `w>max e_i`. Section 4.2 of the follow-up report treats matrix perturbations as well. In both C2 and D10, determinant valuation four at 3 admits `(0,4)` and `(2,2)`, distinguished already modulo 9 by kernel sizes 9 and 81. The common rank-two determinant valuation therefore cannot determine usable precision.

**Arithmetic stress tests.**

1. **Independence need not suppress interaction.** The product `E_B⊗E_C→E_{BC}` is surjective for the designated disjoint subwords (`389-VII.A/paper.tex:298-321`). It gives no general tensor isomorphism. Restricting bidegrees to the diagonal loses separate degrees (D4). Adding a translated profile with compensating weight changes a frequency contribution by `|1+e^{ita}|²=2+2cos(ta)` even at large separation (`389-I/paper.tex:510-518`). A sign-changing trigonometric cross term has no implied feedback channel.
2. **Multiplicities require joint data.** At the existence stage the trace equation holds at all conjugate placements of almost all degree-one places. The polynomial equation is required at one placement of one spherical finite place. Recovery at all spherical places is a further implication (`389-VII/paper.tex:870-907`). D5 shows that even a correct trace can admit the wrong multiplicity list. D8 checks recovery from three power sums in rank three. Even all power traces miss the difference between a scalar matrix and its nontrivial Jordan extension (D10).
3. **Nonnegative rank tests integrality.** The relevant falling factorial uses the atom mass except at frequency zero in real type, where it uses half the mass. For nonintegral positive `k`, taking `⌊k⌋+2` factors gives exactly one negative factor. This proves the final sign step once the nonnegative rank limits are available (`389-I/paper.tex:17939-17956`, D6). It is distinct from positivity of the height.
4. **Changing the order of quantifiers breaks lifting.** In the common-residue module of XXV, every finite order admits a lift but no compatible system exists. Finite-support torsion is dense in the residue kernel. A continuous integral functional therefore factors through the residue field and vanishes. Bounded torsion at an integral packet point restores a finite criterion (`389-XXV/paper.tex:42787-42807`, `389-XXV/paper.tex:42847-42875`). D11 checks finite projections only. No finite enumeration proves the density argument.

| Test | Result |
|---|---|
| T1 | The Hankel system is an exact shared linear map pattern. Gallery steps, cell permutations and steering pulses do not have the same type. |
| T2 | Integral invertible basis changes preserve Smith exponents. Real scaling and Euclidean conditioning are separate. |
| T3 | A diagonal restriction forgets degrees, a trace forgets extensions, determinant valuation forgets the largest factor, separate lifts forget compatibility. |
| T4 | D1-D12 and C2 are `CHECKED` examples. The Smith and density arguments identify their boundaries. `NO_FORCED_LINK` to a global arithmetic or dynamical construction. |

## 7. Which intuitions fail under reversal?

These are logical failure modes. The manuscripts do not establish a collective historical belief or a cause for the release date.

| Family | Tempting inference | Decisive reversal |
|---|---|---|
| 388 | Dissipation bounds every retraced return in the original norm. | Conjugate the damping and test the pulled-back metric. Magnetic induction already offered related calculations, with a distinction between a single period and fixed-drift asymptotics (`388-I/main.tex:764-787`). Even the conjectural null set mentioned in `388-IV/main.tex:104-109` had no specified measure. |
| 389 | The absence of an ordinary algebraic curve rules out a real Frobenius flow. | The guide credits Deninger with the dynamical proposal. The manuscript starts with a tensor price and produces a stack (`389-guide/guide.tex:89-105`). A periodic gallery with a recurring jump cannot globally preserve that jump in a compactly supported filtration. This rules out that encoding. A comparison using one period remains open. |
| 390 | Local attraction determines visibility, or rough instability settles smooth stability. | Perturbation class matters (`390-I/main.tex:481-500`). Even with a common core, black interior starts at `b>B`, completeness at `b≥C` and hidden tails at `b>C`. At `C` completeness coexists with visibility. Fixed finite linear readings, memory and angular flux can all agree across the phases (`390-VI/main.tex:224-269`, `390-VI/main.tex:27250-27289`, GR1-GR3). |
| 391 | Probability one for every quantum evolution entails probability one of classical survival. | Enlarge the detector first to get one. Take the semiclassical limit first and then enlarge to get survival, with the defect at joint infinity under the stated hypotheses (`391-V/main.tex:125-148`, `391-V/main.tex:220-238`, C8). Computable bounded windows do not give a computable tail bound (`391-IV/main.tex:8241-8264`). |

### Final test by family

| Family | T1 · Object | T2 · What must be fixed | T3 · Failed converse | T4 · Scope |
|---|---|---|---|---|
| 388 | Imposed motion, predictor and free flow are separate | Damping schedule, metric, pose and viscosity | Noncommutation need not give gain | A1-A7, B1-B5, B7-B8. `NO_FORCED_LINK` to unforced Euler |
| 389 | Arithmetic sections and the observed recurrence | Coefficient ring, level and marking | All finite lifts need not cohere | D1-D12. `NO_FORCED_LINK` to independent zero counts or cycles |
| 390 | Reduced return, contact plane and exterior | Gauge, Sobolev order and observer | Completeness need not hide the emitters | B3, B6, E3, GR1-GR3. `NO_FORCED_LINK` to scalar stability |
| 391 | Successful passage and partial flow | Joint level, orientation and clock | Positive volume need not imply interior | C1-C8, E1, E4. `NO_FORCED_LINK` to an open attractor or a program for each launch |

The strongest shared statements concern **specified maps**. Their inputs, admissible errors, state spaces and orders of quantifiers determine how far each result travels.
