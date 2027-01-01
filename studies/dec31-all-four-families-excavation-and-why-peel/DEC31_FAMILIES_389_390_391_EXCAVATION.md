# Operators in Families 389, 390 and 391

The reference edition is `openai/math` at commit `a2bbc6fd79ca59f967fa6599169d1e688ca75185`. Unlabelled manuscript summaries report the authors’ claims.

**Status labels**

| Label | Meaning |
|---|---|
| `STATED` | Read in the source at the cited line. Not re-proved here. |
| `CHECKED` | A finite identity re-verified exactly in `verify_dec31_cross_family_operators.py`. |
| `DERIVED` | Proved in this document from cited statements or elementary algebra. |
| `OPEN` | The source says it is open, or no source supports it. |

**Scope.** The review covers the cited definitions, theorem statements, proof steps and nineteen challenge files in §4. It does not certify the long proofs. `NO_FORCED_LINK` marks a limit on inference. A calculation labelled `CHECKED` applies only to the indicated example or polynomial identity.

**Citation keys.** Line numbers refer to the edition above. `389-guide/guide.tex` and `389-VII.A/paper.tex` follow the arithmetic volume directories. For 388, 390 and 391, `main.tex` means the numbered volume’s `build/main.tex`. For 391 the order is I Sharp phase-volume thresholds, II Symplectic approximation, III Tidal observation, IV Universal computation, V Newtonian explosions.

---

## 1. Family 389 and the arithmetic tensor curve

### 1.1 From a tensor price to an integral trace

**Input.** A nonzero rational matrix with its indices at distance `d` has price `d log rank M`. On several distinct sites `S` the price is `τ = w(S) log φ_S`, where the spectral point `φ_S` multiplies on products, adds on full direct sums and cannot increase under restriction. Euclidean prices are homogeneous in the placement (`389-I/paper.tex:1072-1096`, `389-I/paper.tex:1117-1129`). Admissibility imposes an additional test at **every** positive-width placement. With `R_a D` the centred residues of an integer array modulo `2^a`, the test in `389-I/paper.tex:1149-1160` is

    a ≥ 2,  0 < ‖R_a D‖₂ < 2^{a−1}   ⇒   φ_S(R_a D) ≤ 4a · φ_S(D).

**Output.** The arithmetic system has a degree on coherent objects, an exact tensor functor to the generic fibre and a rank there. Bundles have no nonzero rank-zero subobject. The presheaf `Y` of positions on affine tests carries commuting actions of time and of a compact group `K ↠ G_Q`. For a number field `F`, let `K_F` be the inverse image of `G_F`. With the trivial Grothendieck topology the stack quotients and motion group are (`389-guide/guide.tex:205-213`, `389-guide/guide.tex:230-249`)

    C_F = [K_F \ Y] → [K \ Y] = C_Q,     C_F^n ≃ [K_F^n \ Y^n],     Z_F = ℝ × K_F.

The curve includes flow, arithmetic sections and degrees (`389-I/paper.tex:421-429`). On isomorphism classes of marked positions, each finite place gives a closed orbit of period `log q_v`, each archimedean place a fixed point (`389-guide/guide.tex:89-103`). Paper III states that a simultaneous marking exists with stabilisers `W_{F_v} × SU(2)` and `W_{F_v}` respectively. At finite places measured inertia is `I_v × {1}`, smaller than the time-zero subgroup `I_v × SU(2)` (`389-III/paper.tex:154-171`).

**Section cost.** On a marked compact Lie level `G` take a bounded nonnegative Borel profile `P(x,g)` of bounded time support, with Lebesgue time and probability Haar measure. Write `μ = ∫P`, `ν = ∫e^x P`, `A_ρ(t) = ∫e^{(1/2+it)x} P ρ(g)^{-1}`. For the elementary band in `389-I/paper.tex:368-393`, prescribed evaluations remove rank `μ` from rank `w > μ`. The cost `h_w` is minus the normalised degree of the kernel. These kernels differ from global sections of a constant coefficient, which account for poles (`389-I/paper.tex:28165-28182`).

`STATED` For the indicated profiles and **`w > μ`**, allowing infinite cost (`389-I/paper.tex:462-496`),

    h_w(P) = (w − μ)ν + ½ Σ_ρ Σ_t m_ρ(t) ‖A_ρ(t)‖²_HS,     m_ρ(t) ∈ ℤ_{≥0}.

**Why integrality needs copies.** For a positive atom of mass `m`, the parameter `k` equals `m` except at frequency zero in real type, where it is **`m/2`**. Paper I identifies limits of nonnegative ranks on `n` copies with `k(k−1)…(k−n+1)` (`389-I/paper.tex:17939-17956`, `389-I/paper.tex:18288`). `DERIVED` If `k` is nonintegral, `n = ⌊k⌋+2` gives exactly one negative factor. Thus the exceptional multiplicities must be even. D6 checks the sign step, including `k=3/2` giving `−3/8`. It assumes the rank identification.

### 1.2 What the Hilbert-Pólya operator identifies

1. On the division tower of powers of `M: y² = x³ − x`, a mark `x∈ℚ(i)^n` determines a quadratic height `(deg B − deg B₀)/rank B₀`. For a level `m` clearing denominators, `B` and `B₀` are the family images of `(mx)^*O_M([0])` and the trivial line. Polarise on independent copies, divide out the null space and complete (`389-guide/guide.tex:327-356`).
2. Time preserves rank and scales degree by `e^x`. The separable complex Hilbert space carries an antiunitary `J` commuting with pullback, `J² = −1`, and the complex bilinear alternating form `ω(v,w) = (v, J^{-1}w)` with `ω(v,Jv) = ‖v‖²` (`389-II/paper.tex:174-198`).
3. On the `K_F` invariants, strong continuity and unitarity give `e^{−x/2}φ_x^* = e^{ixD₁}`, with `D₁` self-adjoint. The pullback generator is `½+iD₁` (`389-guide/guide.tex:424-434`).
4. For a unitary Hecke character `χ=χ₀|·|_F^{iu}` in the paper's normalisation, the shifted operator `D_χ` has eigenvalues `t−u`. At `s=½+iy` the claimed completed order is `dim ker(D_χ−y)`. For `χ₀=1` there are simple poles at `−iu,1−iu`. The signed order at any exponent is the degree-one dimension minus those in degrees zero and two (`389-II/paper.tex:220-261`).

**Logical status.** Real spectrum alone does not identify the divisor. Paper I invokes the earlier Dedekind critical-line theorem in a discriminant estimate and in the scalar cost. In the finite Galois case cyclic restriction and that theorem locate the divisor, while Artin holomorphy gives nonnegative orders. The resulting measures enter the section cost (`389-I/paper.tex:7672-7676`, `389-I/paper.tex:11926-11942`, `389-I/paper.tex:11953-12012`). Paper II explicitly separates the divisor comparison from the construction of forms (`389-II/paper.tex:275-286`). The chain provides no independent proof of the imported Dedekind result.

### 1.3 Modifications and simultaneous equations

**Lattices.** An elementary shrinking step has `pM ⊆ N ⊆ M` with `M/N` a line. In rank `n`, a chain of `n` such steps ending at `pM` records a complete flag (`389-VII.A/paper.tex:145-157`, D1). In the separated blocks the marking satisfies `T₀ = φ(T_r)`, `T_i = T_{i−1}B_i` and `T_r = φ(T_r)B` with `B=B₁⋯B_r`. The return in output coordinates is `Φ = B^{-1}φ`, with `φ` Witt Frobenius including the permutation of factors (`389-VII.A/paper.tex:1266-1306`).

**Polarisation.** In additive line classes `[M]=[ΦM:M]/(p−1)`, `[N:M]=[N]−[M]`, `[ΦM]=p[M]`, and `[pM]=[M]`. Unfold with `P=log p` and `M(s+P)=Φ^{-1}M(s)`. Then `e^s[M(s)]` is periodic. Integrating on each constant interval cancels the two boundary terms for a cut missing all jumps (`389-VII.A/paper.tex:187-201`, `389-VII.A/paper.tex:7331-7346`, `389-VII.A/paper.tex:7363-7369`).

    H = ∫_u^{u+P} e^s [M(s)] ds = Σ_{u<s<u+P} e^s [M(s−):M(s+)].

D3 checks a scalar instance, including the jump at the period boundary. Removing the Frobenius factor destroys cut independence in that example.

**Sections.** For the prescribed balanced lists, reserves and finite collections of words, the nonempty word `A` has limiting rank ratio `|E_A|/d_A → (σ/d!)∫ 𝓛_A^d`. For disjoint subwords with inherited data, `E_B ⊗ E_C → E_{BC}` is an epimorphism in the generic category before valuation restriction (`389-VII.A/paper.tex:280-321`). The construction does not identify these quotients with global sections on a special fibre (`389-VII.A/paper.tex:380-388`). On the elementary product of two projective lines, the class `aH₁+bH₂` squares to degree `2ab`, while its diagonal restriction has degree `a+b` (`389-VII.A/paper.tex:231-239`). In D4 the bidegrees `(8,12)` and `(4,16)` have 117 and 85 monomials but the same 21 diagonal images.

**Local depths.** Surjectivity before restriction does not remove the need for a local spanning estimate. At one prime the tensor product pairs elementary lengths by minimum, so it multiplies the profiles `g(t)=#{i : λ_i>t}` pointwise. Equal total lengths can yield different answers. Tensoring the lists `(1,3)` and `(2,2)` separately with `(2)` gives lengths 3 and 4 (D2, `389-VII.A/paper.tex:390-414`). The local argument budgets a loss at most `Bε` after bounding the number of samples in normalised units by `B` (`389-VII.A/paper.tex:418-428`).

**Hecke equations.** For a centred unitary cuspidal representation of rank `n≥2`, the existence theorem gives one nonzero continuous `m` on `Z_F^n` with two tests (`389-VII/paper.tex:870-907`).

    Σ_i R_i(z_v) m = tr(A_v) m,
    Π_i (1 + u R_i(z_v)) m = det(1 + uA_v) m.

The first test applies at every conjugate placement of all but finitely many **degree-one** places. The second requires **one** placement of **one** spherical finite place. The paper separately describes recovery of the polynomial identity at every spherical finite placement. D5 uses a volume tensor. A repeated root can pass each individual annihilator, and even a correct sum can hide wrong multiplicities, as `(2,2,2)` versus `(1,2,3)` shows.

### 1.4 What the series then states

| Paper | Claim and scope | Source |
|---|---|---|
| VII | Completed standard zeros on the critical line and temperedness at every place for unitary cuspidal representations on general linear groups over number fields | `389-VII/paper.tex:191-208` |
| VIII | Unitary cuspidal classes correspond to irreducible unitary representations of `Z_F` of matching dimension with all-place compatibility. The paper also states functoriality for the specified operations and strong Artin reciprocity | `389-VIII/paper.tex:231-247`, `389-VIII/paper.tex:311-332`, `389-VIII/paper.tex:5414-5427` |
| X | Label-preserving comparison over `W_F` is unique up to kernel conjugacy. A continuous splitting exists over `W_Q`, but for any fixed continuous homomorphic section over `W_F` the geometric Frobenius lifts match up to conjugacy on a density-zero set | `389-X/paper.tex:197-210`, `389-X/paper.tex:252-263` |
| XIII | For every geometric `X` and finite set `S` of finite places, with `X^!=X^∨(1)`, `ord_{s=0} L^S(X^!,s) = dim H¹_{g,S}(F,X) − dim X^{Γ_F}` | `389-XIII/paper.tex:228-258` |
| XVIII | For a non-CM elliptic curve over `ℚ` of rank `r`, some deformations at good primes give nearby zeros `s_j(u)=uλ_j` measured from 1, with `Σ‖P_j‖²=2ĥ_{[0]}(P)` for the orthogonal point projections. Each term is positive for a nontorsion point | `389-XVIII/paper.tex:201-239` |
| XX | For each rank bound, a smooth quartic over `ℤ` isomorphic to affine space encodes the completed zeros of centred unitary cuspidal classes over `ℚ` in poles of the shifted height zeta function for **positive** integral points. Twisting by the imaginary power `it` translates ordinates by `−t` | `389-XX/paper.tex:189-242` |

**Open in the guide.** For two choices inducing the same localisation, a single conjugation for the full finite local maps remains open even though conjugacy on each `⟨w⟩ × SU(2)` is stated (`389-guide/guide.tex:662-672`). Fontaine-Mazur remains open in general. The positive cases include weights `{0,1}` and a criterion involving allowed modules of the simple monodromy factors (`389-guide/guide.tex:1467-1490`, `389-guide/guide.tex:1514-1521`). Producing enough independent Abel-Jacobi classes on a given threefold is a separate open problem (`389-guide/guide.tex:1541-1554`).

### 1.5 Comparison with absolute shtukas

The comparison with Alpöge’s definitions uses earlier source snapshots from `constantterm/gln` at `9924a353`, external to the four families. See `Results/Clauses/Shtukas/Defs.lean:221-230` and `Motives/AbelianVarieties/Shtukas/Statement/RepresentationHasShtuka.lean:30-47`.

* `ShtukaCondition` prescribes a characteristic-zero jet filtration `T(μ)` on positive real scales, zero outside a compact interval and locally constant from the left. For all sufficiently small dilations `t>1` in a dense subgroup, `T(μ/t)=T(μ)` off the union of `(a_i,t a_i]`, and `pos(T(μ/t),T(μ))=l_i` on each such interval. The finitely many `a_i` are strictly ordered and the types differ from the all-zero type.
* `ShtukaOf` uses boxes for the `ℤ_ℓ`-algebra generated by the representation. Its Frobenius field asserts two bounded comparisons under scaling by powers of the residue characteristic and conjugation. Uniqueness is generic equivalence among competitors satisfying the low and short conditions. Neither the gallery's exact return equation nor a finite list of legs appears in these fields.

**Lemma 1 (support obstruction).** `DERIVED` A gallery with a nontrivial jump admits no encoding satisfying the compact-support clause of `ShtukaCondition` if the encoding uses `μ=e^s` and preserves each such jump throughout the unfolding.

*Proof.* The semilinear automorphism `Φ^{-1}` preserves inequality of adjacent lattices. A jump at `s₀` recurs at every `s₀+k log p`, hence at arbitrarily large scales. The zero filtration outside a compact interval cannot jump there. ∎

`NO_FORCED_LINK` The lemma concerns a jump-preserving global identification. It leaves open constructions that retain a single period and store the gluing as additional data.

### 1.6 Comparison with Scholze's proposals

The guide distinguishes the Frobenius flow on the Gestalt, with period `log p` on the residue-field object, from a proposed analytic stack with a local quotient expected to recover a relative Fargues-Fontaine curve (`389-guide/guide.tex:253-260`). The precise overlap is Frobenius coupled to a positive coordinate scaled by `p^{-1}` (`389-VII.A/paper.tex:187-194`). The local comparison with `C_Q` remains `OPEN`. Matching the scale relation gives no equivalence of stacks.

### 1.7 Two obstructions to reconstructing arithmetic data

**Precision from a Hankel matrix.** Traces of powers record algebraic multiplicities but miss Jordan sizes. For an invertible operator with monic minimal polynomial `P` of degree `m`, set `r_j=[X^{m−1}](X^j mod P)`. The generating function `Z^{m−1}/(Z^m P(Z^{-1}))` retains the largest block size as a pole order (`389-V/paper.tex:24192-24211`). With `H` multiplication by `X` in the power basis, the integral case gives

    M_J = (r_{J+s+t})_{0≤s,t<m} = M₀ H^J,     v_p(det M_J) = J v_p(P₀).

The paper uses a determinant bound on precision loss for recovering the recurrence (`389-V/paper.tex:24276-24282`, `389-V/paper.tex:24337-24362`).

`DERIVED` For a fixed integral matrix invertible over `ℚ_p`, the worst loss for right-hand-side errors is the **largest Smith exponent**. Unimodular basis changes preserve divisibility, and division by the last diagonal entry attains that loss. For `P=X²−bX+3` at `p=3`, both choices below have determinant valuation `J`. Since `det M₀=−1`, use `H^J` alone. For `b=0`, `H²=−3I` gives exponents `(⌊J/2⌋,⌈J/2⌉)`. For `b=1`, `H mod 3` is nonzero idempotent, so the exponents are `(0,J)`. D10 checks `J=0,…,6`. At `J=4`, adding `3^8` only to the last reading leaves the matrix fixed and yields exact error valuations 6 and 4. The bound survives errors in **all** readings. If `h` is the largest Smith exponent and `ΔM,Δy` are divisible by `p^N` with `N>h`, then `I+M^{-1}ΔM` is unimodular. For integral `c` solving `Mc=y`, the change of solution is

    Δc = (I + M^{-1}ΔM)^{-1} M^{-1}(Δy − ΔM c) ∈ p^{N−h} ℤ_p^m.

D10 checks 162 perturbed four-reading windows at `N=h+1`. At `N=h` the guarantee can fail. For `b=0, J=4`, subtracting 9 from the shared off-diagonal reading makes the entire matrix zero. These local bounds do not address the paper's global height estimates. D9 illustrates a different loss of information in `𝔽₃[u]/(u³)`. The translations `1,1+u,1−u+u²` become indistinguishable on setting `u=0` (`389-guide/guide.tex:2049-2061`).

**Finite lifts versus compatibility.** `STATED` For a profinite module `B` over the integers of a finite extension of `ℚ_p` with uniformiser `ϖ`, a continuous functional modulo `ϖ^s` lifts to order `s+r` iff it kills `B[ϖ^r]`. An integral lift requires annihilating the smallest closed saturated submodule `S(B)` containing torsion. Torsion killed by `ϖ^h` makes the one test at `s+h` sufficient (`389-XXV/paper.tex:42787-42807`). At an integral packet point such a bound exists (`389-XXV/paper.tex:42861-42884`).

For a general profinite module the distinction is sharp. In the closed submodule of `∏_{n≥1} ℤ/2^n` with common parity, the parity functional lifts to each order by projection to the corresponding coordinate. Every continuous integral functional kills the finite-support sequences because they are torsion. They are dense in the parity kernel, leaving a map from `ℤ/2` to `ℤ₂`, necessarily zero. Thus `S(B)=B` even though the torsion closure is just the kernel (`389-XXV/paper.tex:42847-42859`). D11 checks finite truncations and an incompatible pair of lifts. The density argument supplies the infinite conclusion.

`NO_FORCED_LINK` A finite precision bound on one system gives no existence theorem for compatible lifts along an unbounded tower.

---

## 2. Family 390 and vacuum collapse

### 2.1 What repeats and what a distant observer sees

An echo of length `P` obeys `E_P^* ĝ = e^{−2P} ĝ` with `ĝ = e^{2ℓ}g`, `ℓ ∘ E_P = ℓ − P` and periodic `g`. Forward comparisons in the shrinking interior and expanding exterior use opposite iterates. The regions overlap, with data crossing a spacelike surface from interior to exterior (`390-IV/main.tex:143-168`).

On a finite slab, III approximates smooth massless Vlasov matter by vacuum waves under support and regularity assumptions. Away from vertices and conjugate points the average of squared shear over an affine interval of length `h^{1−δ}` for sufficiently small fixed `δ > 0` tends to `|σ|² + Ric_g(V,V)` as wavelength `h` tends to zero along the sequence. This supplies the missing focusing term in the vacuum Raychaudhuri equation (`390-III/main.tex:120-133`, `390-III/main.tex:154-186`). A separate construction gives a self-similar vacuum geometry with an incomplete marked ray visible from a second similarity horizon. That horizon is local. Visibility at null infinity requires an exterior argument (`390-III/main.tex:223-256`).

### 2.2 What actually stabilises the evolution

1. **Delay sensitivity.** At a focus the power is of order `a²`. Interference of incident and cubic scattered waves first detects relative delays in the angular power at order `a⁴`. Differentiation supplies frequency `K`. Setting `a = K^{−1/4}` gives power of order `K^{−1/2}` with order-one derivative (`390-IV/main.tex:119-139`, `390-IV/main.tex:456-463`). B6 checks the exponents.
2. **Observation and actuation.** The limiting normalised pairing is `−Dy Dz` for the mixed angular Hessian in orthogonal directions. Averaging `|D_φ f|²` over rotations with `dφ/(2π)` and integrating over the unit sphere gives `⅛ Σ_{l≥2}(l−1)l(l+1)(l+2)‖f_l‖²₂`. This loses four translations. Detecting and exciting the relevant spacetime modes requires separate tests (`390-IV/main.tex:443-493`).
3. **Sign and direction.** At a near miss `∂²_{b₁}∂²_{b₂} log|b| = 6cos(4φ)/|b|⁴` for nonzero separation. Rotating by `π/4` reverses the sign. A third focus frees the final direction. The three gains and two near misses balance as `(δ^{8/3})³(δ^{−4})² = 1`, whereas shorter chains vanish in the limit (`390-IV/main.tex:498-515`, `390-IV/main.tex:562-569`). B6 checks the polynomial and powers.
4. **Feedback.** The retained modes obey the schematic equations
   ```text
   x_{j+1} = T(x_j + B u_j)
   y_j = C x_j + Σ_{i<j} D_{j−i} u_i
   u_j = −B⁻ C⁻ (y_j − Σ_{i<j} D_{j−i} u_i).
   ```
   With full history, `BB⁻ = I` and `C⁻C = I` give exact one-step cancellation. B3 uses two modes and three control coordinates. The construction approximates a triangular law inside one long period and separately estimates the earlier tail (`390-IV/main.tex:571-592`).
5. **Regeneration.** In V, prescribed waves give way to waves generated by collisions. The example `z ↦ z² z̄` fixes modulus one but has radial derivative three there (B6). Extra collisions cancel on the reference geometry and detect deviations. Three independent changes of ray test for unwanted frequencies (`390-V/main.tex:454-485`).

### 2.3 What the two stability theorems control

**IV, fixed profile.** With incoming profile and frame rates fixed, the interior linear estimate is `‖δa(nP)‖_{X^{s+2}} ≤ Ce^{−γnP}‖δa(0)‖_{X^{s+3}}`. The derivative loss occurs once. At fixed exterior inflow the continued spectral block has linear part `I + σA` with `Re spec A < 0` and prescribed projected quadratic coefficient `Q`. Invariance of a nonlinear block is not asserted (`390-IV/main.tex:206-255`).

At `σ = 0`, the second-order obstruction on a neutral direction after `m` echoes is `mQ(x)`. Passing to a longer period cannot remove it. For `Q(x) = (x₁x₂,0)` each coordinate axis passes while a mixed direction fails. Vanishing only ensures extension through degree two (`390-IV/main.tex:309-339`). A separate result gives exactly `2m` nearby attracting periodic exteriors for one interior. The inflow surface fails to be Cauchy for the exterior. B6 tests the two-dimensional example's roots and Jacobians (`390-IV/main.tex:341-376`, `390-IV/main.tex:384-419`).

**V, free evolution.** For each sufficiently high order `J`, some open interval above two contains a dense set of exponents realised on relatively open basins of asymptotically flat constraint data. Within each basin, after alignment the rescaled metrics converge exponentially in logarithmic time to the same periodic geometry up to constant scale. On a null geodesic and an arc of freely falling observers the signed Kretschmann scalar satisfies

```text
K(ρ) = Aρ^{−ν}(F(log ρ + B) + O(ρ^ε)),     ν = 4/(2−κ_*).
```

Here `ρ` is remaining affine length or proper time. An echo multiplies model curvature by `e^{4P}` and the remaining time asymptotically by `e^{−(2−κ_*)P}`. The common sign-changing `F` has period `(2−κ_*)P` (`390-V/main.tex:191-216`, `390-V/main.tex:227-286`).

**The limit of finite control.** On unrestricted reduced Cauchy pairs of order `1 ≤ j ≤ J`, the essential spectral radius is `exp(P[1−(j−½)κ_*])`. Exponential stability holds exactly above `j_c = (ν−1)/(ν−2) = ½ + 1/κ_*`. At equality the essential radius is one. No compact additive change can stabilise at or below the threshold, even though every smooth pair decays. Instability on the vacuum constraint set does not follow (`390-V/main.tex:27314-27340`, `390-V/main.tex:27448-27466`). B6 checks the threshold conversion only.

### 2.4 Visibility, crossing and predictability

For each sufficiently high finite `r` and some finite `j` depending on it, Paper I states the following for a nonempty relatively open set of smooth vacuum data on `ℝ³` with `(h−δ,k) ∈ H^j_{1/2} × H^{j−1}_{3/2}` (`390-I/main.tex:232-237`, `390-I/main.tex:253-306`).

- The maximal globally hyperbolic development is past causally complete. Every event is visible and every generator of future null infinity has a finite last Bondi time `U(θ)`. A null and a timelike emitter end in finite parameter with curvature unbounded in both signs. Their first arrivals approach the last cut uniformly.
- A `C^r` vacuum extension crosses the entire future Cauchy horizon. A smooth extension crosses it off one generator. In a continuum of conformally inequivalent maximal smooth extensions, observers in a common open full-measure set have identical tidal jets at crossing. On any fixed parallel rest axis their readings for distinct futures agree only at locally finitely many sufficiently early positive times.
- II measures the remaining Bondi interval with *other* light rays. Launch them along the approaching geodesic using a parallel transverse null velocity. Their remaining physical affine lengths tend to `(U−B)/b`, with arrival time `B` and limiting Bondi rate `b > 0` (`390-II/main.tex:193-216`). In Paper I the escaping geodesic itself has infinite affine length (`390-I/main.tex:432-452`).

These failures exclude density of the corresponding censorship properties in the indicated topology. Relative openness alone gives no density verdict in a larger data class. The variable-launch criterion of Christodoulou and smooth passage on the exceptional generator remain unresolved here (`390-I/main.tex:424-430`, `390-I/main.tex:454-479`, `390-I/main.tex:11150-11166`). Paper V uses different basins with finite-order passages. Its argument does not establish smooth passage by increasing `J` (`390-V/main.tex:371-394`, `390-V/main.tex:413-419`).

### 2.5 Formation and concealment are different tests

VI varies a late pulse along segments with the two singular emitter tails held isometric. The two thresholds `B < C` give five cases (`390-VI/main.tex:166-191`, `390-VI/main.tex:224-269`, `390-VI/main.tex:302-317`).

| Pulse | Black region | Future null infinity | Emitter tails | Distinguishing feature |
|---|---|---|---|---|
| `b < B` | empty | finite last times | visible | regular last cut |
| `b = B` | empty | finite last times | visible | cut exactly `C^{1,1/3}` |
| `B < b < C` | has interior | finite last times | visible | finite horizon section areas with unbounded supremum |
| `b = C` | has interior | complete | visible | first arrivals tend uniformly to infinite Bondi time |
| `b > C` | has interior | complete | hidden | bounded absolute Kretschmann scalar throughout the visible region |

Near `B` the leading arrival potential is `V = z⁴/4 + (v²−λ)z²/2 − ξz` with `λ = b−B`. At `ξ = 0`, completing the square gives two minima precisely for `v² < λ`. Near `C` escape is governed by the maximum height gap between the edge and the auxiliary horizon. At contact the edge cannot signal out, yet arbitrarily close physical points can (`390-VI/main.tex:648-691`). `DERIVED` Even knowing both black-region existence and completeness cannot decide concealment. The last two rows have equal answers to both questions.

A stronger obstruction holds for incoming data. For any fixed finite list of continuous linear readings, VI supplies curves crossing both thresholds at fixed readings, angular energy flux, shear memory and singular core. The theorem chooses the flux and memory values. A nonconstant straight segment is excluded by strict convexity of total energy (`390-VI/main.tex:27250-27289`). `CHECKED` GR1-GR3 test the leading polynomial, all Boolean rules on the phase table and a finite analogue with five time bins. `NO_FORCED_LINK` from those calculations to existence or stability of the geometries.

---

## 3. Family 391 and Newtonian escape

### 3.1 Two thresholds and a distinction about support

`STATED` For arbitrary positive masses in dimension two or three, stop ordinary motion at the first singularity in each direction. Write `D` for the largest separation. The following are phase-volume statements for forward escape, with completeness in both directions in the last column (`391-I/main.tex:129-147`, `391-I/main.tex:221-240`).

| Bodies | Finite lifetime T, D(t) → ∞ as t ↑ T | Complete, D(t)/t → ∞ as t → ∞ |
|---|---|---|
| 2-4 | zero | zero |
| 5 | zero | **positive** |
| ≥ 6 | **positive** even with T below any prescribed τ > 0 | **positive** |

Collisions have zero volume. Through four bodies almost every launch has finite limits of position divided by elapsed time at both ends. This concerns mean velocities, even if instantaneous velocities oscillate. Paper I says Simon's almost-everywhere conjecture holds through five bodies in space and fails from six on. His question about interior of the set failing to give global motion remains `OPEN` (`391-I/main.tex:121-127`, `391-I/main.tex:166-168`).

Theorem A gives product **support** of the two end outcomes. Lower and upper powers are the liminf and limsup of `log D/log t` or `log D/log(1/(T−t))`. In space the five-body superhyperbolic range is `[1,6/5]` and the six-body explosive range is `[3,∞]`. Each ordered pair in the corresponding triangle is in the support. Theorem B realizes prescribed finite interior algebraic powers on infinite volume under its hypotheses. Closure alone does not establish positive mass at a boundary. Positive volume at the exact spatial endpoints remains `OPEN` (`391-I/main.tex:337-372`, `391-I/main.tex:387-422`, `391-IV/main.tex:8311-8319`).

### 3.2 The surplus needed to join flights

`STATED` A tight binary of size comparable to `V⁻²` travels between stations. At fixed centered energy and angular momentum, on ordinary transfer patches with large `L` and small scaled integrals, the diameter scale is `r=L/V²`, duration is comparable to `L/V³` and departure flux to `L^k/V^f`. Here `q=d(d−1)/2`, `k=d(N−4)−q+1`, `f=d(N−1)−1−q` (`391-I/main.tex:1374-1419`, `391-I/main.tex:2269-2284`).

| Transfer | Flux scale | Speed at constant flux | Condition for growing flux when L = Vᵖ |
|---|---|---|---|
| Five, plane | `r²/V²` | `r` | `p > 3` |
| Five, space | `r/V⁶` | `r^(1/6)` | `p > 8` |
| Six, space | `r⁴/V³` | `r^(4/3)` | `p > 11/4` |

`DERIVED`, `CHECKED` (C1). For geometric speed growth and `p>2`, the flight times form a summable sequence exactly when `p<3`. For `p≠3`, summing elapsed or remaining durations gives diameter power `(p−2)/abs(p−3)` in this scaling model. The construction spends **strict** surplus `k−f/p>0` on restrictions needed to join visits. At equality that budget vanishes. Six spatial bodies allow `11/4<p<3`. With `p=14/5` the flux grows like `V^(1/5)` and the explosive power is 4. Five spatial bodies with `p=11` give flux `V³` and complete power `9/8`. For six planar or seven spatial bodies `f=2k`, so every `p>2` gives surplus (`391-I/main.tex:1422-1445`, `391-I/main.tex:1474-1479`, `391-I/main.tex:4005-4028`).

This calculation describes one family of flights. The almost-sure exclusion of faster growth needs separate estimates. For five planar bodies the speed bound still allows logarithms and the paper uses an independent finite-time argument (`391-I/main.tex:487-500`). Exact repetition by one Newtonian similarity also fails as a model for explosion. Under `(x,u) ↦ (a²x,u/a)`, diameter and elapsed time scale by `a²` and `a³` respectively. A shrinking flight time then implies a shrinking diameter. The constructed flights have a growing ratio `L` of the two lengths (`391-I/main.tex:872-883`).

### 3.3 What can be read, and what can be changed

**Scattering.** For three positive masses at negative energy, one common positive iterate of a regularized reduced return in a suitable chart approximates smooth symplectic embeddings on finitely many disjoint closed balls with disjoint images to arbitrary finite derivative order, at arbitrarily small nonzero angular momentum (`391-II/main.tex:98-126`). Paper I uses the matched passages of II Theorem 1.2 and the observation and steering of III Theorem 3.2. It identifies four computer checks in II on the construction side and separate exclusions independent of II and III (`391-I/main.tex:170-180`, `391-II/main.tex:436-446`, `391-III/main.tex:925-951`).

**Observation.** Choose the projection `ΠX=X₁−iX₂`. At order `ρ^m` the coefficient at frequency `m` is `4^(−m) binom(2m,m) M_m`, where `M_m=Σ w_i b_i^m`, `b_i=ΠX_i/‖X_i‖²`, `w_i=β_i/‖X_i‖`. Subtracting the constant and uniform acceleration leaves these coefficients for `m≥2`. With a known count `n` of distinct, nonzero nodes, the Hankel matrix `H_kl=M_(2+k+l)`, `0≤k,l<n`, factors as `V diag(w_i b_i²) Vᵀ` for the Vandermonde matrix `V`. This gives Prony recovery of the nodes and weights (`391-III/main.tex:382-421`, `391-III/main.tex:436-466`).

For straight paths `X_i+tT_i`, values and first derivatives for `2≤m≤2n+1` recover planar positions, velocities and masses up to permutation. In space this reconstruction also uses second derivatives for `2≤m≤n+1` and independence of `X_i,T_i` at each site. Squared distance is the reciprocal of the largest eigenvalue of the projected Gram matrix. Independent reflections through the plane remain invisible. For radial motion even **all** derivatives of the top harmonics can agree for different distances and masses (`391-III/main.tex:468-534`). C2 checks two planar sites, a transverse spatial example and this radial ambiguity.

**A local arithmetic obstruction.** `DERIVED`, `CHECKED` (C2). For two nodes, `det H=w₁w₂[b₁b₂(b₂−b₁)]²`. For nodes `(1,10)` with weights `(1,1)` and nodes `(1,2)` with weights `(9,9)`, both determinants have 3-adic valuation 4. The gcd of the entries has valuation 0 and 2 respectively. Since the invariant factors multiply to the absolute determinant, the Smith exponents are `(0,4)` and `(2,2)`. The kernels modulo 9 have sizes 9 and 81, also checked by enumeration. Determinant valuation alone loses the distinction between node collision modulo 9 and loss of both weights modulo 9. The split persists for fixed nodes and unit weights. Let `p` be odd, `u=p^k`, `k≥1`, and take nodes `1,1+u` with weights `1,w`. For `w=1` and `w=u−1` the determinant has valuation `2k`. The entries `1+w(1+u)^m`, `2≤m≤4`, are units in the first case. In the second they are divisible by `u` and the first entry is `u(u²+u−1)`. This proves the profiles `(0,2k)` and `(k,k)`. C2 tests both at four odd primes for `k=1,2,3`. This is an integral specialization of the moment matrix. `NO_FORCED_LINK` to the arithmetic curve or to physical reconstruction accuracy.

**Steering.** The ideal action `(b,k,ξ) ↦ (b,π_{A(b)}(k),ξ)` uses measured bits `A(b)` at the cell base to permute cell indices. Under the paper's separation, orientation and circuit hypotheses the actual passage on its success set has exact destination index and `O(L^(−P))` errors in base and offset for prescribed fixed `P>0`. At fixed settings the map is injective and preserves section flux on regular joint levels. Absolute omitted flux is `O(L^(−P))` in encounter units for the whole union. Physical time still advances (`391-III/main.tex:110-146`, `391-III/main.tex:269-279`, `391-III/main.tex:1005-1024`).

Paper I removes strips so outputs identify the discrete settings. If input and output fluxes are `Φ_i,Φ_o` and losses `e_i,e_o`, then `Φ_o−e_o=Φ_i−e_i`. From growing available flux the authors select fluxes near the **same** positive constant. For geometrically increasing scales the total loss is bounded by `C Σ L_j^(−c)` and can be made smaller than the starting flux (`391-I/main.tex:434-459`). C3 and C6 test the ideal finite bijection and loss identity, including what fails when branches merge. C4-C5 show how reversible maps can reset or contract a projection with a blank auxiliary system. `NO_FORCED_LINK` from these tests to openness or stability of the physical flow.

### 3.4 The exact output law

`STATED` Use units with total mass and gravitational constant one. Let `R` encode mass ratios. Take a launch law computable relative to `R` with strictly positive continuous density, and a positive `R`-computable time. If the solution has survived, read one Cartesian position or velocity coordinate `z` of any body. For `abs(z)<4` return the empty word. In the band `2^(2^j) ≤ abs(z) < 2^(2^(j+1))` return word number `ν₂(j)`, ordered by length then lexicographically from zero. The empty word counts as success. Failure to survive produces no output (`391-IV/main.tex:121-159`).

Through five bodies the word law is computable in total variation relative to `R`. For six or more there is an experiment-dependent universal prefix-free machine with unconditional weights `μ{output w}=Σ_{U^R(p)=w}2^(−length(p))`. Thus survival has probability `Ω_U^R`, Martin-Löf random relative to `R` (`391-IV/main.tex:128-148`, `391-IV/main.tex:188-204`). The theorem identifies a law of an ensemble. It requires no assignment of a program to each launch.

**Why equality follows.** The pair delays a miss until a program halts and the speed lies in a suitable band. Relative to a reference universal word law `M`, the reserved-prefix lemma requires `ΣP<1`, `P≥cM` and stagewise deficits `P−P_s≥c(M−M_s)` for suitable increasing effective approximations. For dyadic `0<h=2^(−l)<min(c,1−ΣP)`, the last inequality gives `P−hM=sup_s(P_s−hM_s)` pointwise. The differences need not increase. This supplies enumerable residual weights alongside the reserved prefix (`391-IV/main.tex:428-455`, `391-IV/main.tex:1433-1470`). C7 tests band boundaries, fair-bit weights and a finite residual overshoot when only the final domination holds. `NO_FORCED_LINK` from finite enumeration to universality or randomness.

### 3.5 The semiclassical and computational limits

`STATED` Suppose initial Husimi laws converge weakly to a probability `μ` on collision-free phase space, with almost surely no finite collision by time `t>0`. For `t_h→t`, on the product of the one-point compactifications of position and momentum, Paper V gives

    ν_(h,t_h) → (Φ_t)_*(1_{T>t} μ) + μ{T≤t} δ_(∞,∞).

The two infinities are distinct coordinates. For a phase density, taking the semiclassical limit and then enlarging the detector gives survival probability. Enlarging first gives 1. In the plane and space with positive density almost everywhere, these answers differ at each positive time exactly from six bodies on (`391-V/main.tex:125-155`, `391-V/main.tex:220-238`, `391-V/main.tex:256-283`, `391-V/main.tex:5809-5819`). C8 illustrates the order of limits with an escaping atom. `NO_FORCED_LINK` to quantum propagation. On diverging observation times with position divided by `1+t_h`, the minimum subsequential mass at joint infinity includes complete superlinear escapes too, so this threshold is five (`391-V/main.tex:5855-5870`).

**A detector can be computable without a computable cutoff.** In the six-equal-mass Gaussian example at time one, each limiting bounded rational window probability is computable. A miss has two terms, true escaped mass `1−s` and undetected survivors `s−q(r)`. Any radius function giving `s−q(r(k))≤2^(−k)` for all `k` computes the halting problem. Conversely that oracle supplies a common bound for position, velocity and joint tests. Along any computable nondecreasing unbounded positive radius sequence, the errors decay more slowly than every computable positive nonincreasing sequence tending to zero (`391-IV/main.tex:8241-8264`, `391-V/main.tex:6661-6726`). The discontinuous test of the atom explains why a computable compactified law can have a noncomputable mass there (`391-IV/main.tex:8321-8343`).

---

## 4. Comparator audit for Families 389-391 (static)

**Statement audit.** The nineteen challenge sources below contain 22 target theorem bodies with `sorry`. A textual scan found no declarations or markers for `axiom`, `opaque`, `unsafe`, `native_decide`, `implemented_by` or `extern`. All 504 challenge configurations permit exactly `propext`, `Quot.sound` and `Classical.choice`. Each of these nineteen enables independent replay. This describes configuration and visible assumptions only. It cannot establish consistency, non-vacuity or proof dependencies. The nineteen solution modules were absent from the staged checkout. No compilation or replay was performed. The release itself gives a repository-wide estimate of about 42% of headline results formalised and cautions about possible errors (`README.md:9`, `README.md:22`).

**Elaboration state.** Across the directory 28 challenge files including all six inspected for 390 reset the auxiliary-lemma state via `auxLemmasExt.setState` (for example `CosmicCensorship.lean:300`, and ten occurrences in `CauchyHorizonBranching.lean`). A further file uses `modifyState` (`EinsteinFour.lean:98`). This changes elaboration state without declaring an axiom. Actual verification still requires the proofs.

### 4.1 Family 389 and the scope of the formal statements

| File | Conclusion | Scope |
|---|---|---|
| `GrandRiemannHypothesis.lean:300-325` | Standard and Rankin-Selberg incomplete products away from `S` have zeros in `Re s>0` only on `Re s=½` and poles there only on `Re s=1`, simple | No completed function or eigenspace multiplicity |
| `GeneralizedRamanujan.lean:297-322` | Almost-square-integrable matrix coefficients on a central shell at every place and unit-modulus Satake parameters at spherical finite places | The shell estimate uses dense test vectors and every exponent greater than 2 |
| `GlobalLanglandsGroup.lean:313-388` | Compact `K` and cuspidal correspondence with irreducible unitarisable representations of `ℝ × K` | Exact unramified comparison and Galois compatibility, without full ramified parameters |
| `LanglandsFunctoriality.lean:310-324` | Transfer along a continuous homomorphism from a product of general linear groups to a general linear group | Isobaric output with comparison where all inputs are unramified |
| `BlochKato.lean:631-658` | For geometric representations of weight −1 the finite local conditions identify geometric extensions and the order at zero is the Selmer dimension | Omits mixed weights and leading terms |
| `HasseWeil.lean:370-401` | Meromorphic continuation and functional equation, with completed zeros on `Re s=(m+1)/2` in degree `m` | Bad factors, completion scale and gamma shifts are existential with constraints |
| `StrongArtin.lean:327-339` | Cuspidal match for irreducible finite Galois representations | Exact unramified locus and geometric Frobenius comparison there |
| `GaloisReciprocity.lean:1144-1175` | Irreducible geometric representations correspond to algebraic cuspidal data over number fields | Includes local comparisons, weights and real signs. Geometric origin is separate |

**Scope of certification.** None of these targets directly asserts the construction of the tensor curve, the price or the Hilbert-Pólya operator. In the first target `Sound` constrains the diagonal, norm, compact subgroups, coset representatives, measures and quotient (`GrandRiemannHypothesis.lean:239-290`). Cusp existence in each positive rank is a **separate conjunct** in the conclusion (`GrandRiemannHypothesis.lean:317-321`).

**A consequence of varying the omitted places.** `DERIVED` Assume the first target. For an allowed choice of Satake data away from `S`, remove one more place `v`. The new incomplete function equals the old one times the local Euler polynomial by the convergent products and meromorphic continuation. For a parameter `α` of modulus greater than one, every zero of `1−αq_v^{−s}` strictly increases the order. In the positive half-plane this can happen only on real part `½` or `1`, hence `|α|=√q_v` or `q_v`. The latter is impossible because the self-pair also has parameter `α²`, whose factor would vanish in the nonvanishing region `Re s>1`. Even the former requires infinitely many poles on `Re s=1` for that self-pair to cancel the local zeros. The displayed order restrictions alone do not impose a finite pole count. This argument gives a weaker conclusion than the separate Ramanujan target.

### 4.2 Family 390

| Target | What the statement requests | Scope |
|---|---|---|
| `CosmicCensorship.lean:730-735` | For all sufficiently large orders, a nonempty relatively open family with past completeness, visibility, finite arrival, two singular ends and smooth extension | `CosmicCensorship.lean:657-659` tests access to a future-complete light ray. `CosmicCensorship.lean:699-724` uses transverse affine lengths, unbounded `t² abs(K)` near zero and passage through a nonempty horizon. |
| `CauchyHorizonBranching.lean:1723-1729`, `CauchyHorizonBranching.lean:1753-1763` | Observable branching in two open families | The first has full visibility and smooth passage off one generator (`CauchyHorizonBranching.lean:1644-1657`, `CauchyHorizonBranching.lean:1677-1689`). The second has a visible initial slice, an open black region and smooth passage through a crease. |
| `BlackHoleFormation.lean:1203-1244` | Along a perturbed line of pulses, `B < C`, with a common source and both equality cases | The line has fixed memory and increasing rest mass and directional energy. The target omits the fixed-flux curves and horizon area laws. |
| `StableNakedSingularities.lean:1456-1484` | Open basins with common profile and exponent in any nonempty open subset of some `(x,y)` with `2 < x < y ≤ 2 + 4/J` | Every positive mass occurs with smooth data (`StableNakedSingularities.lean:893-902`). No prescription of each exact exponent. |
| `MultipleVacuumSingularities.lean:1150-1176` | Any closed connected smooth three-manifold, any `Λ`, any positive finite number of causally unrelated regions | Local observers, independent open ranges for exponents within a common interval. |
| `AntiDeSitterCosmicCensorship.lean:787-808` | In each open neighbourhood of empty AdS, an open family with smooth crossing and nonresiduality of its no-crossing alternative | Separate boundary problem with `Λ = −3` and compactified spatial jets (`AntiDeSitterCosmicCensorship.lean:644-652`, `AntiDeSitterCosmicCensorship.lean:766-779`). |

### 4.3 Family 391

These are static targets in dimensions two and three except where the table specifies space.

| File | Conclusion | Restrictions |
|---|---|---|
| `NewtonianEscapeThreshold.lean:39-51` | Almost-sure global motion for 2-5 bodies and positive volume of forward escape from 6 on, with lifetime in any prescribed open positive interval | Arbitrary positive masses, Lebesgue volume. No claim of interior |
| `SuperhyperbolicEscapeThreshold.lean:40-54` | Almost-sure finite mean asymptotic velocities through 4 bodies and positive volume of complete superlinear escape in **both** time directions from 5 on | Arbitrary positive masses, Lebesgue volume |
| `NewtonianHaltingProbability.lean:61-74` | Time-one survival equals a universal halting probability. Exact joint weights for survival and each decoded index | At least 6 bodies, masses 1/n, standard Gaussian, machine may depend on coordinate |
| `NewtonianSemiclassicalEscape.lean:96-113` | The fixed-radius limit gives classical survivors in a ball. Enlarging first gives one. The two limits differ iff n ≥ 6 under equivalence to volume | Positive time, initial Husimi convergence to an absolutely continuous probability. The threshold additionally needs reverse absolute continuity |
| `NewtonianEntanglement.lean:105-126` | Existence of product launches with zero initial entropy. For normalized pure families with the same Gaussian limit, divergence across every nontrivial particle cut uniformly on compact time sets away from zero | Six masses 1/6 in space, standard Gaussian physical positions and velocities. Compare the wider manuscript hypotheses at `391-V/main.tex:6458-6475` |
