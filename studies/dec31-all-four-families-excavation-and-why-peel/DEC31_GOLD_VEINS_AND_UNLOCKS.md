# Five research questions after the December 31 release

Citation keys follow `DEC31_FAMILIES_389_390_391_EXCAVATION.md`. A reference such as `388-V/main.tex:2188-2200` points into the corresponding preprint's `build/main.tex`. **STATED** records manuscript claims. **DERIVED** is an argument below, conditional on any cited inputs. **CHECKED** covers only exact finite calculations in `verify_dec31_cross_family_operators.py`. **OPEN** marks a proposed investigation or remaining gap. No priority claim is made.

| Question | Strongest conclusion here | First decisive test |
|---|---|---|
| 1. Can buoyancy destroy a returning profile? | A conditional restart argument for small scalar forcing | Verify uniform decay relative to the fitted pose on one fixed block |
| 2. Which scalar perturbations can survive an echo? | A conditional essential radius and linear decoupling | Isolate the remaining scalar multipliers above the threshold |
| 3. Can Newtonian failure contain a ball? | A density criterion and an obstruction to effective certification | Bound the pullback of one missed encounter |
| 4. Which arithmetic information survives finite precision? | A sharp precision law and an obstruction to lifting | Measure the last Smith exponent and test saturation separately |
| 5. Can one record both control and reverse a disturbance? | Matching bounds at one alphabet size and a strict gap above it | Count reachable states for each message history |

## 1. Buoyancy near a returning fluid profile

**STATED.** Moving classes with open basins have transverse rank four (`388-V/main.tex:265-291`). The late-kick corollary at viscosity one allows a smooth compactly supported force only on the first half of the remaining interval of length `r²=T−t_a`, plus finitely many specified jumps. With no jumps, the cost is

    I = ∫ min(‖h(t)‖₃, r^{1/4}‖h(t)‖₄) dt,
    |ΔT|/r² + |Δz|/r + d_P(Y′,Y) ≤ C I     if I < ε.

The constants are uniform by class. How late the pulse must start depends on the launch, uniformly on compact subsets of the basin (`388-V/main.tex:2485-2510`). A persistent force lies outside this statement.

### A conditional argument for viscous Boussinesq flow

Take on ℝ³ the solenoidal Navier-Stokes equation with force `θe₃` and `θ_t+u·∇θ=κΔθ`, `κ≥0`. Set viscosity to one. For viscosity `ν>0`, change time to `νt`, velocity to `u/ν`, temperature to `θ/ν²` and diffusivity to `κ/ν`. Testing with `θ³` gives `‖θ(t)‖₄≤Θ=‖θ₀‖₄` by incompressibility. A half-window costs at most `r^{9/4}Θ/2`. In a zoom of length `ℓ` the force is `ℓ³ θ(t+ℓ²τ,z+ℓy)e₃`, of spatial fourth norm at most `ℓ^{9/4}Θ`. This also covers diffusion tails.

**DERIVED, conditional on the uniform fit and tracking graph in Paper V and classical local continuation.** For a stable class, velocities sufficiently close in `L⁴` to its compact pose set, with sufficiently small `Θ`, yield finite-time divergence of the velocity norm in `L⁴` along a sequence. Take strong launches in `H^m_σ × H^m` with integer `m≥4`. These conditions define a nonempty open set there by solenoidal approximation and Sobolev embedding. The conclusion concerns selected scales. Uniqueness of the singular site for the coupled system is outside the argument.

1. **Fit an unforced reference at each restart.** In current units let `v` be the velocity, `Y₀∈P` a nearby pose and `e=‖v−Y₀‖₄`. Write `(d,c,Y)` for the fitted remaining time, centre and pose. Then `|d−1/2|+|c|+d_P(Y,Y₀)≤C e`. For large `h`,

       ‖X_h(v;d,c)−F_h Y‖₄ ≤ C exp(−βh) e,
       X_h(v;d,c)(y) = ρ (S_{d−ρ²/2}v)(c+ρ y),    ρ=exp(−h).

   The factor `e` matters. The fit puts `(X₁,F₁Y)` on the tracking graph. At scale time one their difference is `O(e)` by smooth positive-time evaluation and the fit, with equality of the two states at the reference pose. Apply the graph estimate from that time and take a finite cover of `P` (`388-V/main.tex:2107-2120`, `388-V/main.tex:2188-2244`, `388-V/main.tex:2631-2639`). Choose one fixed `h` so the coefficient is below `1/4`.
2. **Compare on a fixed regular interval.** Shrink the neighbourhood after fixing `ρ` so `|d−1/2|<ρ²/8`. The block ends at `τ=d−ρ²/2`, uniformly before `1/2`. Compactness and local dependence give a common bound for the unforced trajectories up to `1/2−ρ²/4`. In these units the forced trajectory differs by at most `C_ρ ℓ^{9/4}Θ` in `C_τ L⁴` through the block. Indeed the direct integral costs at most a constant times the length times the forcing bound. The bilinear term on length `a` costs `Ca^{1/8}` times the product of the two sup norms (`388-V/main.tex:1756-1775`). Subtract the equations, absorb the linear terms on sufficiently short pieces and close the quadratic estimate by continuity. Finitely many pieces suffice, independently of the block number.
3. **Continue before iterating.** The continuation input is that bounded velocity in `L^∞_t L⁴_x` together with the scalar bound precludes an earlier strong endpoint. Applying a derivative of the projected heat semigroup from `L⁴` to `L^∞` costs `C(t−s)^{−7/8}` by heat scaling and bounded projection on `L⁴`. The integrand before this operator is bounded in `L⁴` by `‖u‖₄ ‖∇u‖_∞+Θ`. Short intervals therefore bound `∇u` by absorption, starting with the finite initial gradient. The differentiated scalar maximum principle then bounds `∇θ`, also for `κ=0`. The differentiated energy estimate has coefficient `C_m(1+‖∇u‖_∞+‖∇θ‖_∞)` multiplying the sum of squared Sobolev norms, by the transport commutator estimate and divergence cancellation. This supplies the bounds for local strong continuation on each finite block.
4. **Close the iteration.** Start with `ℓ₀=1`. Re-centre by `ℓ_n c_n`, advance by `ℓ_n²τ_n` and set `ℓ_{n+1}=ρℓ_n`, choosing `F_hY_n` as next reference. The change of spatial units multiplies the difference norm by `ρ^{1/4}`. Thus

       e_{n+1} ≤ e_n/4 + C_ρ Θ ρ^{9n/4}.

   Small initial error and small `Θ` keep the sequence in the fitted neighbourhood and force geometric decay. B8 checks the scaling and a sample geometric convolution. The clock increments sum to a positive finite time. Since `P` is compact and excludes zero (`388-V/main.tex:1830-1842`), the physical norms exceed `c₀ℓ_n^{−1/4}` eventually for some `c₀>0`. This precludes strong continuation through the limit.

**Review priority.** Check the fitted graph estimate in step 1 independently. A bound independent of `e` would require care. The returned error must fit inside the restart radius, which in step 2 shrinks with `ρ`. One could instead seek uniform bounds up to each fitted endpoint minus `ρ²/2` on a neighbourhood fixed in advance. Full tracking with a single limiting time, site and pose at every intermediate zoom is a stronger target. B4 alone implies none of this (`NO_FORCED_LINK`).

### Why the magnetic problem changes

At zero field, resistive induction linearises to `B_t=∇×(u×B)+ηΔB`. Its parabolic scaling is that of velocity. Paper I uses the **imposed** motion `h` and a linearised seed-to-target map (`388-I/main.tex:224-258`, `388-I/main.tex:268-273`). **OPEN.** On divergence-free rescaled data at fixed `η/ν>0`, estimate powers of the induction return on a moving class after undoing its closing rotation. Strict contraction would support a nonlinear test of the quadratic Lorentz force. A growing multiplier obstructs linear attraction to that class, a unit multiplier requires further analysis, and neither counts the codimension of all blowup data. Field reversal fixes zero and supplies no tangent mode. The inviscid limit is outside the positive viscosity interval. The cancellation at zero loss in A3 concerns imposed retracing alone.

## 2. A scalar on the vacuum background

**STATED.** For unrestricted reduced gravitational data of admissible order `1≤j≤J`, exponential contraction holds precisely for `j>j_c=½+1/κ_*=(ν−1)/(ν−2)`. Below the threshold smooth pairs still decay. This concerns the reduced equations and does not give instability for constraint data (`390-V/main.tex:27314-27340`, `390-V/main.tex:27448-27466`). The scalar comparisons in `390-I/main.tex:481-500` vary both topology and allowed perturbations.

**DERIVED.** At a constant scalar background for `Ric(ĝ)=dφ⊗dφ`, `□_ĝ φ=0`, the derivative of the stress vanishes, and varying the metric in the wave operator on a constant also gives zero. Thus the linearisation splits. Metric-only feedback cannot sense or actuate the scalar block at first order. A constant shift can be removed only when the boundary conditions and state space admit it.

### A test of the essential spectrum

Assume the rescaled scalar equation on the periodic working ball meets the seam, regularity and pure-outflow hypotheses of the wave period theorem (`390-III/main.tex:16602-16651`). Use unrestricted pairs in `H^j × H^{j−1}` and both wave signs. **Conditional prediction with derivation.** For its one-period map `M_φ`,

    r_ess(M_φ) = exp(P[1 − (j−½)κ_*]).

The scalar added for the polarisation construction in `390-III/main.tex:11065-11075` has the same transport weight (`390-III/main.tex:11126-11134`). It is discarded there. For the scalar alone, a phase covector `k` transports action by `div_ĝ(|a|² ĝ^{-1}k)=0`. With `ĝ=e^{2ℓ}g`, its slice flux density is `e^{2ℓ}√|det g| |(g^{-1}k)^τ| |a|²`. Taking square roots and weighting a spatial half-density at order `j` gives norm transport comparable to

    exp(−Δℓ + (j−½)Δlog|ξ|).

Here `ξ` is spatial frequency and `|(g^{-1}k)^τ| ≍ |ξ|` on compact spacelike slices. The omitted endpoint factors must be uniform over surviving rays. Over `n` periods the first exponent is `nP+O(1)`. The least mean redshift is `κ_*`, attained on the marked ray. Longer segments violating the corresponding upper bound with any fixed positive slack would give a trapped invariant occupation measure violating minimality (`390-V/main.tex:26896-26905`, `390-V/main.tex:27361-27402`). The marked orbit supplies the reverse bound. Taking the nth root and using equality in the pure-outflow theorem gives the prediction.

**OPEN.** Verify the scalar seam spaces and coefficient bounds, then enclose the discrete spectrum outside a circle strictly between this radius and one when `j>j_c`. Only finitely many multipliers can remain there. At or below the threshold no compact additive correction can give exponential stability. Above it, one transverse multiplier outside the unit disk obstructs linear attraction. A unit multiplier by itself gives no codimension theorem. Even in vacuum the quadratic obstruction on the neutral subspace becomes `mQ(x)` after `m` periods. For `Q=(x₁x₂,0)` the axes pass separately and their sum fails (`390-IV/main.tex:309-339`).

### A separate test for visibility

To obtain a nonlinear Einstein-scalar theorem one still needs the constraints, estimates coupling the scalar stress back to the metric, and control of the exterior. **STATED.** In vacuum the same emitter tails can coexist with an empty black region, with a black region and visible tails, or with hidden tails. At `b=C` null infinity is complete yet every emission still reaches every generator. Concealment occurs only for `b>C` (`390-VI/main.tex:224-269`).

**DERIVED.** No classifier on the full family of experiments using a fixed finite list of continuous linear news readings, plus angular energy flux, memory and the common core, can decide concealment. Given the list, the second experiment of `390-VI/main.tex:27250-27289` gives a curved slice with those quantities fixed and both thresholds in its interior. Two points on opposite sides of `C` have identical inputs and different labels. The theorem chooses the common flux and memory. It leaves room for nonlinear or infinite observations. GR1-GR3 check the quartic normal form, truth table and a finite illustration only. `NO_FORCED_LINK` from linear control to global censorship.

## 3. Can Newtonian failure contain a ball?

**STATED.** From six bodies on the manuscript gives positive phase volume of forward explosions. Simon's question concerns interior of **failure of global motion**, a broader event (`391-I/main.tex:129-147`, `391-I/main.tex:166-168`). A zero-volume collision exception cannot simply be discarded in a pointwise argument.

### Two reductions and a quantitative obstruction

**DERIVED, topological criterion.** In collision-free launch space put `S_m^±={T_±>m}` for positive integers `m`. These sets are open by lower semicontinuity (`391-I/main.tex:241-246`). Global failure has empty interior iff every `S_m^+` is dense. Indeed time reversal then gives density for both signs and Baire gives density of their intersection. Conversely every global launch is in every such set. Thus interior would force a **uniform finite deadline on a smaller ball**, after reversal if needed. Equivalently test positivity of `μ(B∩S_m^+)` for each rational ball in the domain and each `m`, with any one full-support probability.

The criterion even has an effective consequence. Use units with total mass and gravitational constant one and let `R` supply the binary digits of the mass ratios, terminating at dyadic rationals. Both survival sets are effectively open relative to `R` by the forward result and time reversal (`391-IV/main.tex:121-126`, `391-IV/main.tex:815-844`). Under the density hypothesis, inside any rational launch ball search successively for nested closed rational balls of radii below `2^{−m}` in the preceding interior and in both survival sets at stage `m`. Inclusion can be certified by finite open covers. This produces an `R`-computable global launch in each ball. Termination for every ball is the unresolved part.

**DERIVED, missed mass.** Take the experiment of `391-IV/main.tex:128-143` with at least six bodies, positive computable time relative to `R` and an `R`-computable law with strictly positive continuous density. For **every** `R`-effectively open sound certificate `U⊆{T₊≤t}`, the missed probability

    δ = μ{T₊≤t} − μ(U)

is positive and Martin-Löf random relative to `R`. Indeed survival has probability `Ω` of a universal machine (`391-IV/main.tex:196-204`), while `u=μ(U)` is approximable from below (`391-IV/main.tex:740-745`). Equality `Ω+u=1` would make `Ω` computable relative to `R`. For the stronger claim take the machine's word law and add `u` to the empty word. Using the same enumerations and increasing approximations to `u`, this augmented law dominates the original law and its remaining deficits with constant one. Its total is below one. The reserved-prefix construction (`391-IV/main.tex:1445-1470`) therefore realises `Ω+u` as another universal halting probability. Reflection preserves randomness (`391-V/main.tex:6744-6749`). This rules out effective open coverage up to null sets. It does **not** rule out a single open ball.

### The dynamical test

One exact similarity sends `(x,u)↦(a²x,u/a)` and multiplies duration by `a³` (`391-I/main.tex:872-883`). Repetition with shrinking durations forces shrinking diameters. Thus a periodic orbit up to this similarity cannot supply forward explosion, whatever its multipliers. The construction has **two** lengths, `V⁻²` and `LV⁻²`, with `L→∞`. In the six-body spatial example `L=V^{14/5}` gives flight time of order `V^{−1/5}` and available flux of order `V^{1/5}` (C1). E4 shows only that a conformally symplectic matrix can contract.

**OPEN.** Approximate every constructed launch by forward ordinary ones. At a late cut with fixed cell base the virtual displacement `Δ_n m_n`, `Δ_n=L_n^{−1/5}`, `m_n=∂_yaw Z_T` at the reference labels, makes the pair miss. Perturbations of order `L_n^{−2}` within the indicated branch are allowed. Sites scatter and the binary remains bound (`391-I/main.tex:5792-5817`, `391-I/main.tex:5820-5834`). Seek a smooth lift `Ψ_n` from virtual coordinates to launches on the entire segment, returning the original launch at its start and realising the missed cut at its end, with

    Δ_n ∫₀¹ ‖DΨ_n(y_n+s Δ_n m_n) m_n‖ ds → 0.

The fundamental theorem of calculus then proves the approximation. Full inverse norms are unnecessary. Branch loss along the segment or failure of this directional bound defeats this route. Even success would leave other launches untreated. Almost-everywhere growth bounds do not cover them. Likewise positive volume at the exact powers `6/5` and `3` remains open despite support at those endpoints (`391-IV/main.tex:8311-8319`).

## 4. Arithmetic reconstruction and its limits

### 4.1 Replace the input before claiming an independent zero count

**STATED.** Positivity of the polarised height after quotient by the null space yields a Hilbert space. Normalised pullback is unitary (`389-guide/guide.tex:343-356`, `389-II/paper.tex:174-198`). A real spectrum does not identify all zeros. The dependency audit gives three distinct entry points.

| Input | Where it enters |
|---|---|
| Dedekind critical-line theorem | The discriminant term of the half-space estimate in `389-I/paper.tex:7672-7676` |
| Scalar critical-line and counting results | The scalar section cost in `389-I/paper.tex:11926-11949` |
| Dedekind location through cyclic restrictions, Artin holomorphy for nonnegative orders | The finite Galois cost in `389-I/paper.tex:11953-12012` |

Paper II explicitly separates divisor comparison from harmonic realisation (`389-II/paper.tex:275-286`). This is a dependency of the stated proof. It would be circular to reuse that cost as an independent proof of its own input.

**OPEN.** Recover the trace for the trivial coefficient over every number field without those inputs, including independent growth bounds. For `h∈C_c^∞(0,∞)`, set `Lh(z)=∫₀^∞h(x)e^{zx}dx` and `m(t)=dim ker(D₁−t)` from the operator. The target in `389-guide/guide.tex:436-465` is

    Σ_v I_v(h) = Lh(−½) + Lh(½) − Σ_t m(t)Lh(it).

The finite local term is `(log q_v)Σ_{j≥1}q_v^{−j/2}h(j log q_v)`. The tests avoid zero, where the discriminant also enters.

**DERIVED, why this target suffices.** Suppose both multisets of exponents, `it` and `s−½` for nontrivial zeros, are locally finite in a fixed vertical strip with polynomial counting bounds. Subtract the explicit formula with the same local terms. Write `a_z` for the signed multiplicity difference. Translate a fixed test `g` right by `y≥0`. Then `Σ a_z Lg(z)e^{zy}=0`. Laplace transformation in `y` far enough to the right gives `Σ a_z Lg(z)/(w−z)=0`. Repeated integration by parts gives rapid decay of `Lg` in the strip, so the sum continues normally off its discrete poles. Every residue vanishes. At any one exponent choose a test with nonzero transform there, forcing `a_z=0`. This closes the uniqueness step only. An argument depending on even one imported location estimate still fails the independence test.

### 4.2 What a finite observation can recover

A triangular extension has the same traces of powers as its split diagonal. A good Frobenius fixed point `(1−φ)^{-1}c(φ)` instead moves with the extension. Differences of readings `Y_i−v_{ij}U` cancel each unknown origin. The chosen witness in XI is invertible modulo the maximal ideal (`389-guide/guide.tex:1127-1140`, `389-XI/paper.tex:406-446`). D10 exhibits the trace blindness with a Jordan block.

**DERIVED, precision theorem.** Suppose an integral square matrix `M` invertible over the fraction field has Smith exponents `e₁≤⋯≤e_d` over a discrete valuation ring with uniformiser `ϖ` and residue size `q`. A consistent system modulo `ϖ^w` has `q^{Σ min(w,e_i)}` solutions. In coordinates with `PMQ=diag(ϖ^{e_i})`, the ith input can vary by multiples of `ϖ^{max(w−e_i,0)}`. Consequently `Xu` is fully determined modulo `ϖ^w` iff column `i` of `XQ` is divisible by `ϖ^{min(w,e_i)}` for every `i`. This follows by testing each kernel generator separately. D12 exhausts the 729 linear targets modulo 27 for difference rows `(1,1),(0,9)`. The nine inputs in a fibre give a unique `ax+by` precisely when `9` divides `b−a`.

The same loss controls perturbations of **both** inputs. For integral `u`, `Mu=b` and errors `ΔM,Δb` divisible by `ϖ^w`, if `w>e_d` then `I+M^{-1}ΔM` is integrally invertible. Hence

    u′−u = (I+M^{-1}ΔM)^{-1} M^{-1}(Δb−ΔM u)

has precision at least `w−e_d`. A perturbation in the last Smith direction of the right side attains this worst case. Even with Hankel overlap the boundary can be singular. In Curve V the published determinant estimate costs `Jv_p(P₀)` (`389-V/paper.tex:24337-24362`). For `P=X²−bX+3`, `J=4`, D10 gives `(2,2)` at `b=0` and `(0,4)` at `b=1`. At `b=0` the matrix has diagonal zero and off-diagonal 9. Changing that one shared reading by −9 destroys invertibility. C2 gives the same splitting for an integral specialisation of the tidal moments (`391-III/main.tex:436-466`). These are statements about linear systems. `NO_FORCED_LINK` to global heights or real-valued measurement accuracy.

**An independent limit.** For a profinite module `B`, lifting a continuous functional from order `s` to `s+r` tests annihilation of `B[ϖ^r]`. An integral lift tests annihilation of the smallest closed saturated submodule `S(B)`. Thus every finite order together tests only the **closure of torsion**. For the common-residue submodule of `∏_{n≥1} O/ϖ^n`, each projection lifts the residue at its own order. Continuous integral functionals kill finite-support torsion, dense in the residue kernel, and then factor through the residue field, hence vanish. The residue has no compatible lift. At integral packet points a torsion bound `r_x` restores a single test at `s+r_x` (`389-XXV/paper.tex:42787-42807`, `389-XXV/paper.tex:42847-42875`, D11). **OPEN test.** Seek a uniform bound over a specified family of points. An unbounded sequence of exponents in their torsion submodules rules out that proposed bound. It does not contradict the pointwise theorem.

### 4.3 Cycles, special values and local comparison

* **Cycles.** The order formula `ord₀ L^S(X^!,s)=dim H¹_{g,S}(F,X)−dim X^{Γ_F}` is stated for geometric representations (`389-XIII/paper.tex:228-258`). For a smooth projective threefold use `U=H³_ét(X̄,ℚ_p)(2)`, `W=AJ(CH²(X)_hom⊗ℚ_p)`. The corank of `S₁/S₀` is `dim H¹_f−dim W`. Finiteness allows nonzero torsion. Pair candidate classes with a basis of the **whole** dual Selmer space via the stationary cup-degree matrix (`389-guide/guide.tex:1542-1554`, `389-guide/guide.tex:1577-1593`). **OPEN test.** For a product of three elliptic curves first isolate the triple tensor summand from the degree-one factors. On a summand of known Selmer dimension `r≥2`, exhibit `r` projected cycles with a certified nonzero minor of size `r`. Full row rank with fewer cycles is insufficient. An effective calculation needs a basis, a justified comparison and precision beyond the last Smith loss.
* **BSD and Hodge.** For an abelian variety of dimension `g`, rank `r` and field degree `n`, Paper XV imports numerical BSD in the comparison `D_A^*(0) = vol G₂ / vol G₁ = (2π)^{r−ng} L^{(r)}(A/F,1)/r!` (`389-XV/paper.tex:187-206`, `389-XV/paper.tex:212-233`). Once the order and finiteness of the Tate-Shafarevich group are given, the equality with the volume ratio is equivalent to that numerical formula. The geometric realisation criterion extends beyond weights zero and one under an allowed-module hypothesis (`389-guide/guide.tex:1511-1521`). Realisation of a representation does not construct algebraic cycles for arbitrary Hodge classes. `NO_FORCED_LINK`.
* **Arithmetic cohomology.** Periodic unfolding and the weighted jump formula are already proved in VII.A (`389-VII.A/paper.tex:7331-7346`, `389-VII.A/paper.tex:7363-7369`, D3). A jump-preserving encoding on the entire scale axis cannot have compact support. **OPEN test.** For a proposed comparison retaining one period and the gluing map, compute the induced map on automorphisms over a finite place. For the marking in `389-III/paper.tex:154-171`, time zero includes `I_v × SU(2)` while measured inertia is `I_v × {1}`. Collapsing that distinction rules out full faithfulness on these marked objects even with the correct period. The comparison with the proposed analytic stack remains open (`389-guide/guide.tex:253-260`).

## 5. What delayed control costs

These results concern specified discrete models. The printed control laws motivate them (`388-IV/main.tex:387-401`, `390-IV/main.tex:571-592`, `391-III/main.tex:110-146`). `NO_FORCED_LINK` to implementation by a fluid, a vacuum metric or a Newtonian encounter.

### 5.1 Precision of a delayed predictor

**DERIVED, CHECKED in B2.** For `x_{i+1}=A x_i+b_i+f_{i+1}`, real model gain `m=A+ε`, integer delay `d≥0`, use

    b_i = −m^{d+1} x_{i−d} − Σ_{k=1}^d m^k b_{i−k}.

The homogeneous transition on `(x_i,…,x_{i−d},b_{i−1},…,b_{i−d})` has characteristic polynomial

    z^d [ z^{d+1} + ε Σ_{k=0}^d m^k z^{d−k} ].

For nonzero `z`, subtract the command from the plant equation and eliminate the delay registers, writing the current command as `(z−A)x_i`. The registers have triangular pivots `z` repeated `2d` times. With `S=Σ_{k=0}^d m^k z^{−k}` the determinant is `z^{2d}[(z−A)S+m^{d+1}z^{−d}]`. Telescoping gives `z^{2d}(z+εS)`. Polynomial identity extends it to zero.

The product of the roots of the bracket gives the necessary condition `|ε| |m|^d<1`. Comparison on the unit circle gives sufficiency of `|ε|Σ |m|^k<1` by Rouché. For `m≥0, ε≤0` the latter is **exact**. If it fails the bracket is nonpositive at one and has a real root at least one. For `d=1` the full real test is `|mε|<1` and `|ε|<1+mε` by the quadratic disk criterion. At `m=2, A=7/3` the product passes but a root equals one. Exponential precision in delay follows for model modulus bounded away from one on the expanding side.

### 5.2 Counting the retained record

**DERIVED.** For finite nonempty sets, if all histories from `X × F^N` inject into final plant and archive `E × A_N`, then

    |A_N| ≥ ⌈ |X| |F|^N / |E| ⌉.

Count images. The archive includes **every** retained record outside the plant. For a single reset from a blank auxiliary state, with no fresh disturbance and a singleton target, this gives `|A|≥|X|`. Swap attains equality (C4). In a continuous symplectic example a contracted projection transfers amplitude to a second pair (C5). No finite cardinality cost follows for that continuum without specifying a discretisation.

### 5.3 When sensing and storage can share one record

**DERIVED, CHECKED in F1-F2.** Let `A≥2` be an integer. Take the same scalar plant with integer states and commands. The controller learns only a message transcript, chooses a common command for each transcript, and then a fresh digit `f∈{0,…,m−1}` arrives. Require all states to stay in a fixed finite set of size `L`. Count possible transcripts, including any side information used to choose commands. The costs below are logarithms of counts in a common base.

**Equality at `m=A`.** Take `X={0,…,A−1}`. For the first `d` steps use zero commands. Thereafter read `x_{i−d} mod A`, append that digit to the archive and apply `−A^{d+1}(x_{i−d} mod A)`. Inductively the state is the integer represented by the last at most `d+1` digits, starting with `x₀`. The sensed residue is exactly the oldest digit. Multiplication shifts, the command removes that digit and the disturbance appends the next. For `N≥d`, the archived prefix and the final state padded to `d+1` digits reconstruct the whole input. The archive has `A^{N−d}` possibilities, attaining §5.2 for `L=A^{d+1}`. The same digits serve as measurements. This is reversibility of the complete history map on its allowed inputs.

**Strict gap for `m>A`.** After `n` steps let `H_n` count transcripts, `S_h` the nonempty set of reachable states for transcript `h` and `M_n=Σ_h |S_h|`. For the next message, the parent set is covered by the possible child input sets `S`, which can overlap if the sensor has memory. For each child the union of translates `A x+b+{0,…,m−1}`, `x∈S`, has at least `A|S|+m−A` elements. Sort the states. The first interval gives `m` elements and each further interval adds at least `A`. Hence

    M_{n+1} ≥ A M_n + (m−A)H_{n+1},      H_n ≥ M_n/L,
    H_n ≥ (M₀/L) [ A/(1−(m−A)/L) ]^n.

Feasibility requires `L≥m`. This proves the sensing rate `log A` is sharp at equality and insufficient for any fixed `L` above it, even with immediate sensing. For smaller alphabets the interval bound fails. A singleton launch and zero disturbances can even require no messages. A universal rate claim based solely on the gain is untenable.

**OPEN.** For `A=2, m=3` and fixed delay, determine the optimal rate as a function of feasible `L`. A converse must respect reachable sets and information timing. A finite search can refute a proposed finite controller, but cannot alone establish an asymptotic gap. Rank loss alone implies neither stable control nor a cost bound without the hypotheses above.
