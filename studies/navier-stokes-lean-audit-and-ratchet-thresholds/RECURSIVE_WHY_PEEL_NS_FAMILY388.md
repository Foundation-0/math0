# Recursive why-peel: the unforced Navier-Stokes blowup construction

Companion files: `NS_FIVE_PAPER_SYNTHESIS.md` (statements), `verify_ns_ratchet_toy.py` (exact checks T1-T5 of the toy).
To avoid a clash of names, toy theorems are written **Toy-1 … Toy-5** here, and sieve tests **S-T1 … S-T4**.

## 0. The sieve

The brief names a T1-T4 false-bedrock sieve without defining it, and no definition was found in the material searched. The working definition used here:

| Test | Question | Fails when |
|---|---|---|
| S-T1 representation | Does the statement survive a change of coordinates, norm or vocabulary? | it lives in one presentation |
| S-T2 matched null | Does removing the claimed cause remove the effect, all else fixed? | the effect persists |
| S-T3 necessity | Is every hypothesis needed, and is the claim false without it? | a counterexample satisfies the stated cause |
| S-T4 terminal | Is what remains an identity or a theorem with a complete proof in view? | an estimate or an order of quantifiers is still being trusted |

Labels: `BEDROCK` (passes all four, exact proof in hand), `CITED` (passes S-T1 to S-T3, but S-T4 rests on a long proof not re-derived), `FALSE_BEDROCK` (fails).

---

## 1. Why does retracing plus diffusion amplify?

**Layer 1. "Because diffusion amplifies."** `FALSE_BEDROCK` (S-T3). Diffusion contracts every mode. With U = I nothing grows.

**Layer 2. "Because U is non-normal, and contraction inside U⁻¹(·)U is not a contraction."** `FALSE_BEDROCK` as an equivalence; it fails in both directions.

- *Normal and amplifying:* U = [[2,1],[1,1]] is symmetric, D = diag(1, ½). Then R = U⁻¹DUD has trace 3/2 and determinant 1/4, so 1 − tr + det = −1/4 < 0 and ρ(R) > 1.

- *Non-normal and not amplifying:* the shear with s = 15 at D = diag(½, ¼) has ‖R‖ ≤ 1, the threshold being s² = 3825/16.

**Layer 3. The exact condition for no gain.** `BEDROCK`. If D commutes with UUᵀ then U⁻¹DU is self-adjoint. (With DUUᵀ = UUᵀD: (U⁻¹DU)ᵀ = UᵀDU⁻ᵀ = U⁻¹(UUᵀD)U⁻ᵀ = U⁻¹DUUᵀU⁻ᵀ = U⁻¹DU.) It has the spectrum of D, hence norm ≤ 1. Orthogonal U, and any U commuting with D, are special cases. The converse also holds at the level of self-adjointness.

So the obstruction is *whether U maps orthogonal diffusion modes to orthogonal directions*, i.e. whether U⁻¹DU is an oblique or an orthogonal spectral operator.

**Layer 4. The exact threshold.** `BEDROCK` (Toy-3, Toy-4). Let a = e^{−νλ₁}, b = e^{−νλ₂}.
- Shear U = [[1,s],[0,1]]: R = [[a², sb(a−b)],[0,b²]], and

  ‖R‖ > 1 ⇔ s²b²(a−b)² > (1−a⁴)(1−b⁴) ⇔ s² > e^{ν(λ₂−λ₁)} sinh(2νλ₁) sinh(2νλ₂) / sinh²(ν(λ₂−λ₁)/2).

  As ν → 0⁺ this becomes |s| > 4√(λ₁λ₂)/|λ₂−λ₁|. With λ₁ = 0 < λ₂ every s ≠ 0 and every ν > 0 amplify.
- SL₂ with g = U₁₂U₂₁ ≥ 0: ρ(R) > 1 ⇔ g > sinh(νλ₁) sinh(νλ₂) / sinh²(ν(λ₂−λ₁)/2).
- A pure shear has g = 0. It gives a one-cycle norm gain and **never** exponential growth under repetition.

The threshold has a finite positive limit as ν → 0⁺ (for λ₁, λ₂ > 0), yet at ν = 0 the effect is exactly zero. No contradiction: the size of the excess ‖R‖ − 1 tends to 0 while its sign does not change.

**Layer 5. Is this the mechanism of Paper I?** Partly. The one-cycle shear picture shows how a contraction between U and U⁻¹ can leave a residue. Paper I's residue is different: it is *second order* in the displacement and *linear* under repetition.

**Layer 6. The bare operator of Paper I.** `BEDROCK` for the frozen model (Toy-5). With q = e^{−νk²t} and the seed S = ½(−y₂dy₁ + y₁dy₂), a complete cycle is

  R(S) = S + r²k(1−q) dz + (oscillation with factor 1−q).

- Both signs of the displacement contribute the same mean ½r²k, since area is even under y → −y.
  - The oscillation contributes −r²k·q on the return trip.
  - Null 1 (q = 1): result S exactly. Null 2 (every mode damped equally, D = cI): result c²S. Only *mode-selective* damping leaves a residue.
  - n cycles: r²k (1−q)/(1+q) · [n + q(1−q^{2n})/(1−q²)], asymptotically n·r²k·tanh(νk²t/2).

The operator is triangular with spectral radius 1: linear, not exponential.

**Terminal statement.** *Signed area is even under reversal, while the fast phase that carries its cancellation is not protected from damping.* It reduces to Stokes' formula and e^{−νk²t} < 1. S-T1: area and pullback are coordinate-free. S-T2: two nulls. S-T3: selectivity is necessary. S-T4: an exact identity.

**What this does not include.** The passage from the frozen model to the PDE (slow variables, self-advection O(√t), factor O(kr) on the return, total O(k^{−1/8})) is `CITED`.

---

## 2. Why does unstable shear stabilise the cascade?

**Layer 1. "Because shear damps perturbations."** `FALSE_BEDROCK` (S-T2). In the working band the shear is unstable: eigenvalues ±√(E_k² − (1−bk)²) with |1−bk| < E_k. Without instability the correction would be too weak.

**Layer 2. "Because it is an amplifier in a feedback loop."** True but incomplete. An amplifier with a delayed answer usually destabilises.

**Layer 3. Because the error is cancelled, not damped.** `BEDROCK` for the scalar model. Take x_{i+1} = A x_i + b_i + f_{i+1}, observation y_i = x_{i−1}, and b_i = −A(A y_i + b_{i−1}). Substituting x_i = A x_{i−1} + b_{i−1} + f_i,

  x_{i+1} = A(A x_{i−1} + b_{i−1} + f_i) − A(A x_{i−1} + b_{i−1}) + f_{i+1} = **A f_i + f_{i+1}.**

  The memory is finite for *every* A, including |A| > 1. In control language this is a deadbeat law with a one-step delay. It requires knowing A and storing b_{i−1}.

**Layer 4. Why is late cancellation good enough?** `BEDROCK`. Only integrals over a slot matter for the next layer, and for a supported on an interval |∫(a(t) − a(t−d))dt| ≤ 2d‖a‖_∞. S-T3: pointwise cancellation is false; a jump in the incident field survives for the length of the delay.

**Layer 5. Why can a fluid store b, know A, and multiply?** `CITED`: Paper I, Thm 28.1 (arithmetic on amplitudes in packets), Paper II (signals carried as harmonic jets), Paper III (actuator, exponent of C_n fixed before b).

**Layer 6. Why do finitely many observations control an infinite-dimensional perturbation?** `CITED`: Paper IV, Thm 7.1. Unobserved components are contracted by diffusion and by the area-contracting return map of the protected ball. The rest depends on finitely many coefficients.

**Terminal statement.** *A finite expanding subspace with known dynamics can be cancelled in finitely many steps, whatever its growth rate, if everything transverse to it contracts.* The algebra is bedrock. That the PDE has this form **with constants uniform in the scale** is the content of Papers III and IV and is not certified here.

---

## 3. Why can an open ball of initial data reach finite-time blowup?

**Layer 1. "Because the centre blows up and solutions depend continuously on data."** `FALSE_BEDROCK` (S-T3). Continuity holds on compact time intervals before T. It yields longer and longer agreement, not blowup.

**Layer 2. "Because the profile is stable."** Too strong. Convergence to a profile is not needed and is not claimed in Paper IV. Even a stable profile has at least four expanding directions, for time and site.

**Layer 3. Because one step maps a neighbourhood strictly into itself, with parameters released.** `CITED`: Thm 20.1, (U_i ≤ e^{−2X}, R_i ≤ e^{−Y}) ⇒ both halved. Time, site and frame are recomputed at each scale and are not held fixed.

**Layer 4. Because the neighbourhood is chosen before the number of steps.** The decisive order of quantifiers is

  ∃ r > 0 ∀ q: every datum in B_r completes q transfers,  and not  ∀ q ∃ r_q > 0.

  With the second order ⋂_q B_{r_q} may be a single point. The implication "first order ⇒ all steps" is `BEDROCK`; that the first order holds is `CITED`. **This is the critical point of the whole family.**

**Layer 5. Why infinitely many transfers in finite time and with finite energy?** `BEDROCK`. ℓ_{q+1}/ℓ_q ≤ 2/n < 1 gives Σℓ_q² < ∞ (time) and Σℓ_q < ∞ (energy, dissipation). A gradient ≥ 1/(Pℓ_q²) then contradicts regularity at T. The scaling u ↦ λu(λ²t, λx) turns energy into λ^{−1}·energy; this is why energy does not forbid the cascade.

**Layer 6. Why every ν > 0?** `BEDROCK`. ν^{−1}u(t/ν, x) solves the equation at viscosity one. One viscosity suffices, with a *different* ball for each ν.

**Terminal statement.** *A strictly invariant neighbourhood that is uniform in scale, and a convergent geometric series.* The logic and the series are bedrock. The strict invariance is a theorem of about 21,000 source lines and a large Lean development, inspected statically and not re-derived or compiled.

**Precision about "smooth".** The ball is open in H³, L^∞ or L³, not in the topology of C_c^∞ or of Schwartz space. Intersected with Schwartz space it is open for the coarser H³ topology.

### Summary of the sieve

| Claim | S-T1 | S-T2 | S-T3 | S-T4 | Label |
|---|---|---|---|---|---|
| Diffusion amplifies | - | - | ✗ | - | `FALSE_BEDROCK` |
| Non-normal ⇔ amplifying | ✗ | ✓ | ✗ | - | `FALSE_BEDROCK` |
| [D,UUᵀ] = 0 ⇒ ‖R‖ ≤ 1; thresholds | ✓ | ✓ | ✓ | ✓ | `BEDROCK` |
| Signed area + selective damping (frozen) | ✓ | ✓ | ✓ | ✓ | `BEDROCK` |
| The same for the PDE | ✓ | ✓ | ✓ | ✗ | `CITED` |
| Shear damps | - | ✗ | - | - | `FALSE_BEDROCK` |
| Two-step cancellation for any A | ✓ | ✓ | ✓ | ✓ | `BEDROCK` |
| Physical realisation, uniform constants | ✓ | ✓ | ✓ | ✗ | `CITED` |
| Openness by continuity | - | - | ✗ | - | `FALSE_BEDROCK` |
| Uniform strict renewal | ✓ | ✓ | ✓ | ✗ | `CITED` |

---

## 4. Relational map: bare operators only

A link is recorded only if the *same operator with the same hypotheses* occurs on both sides. Shared words ("cascade", "collapse", "transport", "lattice") do not count. The bare structures in Family 388 are:

- **(R)** conjugated selective contraction U⁻¹DUD with [D, UUᵀ] ≠ 0;
- **(C)** delayed deadbeat cancellation of a finite expanding block;
- **(N)** scale-indexed renewal: a neighbourhood fixed in advance, uniform strict improvement, summable cost;
- **(A)** exact arithmetic on amplitudes stored in transported packets.

### Family 390, *Vacuum gravitational collapse I*

The paper exhibits an open set of smooth vacuum data, in a weighted Sobolev topology, for which weak and strong cosmic censorship fail. Incoming waves are regenerated through infinitely many shrinking scales, and focused waves stabilise the process.

| Structure | Verdict |
|---|---|
| (R) | `NO_FORCED_LINK`. The vacuum equations are hyperbolic and have no operator D_ν. Loss of energy to infinity is not a mode-selective contraction between U and U⁻¹. |
| (C) | `ANALOGY_ONLY`. A finite set of growing directions is corrected there too. Identity with the recursion of §2 was not established. |
| (N) | `SHARED_SCHEMA`. Open set, neighbourhood fixed before the number of scales, geometric series of scales. What is shared is the *logical schema* of §3, layers 3-5; no estimate transfers. |
| (A) | `NO_FORCED_LINK` |

No citation of the Navier-Stokes series was found in Paper I of Family 390. Conclusions also differ in kind: Family 388 has blowup of the velocity at one point; Family 390 has a naked singularity and non-unique extensions.

### Family 389, *The arithmetic tensor curve* (reading guide)

The guide constructs a quotient space with a flow, a Hilbert space with a one-parameter **unitary** group, and a Frobenius normalised by q^{−1/2} to be isometric.

| Structure | Verdict |
|---|---|
| (R) | `NO_FORCED_LINK`. An isometric action satisfies UU* = I, hence [D,UU*] = 0 for every D: exactly the null side of §1, layer 3. No gain is possible. |
| (C), (N), (A) | `NO_FORCED_LINK`. No scale-indexed dynamics, no error to be cancelled. |

**On "Alpöge's Absolute Shtukas".** The staged guide does not contain this name or an author of that name. It discusses shtukas and lattice modifications in connection with work of *Scholze*, and describes the comparison as open. The requested comparison therefore has no source here: `UNSUPPORTED`, and no statement about it is made.

The name Alpöge does occur in Family 388 (Papers I, IV and V), but for joint work on Euler and Navier-Stokes blowup, which is unrelated to shtukas. The two should not be merged.

A lattice modification changes a lattice at a point and is invertible in the relevant category. Without an irreversible factor D it has no place in (R).

### Family 391, *Universal computation and algorithmic randomness in Newtonian gravity*

For N ≥ 6 bodies the paper encodes programs in encounters. Survival probabilities realise halting probabilities.

| Structure | Verdict |
|---|---|
| (R) | `NO_FORCED_LINK`. The flow is Hamiltonian and preserves volume; no contraction D exists. |
| (C) | `NO_FORCED_LINK`. Not found as a feedback law. |
| (N) | `ANALOGY_ONLY`. An infinite sequence of encounters with summable loss. The set of data there is selected by the program, not a ball on which one outcome persists. |
| (A) | `ANALOGY_ONLY`. Both realise arithmetic in a continuous dynamical system. One uses *linear* operations on amplitudes to a fixed accuracy, for control; the other universal computation. Paper I of Family 388 claims no universality, and none should be inferred. |

### Result

| | (R) | (C) | (N) | (A) |
|---|---|---|---|---|
| 390 | none | analogy | **shared schema** | none |
| 389 | none (null side) | none | none | none |
| 391 | none | none | analogy | analogy |

Only one entry goes beyond analogy, and it is a pattern of quantifiers, not a transferable theorem. **The diffusion ratchet (R) is specific to Family 388 in this comparison**, because it needs an irreversible, mode-selective contraction, which none of the other three has.

*Coverage.* For Families 390, 389 and 391 the introductions and main statements were read, with targeted text searches elsewhere. "Not found" means not found in that reading.
