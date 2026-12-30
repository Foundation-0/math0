# KP599: Kneser-Poulsen (`1337isnot1337/solved-conjectures#599`): a proof of the wall-local joint-affine-rank criterion, a precise radial-convexity criterion, and exact-rational certificates

Original submission dated 2026-12-30. Revised after independent review.
**Scope.** This report proves conditional union comparisons. It makes no claim to settle the unrestricted problem.


1. **Theorem A (Track A, proved).** Fix an expansion `p → p'` in `R^d`. Suppose that for every pair of balls
   that intersect and whose center distance strictly increases, the balls meeting `B_i ∩ B_j` in the initial
   configuration have joint affine rank `<= d+2`. Then `Vol_d(∪B') >= Vol_d(∪B)`. This strictly contains
   Gorbovickis' theorem (CDM 2014), which counts balls instead of measuring rank. The bound `d+2` is sharp for
   the wall-by-wall method (Prop. A3).
2. **Track A.** Initial triple intersections give a sufficient monotone influence set. Neither cutting the radical
   disk nor meeting that disk is a monotone predicate (E2).
3. **Theorem B (Track B, proved).** If every other influencing ball strictly power-owns the radical foot along the
   Bezdek-Connelly motion (the "lower bounds along rays" situation), the admissible local joint rank rises from
   `d+2` to `d+4`. For `d ∈ {3,4}` this removes the rank condition entirely. The exact limit of the method is
   `b >= 2k−4` (sign table C4B).
4. **Triangle identity (elementary algebra).**
   `Φ_{ij|l} + Φ_{jl|i} + Φ_{li|j} = −16·Area(p_i p_j p_l)^2`. So at most two of a triangle's three radical feet
   are strictly owned by the third ball. This constrains where Theorem B can be used.
5. **Track C.** The question "does an inertia/rank condition on the Gram difference give an `R^{d+2}` motion?"
   has the answer *yes, and it is essentially Bezdek-Connelly Remark 1*. The exact invariant is
   `jrank = rank(G+G')`. A clean sufficient test is `n_+(G'−G) <= 2` or `n_-(G'−G) <= 2`, which is strictly weaker than
   `rank(G'−G) <= 2` (certificate E3b). Neither condition is necessary for a monotone motion to exist (E3).
6. **Verification package.** Two separately implemented rational verifiers pass 77/77 and 76/76 exact checks.
   All 53 adversarial mutants are killed, with no survivors. 3×R4 parity is 9/9.

---------------------------------------------------------------------------------------------------

## 1. Setting and notation

Take finitely many closed balls with positive radii and distinct initial centers in dimension d ≥ 2.
Zero radii may be dropped for union volumes. Among coincident initial centers retain one largest ball,
which preserves the initial union and can only decrease the final one. On retained pairs the initial
influence sets only shrink. This also gives the reduction for Gorbovickis' theorem in d ≥ 2.
Write B_i = B(p_i, r_i) ⊂ R^d and R_i = r_i². The expanded configuration has centers p'_i, with
`D_ij = |p_i−p_j|^2 <= D'_ij = |p'_i−p'_j|^2`. Power functions are `π_i(x) = |x−p_i|^2 − R_i`. Power cells are
`V_i = {π_i <= π_l ∀l}`, radical hyperplanes are `H_ij = {π_i = π_j}`, and walls are `W_ij = B_i ∩ B_j ∩ V_i ∩ V_j ⊂ H_ij`.
The *radical foot* `f_ij` is the point of the line `p_i p_j` lying on `H_ij`. Explicitly,
`f_ij = p_i + λ(p_j−p_i)` with `λ = (D_ij+R_i−R_j)/(2D_ij)`, and it is the center of the disk `B_i ∩ H_ij` when this disk is nonempty.

* **Joint affine rank.** For an index set `S`, `jrank(S)` is the affine dimension of `{(p_i, p'_i) : i ∈ S} ⊂ R^{2d}`.
* **Initial influence sets.** For `i<j`, `N_ij := {i,j} ∪ {k : B_i ∩ B_j ∩ B_k ≠ ∅}`, computed in the
  initial configuration with closed balls.
* **Changed pairs.** A pair is changed if `D'_ij > D_ij`.

**The motion.** We use the Bezdek-Connelly motion [BC, Lemma 1], `q_i(t) = (a_i + cos(πt) b_i, sin(πt) b_i) ∈ R^{2d}`
with `a_i = (p_i+p'_i)/2` and `b_i = (p_i−p'_i)/2`. Put `σ(t) = (1−cos πt)/2 ∈ [0,1]`. Then exactly

    |q_i(t) − q_j(t)|^2 = (1−σ) D_ij + σ D'_ij                                         (1.1)

(certificate C1). For `t ∈ (0,1)` the map `(p_i, p'_i) ↦ q_i(t)` is an invertible linear map applied to
`(a_i, b_i)`. Hence

    affine rank {q_i(t) : i ∈ S} = jrank(S)  for t ∈ (0,1),   and  <= d at t ∈ {0,1}.   (1.2)

Fix `k := ⌈d/2⌉` and `D := d + 2k`, so that `2d <= D`. We regard `R^{2d} ⊂ R^D`.

## 2. Prior art actually used (details: `PRIOR_ART_KP599.md`)

* **[BC]** Bezdek-Connelly, J. reine angew. Math. 553 (2002). Used: Lemma 1, Thm 1, Remark 1, Cor. 3-5, Cor. 7
  (Kirszbraun), and Remark 3, which proposes positivity of `k`-th `s`-derivatives in `E^{4k}`.
* **[G]** Gorbovickis, Contrib. Discrete Math. 9(1) (2014). Thm 1.3 assumes "the intersection of every pair of
  balls has common points with no more than `d+1` other balls". His proof runs Alexander's motion in
  `E^{d+2k}` with `d+2k >= N−1` and uses the `s`-derivative calculus (Lemma 3.1, Cor. 3.2, Lemma 3.3).
* **[Cs]** The union variation formula as printed in [BC, Thm 2] and [G, Thm 2.2] requires care at
  coincident radical hyperplanes with the closed walls defined here. We justify the integrated version below.
* **[CTZ]** Cheng-Tan-Zheng, arXiv:1107.0140: `2d` dimensions are needed in general for a continuous expansion.
* **[AL]** Aishwarya-Li, arXiv:2609.07041v2: abstract only. Not used.

## 3. The wall calculus in `R^{d+2k}`

Let `u` be a radius parameter. Replace every `R_i` by `R_i + u` for `|u| < δ <= ½ min R_i`. Power differences do
not depend on `u`, so cells and radical hyperplanes are independent of `u` [BC Lemma 5; G Prop. 4.2]. Write
`B_i^{(u)} = B(p_i, (R_i+u)^{1/2})`.

**Lemma 3.1 (endpoint identity).** Let the centers lie in a `d`-dimensional affine subspace of `R^D`. Put
`V(v) := Vol_d(∪ B^d(p_i, (R_i+v)^{1/2}))`, where a ball with negative squared radius is empty. Then
`G(u) := Vol_D(∪ B^{D,(u)}_i) = (π^k/(k−1)!) ∫_{−∞}^u (u−v)^{k−1} V(v) dv`. Consequently `G ∈ C^k` and
`G^{(k)}(u) = π^k V(u)`.

*Proof.* Slice the union at a point `z` of the orthogonal `R^{2k}`. The slice is `∪ B^d(p_i, (R_i+u−|z|^2)^{1/2})`.
Integrate in polar coordinates: `dz = (σ_{2k−1}/2) t^{k−1} dt` with `t = |z|^2`, and `σ_{2k−1}/2 = π^k/(k−1)!`
(certificate C3a). Then `V` is continuous, and `d^k/du^k ∫_{−∞}^u (u−v)^{k−1}V = (k−1)! V(u)` (certificate C3b
checks the polynomial case of this calculus). ∎

This is [G, Cor. 3.2] / [BC, Lemma 7] in integrated form.

**Lemma 3.2 (wall structure).** Write p_i=q_i(t) locally. Fix `t`, a pair `(i,j)`, and `|u| < δ`. Put `H = H_ij`, `f = f_ij`, and
`ρ^2 = R_i − |f − p_i|^2`. Then `W_ij^{(u)} = P ∩ {x ∈ H : |x−f|^2 <= ρ^2 + u}`. The polyhedron is
`P = {x ∈ H : π_i(x) <= π_l(x), l ∈ N^δ_ij(t)}`, where `N^δ_ij(t)` is computed with the enlarged balls
`B^{(δ)}` at time `t`.

*Proof.* Take `l ∉ N^δ_ij(t)`. Suppose `x` lies in the `δ`-disk and `π_l(x) < π_i(x)`. Then
π_l(x) < π_i(x) = π_j(x) <= δ in unshifted powers, so x belongs to the enlarged triple intersection, a
contradiction. So constraint `l` is redundant on the `δ`-disk. ∎

**Lemma 3.3 (propagation).** The configuration `q(t)` is an expansion of `q(0)`. By Kirszbraun's theorem
[BC Cor. 7; G §5], `N^δ_ij(t) ⊆ N^δ_ij(0)`. For `δ` small enough, `N^δ_ij(0) = N_ij`. The reason is that a finite
family of empty pair and triple intersections of compact balls stays empty under a small enlargement
(otherwise take a converging subsequence of witnesses). Orthogonal projection to the endpoint plane
preserves membership, so this test is the same in the lift. Fix one such δ for all pairs and triples.

**Lemma 3.4 (radial representation).** Let `L = span{q_l − q_i : l ∈ N^δ_ij(t) ∪ {j}}`, with
`ℓ := dim L <= jrank(N_ij)` by (1.2) and Lemma 3.3. Put `L_0 = L ∩ (q_j−q_i)^⊥`, with `a' := ℓ−1`, and
`b := D−1−a' = d+2k−ℓ`. Then `P = f + (Q × L^⊥)` with `Q ⊂ L_0` a closed convex polyhedron, and

    m(u) = Vol_{D−1}(W_ij^{(u)}) = ω_b (K_b * μ)(ρ²+u).                         (3.1)

Here μ is the pushforward of Lebesgue measure on Q by y ↦ |y|². Use K_b(x) = x_+^{b/2} for b>0
and K_0 = 1_{x>0}. A negative disk parameter gives zero. When b=0 the sphere of equality has
measure zero because a'=D−1>0. For a'=0 use μ=δ_0 if Q={0} and μ=0 if Q is empty.
For a'>0, μ=h(s)ds on s>0 with h(s)=½ s^{a'/2−1} σ_Q(√s), where σ_Q(R) is the surface
measure of the unit directions θ with Rθ ∈ Q. Extend the density by zero for s<0.

*Proof.* The constraint normals `q_l − q_i` lie in `L`, and `f − q_i ∈ L`. Use Fubini over `L^⊥`, whose
dimension is `b`. ∎

**Lemma 3.5 (Csikós integrated).** For each `|u| < δ`,
`Vol_D(∪B^{(u)}(q(1))) − Vol_D(∪B^{(u)}(q(0))) = ∫_0^1 Σ_{i<j} d'_ij(t) m_ij(t,u) dt`. Here
`d'_ij(t) >= 0` by (1.1), and `d'_ij ≡ 0` for unchanged pairs.

*Proof.* Use unshifted powers. For any fixed level the union volume is Lipschitz in time by
bounding the symmetric difference by the sum of the swept spherical shells. Its derivative is the sum
of velocity fluxes on exposed spherical patches. Indeed, replace the balls one at a time in a time
increment h. In radial coordinates about the old center the moving boundary shifts by
h times its normal velocity plus O(h²) uniformly. Away from the other boundary spheres the
exposure indicator has a limit. Those exceptional sphere intersections are surface-null since centers
are distinct. Bounded convergence in the shells gives the flux formula.

Apply zero flux of each constant velocity vector on its full-dimensional truncated cell. Paired
internal facets then contribute (q'_j−q'_i)·(q_j−q_i)/d_ij = d'_ij, with the sign for unions.
Faces of codimension at least two contribute nothing. If a facet has more than two tied indices,
their centers are collinear. At any interior time this implies joint collinearity by (1.2).
Write q_l=q_i+α(q_j−q_i) with fixed α distinct from 0,1. Coincident bisectors require
R_l=(1−α)R_i+αR_j−α(1−α)d_ij². This happens at most once for a changed pair.
Otherwise all distances of that triple are constant. Thus outside finitely many times every
multiply counted facet contributes zero, both for the two actual adjacent full cells and for every
pair in the closed-wall sum. Cells without interior contribute no exposed spherical patch of
positive measure. This proves the identity by integration. In particular the argument requires
no pointwise counting convention at exceptional times. The wall volumes are measurable in (t,u)
by local continuous orthonormal coordinates on the moving hyperplanes and integration of
indicators of closed inequalities. The volumes and speeds are uniformly bounded. ∎

**Master inequality.** Take `φ ∈ C_c^∞((−δ,δ))` with `φ >= 0`. Lemma 3.1 at both endpoints, Lemma 3.5, and
Fubini (all integrands are bounded) give

    π^k ∫ (V_1 − V_0) φ du = ∫_0^1 Σ_{i<j} d'_ij(t) ⟨ ∂_u^k m_ij(t,·), φ ⟩ dt .        (3.2)

Here `⟨∂_u^k m, φ⟩ := (−1)^k ∫ m φ^{(k)} du` is the distributional derivative. So **if every changed, intersecting
pair has `∂_u^k m_ij(t,·) >= 0` as a distribution on `(−δ,δ)` for a.e. `t`, then `V_1 >= V_0` on `(−δ,δ)`.**
Continuity then gives `V_1(0) >= V_0(0)`, which is KP. No continuity of the wall terms in `t` is needed, so wall births,
deaths and affine degeneracies cause no difficulty. In fact, for fixed u the set of σ where a given
wall is nonempty is an interval. Given witnesses at two parameters, concatenate their configurations
and witnesses with weights √(1−s), √s in orthogonal blocks. Powers interpolate, as do squared
distances. The centers are congruent to those at the intermediate parameter. Project the witness
to their affine span, preserving power differences and decreasing powers weakly.
The distributional argument dispenses with the affine-independence perturbation used by Gorbovickis.

By (3.1), ∂_u^k m = ω_b (K_b^{(k)} * μ)(ρ²+·). In case (b) with a'≥2 this also equals
ω_b (K_b^{(k−1)} * h')(ρ²+·). These distributional convolutions are proper locally since both
supports are bounded below. Put P(β,j) = Π_{m=0}^{j−1}(β−m) (C4). For the indicated
nonnegative b and derivative orders, ordinary differentiation on x>0 gives the coefficients.
Integration by parts gives no endpoint term until differentiating a step, which gives a unit atom.
Below the threshold, the coefficient refers only to the restriction to x>0.

* K_b^{(k)} = P(b/2,k) x_+^{b/2−k}, positive on x>0 and locally integrable for b ≥ 2k−1. It equals
  `(k−1)! δ_0 >= 0` for `b = 2k−2`, and has a negative coefficient for b=2k−3 when k≥2 (C4A).
* For k≥2, K_b^{(k−1)} is positive on x>0 and locally integrable for b ≥ 2k−3. It equals
  (k−2)! δ_0 for b=2k−4 and has a negative coefficient for b=2k−5 when k≥3 (C4B).

## 4. Track A: the wall-local joint-affine-rank criterion

**Theorem A.** Let `d >= 2` and let `p → p'` be an expansion in `R^d` with pairwise distinct initial centers.
Suppose that every changed pair `(i,j)` with `B_i ∩ B_j ≠ ∅` satisfies `jrank(N_ij) <= d+2`. Then
`Vol_d(∪_i B(p'_i, r_i)) >= Vol_d(∪_i B(p_i, r_i))`.

*Proof.* Take `ℓ <= jrank(N_ij) <= d+2` (Lemma 3.4). Then `b = d+2k−ℓ >= 2k−2`, so `K_b^{(k)} >= 0`. Since
μ is a positive measure, (3.1) gives ∂_u^k m_ij ≥ 0 for every interior time.

Two kinds of pair need no condition. Unchanged pairs have `d'_ij ≡ 0`. Pairs that are disjoint at time 0 stay
disjoint at level `δ` for all `t`, by Kirszbraun and smallness of `δ`, so `m_ij ≡ 0`. Now apply (3.2). ∎

**Corollary A1 ([G, Thm 1.3] recovered).** If `|N_ij| <= d+3` for all pairs, then `jrank(N_ij) <= d+2`.

**Remarks.** (i) The influence set is taken at the initial configuration. Propagation along the motion is
automatic by Kirszbraun (Lemma 3.3). (ii) An affinely independent perturbation would force local rank
to be cardinality minus one. The unperturbed interpolation preserves joint affine relations.
BC §2 already relates the motion to Alexander's formula.

**Example E1 (certificate C6).** Take `d = 3`, `R_i = 1`, and 16 balls: a 7-ball unit-cube cluster, three
2-ball arms, and three movers. The motion is `p' = 2p` except that the movers receive the out-of-pattern
offsets `(0,½,0)`, `(0,0,½)`, `(½,0,0)`. Every pair is strictly changed.

* jrank(all) = 6 > d+2, so the standard lift misses the dimension test. The displacement subspace also
  has dimension three, outside BC Cor. 3.
* `N = 16 > d+3`, so BC Cor. 4 does not apply.
* Pair `(0,1)` has 5 > `d+1` other balls through the common point `(3/7,3/7,3/7)`, so Gorbovickis' hypothesis fails.
* Every possibly-intersecting pair (45 pairs; disjointness certified exactly) has `jrank(N̂_ij) <= 3 <= 5`.

Thus Theorem A applies outside the count bound. BC Remark 1 also applies by a different motion.
For v_i=p'_i−p_i the minimum of (p_i−p_j)·(v_i−v_j) over all pairs is 1. Hence straight
interpolation strictly expands every distance and spans dimension at most three.

**Proposition A2 (failure of two monotonicity tests, C7).** Put all centers on
one line in `R^d`. Take `p_i = 0` with `R_i = 4`, `p_k = −1` (fixed), and move `p_j` from 1 to `5/4` with
`R_j = 2`. The pairwise distances go `1→5/4`, `1→1`, `2→9/4`, so this is an expansion. The radical foot moves
from `3/2` to `57/40`, and the radical disk stays nondegenerate.

* With `R_k = 198/25`: `π_i(f) − π_k(f)` is `−2/25` at time 0 and `+7/100` at time 1. So `k`'s halfspace does
  not cut the wall initially, but at time 1 it swallows the whole candidate disk (collinear centers).
* With `R_k = 15129/2500`: `π_k(f)` is `124/625 > 0` at time 0 and `< 0` at time 1. So `B_k` misses the radical
  disk initially and meets it later.

In both cases the initial triple contains 1. This disproves propagation of the two disk tests
from the initial time. It does not characterize all sufficient influence sets.

**Proposition A3 (sharpness of `d+2` for wall-by-wall positivity).** Let `k >= 2` and `D = d+2k`. Take any wall
whose polyhedron in H has the form f + (Q × R^{2k−3}), with Q a bounded full-dimensional polytope in a (d+2)-dimensional
`L_0` lying strictly inside the disk `|y|^2 < ρ^2`. For example, `Q` can be a `(d+2)`-simplex cut out by `d+3`
balls. In coordinates f=0 take base centers ±e normal to H with squared radii 1+ρ². For each
inequality n·y ≤ c choose a third center w=n+αe with squared radius |w|²+ρ²−2c, taking |α|
large if necessary. The projected normals span L_0. Thus the centers have affine rank d+3.
For a compact full-dimensional Q strictly inside the disk, differentiation under the integral near u=0 gives
`∂_u^k m = ω_{2k−3} P(k−3/2, k) ∫_Q (ρ^2+u−|y|^2)^{−3/2} dy < 0`, because `P(k−3/2,k) < 0` (C4A).
This proves a sharp threshold for arbitrary individual walls. A growing pair with this behavior
on the actual interpolation is given in the examples below. No conclusion about the
sign of the sum or its time integral follows.

## 5. Track B: radial convexity from the radical foot

**Lemma B1 (ownership polynomial; certificate C5a,b).** Define
`Φ(D_ij, D_il, D_jl, R_i, R_j, R_l) := 2D_ij(R_l−R_i−D_il) − (D_ij+R_i−R_j)(D_jl−D_il−D_ij)`. Then
`Φ = 2D_ij (π_i(f_ij) − π_l(f_ij))`, and `Φ` is symmetric under `i ↔ j`. So `Φ > 0` exactly when ball `l` strictly
power-owns the radical foot `f_ij`. Equivalently, `f_ij` lies strictly outside the halfspace `{π_i <= π_l}` of `H_ij`.

*Proof.* `π_i(f)−π_l(f) = R_l−R_i−D_il−2λ⟨p_i−p_l, p_j−p_i⟩` and `⟨p_i−p_l, p_j−p_i⟩ = (D_jl−D_il−D_ij)/2`. ∎

**Lemma B1′ (lower bounds along rays).** Take a finite nonempty system Q of inequalities
⟨y,n_l⟩ ≤ c_l < 0 in dimension a'≥2. A zero normal makes Q empty. Otherwise every ray
meets Q in [α(θ),∞) or misses it, with α(θ) ≥ min_l |c_l|/|n_l| > 0. Hence σ_Q and h are
nondecreasing, and h vanishes near zero.

*Proof.* If `⟨θ,n_l⟩ >= 0`, then `R⟨θ,n_l⟩ >= 0 > c_l` has no solution. Otherwise the constraint reads
`R >= c_l/⟨θ,n_l⟩ > 0`. ∎

**Theorem B.** Let `d >= 3`, `k = ⌈d/2⌉`, and let `p → p'` be an expansion with distinct initial centers.
Suppose every changed pair `(i,j)` with `B_i ∩ B_j ≠ ∅` satisfies one of:

* **(a)** `jrank(N_ij) <= d+2`; or
* **(b)** `jrank(N_ij) <= d+4`, and for every `l ∈ N_ij∖{i,j}` and every `σ ∈ [0,1]`,
  `Φ(D_ij(σ), D_il(σ), D_jl(σ), R_i, R_j, R_l) > 0`, where `D(σ) = (1−σ)D + σD'`.

Then KP holds for `p → p'`. For `d ∈ {3,4}` the rank bound in (b) is automatic (`jrank <= 2d <= d+4`), so (b) is
just the radial condition.

*Proof.* Use the pairwise argument of A in case (a) or whenever the current ℓ≤d+2, regardless
of initial rank. Otherwise use (b) at this interior time. Remove i and j from the list of constraints.
The remaining list is nonempty since ℓ>d+2. By Lemmas 3.3 and B1 every retained inequality
has negative offset relative to the foot. Now a'=ℓ−1≥2. Lemma B1′ gives h' ≥ 0 (a measure) and
`h(0+) = 0`. Also `ℓ <= d+4` gives `b >= 2k−4`, so `K_b^{(k−1)} >= 0`. Hence
`∂_u^k m = ω_b K_b^{(k−1)} * h' >= 0`. Conclude with (3.2). ∎

**Why this is the right form of the #599 "radial convexity" test.** For `k = 2`, which is all that `d ∈ {3,4}`
needs, `∂_u^2 m >= 0` says exactly that the wall volume is **convex in the common squared-radius increment**. Case (b) supplies this
because in the full wall space each allowed ray contributes (g−α^{D−1})_+/(D−1), where
g(u)=(ρ²+u)_+^{(D−1)/2} is convex. For k≥3 the bound b≥2k−4 is sharp for the kernel
argument. Below it the derivative kernel fails positivity (already test h a single upward step at 1
for b=2k−5). This test alone would not prove geometric sharpness. See the examples below.
For lower b the same kernel obstruction follows by convolution with the positive radial
measure of the missing free coordinates to reach 2k−5. An upper cutoff contributes a negative kink on its individual ray. The angular average may smooth it.

**Lemma B2 (triangle identity; certificates C5c, C5d).** As a polynomial identity in
`(D_ij, D_il, D_jl, R_i, R_j, R_l)`,

    Φ_{ij|l} + Φ_{jl|i} + Φ_{li|j} = −(2(D_ijD_il + D_ijD_jl + D_ilD_jl) − D_ij^2 − D_il^2 − D_jl^2) = −16·Area^2 .

For a noncollinear triangle only, Φ_{ij|l} = −λ_l · 16·Area², where λ_l is the coordinate
at l of the unique radical center in the triangle plane. Indeed write that center as f+λ_l h,
where h is the component of p_l−p_i perpendicular to p_j−p_i. The power difference at f
is −2λ_l |h|². Multiplying by 2D_ij proves the formula, and summation proves the cyclic
identity, which also follows by polynomial expansion and holds in degenerate cases.
Consequently at most two of the three feet are strictly owned. Thus three changed walls
(i,j), (j,l), (i,l) with a common initial triple point cannot all be handled by (b).

**Example E4 (local certificate for (b) where (a) fails; certificate C9).** Take `d = 3` and `R = 2` for all
balls. The pair is `i = (−1,0,0) → (−6/5,0,0)` and `j = (1,0,0) → (6/5,0,0)`. Five balls `l` near the origin move
by `l' = (11/10)l + w_l`. Then:

* The configuration is an expansion on all 21 pairs.
* The origin lies in all 7 balls, so `N_ij` is everything.
* `jrank(N_ij) = 6 > 5`, so (a) fails.
* Each `Φ_l(σ)` is positive on `[0,1]`, by exact quadratic certificates.

**Separation and sharpness examples.** The following additions are separate from the C1-C10 receipts.

For a complete separation take m=3 or 4, d=m+2. Use anchors 0,e_1/2,e_2/2 and the first m
directions u in (e_1,e_2,−e_1,−e_2), each assigned a different axis w among e_3,…,e_d.
For each direction take A=2u+w/10 and B=u+w/10. Change only B to u−w/10 in every pair.
Use R_x=10^6+|x|²+Z_x, with Z_A=100 and all other Z=0. All balls contain 0 initially.
Only matched distances grow, from square 1 to 26/25. The fixed centers span d dimensions
and the m displacements are independent, so every initial influence set has joint rank d+m.
At parameter σ write the lifted centers as a,b. They retain their norms. The foot is
f=a−λ(a−b), λ=(52+σ/50)/(1+σ/25), with 50≤λ≤52. Smaller power corresponds to larger
score 2x·f+Z_x at lifted center x. The common pair score 108+1/50−(4+σ/25)λ is below −91.
All other scores are at least −50 by orthogonality and the anchor lengths. Thus every changed
pair passes (b). At σ=1/2 the point (w,501w) in the two blocks has tied scores 100+1/5
for this pair, strictly above every other score and strictly inside both balls. The wall has
positive relative volume. This separates the hypotheses even at d+4 when m=4.

For a negative A3 term in d=3, take ±e_1 going to ±5e_1 and six centers ±2e_s going to
±8e_s+w_s, with (w_1,w_2,w_3)=(e_2,e_3,−e_2−e_3). Every distance increases by direct
comparison. Write v for the lifted centers at t=1/2 in six coordinates before padding.
Set R=100+|v|² on the first pair and R=100+|v|²−1/10 on the six others. All eight
initial balls contain 0. The wall in the first six coordinates satisfies y·v_1=0 for the first
center and 2y·v_l≤1/10 for the six cutters. Their normals sum to zero. Omitting each cutter
in order (+ then − per axis), the other five equalities and the bisector give unique vertices
of squared norms 287/400, 287/400, 397/800, 301/800, 193/800, 97/800. Positive balance
and full projected rank make this a simplex. The disk parameter is 100. One free coordinate
remains, so A3 gives strict negativity. All strict margins persist on a time neighborhood.

For a sharp radial wall in the ambient problem let k≥3, b=2k−5 and n=d+3. In dimension
a'=n+1 take Q_ε given by x≥1 and |y_j|≤ε(x−1/2) for j=1,…,n. All offsets are negative.
Use the realization in A3 with these inequalities and b free coordinates. After division by
ω_b(2ε)^n the volume at disk parameter T tends locally uniformly as ε↓0 to
∫_1^∞ (x−1/2)^n (T−x²)_+^{b/2} dx by rescaling the box and uniform continuity on compact
sets. At T=1+u, u>0, substitution z=x²−1 gives u^{k−3/2} times a smooth factor positive
at zero (scale z by u). Its kth derivative is strictly negative just to the right of zero.
Positive distributions are closed under limits, so sufficiently thin boxes violate positivity.
This concerns individual walls, without a global expansion hypothesis.

## 6. Track C: Gram, inertia, and the `R^{d+2}` question

**Lemma C2.** Let `G, G'` be the centered Gram matrices of `p, p'`, so `G = −½ J D J` (C2d). Then:

* `jrank(all) = dim(col G + col G') = rank(G+G')`.
* `n_+(G'−G) >= jrank − rank G` and `n_−(G'−G) >= jrank − rank G'`.

*Proof.* `rank(G+G') = dim(col G + col G')` holds for PSD matrices, and this equals the rank of the stacked
coordinates, i.e. `jrank`. For the inertia bound: on `ker G`, the form `x^T(G'−G)x = x^T G'x` is PSD. Its rank
there is `dim ker G − dim(ker G ∩ ker G') = (N−rank G) − (N−jrank)`. ∎

**Proposition C1 ([BC] Lemma 1 + Remark 1; N0).** If `jrank(all) <= d+2`, then KP holds for unions and
intersections. The dimension of the affine span is piecewise constant and ≤d+2. BC Cor. 3
and Cor. 4 follow. For r=rank G the equivalent affine condition is that all p'_i−Ap_i lie in
a linear space of dimension ≤d+2−r for some affine A. Indeed project the joint direction
space to the first factor and choose a linear section on its image. The residuals after
translation lie in the kernel of that projection, of dimension jrank−r. Conversely a graph
over the initial affine hull plus the residual space bounds joint rank by r plus its dimension.

**Corollary C3.** If `n_+(G'−G) <= d+2−rank G` or `n_−(G'−G) <= d+2−rank G'`, then KP holds. In particular
**at most two positive or at most two negative eigenvalues of `G'−G` suffice, in every dimension and for every
cardinality.** This answers the brief's question affirmatively, but the substance is BC Remark 1. Certificate
E3b has `inertia(G'−G) = (2,2,3)` and `rank(G'−G) = 4`, so the inertia test strictly extends `rank(G'−G) <= 2`.

**Remark C4 (no characterization).** `jrank <= d+2` characterizes exactly when *the BC/Gram-linear motion*
can be realized up to time-dependent isometry in R^{d+2}. For sufficiency, translate away the
centroid and take the positive square root of the interpolated centered Gram matrix on its
fixed interior column space. It is smooth there and continuous to the ends. Embed that space
isometrically in R^{d+2}, then append rigid motions to match endpoint placements (each endpoint
span has positive codimension so a proper rotation suffices). E3 instead has an expanding
motion in R³ despite jrank=6 and inertia (3,3,1). [CTZ] rules out a universal constant number
of extra dimensions independent of d.

## 7. Verification receipts

| Artifact | Result |
|---|---|
| `python3 -I -B verify_kp599.py` | `VERIFY_KP599: ALL 77 CHECKS PASS` (≈0.3 s) |
| `python3 -I -B independent_recheck.py` | `INDEPENDENT_RECHECK: 76/76 claims confirmed` (≈1.1 s) |
| `python3 -I -B mutate_kp599.py` | `53 mutants, 53 killed, 0 survived, 0 invalid` (all killed by a failing check, rc=1) |
| `python3 -I -B run_r4.py` | `R4: 9/9 runs exit 0 with empty stderr; stdout parity per script: YES` |

* **Hygiene.** No float literals or calls, no `/` or `//`, no `assert`, and imports limited to
  sys, ast, fractions in both verifiers. The syntax checks cover the listed direct forms and selected
  additional patterns. They do not certify exactness of arbitrary edited programs.
* **Independence.** The re-checker uses different algorithms for key operations, including Bareiss rank,
  Faddeev-LeVerrier characteristic polynomial with Descartes' rule for inertia, and a grid `{0..3}^6`
  determination proof of the polynomial identities.
* **Mutant coverage.** Certificate and data tampering, matrix and sign flips, counterexample invalidation, and
  AST injections.
* **R4 history.** The first R4 run caught `ResourceWarning`s under `-W error` from unclosed files. These were
  fixed, and the final run is clean.
* **Pinned files.** All release files are pinned in `SHA256SUMS`. Third-party prior-art PDFs are cited by reference and URL in `PRIOR_ART_KP599.md` and are not committed.
* Verification is sequential. The mutation harness requires explicit failed checks and clean stderr.

## 8. Novelty separation (summary; full table in `PRIOR_ART_KP599.md`)

* **N0:**
  * Prop. C1 (BC Remark 1).
  * Cor. A1 (Gorbovickis Thm 1.3).
  * The `s`-derivative mechanism ([G], [BC Remark 3]).
  * Csikós' formula, the BC motion, and Kirszbraun.
* **N1_provisional:**
  * Theorem A as stated, with a complete distributional proof. Credit for the formulation belongs to the
    #599 author's lead.
  * Theorem B, the precise radial criterion with the `d+4` rank and its `b >= 2k−4` limit. Credit for the idea
    belongs to the #599 lead.
  * Prop. A2 (non-monotone wall-disk influence).
  * Prop. A3 (sharpness).
  * Lemma C2 and Cor. C3 (inertia form; minor).
  * The use of Lemma B2. The identity itself is likely classical.

## 9. Limitations and open questions

1. Theorems A and B address unions. A farthest-wall analogue is outside this report.
2. B is strictly more general than A as a sufficient test. No separation from all other motion arguments is claimed.
3. A negative individual term need not give a negative time-integrated sum.
4. With the same endpoint conditions, a uniform shift interval and a piecewise smooth expansion
   with distinct centers and a valid integrated formula, the master inequality already suffices if the
   current ranks of enlarged influence sets obey the bound almost everywhere on moving pairs.
   For this interpolation the enlarged triples persist near time zero by the strict enlargement
   and finiteness, so this observation alone gives no improved initial test.
