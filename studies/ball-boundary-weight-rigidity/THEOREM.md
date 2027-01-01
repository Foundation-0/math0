# Only inverse-radius weights make the boundary of a ball union monotone

## 1. Statement

Balls `B_i = B(p_i, r_i)` in `R^d`, `d >= 2`, have distinct centres and positive radii. Fix real
weights `w_i` and put `c_i = w_i r_i`. Define

- `P_U = Σ w_i · area(∂B_i outside the interiors of the other balls)`, the weighted boundary measure of
  the union;
- `P_I = Σ w_i · area(∂B_i inside all the other balls)`, that of the intersection (0 if it is empty).

Here `area` is `(d-1)`-dimensional measure. With `w_i = 1` these are the ordinary surface measures. An
*expansion* `p → p'` satisfies `|p_i-p_j| <= |p'_i-p'_j|` for all pairs. A *smooth* expansion is a path of
centres in `R^d`, continuous on `[0,1]` and `C^1` on `(0,1)`, along which no distance decreases.

**Theorem 1.** Let `N >= 3`. For given radii and weights the following are equivalent.

- (U) `P_U` does not decrease under any smooth expansion of `N` centres in `R^d`.
- (W) `c_1 = c_2 = ... = c_N >= 0`, that is, `w_i = c/r_i` with one constant `c >= 0`.

For `N = 3` they are also equivalent to

- (I) `P_I` does not increase under any smooth expansion of the centres in `R^d`.

If the `c_i` are not all equal, both (U) for `N >= 3` and (I) for `N = 3` fail with three centres in a plane
and a single changing distance, at arbitrarily large rate. During that motion the volume of the union
strictly increases and, for `N = 3`, the volume of the intersection strictly decreases.

(W) implies the union and intersection inequalities for every `N`. If `N <= d+1` they then hold for
arbitrary expansions, not only smooth ones.

**Corollary 2 (ordinary surface measure).** Fix `d >= 2` and radii `r_1, r_2, r_3`. The surface measure of
the union of three balls with these radii is monotone under expansions if and only if `r_1 = r_2 = r_3`. The
same holds for the intersection. It fails for every other triple, however close the radii are.

**Proposition 3 (three is minimal).** For two balls of any radii, expansion never decreases the surface
measure of the union and never increases that of the intersection, in every dimension `d >= 2`.

**What is known and what is added.** Bezdek and Connelly [BC, Theorem 3] proved the `1/r`-weighted
inequality for smooth expansions, so (W) ⇒ (U) is theirs; Section 2 gives a short proof to keep this note
self-contained. That ordinary perimeter fails for intersections of unequal disks is also known: [BCC] has a
three-disk example. The addition is the converse, (U) ⇒ (W) and (I) ⇒ (W): the `1/r` weights are the
only ones, for every prescribed radius list and in every dimension, and three balls already detect this. We found no
earlier statement of the converse, but the literature search was limited (see the README).

Smoothness matters in (U). For congruent disks, Habicht and Kneser showed that union perimeter can fail
under a general expansion (reported in [S]). This does not conflict with Theorem 1, which allows
arbitrary expansions only for `N <= d+1`.

## 2. First variation, and why `1/r` works

Write `V_U`, `V_I` for the volumes of the union and the intersection.

**Lemma 1.** On the set of configurations with distinct centres, `V_U` and `V_I` are `C^1` functions of
all centres and radii, and `∂V/∂r_i` is the area of the exposed part of `∂B_i`.

*Proof.* Let `A` be the union (or intersection) of the other balls. Then `V_U = vol(A) + vol(B_i \ A)`
and `V_I = vol(B_i ∩ A)`. Moving `p_i` with velocity `v` and `r_i` with speed `s` changes these at rate
`∫ (v·n + s)` over `∂B_i \ A`, respectively `∂B_i ∩ A`, because `∂B_i ∩ ∂A` is null: distinct centres give
distinct spheres, which meet in null sets. By the same fact and dominated convergence the integrals depend
continuously on all parameters. Continuous partial derivatives give `C^1`. ∎

Let `π_i(x) = |x-p_i|^2 - r_i^2`, `V_i = {π_i <= π_j for all j}` and `V^i = {π_i >= π_j for all j}`. For a pair
`i,j` let `W_ij` be the set of `x` in the common facet of `V_i` and `V_j` with `π_i(x) <= 0`, and `W^ij` the
same for `V^i` and `V^j`. Only cells with interior count here, and the wall is null if there is no common
facet.

**Lemma 2 (Csikós' formula).** Along a `C^1` motion with distinct centres and fixed radii,
`V_U' = Σ_{i<j} d_ij' |W_ij|` and `V_I' = -Σ_{i<j} d_ij' |W^ij|`, where `d_ij = |p_i-p_j|`.

*Proof.* The convex body `K_i = B_i ∩ V_i` is bounded by the exposed part `E_i` of `∂B_i` and by the walls
`W_ij`, whose outward normal is `n_ij = (p_j-p_i)/d_ij`. Integrating the constant field `v_i = p_i'` over `∂K_i`
gives 0, so `∫_{E_i} v_i·n = -Σ_j |W_ij| v_i·n_ij`. If `V_i` has no interior, it lies in a hyperplane and `E_i` is
null. Sum over `i` and use Lemma 1 and `(v_j-v_i)·n_ij = d_ij'`. For the intersection use `B_i ∩ V^i`; its walls
have outward normal `-n_ij`, because `V^i` lies on the side of the radical hyperplane that contains `p_j`. ∎

**The basic device.** Put `r_i(u)^2 = r_i^2 + 2 c_i u`. Then `dr_i/du = c_i/r_i = w_i` at `u = 0`, so by Lemma 1

    P_U = d/du V_U(u) at u = 0,     P_I = d/du V_I(u) at u = 0.                            (0)

**(W) ⇒ (U), (I).** Let all `c_i = c >= 0`. Then `π_i - π_j` does not depend on `u`, so neither do the
cells, and `W_ij(u) = {x in the facet : π_i(x) <= 2cu}` (with `π_i` taken at `u = 0`) grows with `u`. So
does `W^ij(u)`. Integrating Lemma 2 over a smooth expansion, `V_U(u)` at the end minus `V_U(u)` at the start is a
nondecreasing function of `u`, for small `|u|`. By (0) its derivative at `u = 0` is the change of `P_U`, which is
therefore `>= 0`. The intersection is the same with the opposite sign.

If `N <= d+1`, let `G, G'` be the Gram matrices of `(p_i-p_1)_{i>=2}` and `(p'_i-p'_1)_{i>=2}`, and
`G_t = (1-t)G + tG'`. This matrix is positive semidefinite of size `N-1 <= d`. Take `p_1(t) = 0` and the columns of `G_t^{1/2}` as the other
centres. All squared distances are then affine in `t`, hence nondecreasing and positive. For `0 < t < 1` the range of `G_t`
is the constant space `ran G + ran G'`, on which `G_t` is positive definite, so the square root is smooth
there; it is continuous on `[0,1]`. So any expansion is joined by a smooth one. ∎

## 3. An exact derivative

Let `0 < h < min(r_1,r_2,r_3)`. Choose signs and set `q_i = ±(r_i^2-h^2)^{1/2}` with `q_2 ≠ q_3`. In a plane
with coordinates `(x,z)`, for `0 < θ < π/2`, put

    p_1 = (q_1 cos θ, -|q_1| sin θ),   p_2 = (q_2, 0),   p_3 = (q_3, 0),
    m = q_1 cos θ,   H = |q_1| sin θ,   a = |q_2-q_3|.

Every centre satisfies `|p_i|^2 - r_i^2 = -h^2`, so the origin is the radical centre. As `θ → 0` the three
spheres approach a common pencil. Let `Λ` be the affine function of `x` with `Λ(q_2) = c_2`, `Λ(q_3) = c_3`, and let
`κ_k` be the volume of the unit ball of `R^k` (`κ_0 = 1`, `κ_1 = 2`, `κ_2 = π`).

**Proposition 4.** Increase `a = |p_2-p_3|` while keeping `|p_1-p_2|` and `|p_1-p_3|` fixed. At the configuration above

    dP_U/da = κ_{d-2} h^{d-2} (Λ(m)-c_1)/H + ((d-1)/2) κ_{d-1} h^{d-3} Λ(0),
    dP_I/da = κ_{d-2} h^{d-2} (Λ(m)-c_1)/H - ((d-1)/2) κ_{d-1} h^{d-3} Λ(0).              (1)

Also `dV_U/da = -dV_I/da = κ_{d-1} h^{d-1}/2`.

*Proof.* Use the radii `r_i(u)`. Only one distance changes, so Lemma 2 gives `∂V_U/∂a = |W_23|` and
`∂V_I/∂a = -|W^23|`. The radical hyperplane of balls 2 and 3 is `x = X(u)`. It meets either ball in a
`(d-1)`-ball of radius `ρ(u)` centred at `(X, 0)`. Let `z` be the coordinate of this hyperplane in the plane of the
centres. There, `π_2 <= π_1` is the condition `z >= z_0(u)`, because `p_1` has height `-H < 0`. So

    |W_23| = ∫_{z_0}^{ρ} κ_{d-2} (ρ^2-z^2)^{(d-2)/2} dz,

and `|W^23|` is the same integral from `-ρ` to `z_0`. At `u = 0` we have `X = z_0 = 0` and `ρ = h`. Both walls are
half-balls, which gives the volume statement. Both are `C^1` in `(a,u)` near this point, since `|z_0| < ρ`.
Integrate `∂V/∂a` in `a`, differentiate in `u`, and use (0): `dP_U/da = d|W_23|/du` and
`dP_I/da = -d|W^23|/du`.

It remains to differentiate `z_0` and `ρ`. Solving the two linear equations for the radical hyperplanes, with
`R_i(u) = r_i^2 + 2c_i u`:

    X = (R_2 - R_3 + q_3^2 - q_2^2) / (2(q_3-q_2)),          X' = (c_2-c_3)/(q_3-q_2),
    z_0 = (R_1 - R_2 + q_2^2 - q_1^2 - 2(q_2-m)X) / (2H),     z_0' = (c_1 - c_2 - (q_2-m)X')/H = (c_1-Λ(m))/H,
    ρ^2 = R_2 - (X-q_2)^2,                                    (ρ^2)' = 2(c_2 + q_2 X') = 2Λ(0).

The endpoint `z_0` contributes `-κ_{d-2} h^{d-2} z_0'` to `|W_23|'` and the opposite amount to `|W^23|'`. The
half-ball volume `κ_{d-1}ρ^{d-1}/2` contributes `((d-1)/4) κ_{d-1} h^{d-3} (ρ^2)'` to both. This is (1). ∎

## 4. Proof that nothing else works

**Equal but negative.** If all `c_i = c`, then `Λ ≡ c` and (1) gives `dP_U/da = -dP_I/da = ((d-1)/2) κ_{d-1} h^{d-3} c`.
Both monotonicities force `c >= 0`.

**Not all equal, `N = 3`.** As `θ → 0`, `H → 0` and `Λ(m) → Λ(q_1)`, while the second term in (1) is
constant. If `Λ(q_1) < c_1` then `dP_U/da → -∞`, so (U) fails. If `Λ(q_1) > c_1` then `dP_I/da → +∞`, so (I)
fails. It remains to find labellings and signs of both kinds.

*Case A: `r_i = r_j` and `c_i ≠ c_j` for some `i ≠ j`.* Let `e = (r_i^2-h^2)^{1/2}`. Put `q_i = q_j = e` and give
the third ball the negative sign. With `i` in the role of ball 1, `Λ(q_i) - c_i = c_j - c_i`. With `j` in that
role the difference is `c_i - c_j`. Both signs occur. (The centres are distinct for `θ > 0`.)

*Case B: equal radii have equal `c`.* We claim that signs can be chosen so that the `q_i` are distinct and
the points `(q_i, c_i)` are not collinear.

- Two distinct radii, `r_i = r_j ≠ r_k`: take `q_i = -q_j`. Then `c_i = c_j ≠ c_k` and `q_k ≠ q_i, q_j`.
- Three distinct radii: take all signs positive. If the points are collinear, they lie on a line of nonzero
  slope `β`, since the `c_i` are not all equal. Changing the sign of `q_3` moves that point off the line through the
  other two, which would need the value `c_3 - 2βq_3 ≠ c_3`.

For three non-collinear points over distinct abscissae, the one in the middle lies strictly above the chord of the other
two if and only if each outer one lies strictly below the line through the other two. So some labelling has
`Λ(q_1) < c_1` and another has `Λ(q_1) > c_1`. This proves the theorem for `N = 3`, with the volume statement
from Proposition 4.

**(U) ⇒ (W) for `N > 3`.** If (W) fails, some three balls violate it: two with `c_i ≠ c_j` and any third, or
any three if all `c_i` are equal and negative. Move these three as above for a short time, so that their `P_U`
strictly decreases, and let `σ` bound their speeds. Put the other balls on a ray at `(L_k + 2^k σ t)e`,
`k = 2, 3, ...`, where `e` is a fixed unit vector and `L_2`, `L_3 - L_2`, `L_4 - L_3`, ... are large. Their distances to each other and to the
three moving centres increase. They meet nothing, so they add a constant to `P_U`. The result is a
smooth expansion that decreases `P_U`. ∎

This argument does not extend (I) ⇒ (W) to `N > 3`: an added ball must contain the relevant part of the
intersection, which the prescribed radii may not allow. That case is left open here.

Corollary 2 is the case `w_i = 1`, `c_i = r_i`, with `N = 3 <= d+1`.

## 5. Two balls

*Proof of Proposition 3.* Surface measure is continuous in the distance `a`, by Lemma 1, and it is constant when
the spheres do not cross. When they cross, `|W_12| = κ_{d-1} ρ^{d-1}`. As in Section 3,
`dP_U/da = -dP_I/da = (d-1) κ_{d-1} ρ^{d-3} Λ(X)`. Here `Λ(X) = (c_1 x_2 + c_2 x_1)/a`, where `x_1 + x_2 = a` are the signed distances from the
centres to the radical hyperplane. For unit weights put `x_i = r_i cos α_i` with `0 < α_i < π`. Then
`c_1x_2 + c_2x_1 = r_1r_2(cos α_1 + cos α_2)`. This is positive, because `α_1, α_2` are two angles of a triangle
and so `α_1 + α_2 < π`. ∎

## 6. Integer witnesses

These are finite moves, certified by rational interval arithmetic in `verify.py`.

| | Radii | Centres before | Centres after | Squared distances `12, 13, 23` | Perimeter |
|---|---|---|---|---|---|
| Union | 2, 5, 5 | (0,0), (4,0), (-4,1) | (0,0), (5,0), (-2,4) | 16, 17, 65 → 25, 20, 65 | 50.1708… → 49.4029… |
| Intersection | 2, 4, 4 | (0,0), (3,0), (-1,3) | (0,0), (3,0), (-3,1) | 9, 10, 25 → 9, 10, 37 | 9.5769… → 9.8195… |

In the first row the disks are pushed apart, so their union has at least the old area [BC], yet its
perimeter drops by more than 0.76. With weights `1/r_i` both moves go the other way, as Theorem 1 requires: 10.0341… →
10.6321… and 3.2245… → 2.8663….

## References

- [BC] K. Bezdek, R. Connelly, *Pushing disks apart: the Kneser-Poulsen conjecture in the plane*, J. reine
  angew. Math. 553 (2002), 221-236, [arXiv:math/0108098](https://arxiv.org/abs/math/0108098).
- [BCC] K. Bezdek, R. Connelly, B. Csikós, *On the perimeter of the intersection of congruent disks*,
  Beiträge Algebra Geom. 47 (2006), 53-62.
- [Cs] B. Csikós, *On the volume of the union of balls*, Discrete Comput. Geom. 20 (1998), 449-461.
- [S] K. Bezdek, *From the Kneser-Poulsen conjecture to ball-polyhedra*,
  [arXiv:0903.4846](https://arxiv.org/abs/0903.4846).
