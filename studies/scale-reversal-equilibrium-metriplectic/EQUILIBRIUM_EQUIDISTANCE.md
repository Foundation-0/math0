# Is a circle an illusion made of equidistant points?

[EquilibriumEquidistance](../../lean/Math0/EquilibriumEquidistance.lean) contains 61 Lean theorems. [PureGradientFlow](../../lean/Math0/PureGradientFlow.lean) adds one about closed paths with nonincreasing energy. The [verifier](verify_equilibrium_equidistance.py) runs 4,026 exact checks.
**Novelty:** all the mathematics here is classical (`N0`).

The `N1` rows in section 9 are repairs to the wording of the brief. There are no `N2` claims.

## 1. The answer in plain words

**The postulate:** *a circle is an illusion that arises from drawing a series of equidistant points from a single starting point.*

**The verdict: true for the picture, false for the length, and "equidistant" needs one more ingredient.**

**Where the distance comes from.** Put a marble in a round valley. Too close to the centre, it is pushed out; too far, it is pulled back. With energy $1/r^2 - 1/r$, the push at distance 1 is $+1$ (outward) and at distance 4 it is $-1/32$ (inward). The push changes sign at distance 2, and only there, so the marble rests at distance 2. All its possible resting places form the ring of radius 2.

If the push never changes sign, there is no ring.

**Why "equidistant" is not enough.** In a city of square blocks, distance is the number of blocks walked. Mark every point 100 m from home by that rule and you get a **diamond** with four sharp corners. The rule was the same; only the ruler changed. You get a circle when the ruler treats every direction alike.

**Where the postulate works.** Start at one point on a circle. Turn by the angle in a 3-4-5 triangle, mark a point, and repeat. Every mark is the same distance from the centre. The marks never repeat, and they eventually come as close as you like to every point of the circle. At any fixed eyesight, the dots and the circle look the same.

**Where it breaks.** Walk around a circular park of radius 100 m.

| Route | Length |
|---|---|
| Around the circle | about 628.3 m |
| Straight cuts between marked points | rises towards 628.3 m |
| Along square city blocks hugging the edge | **800 m, always** |

Make the blocks a metre wide, or a millimetre. The block route becomes indistinguishable from the circle on any map, and it is still 800 m long. So the dots do not tell you the length. The directions you travel between the dots do.

**In one sentence:** the *look* of a circle emerges from equidistant dots, but its length does not come with the look.

## 2. Pillar 1: equilibrium and force reversal

Write $F=-V'$.

**Theorem 1 (corrected equivalence).** Let $V$ be differentiable on $(r_*-\delta, r_*+\delta)$ with $V'\neq0$ there except possibly at $r_*$. Then $r_*$ is a strict local minimum **iff** $F>0$ on the left and $F<0$ on the right. In that case $V'(r_*)=0$.

*Proof.* If $F$ reverses, $V$ strictly falls and then strictly rises, so $r_*$ is a strict minimum. Conversely, by Darboux's theorem a derivative with no zero on an interval keeps one sign there. The wrong sign on either side would put lower values of $V$ next to $r_*$. ∎ Lean: `strictMin_iff_forceReversal`, `deriv_zero_of_forceReversal`.

**Two repairs to the brief's "iff":**

- **$V''(r_*)>0$ is sufficient, not necessary.** $V=(r-1)^4$ is a stable well with $V''(1)=0$. Lean: `quartic_well_flat_second_derivative`.
- **The isolated-zero hypothesis cannot be dropped.** $x^4(2+\sin(1/x))$ has a strict minimum at $0$, but its force takes both signs in every interval $(0,\delta)$. Lean: `strictMin_without_forceReversal`.

**The worked family.** For $V=a/r^2-b/r$ with $a,b>0$ (the radial energy of a Kepler orbit):

$$F=\frac{2a-br}{r^3},\qquad r_*=\frac{2a}{b},\qquad V''(r_*)=\frac{b^4}{8a^3},\qquad V(r)-V(r_*)=\frac{(br-2a)^2}{4ar^2}\ge0 .$$

For $(a,b)\ne(0,0)$, a force zero at some $r>0$ exists iff $ab>0$: without two competing terms there is no shell (`shell_exists_iff`).

**Theorem 2 (the equilibrium set is the sphere of the norm).** In any nontrivial real normed space, the minimisers of $V(\|x\|)$ over $x\ne0$ are exactly $\{\|x\|=2a/b\}$. Lean: `equilibrium_set_eq_sphere`.

The two roles separate cleanly: **the sign reversal fixes the radius, and the norm fixes the shape.** With $\ell_2$ the set is a circle or sphere; with $\ell_1$ it is a diamond.

**What the ring is.** For $\ell_2$, the Hessian on the shell is $V''(r_*)\,\hat x\hat x^{\mathsf T}$, which has rank one. The particle is held radially and is free to slide along the ring. The circle is the set of *possible* resting places; one particle occupies one of them.

## 3. Pillar 2: equidistance does not force roundness

| Ruler | "Circle" of radius 1 | Euclidean length | Length by its own ruler |
|---|---|---|---|
| $\ell_1$ | diamond, 4 corners | $4\sqrt2\approx5.657$ | $8$ |
| $\ell_2$ | round circle | $2\pi\approx6.283$ | $2\pi$ |
| $\ell_\infty$ | square, 4 corners | $8$ | $8$ |
| hexagonal | hexagon, 6 corners | depends on the hexagon | $6$ |

The last column always lies in $[6,8]$. The value 6 occurs only for affine regular hexagons and 8 only for parallelograms (Gołąb, 1932). The verifier computes the four entries; the general bound is cited.

**Theorem 3 (isotropy makes it round).** A positively homogeneous $N:\mathbb R^2\to\mathbb R$ that is unchanged by every rotation is $N(1,0)\cdot\|\cdot\|_2$. Lean: `isotropic_gauge_is_euclidean`.

**Theorem 4 (one rotation is enough).** If $N$ is also continuous, invariance under the *single* 3-4-5 rotation already forces the same conclusion. Lean: `one_rotation_forces_round`.

*Proof.* Powers of that rotation are dense in all rotations (Theorem 6), and $N$ is continuous. ∎

This gives a sharp split. Closed subgroups of $SO(2)$ are finite or everything, so a continuous gauge has either finitely many rotational symmetries, as polygons do, or all of them. There is nothing in between. The 3-4-5 test detects the failure at once: $(1,0)\mapsto(3/5,4/5)$ has $\ell_1$ length $7/5$ and $\ell_\infty$ length $4/5$.

**Crystals (Wulff).** Minimise $\int\gamma(n)\,ds$ at fixed area. For square-lattice bond energy $\gamma(n)=|n_1|+|n_2|$, a shape with bounding box $w\times h$ costs at least $2(w+h)\ge4\sqrt{wh}$, with equality in the second step iff $w=h$ (`lattice_box_energy`). The square wins. The verifier enumerates every polyomino with up to 8 cells and finds the minimum perimeter $2\lceil2\sqrt n\rceil$ each time.

**Three limits on the slogan "roundness = equidistance + isotropy":**

1. **Smooth is not the same as round.** The norm $\sqrt{x^2+4y^2}$ is anisotropic, and its "circle" is a smooth ellipse. Anisotropy rules out roundness; it does not force corners. Corners appear exactly where the norm is not differentiable.

2. **For Wulff shapes the claim is exact when $\gamma$ is continuous:** the shape is a ball centred at the origin iff $\gamma$ is constant. *Proof of the hard direction.* Suppose the shape is the ball of radius $c$, so $\gamma\ge c$. If $\gamma(n)>c$, continuity gives $\gamma>c$ near $n$.

   Then $(1+\varepsilon)cn$ satisfies every constraint for small $\varepsilon$: near $n$ because $\gamma$ is larger there, elsewhere because $n\cdot m$ is bounded below 1. That contradicts the radius. ∎

3. **An isotropic energy can still choose a polygon.** Sticky discs attract equally in all directions, yet their large ground-state clusters take a unique **hexagonal** shape (Au Yeung–Friesecke–Schmidt, arXiv:0909.0927, abstract). Isotropy of the energy makes the *set of all* minimisers rotation-invariant. Each individual minimiser can be faceted.

Point 3 also completes the link to equilibrium. One sign reversal around a **single centre** gives a round shell. The same kind of reversal between **every pair** of particles gives a crystal.

**A U-shaped window needs competing scales.** The Wulff shape has no built-in size: changing the volume only rescales it. Isotropic and anisotropic surface energies both scale as $R^{d-1}$, so size alone never makes one overtake the other. A window needs extra terms with different exponents.

Examples are a corner-bending energy at small $R$, and self-gravity (which scales as $R^5$ against $R^2$ in 3D) at large $R$. With the two-cost model $2/R+R^2$, whose minimum is $3$ at $R=1$, a faceted window exists iff the facet strength exceeds 3. That algebra is exact; its identification with real materials is a model.

## 4. Pillar 3a: equidistant points in arithmetic

**No points.** Squares are 0 or 1 mod 4, so $x^2+y^2=N$ has no integer solution when $N\equiv3\pmod4$, which covers 3, 7 and 15 (`no_lattice_points_three_mod_four`). The converse fails: $21\equiv1\pmod 4$ is also empty. For $N\le200$, 121 values are empty, and all 200 counts match Jacobi's $r_2(N)=4(d_1(N)-d_3(N))$.

**Many points that spread out.** For $N=5^k$ there are exactly $4(k+1)$ points, $i^m(2+i)^j(2-i)^{k-j}$.

**Theorem 5.** As $k\to\infty$, these points, scaled to the unit circle, equidistribute.

*Proof.* Let $w=(3+4i)/5$. The quarter-turn symmetry kills every Fourier mode not divisible by 4. For mode $m=4l\neq0$ the sum is geometric with ratio $w^{m}$, so its modulus is at most $8/|1-w^{m}|$. This is finite because $(3+4i)^n\equiv3+4i\pmod5$ for all $n\ge1$, so $w^n$ is never real, hence never 1. Dividing by $4(k+1)$ sends it to 0, and Weyl's criterion finishes. ∎

**Correction to the brief.** These are not "rational-angle" points. Their *coordinates* are rational after scaling when $k$ is even. Their *angles* relative to the axes are, apart from the axis points themselves, irrational multiples of $\pi$. That irrationality is what makes them spread out.

**The postulate made literal.**

**Theorem 6.** Start at $1$ and multiply repeatedly by $w$. All points lie on the unit circle, consecutive points are always $2/\sqrt5$ apart, no point repeats, and the sequence is dense. Lean: `one_point_one_turn_dense`.

So the circle is exactly the **closure** of a series of equidistant points from one starting point. But the drawn points have total length **zero**, because they are countable (`series_has_zero_length`). All of the circle's length sits on points that are never drawn.

**Two ways refinement fails:**

- **Growing the radius can add nothing.** On radius $2^k$, for every $k$, the only lattice points are $(\pm2^k,0)$ and $(0,\pm2^k)$, the four corners of the $\ell_1$ diamond. Lean: `radius_two_pow_only_corners`.
- **Many points can still cluster.** With the prime $p=400^2+1=160001$ and $N=p^8$, there are 36 lattice points, and every one lies within $R/50$ of an axis. From a distance the picture is four dots.

## 5. Pillar 3b: repelling points on a sphere

Sampling distorted arrangements cannot prove that one arrangement is best, so this section uses a certificate that covers **all** arrangements (the Delsarte–Yudin method).

**Theorem 7.** Any six distinct points on the unit sphere have Coulomb energy $\sum_{i<j}1/|x_i-x_j|\ge6\sqrt2+\tfrac32$. The octahedron attains this, and any arrangement attaining it has only $90^\circ$ and $180^\circ$ angles, so it is an octahedron. Lean: `thomson_six`, `octa_attains`, `thomson_six_equality`.

*Proof.* With $t=x_i\cdot x_j=1-d^2/2$, the parabola $h(t)=\frac{\sqrt2}2+\frac{\sqrt2}4t+\frac{2-\sqrt2}4t^2$ stays below $1/d$, because

$$1-d\,h=(d-\sqrt2)^2(2-d)\Big(\tfrac{2-\sqrt2}{16}\big(d^2+(2+2\sqrt2)d\big)+\tfrac14\Big)\ge0 .$$

Now sum over pairs, using $\sum_{i,j}t_{ij}=|\sum x_i|^2\ge0$ and $\sum_{i,j}t_{ij}^2\ge n^2/3$. Equality forces $d\in\{\sqrt2,2\}$. At most three lines through the origin are mutually orthogonal, and each carries at most two of the points, so six points fill all three. ∎

With inverse-square repulsion $1/d^2$, everything is rational:

| $N$ | Shape | Minimum energy | Certificate polynomial $g(t)$ |
|---|---|---|---|
| 4 | tetrahedron | $9/4$ | $(t+\frac13)^2$ |
| 6 | octahedron | $27/4$ | $(t+1)t^2$ |
| 12 | icosahedron | $39$ | $(t+1)(t^2-\frac15)^2$ |

For the icosahedron, built from $\varphi$, the squared distances are $2\pm\frac2{\sqrt5}$ and $4$, and every $\sqrt5$ cancels in the total. The $N=4$ and $N=12$ rows are certified in Python. The $N=12$ row also relies on the classical positivity of Legendre kernels up to degree 4, which is not formalized here.

**Most symmetric is not always lowest.** For $N=8$ and $1/d^2$, the cube has energy $29/2$. An explicit twisted cube has about $14.34$, which is lower.

**Large $N$.** Minimisers approach the uniform distribution on the sphere in the weak sense (classical potential theory, cited, not verified here). This is convergence of *distributions*. By Pillar 4, it gives no automatic control of lengths or areas of surfaces drawn through the points.

## 6. Pillar 4: the exact obstruction

**Theorem 8.** Let $x$ decrease from $R$ to $0$ while $y$ increases from $0$ to $R$ in any number of steps. The staircase has length exactly $2R$.

*Proof.* $\sum|\Delta x|+\sum|\Delta y|$ telescopes to $R+R$. ∎ Lean: `stairLength_eq`.

**Theorem 9 (main obstruction).** For staircases through $n$ equal angular steps of the quarter circle:

1. Every staircase point is within $\frac{\pi R}{2n}$ of the circle, and every point of the quarter circle is within $\frac{\pi R}{2n}$ of the staircase.
2. The full loop (four congruent copies) has length $8R$ for every $n$. The excess over the circle is the constant $(8-2\pi)R\approx1.717R$.
3. The inscribed regular $n$-gon has perimeter below $2\pi R$, converging to $2\pi R$.

Lean: `staircase_obstruction`, with `stair_near_circle`, `circle_near_stair`, `circle_stair_length`, `ngon_lt_circle` and `ngon_tendsto`. Real $\pi$ is used throughout, including $4\sqrt2R<2\pi R<\frac{44}7R<8R$ (`perimeter_gap`).

**Same dots, two rulers.** Take the chord polygon through the *same* circle points. Its $\ell_2$ length tends to $2\pi R$. Its $\ell_1$ length is exactly $8R$ for every $n$ (`circle_chords_l1_length`). So $8R$ is not a mistake: it is the circle's correct length in the city-block metric. The staircase converges perfectly well, to a different ruler's answer.

**What converges and what does not** (exact values for $n=1,2,\dots,64$, with $R=1$):

| Quantity | Chords | Staircase |
|---|---|---|
| Position | converges | converges |
| Enclosed area | converges to $\pi$ | converges to $\pi$ |
| Euclidean length | converges to $2\pi$ | stuck at $8$ |
| Signed turning | $2\pi$ | $2\pi$ |
| Absolute turning | $2\pi$ | $(8n-4)\cdot\frac\pi2\to\infty$ |

**Three repairs to the brief:**

- **Signed turning does not separate the two cases.** Every simple closed polygon turns $2\pi$ in total. The *absolute* turning separates them.

- **"Exactly $8R$" needs the staircase to pass through the four poles.** Pixels lying entirely inside the disk have boundary length $8R-8h$ for pixel size $h$, as the verifier confirms.

- **"A curve is not just a point set" is too strong.** The *complete* circle, as a subset of the Euclidean plane, does determine its length and tangents. What fails is **continuity**: length cannot be read from an approximate picture, however good. Length can only drop in a limit, never jump up (lower semicontinuity), and $8R\ge2\pi R$ is consistent with that.

  To recover it, the directions must converge as well as the positions.

## 7. Why the norm controls both shape and length

| Level | Question | Exact answer |
|---|---|---|
| **T1** | Why do equidistant dots look like a circle? | The dots are dense in the sphere of the chosen norm (Theorems 2 and 6). At any fixed resolution, finitely many dots suffice. |
| **T2** | Why is that sphere round? | Because the norm is isotropic. One rotation of infinite order is enough, since its powers are dense in $SO(2)$ (Theorem 4). |
| **T3** | Why does length not follow the dots? | Length adds up a norm of *steps*. In $\ell_1$, $\lVert(\Delta x,0)\rVert+\lVert(0,\Delta y)\rVert=\lVert(\Delta x,\Delta y)\rVert$, so zigzags cost nothing extra. In $\ell_2$ they always cost more. |
| **T4** | Why do zigzags cost nothing in $\ell_1$? | Because the $\ell_1$ "circle" has flat sides. In any normed space, two non-parallel steps satisfy $\lVert u+v\rVert=\lVert u\rVert+\lVert v\rVert$ for some pair iff the unit sphere contains a line segment. |

**Bedrock: strict convexity of the norm.** The flat sides that make the $\ell_1$ "circle" a diamond (Pillar 2) are the same flat sides that make staircases free (Pillar 4). They are also why the square crystal has sharp corners: a slanted face costs exactly as much as the axis-parallel steps that replace it, so it gains nothing.

*Proof of T4.* If equality holds for non-parallel $u,v$, then $\frac{u+v}{\|u\|+\|v\|}$ is a unit vector strictly between the distinct unit vectors $\frac u{\|u\|}$ and $\frac v{\|v\|}$. By convexity the whole segment between them has norm 1.

Conversely, the ends $p,q$ of a segment in the unit sphere satisfy $\|p+q\|=2$, and they are not parallel, since a segment from $p$ to $-p$ passes through 0. ∎ Below this lies only the triangle inequality. **Halt.**

**A second exact link.** At equal area, the wrong shape costs the same factor in both worlds:

$$\frac{\ell_1\text{ length of the circle}}{\ell_1\text{ length of the square}}=\frac{8R}{4\sqrt\pi R}=\frac2{\sqrt\pi}=\frac{4\sqrt\pi R}{2\pi R}=\frac{\ell_2\text{ length of the square}}{\ell_2\text{ length of the circle}} .$$

This is not a coincidence. Both numerators are twice the same mixed area of a disk and a square, and mixed area is symmetric. Both ratios exceed 1 exactly because $\pi<4$.

**A consequence for lattices.** Finer spacing does not make a square lattice isotropic. More bond *directions* do. A centrally symmetric $2M$-gon is the Wulff shape of an energy with $M$ bond directions. In the verifier its inradius (with circumradius 1) rises $\frac35,\frac{15}{17},\frac{63}{65},\frac{255}{257},\frac{1023}{1025}$ for $M=2,4,8,16,32$.

## 8. Pillar 5: links to `Foundation-0/continuum`

Checked read-only at commit `1f61088`. **I found no direct earlier experiment there on polygons, equidistant points or staircases converging to a circle.**

| Location | What it contains | Relation |
|---|---|---|
| `studies/curvature-triad-and-transform-crossover/exact_triad_witnesses.py`, `_verify_cauchy_width_on_triangle` | Width of a triangle = half the sum of projected edges | **Same identity.** Our support check $4h(n)=\sum\lvert n\cdot e\rvert$ is the centrally symmetric case. The $\ell_1$ length $2(w+h)$ is this formula in two directions only. |
| `studies/schur-omitted-gauge-invariance/GaugeShadow.lean` | Invariance under rational Pythagorean rotations | **Same group elements**, different object (rank-2 spikes, not norms). |
| `packages/schur-steklov-galois`, `steklov_schur_symbol_convergence` | An even-$N$ ring operator's symbol tends to $4\xi(1-2\xi)$, with error below $1/M$ | A genuine discrete-to-continuous limit, but of a *spectrum*. No statement about length. |
| `packages/pi-packing-covering-dichotomy`, `regular_ngon_classI` | Angles $2\pi/N$ and $\pi/N$ are rational multiples of $\pi$, by definition | Classification only. |

The package `pi-packing-covering-dichotomy` classifies angles of regular polygons. Convergence of the regular $N$-gon perimeter to the circle's length is proved here in `ngon_tendsto`.

## 9. Scope and prior work

| Item | Tier | Basis |
|---|---|---|
| Theorems 1–9, T4, the mixed-area identity, the $N=4,6,12$ minima | `N0` | Classical. |
| Equivalence with its needed hypothesis, plus counterexamples on both sides | `N1` | Repairs the brief's "iff". |
| "Rational-angle" → rational coordinates, irrational angles | `N1` | Repairs the brief; the original wording would contradict equidistribution. |
| Signed vs absolute turning; the pole condition for $8R$; the narrowed "not just a point set" | `N1` | Repairs the brief. |
| Isotropic energy with a hexagonal minimiser; the scale-free Wulff shape | `N1` | Limits the brief's roundness and U-window claims. |
| Lean formalization | not claimed as new | An independent Lean proof has been reported for the harder $N=7$ Thomson case. |

**Sources, and how far each was read.** Search summaries or abstracts only; no paper was read in full.

- Gołąb's bounds: [PlanetMath](https://planetmath.org/golabstheorem), [arXiv:2107.07715](https://arxiv.org/pdf/2107.07715v1)
- Hexagonal clusters: [arXiv:0909.0927](https://arxiv.org/abs/0909.0927)
- $N=4,6,12$ optimality: [arXiv:1610.04905](https://arxiv.org/pdf/1610.04905), [arXiv:1504.02544](https://web3.arxiv.org/pdf/1504.02544)
- Polyomino perimeter: [arXiv:math/0506428](https://arxiv.org/pdf/math/0506428)

Cilleruelo's 1993 paper on lattice points on circles is relevant to clustering, but I could not confirm its statement, so nothing here depends on it.

## 10. What is proved where

- **Lean only:** the general equivalence and its counterexample, Theorem 2 in every normed space, density, zero length, isotropy from one rotation, and Theorem 9 with real $\pi$.

- **Lean and Python:** the worked family, rotation tests, mod 4 and radius $2^k$ facts, $N=6$ optimality, and staircase length.

- **Python only:** counts for $N\le200$ and $5^k$, Weyl sums at sampled $k$, the $N=4$ and $N=12$ certificates, polyominoes, area and turning, and pixel disks.

- **Proved in this document only:** Theorem 5 in the limit, the Wulff ball statement, and T4.

- **Cited, not verified:** Gołąb's general bound, the sticky-disc result, large-$N$ limits, and lower semicontinuity of length.

- **Not claimed:** that physical space is discrete or continuous. Nothing here bears on that.
