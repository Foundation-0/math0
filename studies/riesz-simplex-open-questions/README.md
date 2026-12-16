# Riesz charges on a simplex: three open questions answered, one lemma sharpened

Sean Moran and Francesco Cordella, *A sharp four-equilibrium bound for three positive Riesz charges and uniqueness of the minimum on a simplex* ([arXiv:2612.22234](https://arxiv.org/abs/2612.22234)), prove that three positive Riesz charges have at most four equilibria, and that on an affinely independent configuration there is at most one local minimum, necessarily nondegenerate. They give two proofs, a finite-sample moment inequality (Proof 1, §5) and strict log-convexity of $-M''$ (Proof 2, §6), and close with open questions. Cordella's companion note ([doi:10.5281/zenodo.25067638](https://doi.org/10.5281/zenodo.25067638)) cited our earlier [four-charge note](https://fdn0.org/research/maxwell-charges/); this study answers in kind.

## Three further results

Four charges can have three strict minima even when **every site is a vertex**. In a triangle, where the barycentrics are unique, the same squared directions that locate the incenter give a smooth critical oval with precisely three ordinary cusps in its charge image, for every shape and positive exponent. On a regular simplex, unimodality of one barycentric equation forces every companion onto a face ray.

**Prior work at Coulomb.** For $\alpha=1$ the triangle result is already proved, twice: by hand in [Kintali, *A Sharp Maxwell Bound for Three Point Charges*](https://shivakintali.github.io/papers/Maxwell3.pdf) (1 August 2026), and with interval certification in [Besevic, hexagon:2612.01132v2](https://hexagonmath.org/pdf/2612.01132v2) (10 December 2026; [doi:10.5281/zenodo.25069237](https://doi.org/10.5281/zenodo.25069237), code at [`ivan-fr/maxwell-three-charges-proof`](https://github.com/ivan-fr/maxwell-three-charges-proof)). Kintali's shape function $\Xi$ is our $Z$, his fold $|\Xi|=1/3$ is our $|Z|=r$ at $r=1/3$, and he counts exactly three ordinary cusps on each fold circle; Besevic's Theorem 3.1 is our determinant identity at $d=3/2$. What this study adds to the triangle is every other exponent, where the cusp count needs the sign of the power mean's fourth derivative for all $r\in(0,1)$; a one-line orientation identity in place of Kintali's degree-11 polynomial; and the incenter as the unique zero of $Z$, around which every level is a single oval. Neither paper treats strict minima at convex sites or the regular simplex. The counterexamples to Maxwell's total count in space (Kintali; Arathoon, Ball and Kvalheim) bound all equilibria in $\mathbb R^3$, which is a different question from strict minima of the planar energy.

The [proofs and ray table](RIESZ_CLASSIFICATION.md) and [lower-exponent examples](RIESZ_BOUNDARY.md) use the **distance exponent** $\alpha$ in $U_\alpha=\sum q_i|p-a_i|^{-\alpha}$. The lowest certified convex example here has $\alpha=12484029160831/2^{40}\approx11.35415838$. The feasible set is open. Its infimum and the Coulomb case remain unresolved.

**Correction.** In four dimensions the ten edge-ray companions occur at $\alpha=D-2=2$, so $s=\alpha+2=4=D$. The previous value one was the power of squared distance. Coulomb $\alpha=1$ gives five vertex companions and a central maximum.

## Earlier notation

Sections 1–5 below retain the paper's $R_i^{-\alpha}$ convention with half the distance exponent. Thus $d = 1+\alpha$, $r = 1 - 1/d$, $R_i$ is **squared** distance, $M(t) = \bigl(\sum \pi_i \ell_i(t)^r\bigr)^{1/r}$ with $y_i = \gamma_i/\ell_i$ and expectations under $P_i \propto \pi_i \ell_i^r$; $z_k$ are central moments of $y$ and $u_1 = \mathbb{E}[y]$.

## 1. Open Question 1: Proof 1 already contains Proof 2, and Lemma 6.1 was not sharp

The paper asks whether Lemma 5.2 (Proof 1) and Lemma 6.1 (Proof 2) imply one another. Expanding both proofs at infinitesimal separation answers the forward direction exactly. The $\varepsilon^4$ excess of Lemma 5.2 reassembles $-M^{(4)}(0)/M(0)$ as a sum of nonnegative terms,

$$-\frac{M^{(4)}(0)}{M(0)} = 6(1-r)\,\mathrm{ex}_4\!\left(\tfrac{2}{3}u_1\right) + \tfrac{4}{3}(1-r)\,z_2u_1^2 + 3(1-r)^2z_2^2,$$

so $M^{(4)} < 0$ and Theorem 1.2 follow from Proof 1 with no appeal to §6, while the $\varepsilon^6$ Cauchy–Schwarz excess $\mathrm{CS}_6$ of Eq. (5.8), which is independent of $u_1$, gives

$$(\log(-M''))''(0) = \frac{6\,\mathrm{CS}_6}{z_2^2} + \frac{\bigl((2-r)z_3 + 2u_1z_2\bigr)^2}{2z_2^2} + u_1^2 + 3(1-r)z_2 > 0,$$

which is Lemma 6.1's log-convexity.

Doing the same bookkeeping without discarding $(2-r)^2\operatorname{Var}_H(y_i+y_j)$ in Eq. (6.3) gives an exact four-term sum of squares,

$$(\log(-M''))'' = (1+r)\,\mathbb{E}[y^2] + (2-r)(3-r)\frac{s}{z_2} + (2-r)\frac{(z_3+u_1z_2)^2}{z_2^2} + 2(1-r^2)\,z_2,$$

where $s = z_4 - z_2^2 - z_3^2/z_2 = \mathbb{E}\bigl[\bigl((y-u_1)^2 - \tfrac{z_3}{z_2}(y-u_1) - z_2\bigr)^2\bigr] \ge 0$ is the kurtosis excess. Hence $(\log(-M''))'' > (1+r)\,\mathbb{E}[y^2]$ for every $r \in (0,1)$, against the paper's $\min(1+r,\,2-r)\,\mathbb{E}[y^2]$. The two agree for $r \le 1/2$; for every $r > 1/2$ (every $\alpha > 1$) the new bound is strictly larger, approaching twice the old one as $r \to 1^-$. The constant cannot be improved: on $P = (p, 1-p)$, $y = (-p, 1-p)$ both $s$ and $z_3 + u_1z_2$ vanish identically and

$$\frac{(\log(-M''))''}{\mathbb{E}[y^2]} = \frac{(1+r)\bigl(1-(1+2r)p(1-p)\bigr)}{1-3p(1-p)} \xrightarrow{\;p\to 0^+\;} 1+r.$$

The identity also matches, symbol for symbol, the moment expression in Cordella's companion check script, whose joint numerical minimisation over $r$ drifts towards small $r$, exactly where the two constants coincide.

## 2. Open Question 3: planar uniqueness fails for every $\alpha > 0$

Uniqueness of the minimum needs affine independence. Four charges in the plane at rhombus sites $(\pm1, 0), (0, \pm h)$ with weights $(w,w,q,q)$,

$$w = (1+y^2)^d, \qquad q = \frac{2y}{(h-y)^{1-2d} - (h+y)^{1-2d}},$$

have two strict minima at $(0, \pm y)$ for every $d > 1$, every $h > 0$ and all sufficiently small $y > 0$: strict convexity of $t^{-2d}$ makes both Hessian eigenvalues positive and keeps $q/w$ strictly below the centre's transverse-stability threshold $h^{2d}/(2d-1)$, so the centre splits symmetrically. A rational Coulomb witness at $h = 1$, $y = 5/12$: $w = 2197/1728$, $q = 14161/41472$, Hessian$/2\alpha$ $= \operatorname{diag}(25583, 51650)/20111$. Nondegeneracy makes the double well persist under small independent perturbations of shape and weights.

Which reduction of the paper's quotient $F$ survives the loss of independence? On each barycentric fiber $\pi^{-1}(p)$, $H = G^{1/r}$ is strictly concave and $J$ affine, so $\sup_{\text{fiber}} F$ is attained at a unique interior point, is smooth, and has Hessian inertia equal to the physical one: both strict wells survive on the sup, while full $F$ has saddles (fiber curvature $-32/3$ at the centre of the square). The inf is the wrong quotient. It is attained at fiber endpoints, creases where they tie (a $|t|^r$ bottom for equal weights), and for Coulomb weights $(1,4,1,4)$ it has its own two strict local wells at $(-1/3, 0)$ and $(0, -1/3)$.

## 3. Open Question 5 and the incenter

Cauchy–Binet and subtriangle areas give $\det S = A^2\lambda_1\lambda_2\lambda_3J/(R_1R_2R_3)$ with $A$ twice the area. At the incenter of any triangle Heron's identity forces $\det S = 1/4$, so $S = \tfrac12 I_2$ by trace one, and the gap to the critical curve is

$$\frac{\alpha^2}{4(\alpha+1)^2} > 0$$

for every $\alpha > 0$ and every triangle shape. This is the all-$\alpha$ form of the incenter theorem in [`Foundation-0/point-charges`](https://github.com/Foundation-0/point-charges); along the isosceles family the same algebra gives the universal relation $y_h = (2d-1)\,y_*$ between pitchfork and fold, since $\mathrm{Pitch}((2d-1)y) = (2d-1)\,\mathrm{Fold}(y)$ identically in $(h, d)$.

For every triangle the [physical oval](RIESZ_CLASSIFICATION.md) is smooth. In the equilateral example the anisotropy crosses $\pm(d-1)/d$ simply on each median. Its projective charge image $[\lambda_iR_i^d]$ has exactly three ordinary semicubical cusps, at $p = s\,a_i$ with

$$s = \frac{\sqrt{d^2+6d-3}-d-1}{2},$$

irrational at $\alpha = 1/2, 1, 2, 4$ (discriminants $33/4, 13, 24, 52$). Any other cusp would force the three logarithmic derivatives to agree; reducing the resulting polynomial modulo the root cubic leaves the constant $P\,d(3d-1)\bigl[3+d(1-z)\bigr]/H > 0$, so there is none.

## 4. Flat Coulomb tetrahedra

Normalise positive $u \in \mathbb{R}^4$ and let $B_i$ be the rows of an orthonormal basis of $u^\perp$. Sites $X_i = u_iB_i/(1-u_i^2)$ with charges $q_i = u_i^3/\sqrt{1-u_i^2}$ force a flat harmonic equilibrium at the origin, $S = \tfrac13 I_3$. Over 121 configurations a numerical search found at most three further equilibria (111 configurations), never more, so at most 4 in total against 11 for the known non-flat tetrahedron. Every companion root is certified nondegenerate by outward-rounded interval contraction on $10^{-32}$ boxes over a $10^{-85}$ grid, and all 693 pairs of equilibria satisfy the paper's Eq. (5.13) with strict margin (lower bound $> 4.68 \times 10^{-13}$), which also separates the roots.

## 5. What changes when we keep the discarded terms?

**Power means.** The coefficients of the two squares add to three. Completing the square cancels the mean shift and gives the sharp $\beta^*=1/3$ for $(-1/3)$-convexity of $|M_r''|$ throughout $-1<r<3/2$ wherever curvature is nonzero. The same three-term identity covers attractive Riesz, the geometric mean, repulsive Riesz and convex $L_r$ norms, with normalisation at the affine case $r=1$. Negative powers separate Proof 1 from Proof 2, and $h(t)=\sqrt{1+99t}$ shows why the curvature bound alone cannot recover the finite chord inequality.

**Five charges, five strict minima.** A small charge at the centre of an equilateral triangle gives three minima for every $\alpha>0$. The tetrahedral construction gives four in 3D. Splitting one isotropic well along the cubic gives $M_2(5)\ge5>N-1$, with rational Krawczyk boxes for both Coulomb and inverse square. Splitting all three gave nine wells for seven charges numerically. The required fiber deficit on the tuned square is visible in the exact comparison, approximately $32.045>3.170$.

**The incenter.** For every triangle $\partial_p S_{\rm aniso}(I)=0$, $\partial_{\bar p} S_{\rm aniso}(I)=-\Omega/r_{\rm in}$ and $\det DS_I=-1/r_{\rm in}^2$. Anti-conformality gives the limiting deltoid and three cusps for sufficiently small positive $\alpha$. Isotropy in dimension $D$ has codimension $(D-2)(D+1)/2$. Outside that locus the no-minimum gap extends to $\alpha_{\rm crit}>(D-2)/2$. Even on it, the unit trirectangular tetrahedron gives $\lambda_0=(\sqrt{13}-3)/2$ against the incenter's $\sqrt3/(3+\sqrt3)$.

**Flat equilibria.** The $D_{2d}$ cubic degeneracy explains where to look for the nine missing companions in `flat_boxes.json`. Numerical recovery brings the count to three in 120/120 frames. For the regular 4-simplex at inverse square all ten edge-midpoint rays carry companions at the real root of $9t^3-6t^2+13t-3=0$, discriminant $-57375$. Their indices force $+6$ at the flat origin.

[Detailed arguments](DEEP_ANALYSIS_AND_GENERALIZATIONS.md) · [Research and formalisation targets](FUTURE_BACK_UNLOCKS.md)

## Scope

| Claim | Status |
|---|---|
| Open Question 1, forward direction (Proof 1 $\Rightarrow$ Lemma 6.1 and Theorem 1.2), infinitesimal identities | exact, symbolic |
| Sharp constant $1+r$ in Lemma 6.1 with SOS and two-point witness | exact, symbolic |
| Converse: Lemma 6.1 $\Rightarrow$ finite-separation Eq. (5.13) or Lemma 5.2 | curvature alone insufficient, power-mean converse open |
| Two strict planar minima for every $\alpha > 0$, $h > 0$ (small $y$); rational witnesses at $h = 1, 2$, $\alpha = 1/2, 1, 2, 4$ | exact |
| Global upper bound on planar four-charge minima | open, at least three even in strictly convex position at the exponents above |
| Sup-quotient smooth with physical inertia; inf-quotient creases and double well | exact |
| Incenter gap $\alpha^2/(4(\alpha+1)^2)$, every triangle; $y_h = (2d-1)y_*$ | exact |
| Equilateral: one smooth oval, exactly three ordinary charge cusps | exact; at $\alpha=1$ already in Kintali and Besevic v2 |
| Cusp count for non-equilateral triangles | one smooth physical oval, no physical cusps and three ordinary image cusps for all $\alpha>0$; known at $\alpha=1$ (Kintali; Besevic v2), new for $\alpha\ne1$ |
| Orientation identity $[e_1,e_2,e_3]=-4[v_1,v_2][v_2,v_3][v_3,v_1]/(R_1R_2R_3)$; unique zero of $Z$ at the incenter | exact, closed form; same conclusion $\lvert b\rvert<\lvert c\rvert$ as Kintali's identity (3.3) |
| Determinant identity for general $d$ | exact; at $d=3/2$ it is Besevic's Theorem 3.1 |
| Flat tetrahedron family, nondegenerate companions, 693 Eq. (5.13) margins | exact construction; interval-certified roots |
| Maximum number of equilibria for a flat Coulomb tetrahedron | open, four observed |
| Regular simplex with equal charges | all dimensions and face sizes, signed harmonic index $(-1)^{D+j}\binom Dj$ with $j=\lfloor D/2\rfloor$ |

The Python checks verify rational identities, polynomial reductions on rational grids and interval enclosures. They do not formalise the analysis, and there is no Lean component. The earlier arguments are in [`OPENQ3_Q5_REPORT.md`](OPENQ3_Q5_REPORT.md).

## Replay

Tested with CPython 3.12.16 and SymPy 1.14.0. Run from this directory.

```sh
python3 -I -B verify_formulas_and_bridges.py   # needs SymPy (tested 1.14)
python3 -I -B verify_openq3_q5_exact.py        # standard library only
python3 -I -B verify_riesz_simplex_unlocks.py  # SymPy
python3 -I -B verify_riesz_open_strike.py     # SymPy
python3 -I -B verify_riesz_boundary.py        # SymPy
sha256sum -c SHA256SUMS
```

The first prints `ALL 6 VERIFICATION BLOCKS PASSED!`. The second reads `flat_boxes.json`, rewrites `OPENQ3_Q5_CERT.json` byte-for-byte and prints `PASS 31698 5b9e4122…` with the certificate hash, so `sha256sum -c` still passes afterwards. The third regenerates `RIESZ_SIMPLEX_UNLOCKS_CERT.json` byte-for-byte. The last two regenerate `RIESZ_OPEN_STRIKE_CERT.json` and `RIESZ_BOUNDARY_CERT.json`. All five give identical output in plain, optimised and warnings-as-errors modes.

| File | Contents |
|---|---|
| `verify_formulas_and_bridges.py` | Eq. (6.4), $K_r$ factorisation, Open Question 1 identities, sharp $1+r$, isosceles relation, square fiber deficit |
| `verify_openq3_q5_exact.py` | planar wells, fiber curvatures, triangle algebra, incenter identity, interval certificates |
| `flat_boxes.json` | flat-tetrahedron frames, box centres and approximate inverses |
| `OPENQ3_Q5_CERT.json` | certificate emitted by the verifier, bound to the input SHA-256 |
| `OPENQ3_Q5_REPORT.md` | proofs for Open Questions 3 and 5 and the flat tetrahedra |
| `verify_riesz_simplex_unlocks.py` | symbolic identities, rational Krawczyk tests and interval Hessians |
| `RIESZ_SIMPLEX_UNLOCKS_CERT.json` | exact witnesses and check results |
| [Classification](RIESZ_CLASSIFICATION.md) and [verifier](verify_riesz_open_strike.py) | convex examples, universal cusp count and regular simplex rays |
| [Boundary](RIESZ_BOUNDARY.md) and [verifier](verify_riesz_boundary.py) | two more convex examples, exact slope ratio and flat degree |
