# Four planar charges, triangle caustics and flat tetrahedra

N0 denotes a result of Moran & Cordella (arXiv:2612.22234) or a direct check of one. N1 denotes a new extension, with no claim of literature priority. “Exact” includes proofs below. The Python certificate checks rational identities and root enclosures, and does not formalize the analysis. Inputs are Moran & Cordella (arXiv:2612.22234) §§2–9 and the companion verifier `verify_formulas_and_bridges.py`. Throughout, R is **squared** distance, d = 1+α, r = 1−1/d. Here α=1 gives inverse square potential. Logarithmic potential requires a rescaled limit at zero.

## Q3 · Two strict minima even on a square [N1 exact]

Use sites (−1,0),(1,0),(0,−h),(0,h), weights (w,w,q,q). For 0<y<h take

    w=(1+y²)^d,    q=2y/[(h−y)^(1−2d)−(h+y)^(1−2d)].
    T=q[(h−y)^(−2d)+(h+y)^(−2d)].

At (0,±y) the horizontal field cancels and the vertical balance is the defining equation for q. The Hessian divided by 2α is diagonal with entries

    X=4d/(1+y²)−2−T,    Y=2(d−1)(2+T)−X.

**For every d>1 and h>0**, sufficiently small y gives two strict minima. Indeed T is 2/(2d−1) times the ratio of endpoint average to integral average of t^(−2d) on [h−y,h+y]. Strict convexity makes this ratio >1, tending to 1. Thus Y=(2d−1)T−2+4dy²/(1+y²)>0 and X tends to 4d−2−2/(2d−1)>0. The center changes transverse stability at q/w=h^(2d)/(2d−1). The constructed ratio lies strictly below that by strict convexity of the same integrand. It decreases with y since the integral average increases, giving a symmetric split. The other center eigenvalue stays positive near the split. Nondegeneracy gives persistence under small independent shape and weight perturbations.

At y=5/12 the verifier checks h=1,2 and α=1/2,1,2,4. For Coulomb h=1, w=2197/1728, q=14161/41472 and (X,Y)=(25583,51650)/20111. Certificate wells rows give α,h,w,q,X,Y. A failure of field cancellation or either positivity test would falsify this witness. No global upper bound on minima follows.

**[N1 sampled]** 588 seeded trials, 100 starts each, seven shape families, four fixed and eight random exponents per family, equal, tuned and five log-uniform weight vectors per exponent. Newton found 0/1/2 minima in 309/207/72 trials. Two occurred on square, rhombus, kite and perturbed square. Thin, dart and trapezoid misses are inconclusive. The sampled discovery data (shape, α, weights, candidate minima) is not shipped; it is not an input to any certificate. Double precision discovery can miss roots or converge near sites.

### Which quotient?

**[N1 exact]** Write H=G^(1/r). On a nontrivial fiber J is positive affine and H strictly concave by weighted Cauchy–Schwarz in its second derivative (equality requires radial variation, excluded by sum zero). Hence H/J has its minimum at an endpoint and a unique maximum, interior by infinite inward derivatives. In the open hull the maximum is smooth by negative second derivative there. The infimum over positive coordinates uses the same endpoint limits. Endpoint ties and changes of vanishing coordinate can cause creases.

At an equilibrium the maximum branch contains Λ. For a tangent v put u=v−λ(R·v)/J and b_i=a_i−p. Then ΣR_i u_i=0, Σu_i b_i=w₀=Σv_i a_i. The bracketed variance in (3.5) is ΣR_i u_i²/λ_i. Its minimum for fixed w₀ occurs at u_i=λ_i b_iᵀ S⁻¹w₀/R_i by weighted orthogonality and Σλ_i b_i=0. Recover v=u−λΣu_i. The maximum branch Hessian therefore has form (3.6) by eliminating the fiber variable. Its inertia matches the physical Hessian. Both strict wells above survive on **sup**, while full F has saddle points. Equivalence of minima between F and the physical potential therefore does not extend to affinely dependent sites. At λ_i=1/4, charges proportional to λ_i R_i^d, the certificate checks negative fiber curvature on five shapes, including −32/3 on the square for v=(−1,−1,1,1).

**[N1 exact inf examples]** On the unit-radius square J=1−|p|². For equal unit weights the unique global bottom is the center. If max λ≤1/2, G≥2^(1−r). Otherwise with t=max λ, J≤4t(1−t) and G≥t^r+(1−t)^r≥2[t(1−t)]^(r/2)>2^(1−r)J^r. At zero either opposite pair attains equality. Along p=(t,t) both endpoints have masses (1/2,1/2−t,t) up to permutation for small t>0. The leading increase in F is proportional to |t|^r by symmetry, a nonsmooth bottom. This proves global uniqueness only at the bottom.

For Coulomb weights (1,4,1,4), **inf has at least two strict local wells** at (−1/3,0),(0,−1/3). On the horizontal diameter the two-site endpoint has exp F proportional to [1/(1+x)^r+4^(1/d)/(1−x)^r]^(1/r). Its derivative vanishes at x=−1/3 and its second derivative is positive. At this point the other endpoint has masses (1/3,0,1/3,1/3). Multiplying G by the cube root of 3 gives 1+2·16^(1/3) versus 2^(1/3)+16^(1/3), strictly larger. Nearby, the winning branch gains a positive term of order |vertical displacement|^r that dominates smooth O(|displacement|) corrections uniformly. Swap axes for the second well.

## Q5 · Physical critical curve versus charge image

**[N0 exact]** With twice-area A, Cauchy–Binet and the subtriangle areas give det S=A² λ₁λ₂λ₃ J/(R₁R₂R₃). Thus the interior curve is

    4d² A² λ₁λ₂λ₃ J = (2d−1) R₁R₂R₃.

Exclude vertices. Map affinely to p=Σλ_i a_i, then to projective charges [λ_i R_i^d]. For sides a,b,c and perimeter P, incenter λ=(a,b,c)/P, R₁=bc(P−2a)/P cyclically, J=abc/P. Heron's identity gives det S=1/4, so S=I₂/2 by trace one. The gap is (d²−2d+1)/(4d²)=α²/[4(α+1)²]. **No positive threshold or triangle shape permits contact.**

### Equilateral proof [N1 exact]

Take unit circumradius with first vertex (1,0). Write z=|p|², θ=arg p. Then 27Πλ=1−3z+2z^(3/2)cos(3θ), ΠR=1−2z^(3/2)cos(3θ)+z³ and J=1−z. On the curve

    Πλ=P(z)=(2d−1)(1−z)²(2+z)/(27H),   H=d²(1−z)+2d−1.

The angular derivative of the cleared equation is nonzero off the medians. On a signed median p=(s,0), −1/2<s<1, the signed anisotropy Sxx−Syy=s(s+2)/(1+s+s²) increases strictly from −1 to 1. The two crossings at ±(d−1)/d in anisotropy are simple. Thus **no cusps occur in λ or p**. This is one smooth oval. Indeed the curve stays away from edges (det tends to zero there, also at vertices by the product formula with J tending to zero). In each open 60-degree sector z is a local parameter, so arcs must connect its two unique median endpoints and no extra loop fits.

Only the positive crossing has transverse kernel. Its three rotations give the preimages of the charge cusps

    s=(sqrt(d²+6d−3)−d−1)/2,   p=s a₁,
    λ=((1+2s)/3,(1−s)/3,(1−s)/3),
    q ∼ ((1+2s)(1−s)^(2d), (1−s)(1+s+s²)^d, (1−s)(1+s+s²)^d).

For translated/scaled triangles replace p by center+s(vertex−center). The discriminants 33/4,13,24,52 are nonsquares. Rational coordinates in general are impossible.

**Exclusion of additional cusps.** Off medians x=λ_i runs over three distinct roots of f=x³−x²+(1−z)x/3−P. R_i=2+z−3x. If the projective charge derivative vanishes then all three logarithmic derivatives with respect to z equal k. Using x'=(x/3+P')/f_x, the polynomial

    (R−3dx)(x/3+P') + (d−kR)x f_x

must vanish modulo f. Its quadratic remainder coefficient is k(z−1)−1. Setting k=1/(z−1) leaves constant term P d(3d−1)[3+d(1−z)]/H>0. The verifier checks the coefficients by rational grid interpolation after clearing denominators (individual degrees below 12, affine in k).

**Ordinary cusps.** At the positive crossing use local Cartesian coordinates (s,y) and target U=log(q₁/√(q₂q₃)), V=log(q₂/q₃), even and odd in y. U_s≠0 by rank one with transverse kernel, and V_y(s,0)=2√3[1/(1−s)−d/(1+s+s²)] has simple zero. Along the oval s=s(y) is even and z−z₀ has nonzero quadratic term by the cosine equation. U along this curve must have nonzero quadratic term. Otherwise both U,V have zero limiting z derivative (V=O(y³)). The three log derivatives then have a common finite limit k by smooth symmetry of their sum. The polynomial above with this fixed k evaluates at each root to o(1) times f_x times xR. At the coalescing pair f_x is O(root separation), so the limiting polynomial vanishes doubly there by divided differences and also at the third root, contradicting the same remainder. In coordinates (U,y), V_y=0 on the oval and V_Uy≠0. Along it dV/dy=V_U dU/dy has a nonzero quadratic leading term. This proves the semicubical cusp. The negative crossing is regular in the image. Theorem 1.1 excludes self-intersections since each preimage is PSD. This proves a three-cusped charge oval, without claiming a literal classical hypocycloid.

**[N1 sampled]** A numerical scan (not shipped) took 144 points and refined cusp candidates per curve. Sites (±1,0),(0,h), h=√3,2.5,1,0.55 cover equilateral, tall isosceles, right and obtuse. All 16 scans gave three sign changes of the null-direction cubic Σλ_i[3a_i/R_i−2(d+1)a_i³/R_i²], a_i the signed projection of site minus p onto a unit null vector. One bracketed crossing per incenter ray and 720 angular intervals can miss components, tangencies or close roots. An additional isolated zero would falsify the sampled extrapolation.

**[N0 exact, Moran & Cordella §§8–9]** Regular exterior has two saddles (i), regular interior a minimum and three saddles (ii) for the equilateral charge oval. The equal-weight center realizes (ii), a transverse fold changes count by two. A fold has three equilibria (iii), an ordinary cusp two (iv). Explicitly for h=1 and weights (1,1,q), put b(y)=2y(1−y)^(2d−1)/(1+y²)^d, t=1/(d+√(d²+2d−1)). Increasing q through b((2d−1)t) then b(t) gives i → iv → ii → iii → i, counts 2,2,4,3,2. One equilibrium is excluded.

## Flat Coulomb tetrahedra

**[N1 exact construction]** Normalize positive u to unit length. Let rows B_i of an orthonormal basis matrix for u-perp give sites X_i=u_i B_i/(1−u_i²), q_i=u_i³/√(1−u_i²). At zero λ_i=(1−u_i²)/3 gives barycenter zero and S=BᵀB/3. Rank three and a positive barycentric origin imply affine independence. Harmonic PSD forces a zero Hessian. Theorem 1.1 excludes another flat point, not every singular indefinite Hessian.

**[Sampled totals, exact lower bounds]** Among 121 configurations, the regular one returned only the flat point, nine returned two companions, 111 returned three. Maximum found **4 total, 3 nondegenerate**, below the 11 equilibria known for a non-flat Coulomb tetrahedron (Arathoon–Ball–Kvalheim; https://fdn0.org/research/maxwell-charges/). These are lower bounds. No exclusion of further roots or proof of a flat maximum. Search used 450 starts per configuration then 80-digit refinement. Decimal u in flat_boxes.json defines the exact family after renormalization. Small perturbations and wider log-uniform draws both preserve the forced flat point.

**[N1 exact enclosures]** Set t_i=u_i²/(1−u_i²). The site Gram matrix is diag(t_i(1+t_i))−ttᵀ. With λ₄ eliminated, equate λ_i²R_i³/q_i² to the fourth value. Interior positivity removes sign ambiguity. For each center c and approximate inverse M the verifier bounds the map x−MF(x) on the radius 10^−32 cube by row sums of I−MDF and the center residual, using outward rounding on a 10^−85 grid. Strict contraction into itself proves existence, uniqueness there and nonsingular derivative. At a root the equations differ from log charge ratios by invertible row scaling, and differentiating λ−Λ(p) gives the physical field Jacobian up to invertible affine coordinates and scalar, hence nondegeneracy.

For each pair λ,μ use A=μ·Rλ/Jλ and B'=λ·Rμ/Jμ (=B/C of §5). V₊=Σμ_i²Rλ_i/(λ_i Jλ)−A² and V₋ reverses roles. With g=AB'−1, (5.4) gives curvature sum 2(V₊+V₋)/3−2g/(1+A)−2g/(1+B'). Subtract 2g²/[(1+A)(1+B')] for the strict (5.13) margin. All **693 pairs** have g>0 and margin >4.68×10^−13. This also separates the boxes' roots. Cert lower_bounds stores downward bounds for the subtracted term and margin in units 10^−85, lexicographic pairs with flat first. A nonpositive interval lower endpoint would invalidate certification, not itself disprove the inequality.

## Replay

From this directory, with Python 3.10 or later and no third-party packages:

    python3 -I -B verify_openq3_q5_exact.py

The verifier reads only the shipped `flat_boxes.json`, rewrites `OPENQ3_Q5_CERT.json` byte-for-byte and prints its SHA-256. The numerical search that produced the boxes is not shipped; rediscovery can vary with solver and BLAS versions, which is why the certificate binds the exact input bytes. Isolated runs under `-I -B`, `-I -O -B` and `-I -B -W error` agree on 31,698 checks and SHA-256 5b9e41224d30ac13a3257a409f53ce8c2178f74beddf006a73e57b45314a9cb5. No Lean builds.
