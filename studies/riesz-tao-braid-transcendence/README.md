# Moran–Cordella × Tao ISP · Exact operators and transcendental folds

Fix a rational exponent and the equilibrium equation on a regular simplex becomes a polynomial. So why should the exponent at which two equilibria coalesce be algebraic? The degree of that polynomial changes with the exponent. The logarithmic derivative stays quartic.

That distinction came out of applying the companion construction in [Tao’s cyclic chain (#135)](https://github.com/Foundation-0/math0/pull/135) to the rays in the [Moran–Cordella simplex study (#134)](https://github.com/Foundation-0/math0/pull/134). The [analysis](BRAID_ANALYSIS.md) gives the proofs and counterexamples. We use $U(p)=\sum_i q_i|p-a_i|^{-\alpha}$ with positive charges, $s=\alpha+2=2d$ and $h=(d-1)/d$.

**Status:** the results below are claimed. The main proofs are written arguments in the text, backed by exact finite checks over rationals and integers; only the finite arithmetic in `FoldArithmetic.lean` is machine-checked. There has been no peer review and no formal verification of the main arguments.

## How many minima fit in one small ball?

For every $m\ge3$ and every $\alpha>0$, **$2m-1$ positively charged vertices on the unit circle suffice for $m$ strict minima in an arbitrarily small ball**. With both reflections $2m$ suffice. The [proof](CONVEX_POLYGONS.md) gives a single centred flat point for both reflections at every exponent. For one reflection I use the centred construction near the harmonic limit and, for arbitrary exponents and orders, move the first wells towards a short arc where further pairs can be inserted. The sharp rank counts concern the specified moments. The minimum number of sites without these constraints remains open.

Along the centred perturbation with $\epsilon=\alpha$, the small eigenvalue and adjacent saddle height of the raw potential have orders $\alpha^{2m-1}$ and $\alpha^{2m+1}$. The [exact checks](verify_convex_polygons.py) include the positive decic at every exponent and [40 minimum boxes](CONVEX_POLYGONS_CERT.json) on rational nine- and ten-site polygons.

## Five sites for three minima, seven for four

I had imposed both reflections to make the horizontal calculation exact. What if the transverse critical point moves? Keeping one reflection and solving for that motion gives **three nearby strict minima on a convex pentagon and four on a convex heptagon, for every $\alpha>0$**. The [proof](FOLDS_AND_POLYGONS.md) includes the moment rules, the local saddle heights as $\alpha$ tends to zero and the eight-site minimum for the two-reflection unit-circle octic. The literal KMS progression fails at the quartic. The unrestricted minimum site counts remain open here.

A relative charge of $7/8$ gives a simplex fold at $D=8,m=2,s=6$. At fixed group sizes the rational exponents admitting rational weights are locally finite. The same study isolates 246 interior onsets on cross-polytopes and cubes in dimensions 3 through 24. Each interval excludes denominators through 10,000 in $d$. Their transcendence remains undecided.

The [standalone verifier](verify_folds_and_polygons.py) produces the [rational certificate](FOLDS_AND_POLYGONS_CERT.json) including 68 strict minima and 20 logarithmic saddles on 20 convex polygons. The [Lean calculation](FoldArithmetic.lean) checks the finite denominator sieve and eight nonzero modular obstructions with empty axiom dependencies.

## What survives

**Every equal-weight interior fold threshold $\sigma_m$ in $s$ is transcendental** for $2\le m<(D+1)/2$. The stationary quartic leaves at most two possible Galois conjugates for the contact point at a rational exponent. Denominator divisibility and the algebraic integer cases reduce the remaining candidates to eight nonzero resultants. Gelfond–Schneider excludes algebraic irrational exponents. Independently, the sieve over $D=4,\ldots,128$ covers 3,969 pairs, reaches 736 gcd checks and finds zero rational folds. Varying the relative group weight at $(D,m,d)=(4,2,2)$ gives an algebraic fold at the unique positive root of $64c^3+272c^2-223c-96=0$ (§3).

**Hermite–Bézout signatures count the real contacts.** Remove endpoint factors and take the square-free part. If $N$ counts distinct real roots in $(0,1/m)$, then $2N=\operatorname{sig} H_1+\operatorname{sig} H_{t(1-mt)}$. Repeat on the gcd with the derivative to detect multiplicities. The $D=4$ cubic $9t^3-6t^2+13t-3$ has $\Delta=-57{,}375$ and one interior root (§3).

**Three nearby strict minima exist for every $\alpha>0$** on six movable or eight fixed convex planar sites. For each exponent the eight-site geometry stays fixed through the unfolding. Squaring the directions gives the Kac–Murdock–Szegő (KMS) optimum at $M=2$, $\rho=1/h-2h$ and $W=2\rho/h$ when $0<h<1/2$. Its quartic is strictly negative. Mixing in the axes cancels that quartic, and the interval moment bounds give both signs of the sextic. The positive sextic yields three minima after a small perturbation. A separate four-site check at $\alpha=20$ certifies three disjoint balls (§§1, 5).

**One complex measurement recovers the four-site deficit.** For a triangle, averaging the interpolant against $\bar z$ gives $b/c=-\overline{\mathbb E[z^2]}/\mathbb E[|z|^2]$. With $Z=\mathbb E[u^2]$ the directional Fejér–Riesz factor exists exactly when $|Z|\le(d-1)/d$. On the $c_1=0$ slice the minimum support is two on the antipodal boundary and three inside, with a circle of phases and a sharp disk for $c_3$. At four convex sites the projected residual has one real dimension, hence $|\xi^\top Y|^2=\mathcal C\Delta$ (§§1–2).

**Affine squared spectra preserve $(-1/3)$-convexity** of $|M_r''|$ at positive variance for $-1<r<3/2$, $r\ne1$, with a weak endpoint at $3/2$. In the other direction the $r=h=1/2$ chord admits a sharp two-node dual for the relaxed moment problem. On the square the original lower bound, refined lower bound and exact deficit satisfy (§2)

$$
\frac{2687100000}{847691621}
<\frac{522095080000}{100875302899}
<\frac{45775893482730000}{1428495164352739}.
$$

**The odd count obstruction holds for complex atom lists.** At $\varepsilon<1$ a Schur–Cohn step gives $D^*_{\rm int}(2M+1,\varepsilon)\ge2M+4$ including both endpoints. The simplex isotropy locus has codimension $(D-2)(D+1)/2$ by a separate edge calculation (§4).

## What fails

**Falsified by counterexample or proof**

* Equal force weights need not give $c_1=0$. One equilibrium has $c_1=(2+i)/15$. The full antipodal Gram matrix has rank two, the interior phase is nonunique and unscaled Toeplitz positivity allows a negative Hessian determinant.
* Identical angular measures give $A_2,A_3,A_5$ after changes of radii. A symmetric KMS butterfly of order $M\ge2$ would need $c_4/c_2=\rho>1$, whereas a vanishing quartic requires $(4-s)/(s+2)<1$.
* The stronger scalar curvature estimate fails at $r=5/4$. Arbitrary matrix paths can have nonaffine squared spectra. The unconstrained Hölder maximizer can miss the fiber and the ratio of fiber extrema is unbounded even on fixed sites.
* Disk inertia admits a nonreal pair with zero interval roots. The raw discriminant vanishes at an excluded central double root and a reciprocal lift can annihilate the Schur form. Rational clearing gives no algebraic law for the exponent fold.
* The odd atom count implies no real-matrix parity law and identifies neither isotropy codimension nor local degree. The $M=4$ crossover holds for the specified asymptotic comparison. A 13-slot fixed-link example at $M=2$ rules out a universal onset.

**Destructive interference from lost information or sharp bounds**

* Rank alone gives no physical cusp or well count. The triangle needs the moving interpolant and its orientation. Symmetrization erases the cubic, and a fourth site leaves an extra direction in the fiber.
* Trace and product already admit an attaining spectrum. The disk optimum is attained and variable links attain the leading norm constant asymptotically. The curvature identity cannot sharpen these bounds with the same data.
* General chords lack the geometric Fourier progression required by the KMS polynomial. A two-node extremizer need not fit prescribed sites. The sharp geometric floor remains open.
* Similarity preserves a collision while changing the norm. The truncated determinant still needs a separate inverse-series identity. These finite tests settle neither unrestricted finite optima nor the invariant subspace problem.

## Reproduce the exact checks

The [verifier](verify_braid_riesz_x_tao.py) regenerates the [certificate](BRAID_RIESZ_X_TAO_CERT.json) from scratch. The analytic proofs are in the report. From this directory with Python 3.12 and SymPy 1.14.0, run

~~~bash
set -e
ulimit -v 940000
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
    python3 $flags verify_braid_riesz_x_tao.py
    sha256sum -c SHA256SUMS
done
~~~

All three modes produced the same 11,561 bytes. The certificate SHA-256 is `664a5e33213eed260bb163905b3d788c09e6b998c621fadc4fc51eed1b236602`.

The follow-up uses the standard library alone. The [arithmetic file](FoldArithmetic.lean) was checked with Lean 4.37.0. The path-scoped CI job runs the Python verifiers; it does not build the Lean file, so that check remains manual.

~~~bash
python3 -I -B verify_folds_and_polygons.py
python3 -I -O -B verify_folds_and_polygons.py
python3 -I -B -W error verify_folds_and_polygons.py
python3 -I -B verify_convex_polygons.py
python3 -I -O -B verify_convex_polygons.py
python3 -I -B -W error verify_convex_polygons.py
lean FoldArithmetic.lean
sha256sum -c SHA256SUMS
~~~
