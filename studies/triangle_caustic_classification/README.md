# Which vertex does a Riesz cusp belong to?

Three positive charges at the vertices of any triangle have a smooth critical oval in the triangle. Its image in the plane of charge ratios has three ordinary cusps. **Each cusp belongs to a different vertex**, and there is a way to read that vertex off the Hessian.

At the equilibrium $p$ take a unit null vector $u$ of the planar Hessian. Invert the three sites about $p$ and project onto $u$,

$$
h_i=\frac{u\cdot(a_i-p)}{|a_i-p|^2}.
$$

At a cusp these three projections are distinct. Reversing $u$ still leaves the same site in the middle. As the exponent increases without bound, the cusp preimage approaches that site in a direction determined by a cubic in the incident lengths and angle.

The count was proved in the [earlier Riesz study, §2](../riesz-simplex-open-questions/RIESZ_CLASSIFICATION.md). The [proof here](THEOREMS_AND_PEEL.md) gives two positive coordinates for the entire family with a specified middle site. Its map to squared triangle shape is rational, and every nonzero coefficient of its Jacobian numerator is negative. Properness then gives one cusp per chosen label. This also gives a way to construct examples directly.

## An integer example

Take $V(p)=\sum q_i/|p-a_i|^2$ and $p=(0,0)$.

| Site | Charge | Barycentric weight | Horizontal projection after inversion |
|---|---:|---:|---:|
| $(-13,26)$ | 2197 | $10/36$ | $-1/65$ |
| $(5,-25)$ | 1690 | $13/36$ | $1/130$ |
| $(5,5)$ | 10 | $13/36$ | $1/10$ |

The normalized Hessian is $\operatorname{diag}(0,2)$. The critical curve has horizontal tangent and nonzero vertical determinant derivative. The charge image has a cusp labelled by the second site. The bivariate gcd is 1. A gcd can exclude a shared curve component while missing every isolated contact.

## Reading the result

We use $V_\alpha=\sum q_i |p-a_i|^{-2\alpha}$ with $\alpha>0$. Coulomb is $\alpha=1/2$. The [paper by Moran and Cordella](https://arxiv.org/abs/2612.22234) gives the possible equilibrium counts and asks for the degenerate configurations of general triangles. At Coulomb see also [Kintali](https://shivakintali.github.io/papers/Maxwell3.pdf) and [Besevic](https://hexagonmath.org/pdf/2612.01132v2).

| Scope | Result |
|---|---|
| N0, already in the supplied work | Incenter isotropy, one regular physical oval, three ordinary image cusps, the equilibrium count in each of the four charge regions |
| N1, relative to that work | Rational coordinates for each labelled cusp, a sign certificate for their shape Jacobian, the limiting vertex cubic, a transverse derivative bound and the continuation of saddle branches |
| N1, finite certificates | 27 enclosed solutions for nine triangle and exponent pairs, 90 exact eliminations and the integer scalene witness |

There is one strict planar minimum inside the charge curve and none on or outside it. [The table in §6](THEOREMS_AND_PEEL.md#6-the-two-regions-their-boundary-and-the-saddle-branches) distinguishes folds, cusps and the two regular regions. All statements concern positive charges, noncollinear sites and the critical points of the potential. No literature priority is claimed.

## Replay

Run in this directory with Python 3.10 or later. Only the standard library is used.

```sh
python3 -I -B verify_triangle_caustics.py
python3 -I -O -B verify_triangle_caustics.py
python3 -I -B -W error verify_triangle_caustics.py
sha256sum -c SHA256SUMS
```

The verifier reconstructs the certificate and compares its bytes. Add `--write` to regenerate it. The arithmetic checks include the universal polynomial sign, exact rational enclosures and five rejection tests. The analysis and topology are proved in the text. [Further questions](FUTURE_BACK_UNLOCKS.md) include how the coordinates behave when the triangle itself flattens.
