# Why do local counts, fibers and rational points occur together?

On `37a1`, $a_{53}=1$ means the reduction has exactly 53 points.
At 37 the same equation has a nonsplit node, with one component and
conductor exponent one. Over $\mathbb Q$, $(0,0)$ generates an infinite
cyclic group. These statements ask three different questions of one
curve. The first describes Frobenius, the second describes how the
curve degenerates, and the third describes which compatible local
data arise from global points.

## Why does a count determine a polynomial?

For good reduction, Frobenius fixes exactly the rational points over
$\mathbb F_p$. The endomorphism $1-\mathrm{Frob}_p$ is separable, so
its degree counts its kernel. Frobenius on the prime-to-$p$ Tate module
has determinant $p$ by the Weil pairing. Its two eigenvalues therefore
satisfy
$$
\alpha_p+\beta_p=a_p,\qquad \alpha_p\beta_p=p,\qquad
\#E(\mathbb F_{p^k})=p^k+1-\alpha_p^k-\beta_p^k.
$$
A single count gives the trace and hence all extension counts.
The [finite-field records](docs/finite.md) recover the first count
both by counting quadratic lifts and by proving the orders and
independence of generators. Knowing only that an integer kills every
point might determine only a multiple of the exponent. For example,
the group at 157 on `36a1` has exponent 12 and order 144.

Why is the search interval so short? The degree of an endomorphism is
a nonnegative quadratic form. On $m-n\mathrm{Frob}_p$ it is
$m^2-a_pmn+pn^2$. Nonnegativity for all integer pairs, hence by
homogeneity and density for real pairs, forces $a_p^2\le4p$.
Equivalently, the two complex absolute values are $\sqrt p$.
This is the genus-one case of the Weil Riemann hypothesis for curves.
The certificate checks the inequality for each computed trace.
The general reason comes from the degree form.

Extra endomorphisms constrain the traces. For the Gaussian and
Eisenstein examples, at split primes Frobenius can be described by
an element of norm $p$ with a unit ambiguity resolved by the model.
At inert primes the reduction is supersingular. The signed norm
checks and [singular moduli](docs/cm.md) test two consequences of
complex multiplication, one in finite characteristic and one over
the complex numbers.

## What changes at a bad prime?

The smooth elliptic fiber disappears. The identity component of the
smooth group in the special fiber is a torus for multiplicative
reduction and an additive group for additive reduction. In the torus
case Frobenius either fixes the two branches or exchanges them.
A resolution of the singular model also has a configuration of
geometric components, with Frobenius acting on the component group.
Its rational order is $c_p$. It can be smaller than the number of
geometric components.

The local factor of the $L$-function uses the part of the first
cohomology fixed by inertia, with the Frobenius convention giving
the polynomial below. Its dimension drops from two to one or zero.
Writing $T=p^{-s}$ gives

| Reduction | $L_p(E,s)^{-1}$ |
|---|---|
| good | $1-a_p T+pT^2$ |
| split multiplicative | $1-T$ |
| nonsplit multiplicative | $1+T$ |
| additive | $1$ |

Inertia also measures ramification. The Artin conductor includes the
wild contribution. Ogg–Saito expresses its exponent using the
minimal discriminant and the geometric component count,
$f_p=v_p(\Delta_{\min})+1-m_p$. For `32a1` this gives $12+1-8=5$
at 2, even though the local Euler factor is 1.
The [reduction records](docs/reduction.md) distinguish the conductor
$N_E=\prod p^{f_p}$, the Tamagawa numbers and the local factors.
Each carries different information about the same degeneration.

## Why would a product of these factors see a rank?

The Euler product $L(E,s)=\prod_p L_p(E,s)$ converges absolutely
for $\mathrm{Re}(s)>3/2$. Modularity of elliptic curves over
$\mathbb Q$ gives continuation and a functional equation for
$$
\Lambda(E,s)=N_E^{s/2}(2\pi)^{-s}\Gamma(s)L(E,s)
$$
relating $s$ to $2-s$. The fixed point is $s=1$.
Birch and Swinnerton-Dyer predicts
$\mathrm{ord}_{s=1} L(E,s)=\mathrm{rank}\,E(\mathbb Q)$.
Its leading coefficient formula, using the full real period and
the conventional natural-logarithm regulator, predicts
$$
\frac{L^{(r)}(E,1)}{r!}
=\frac{\Omega_E\,\mathrm{Reg}_E\,|\mathrm{Sha}(E)|\prod_p c_p}
{|E(\mathbb Q)_{\mathrm{tors}}|^2}.
$$
The height pairing measures the covolume of independent rational
points. The local component indices and the global obstruction group
appear in this more precise prediction. The height convention in
[the basis proof](docs/mordell.md) differs by a known scaling.
No finite initial segment of the Euler product used here evaluates
the order of vanishing. The ranks below have algebraic proofs.

## Where does a local-to-global obstruction enter?

Choose a half $Q$ of a rational point $P$ over an algebraic closure.
The differences $\sigma Q-Q$ lie in $E[2]$ and form a cocycle.
Changing the half adds a coboundary. A trivial class means a rational
half exists. This is the origin of the injection
$$
E(\mathbb Q)/2E(\mathbb Q)\hookrightarrow H^1(\mathbb Q,E[2]).
$$
Impose membership in the analogous local images at every place,
including the real one. The remaining classes form the 2-Selmer group.
The exact sequence
$$
0\longrightarrow E(\mathbb Q)/2E(\mathbb Q)
\longrightarrow \mathrm{Sel}_2(E/\mathbb Q)
\longrightarrow \mathrm{Sha}(E/\mathbb Q)[2]\longrightarrow0
$$
identifies the gap. A covering may have points over every completion
and still lack a rational point. Such torsors explain why local
solubility alone cannot certify a global generator.

On the congruent-number curves, splitting multiplication by two into
dual isogenies makes the coverings explicit quartics.
[Every candidate](docs/descent.md) has either a local contradiction
or a rational lift. This proves vanishing of the indicated
2-torsion obstruction for these examples. For the prime-conductor
examples, cubic descent bounds the possible squareclasses using units
and ideal classes. Positive height pairings attain those bounds. The
last index check uses small representatives of all cosets.

Why can descent end? Weak Mordell–Weil gives a finite quotient by
doubling. The quadratic growth of canonical height and finiteness of
bounded-height rational points then give finite generation. This is
the input allowing a finite dimension to be interpreted as a rank.
The general finiteness of the Shafarevich–Tate group and the full
Birch and Swinnerton-Dyer conjecture remain beyond these checks.

## Scope of the contribution

**N0 for mathematics.** The group law, Hasse bound, CM classification,
Tate's algorithm, conductor formula, descent maps, arithmetic of
number fields and canonical height theory are classical inputs.
The certificates establish concrete instances and claim no new
theorem or conductor minimality record among all elliptic curves.

**N1 for implementation.** The contribution is the reproducible
collection of witnesses, the independent integer computations in two
languages, and tests that deliberately change both the witnesses and
the computations. The proofs rely on the stated mathematical inputs
and ordinary code review. They have no proof-assistant verification.
