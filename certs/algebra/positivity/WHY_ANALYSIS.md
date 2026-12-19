# Why the same matrix appears twice

## Why can multipliers succeed where squares fail?

Let $V_d$ be polynomials of degree at most $d$ in $n$ variables. Use the
whole monomial column $v_d=(x^\alpha)_{|\alpha|\le d}$ and the trace pairing
on symmetric matrices. Multiplication defines a linear map and its adjoint,

$$
\mathcal G(Q)=\sum_{\alpha,\beta}Q_{\alpha\beta}x^{\alpha+\beta},
\quad
\mathcal G^*(\ell)_{\alpha\beta}=\ell(x^{\alpha+\beta}),
\quad
\ell(\mathcal G(Q))=\operatorname{tr}(Q\mathcal G^*(\ell)).
$$

Repeated index sums explain the Hankel structure. A Gram matrix can have
many entries contributing to one coefficient. Its dual must assign the
same number to all those entries. The off-diagonal contribution occurs
twice. The test suite checks the trace identity without assuming either
matrix is positive.

The image of the positive semidefinite cone under $\mathcal G$ is the
real SOS cone. A Gram factor gives the squares and their coefficient vectors
give the reverse construction. Conversely, $\ell(q^2)\ge 0$ for all
$q\in V_d$ is exactly $\mathcal G^*(\ell)\succeq0$. A rational functional
with a PSD moment matrix works for **real** coefficient vectors as well.
A strict negative pairing therefore excludes every real polynomial SOS.
Higher-degree summands cannot help. Their highest homogeneous parts would
have squares summing identically to zero, forcing each part to vanish.

Every positive measure gives such a functional by integration. The
converse fails for these multivariate truncations. The three functionals in
[the explicit proofs](PROOFS.md) take negative values on globally
nonnegative polynomials. No positive measure can do this. They are
positive on bounded-degree squares only. A norm multiplier changes the
polynomial and the degree, so a separator for $p$ need not separate $Np$.
Here $N=1+\sum x_i^2$ and one factor already suffices in each example.

## Why is the dimension threshold sharp?

Hilbert's boundary counts **variables of a homogeneous form**, including
the homogenizing variable. Homogenizing an affine polynomial of degree
$2d$ preserves nonnegativity by continuity at infinity. An SOS
homogenizes by bringing each summand to degree $d$ with the last
variable. Restriction to that variable equal to one recovers the affine
problem.

The equality cases for nonnegative real forms have direct explanations.

* In degree two the coefficient matrix is the entire test.
* A nonnegative binary form factors into real linear factors with even
  multiplicity and conjugate pairs, including roots at infinity. Splitting
  the factors gives $F=U\overline U$ and hence two real squares.
* For a ternary quartic, subtract its minimum on the unit sphere times
  $(x^2+y^2+z^2)^2$. This preserves nonnegativity and produces a zero.
  Move that zero to $(0,0,1)$. The constant and linear terms there vanish,
  giving $F=Az^2+2Bz+C$ with binary forms of degrees two, three and four.
  Nonnegativity in $z$ forces $A,C,AC-B^2\ge0$.

Here is the extra step that makes the quartic case work. For $A=0$,
$B=0$ and the binary argument applies. For rank one take $A=x^2$ after
a real linear change. Then $x$ divides $B$, and completing the square
leaves the nonnegative binary form $C-(B/x)^2$. For rank two normalize
$A=x^2+y^2$. Write

$$
AF=(Az+B)^2+U^2+V^2,\qquad U^2+V^2=AC-B^2.
$$

The three cubics at $x=iy$ give a constant complex vector times $y^3$,
since $A$ vanishes there. The sum of the component squares is zero.
Its real and imaginary parts are orthogonal with equal length. A real
orthogonal transformation of the cubics therefore makes that vector
$\lambda(1,i,0)$, allowing $\lambda=0$. Call the transformed cubics
$T_1,T_2,T_3$. Then $x-iy$ divides $T_1+iT_2$, its conjugate divides
$T_1-iT_2$, and $A$ divides $T_3$. Dividing by $A$ leaves a modulus
square and $A(T_3/A)^2$, all sums of quadratic squares. Restore the
subtracted square. This proof uses real changes of variables and makes
no claim about rational descent of an arbitrary Gram matrix.

At **$(3,6)$** the Motzkin and Robinson forms supply strict obstructions.
At **$(4,4)$** the Choi–Lam form does so. They remain obstructions in
more variables by restriction. Multiplying by a coordinate square raises
the degree by two while preserving the obstruction. In any purported
SOS, restriction to that coordinate hyperplane forces the coordinate
to divide every summand, so it cancels. These two minimal failures and
the equality cases cover all positive even degrees. In affine notation
the first failures are bivariate sextics and trivariate quartics.

## Why do rational functions enter?

Artin's solution of Hilbert's seventeenth problem permits rational
functions as summands. A strictly positive denominator in a concrete
identity removes any issue about values on its zero set. For $Np=\sum c_i q_i^2$
here, multiply by $N$ and divide by $N^2$. Each product of sums of
squares is a sum of squares. A positive rational $a/b$ can itself be
written as $ab$ copies of $(1/b)^2$. This proves an identity over
$\mathbb Q(x)$ with denominators nonzero at every real affine point.
For larger exponents, multiply once more by $N$ if the exponent is odd.
The examples have zeros, so a theorem requiring a positive definite
form would not on its own justify these norm powers.

For constraints $g_j\ge0$, a preordering certificate writes $p$ as
a sum of squares times square-free products of the $g_j$, with positive
rational weights. Evaluation proves the implication pointwise.
This is one directly verifiable Positivstellensatz certificate type.
At a deeper level, the real Nullstellensatz describes vanishing on a
real zero set through the real radical. The Positivstellensatz extends
the algebraic alternatives to signs and inequalities, with multipliers
or denominators in general. The engine checks supplied identities.
It has no general degree bound or search procedure for those theorems.

## Why do forward amplitudes impose these inequalities?

A causal dispersion argument requires analytic continuation, control
at large energy sufficient for the chosen subtractions, a spectral gap
in the retained terms and unitarity. The optical theorem supplies a
nonnegative forward discontinuity. A contour deformation under these
hypotheses expresses right-cut coefficients as inverse spectral moments.
Crossing relates the other cut to the first. The exact conventions,
finite spectra and a superluminal low-energy example appear in
[SPECTRA.md](SPECTRA.md).

Write $B=M^2$, $x=B/\mu$, $h_i=B^i g_{i+2}$. The functional
$\ell(x^i)=h_i$ now comes from a measure on the compact closure $[0,1]$.
With $v=(1,x,x^2)$, the same matrix $\mathcal G^*(\ell)$ equals
$\int vv^\top d\nu$. The shifted section uses the positive weight $x$,
and the gap gives another PSD section with weight $x(1-x)$.
For $h_0>0$ the mean and variance inequalities are

$$
0\le g_3/g_2\le B^{-1},\qquad
h_0h_2-h_1^2=B^2(g_2g_4-g_3^2)\ge0.
$$

A single support point saturates the variance bound. A pole at the
gap saturates the upper ratio. The lower ratio is an infimum for
finite positive-mass spectra. At zero measure the ratio is undefined.

Why check non-principal minors? For increasing row and column indices
$I,J$ of size $m$, multilinearity and symmetrization give

$$
\det(h_{i+j})_{i\in I,j\in J}=
\frac{1}{m!}\int
\det(x_b^{i})_{i\in I,b=1,\ldots,m}
\det(x_b^{j})_{j\in J,b=1,\ldots,m}\prod_b d\nu(x_b).
$$

Both generalized Vandermonde determinants have the same weak sign
on nonnegative nodes. Each factors into the ordinary Vandermonde
times a Schur polynomial with nonnegative coefficients. The same
argument uses $x\,d\nu$ for the shift. Hence all these minors are
nonnegative, including at repeated nodes. Strict positivity would
incorrectly reject rank-deficient spectra.

## Why does compact support close the degree-four problem?

A quartic $f$ nonnegative on $[0,1]$ yields a nonnegative binary octic
$(u^2+v^2)^4 f(u^2/(u^2+v^2))$. Decompose it into quartic squares and
average over independent sign changes of $u,v$. Each quartic splits into
an even-even part and $uv$ times a quadratic in even powers.
On $u^2+v^2=1$ this gives

$$
 f(x)=\sum_i q_i(x)^2+x(1-x)\sum_j r_j(x)^2,\qquad
 \deg q_i\le2,\quad \deg r_j\le1.
$$

Thus the $3\times3$ Hankel and $2\times2$ gap matrices already test
every nonnegative quartic by duality. The moment cone is closed since
its normalized section is the convex hull of a compact curve with first
coordinate one. Finite-dimensional separation proves sufficiency for
the **closed interval moment problem**. On the unbounded half-line,
finite Stieltjes tests alone need not settle extendibility.

A failed PSD test produces a negative rational direction $c$. Expanding
$(c^\top v)^2$ with the corresponding weight turns that direction
into a linear inequality in the moments. For a failed crossing equality
one takes the sign that gives a negative value. These are the witnesses
in the [results](examples/report.json).

## Why are there cyclic polytopes?

Restricting $x$ to $j/K$ turns normalized right-cut data into the convex
hull of a degree-four moment curve sampled at $K+1$ nodes. A supporting
quartic through four nodes must retain its sign on all the others.
Its roots therefore consist of two disjoint adjacent pairs or both
endpoints and one interior adjacent pair. The crossed projection retains
$(1,x^2,x^4)$, a parabola in $x^2$ with adjacent edges and the closing
edge. The Python implementation uses these descriptions. The C checker
enumerates root subsets, discards sign changes and orients each retained
polynomial. For $K=12$ this gives 65 quartic and 13 projected facets.

The bad full-grid example pairs to $-5/1296$ with a quartic facet
although every projected inequality passes. Projection loses information.
Off-grid positive spectra can also satisfy every continuum constraint.
These tests describe a forward section of EFThedron geometry. They
cannot infer the omitted angular data or prove microscopic causality.

## Scope and novelty

**N0.** The classification of forms, rational-function theorem,
Positivstellensatz, moment duality, dispersion bounds, cyclic-polytope
geometry and the three named polynomial obstructions are classical.

**N1.** The contribution here is a reproducible pair of independent
implementations with explicit rational separators, norm identities,
dual forward witnesses and executable fault tests. This label describes
the artifact. No priority claim is made for the particular numbers in
the certificates or for a new theorem. All proof comparisons are exact.
Timing and memory are measurements of a particular run.
