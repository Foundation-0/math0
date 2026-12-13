# What information determines the answer?

A face count, a lattice count and a reduced cost each discard information.
Three questions expose precisely which data survive. Can we reverse the
geometric construction? Can two different volumes have the same point
counts? Can the best price identify the best adjacent vertex?

## Why does the hull reconstruction work?

In dimension $d$, a facet contains $d$ affinely independent vertices.
The signed maximal minors of their homogeneous coordinate matrix give
a supporting covector exactly when all points lie on one side. Dividing
by the common factor and orienting the result gives a primitive row
$a\cdot x\le b$. Testing all spanning tuples and merging duplicate
supports therefore recovers every facet, including nonsimplicial ones.

For the reverse direction Python takes the vertex mean $c$. Every
proper support has positive slack there, since at least one vertex
is strictly inside that halfspace. In translated coordinates $y=x-c$
the inequalities become

$$
\left(\frac{a_i}{b_i-a_i\cdot c}\right)\cdot y\le1.
$$

Write $Q$ for the hull of the points in parentheses. Its polar is exactly
the translated intersection. The origin is strictly inside $Q$ if and only
if that intersection is bounded. Indeed, a separating normal at an exterior
or boundary origin gives a nonzero recession direction. A facet
$u\cdot q\le\beta$ of $Q$ then recovers the vertex $c+u/\beta$
when $\beta>0$. The code checks full rank, all offsets and the entire
recovered vertex set.

C solves each nonsingular set of $d$ tight equations by Cramer's rule.
It checks feasibility, the complete tight mask and the rational
coordinates with denominators cleared. Full column rank rules out lines.
A nontrivial pointed recession cone has an extreme ray, tight on at least
$d-1$ independent rows. The verifier enumerates these null directions and
excludes both signs.

Every proper face is an intersection of facets. Python enumerates sets of
at most $d$ incident facets at each vertex. A basis of the normals of any
face suffices because the equalities have a common point. C instead closes
the full vertex mask under intersection with one more facet. The dimension
of a face is one less than its homogeneous vertex rank. Thus a ridge has
rank $d-1$, affine dimension $d-2$ and exactly two independent tight
facet normals. A vertex has tight normal rank $d$.

## Why does symmetry need a hypothesis?

Radial projection from an interior point identifies the boundary with
$S^{d-1}$. Its Euler characteristic gives

$$
\sum_{i=0}^{d-1}(-1)^i f_i=1-(-1)^d.
$$

For a simplicial boundary put $f_{-1}=1$ and define

$$
\sum_{k=0}^{d}h_k x^{d-k}
 =\sum_{i=0}^{d} f_{i-1}(x-1)^{d-i}.
$$

Translate an interior point to the origin. The polar is simple. Orient
its edges toward increasing generic height.
At a vertex with $j$ incoming edges, each choice of $m$ incoming edges
determines exactly one $m$-face whose unique maximum occurs there.
This uses simplicity, which makes the local face lattice Boolean, and
linearity, which makes the local maximum global on that face. Include the
whole polar as its unique $d$-face. By polarity, the polynomial on the
right is the sum over polar vertices of

$$
\sum_m \binom jm (x-1)^m=x^j.
$$

Reversing height replaces $j$ by $d-j$ without changing the face counts.
Thus $h_k=h_{d-k}$. This is the counting mechanism behind a line shelling.
For rational simplicial polytopes the same symmetry has a cohomological
interpretation. The projective toric variety of the normal fan of the
simple polar has rational even Betti numbers $h_k$ in degree $2k$.
Rational Poincaré duality pairs degrees $2k$ and $2d-2k$.
The computations require only the face counts.

For the square pyramid the formal transform gives
$(x-1)^3+5(x-1)^2+8(x-1)+5=x^3+2x^2+x+1$.
The polar apex has four incident edges in dimension three. Arbitrary
pairs of its edges need not span two-faces. This explains exactly which
counting step fails. Generalized toric $h$-vectors use a different
construction and retain a duality theorem.

### Why does every cyclic pair survive?

A hyperplane on $(s,s^2,s^3,s^4)$ evaluates to a polynomial of degree at
most four. A plane through four distinct parameters gives a nonzero multiple
of the product of their four linear factors. The omitted points have one
sign precisely when every pair of omitted indices encloses an even number
of roots. This is Gale evenness. No five distinct points are coplanar.

Each supporting quartet is the union of two disjoint edges of the cyclic
order, allowing the wraparound edge. This gives
$\binom n2-n=n(n-3)/2$ facets. For any pair $a,b$ the polynomial
$(s-a)^2(s-b)^2$ is nonnegative and exposes exactly that pair.
The programs also recover every one of the $\binom n2$ edges directly from
incidence. These are the edge and facet maxima in McMullen's Upper Bound
Theorem in dimension four. The computation checks attainment on the named
instances. The general theorem is background.

## Why does one dilation determine area?

For a lattice triangle translate one vertex to zero, orient positively
and write the remaining edges as $u,v$. The index of the generated
sublattice is $|\det(u,v)|$. Each residue has exactly one representative
$\alpha u+\beta v$ with $0\le\alpha,\beta<1$. If the index exceeds one,
take a nonzero representative. It is a nonvertex point of the closed
triangle when $\alpha+\beta\le1$. Otherwise subtract it from $u+v$ to
obtain such a point. Therefore every empty lattice triangle has determinant
one after orientation, and an $SL_2(\mathbb Z)$ change of basis carries it
to the unit triangle.

Triangulate using every lattice point of the polygon. Each triangle is
empty. If there are $T$ triangles and $E$ edges, counting incidences gives
$3T=2E-B$. Euler's disk formula gives $I+B-E+T=1$.
Hence $2A=T=2I+B-2$. The implemented area calculation uses a vertex fan
whose triangles can have larger determinants. Grid enumeration checks
$I,B$ independently, and edge gcds give a second boundary count.

### Where does the argument fail in dimension three?

When three fractional coefficients sum to a number strictly between one
and two, reflection in the parallelepiped leaves their sum strictly between
one and two. Neither point has to enter the simplex. Reeve's vertices
$0,e_1,e_2,(1,1,r)$ realize that obstruction at every positive integer
index $r$. The edge determinant is $r$, so volume is $r/6$.

For a point $(x,y,z)$ of $tR_r$ the four barycentric numerators are

$$
r(t-x-y)+z,\quad rx-z,\quad ry-z,\quad z.
$$

They sum to $rt$. They must be nonnegative for the closed count and
positive for the interior count. At $t=1$ an integer point has
$x,y\in\{0,1\}$. The interval
$r\max(0,x+y-1)\le z\le r\min(x,y)$ collapses to $z=rxy$.
These are exactly the four vertices. Thus $(I,B)=(0,4)$ is compatible
with arbitrarily many different volumes. No function of those two
arguments alone can recover volume in dimension three.

The lattice width is **one for every $r$**. Projection onto the first
coordinate has width one, and any nonconstant integer linear form on
a full-dimensional lattice polytope has positive integral width.
The parameter $r$ is vertical height and normalized volume. This is
consistent with the width-one description of empty lattice tetrahedra
in White's theorem. This family needs no classification theorem.

### What extra observation recovers the volume?

Lift each vertex $v$ to $(v,1)$. In the half-open fundamental
parallelepiped, the zero representative has height zero.
For $1\le k<r$ the representative at third coordinate $k$ has coefficients

$$
(k/r,\ 1-k/r,\ 1-k/r,\ k/r).
$$

It is $(1,1,k,2)$. Integrality of the first two coordinates fixes the
middle coefficients and integrality of the height fixes the first.
These $r$ representatives account for the whole index. Translating by
nonnegative integral multiples of the four generators gives the series

$$
\sum_{t\ge0} L(t) z^t =
\frac{1+(r-1)z^2}{(1-z)^4},\qquad
L(t)=\binom{t+3}{3}+(r-1)\binom{t+1}{3}
=1+\frac{12-r}{6}t+t^2+\frac r6 t^3 .
$$

The height-two representatives become visible at $t=2$.
In fact for **every lattice three-polytope**, expanding the series
numerator gives $h^*_0=1$, $h^*_1=L(1)-4$ and
$h^*_2=L(2)-4L(1)+6$. Reciprocity gives $h^*_3=I(1)$.
The sum of these coefficients is the normalized volume, so both
implementations check the repaired formula

$$
6V=L(2)-3L(1)+3+I(1).
$$

The lattice numerator $h^*$ depends on arithmetic data. Its distinction
from the boundary $h$-vector is already visible here, since all these
tetrahedra have the same simplicial boundary.

### What do five samples establish?

Ehrhart's theorem supplies polynomiality of degree $d$ for lattice polytopes.
The engines interpolate at $0,\ldots,d$, reserve the remaining positive
samples through 5 for extrapolation, and check
$(-1)^d L(-t)=I(t)$ at **all five** positive dilations using independent
strict counts. The latter identity is Ehrhart–Macdonald reciprocity.
For these families the formulas also follow directly. Weak compositions
give $\binom{t+d}{d}$ for the unit simplex. The cube gives $(t+1)^d$.
Choosing $k$ nonzero coordinates, their signs and positive magnitudes gives
$\sum_k 2^k\binom dk\binom tk$ for the cross-polytope. The lifted argument
above covers Reeve. These formulas explain why extrapolation works beyond
the finite checks.

## Why does the long walk win each local comparison?

Let $\epsilon=1/4$, $x_0=0$, and maximize $x_d$ subject to
$\epsilon x_{i-1}\le x_i\le1-\epsilon x_{i-1}$. The interval at each
stage has length at least $1/2$. At most one bound per coordinate can
be tight, so every vertex selects one bound in every pair. Every selection
gives a triangular nonsingular system, hence exactly $2^d$ vertices.

Fix the units before applying Dantzig's rule. Use nonnegative slacks

$$
l_i=8^{i-1}(x_i-\epsilon x_{i-1}),\qquad
u_i=8^{i-1}(1-x_i-\epsilon x_{i-1}).
$$

Substitution gives the standard equality form and scaled objective

$$
l_i+u_i+2\sum_{j<i}2^{i-j}l_j=8^{i-1},
\qquad 8^{d-1}x_d=\sum_{j=1}^d 2^{d-j}l_j.
$$

The basic variable of each pair is its positive slack. Increasing its
nonbasic partner by one unit changes $x_i$ by $\pm8^{1-i}$. Later fixed
lower or upper choices multiply that change by $+1/4$ or $-1/4$.
Write $g_i=1$ for the upper choice. The scaled reduced cost is therefore

$$
(-1)^{g_i+\cdots+g_d}\,2^{d-i}.
$$

The first even suffix has the largest positive coefficient. Only the
opposite slack in that pair can reach zero first, since all later chosen
intervals keep positive length. The two engines verify this by the minimum
ratio test. For the reflected Gray word $g=k\mathbin{\mathrm{xor}}(k\gg1)$,
indexed from the least significant bit, suffix parity gives each bit of
$k$. Flipping the first even suffix's leading bit thus advances to the Gray
word of $k+1$. At $k=2^d-1$ no positive price remains. The programs
compute prices from the basis and check this prediction afterward.

At the origin $l_1$ gains $2^{d-1}$ per unit and can increase by one.
The last variable $l_d$ gains only one per unit but can increase by
$8^{d-1}$. This single pivot reaches $(0,\ldots,0,1)$. In unscaled slack
units the last price is already largest. Changing variables preserves
the feasible geometry while changing Dantzig's ranking.

For a global certificate give the final upper inequality weight 1 and
each earlier lower inequality $\epsilon x_{i-1}-x_i\le0$ weight
$\epsilon^{d-i}$. All other weights vanish. They are nonnegative and
telescope to $x_d\le1$. The final point attains equality. In standard
form the last row multiplier is 1 and the rest vanish. Both dual gaps
are zero.

The path length concerns a particular rule for neighboring bases.
Polynomial-time interior-point algorithms can move through the interior
and use global barrier information. Their bit-complexity guarantees
impose no bound on the length of this edge walk. The local obstruction
is the difference between a per-unit gain and the gain over the feasible
step length.

## Scope and credit

**N0** covers the classical results, example families, counting arguments,
scaling dependence and their elementary consequences. The general theorems
are mathematical context. The executable checks cover the specified
instances.

**N1, implementation only**, refers to the paired reconstructions, common
inspectable certificate and fault tests delivered here. No mathematical
priority or literature-wide novelty is claimed. The tests are finite,
and the programs are independent implementations of a common specification.
