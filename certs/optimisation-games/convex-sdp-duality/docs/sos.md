# Gram certificates and the Motzkin separation

For a monomial vector $v$, a factorization $Q=LDL^\top$ with nonnegative
diagonal weights gives

$$
v^\top Qv = \sum_j d_j \big((L^\top v)_j\big)^2.
$$

The verifier checks the supplied factors, expands every ordered pair of
monomials in the Gram matrix, and requires zero residual at every power.
This includes powers absent from the target. The expanded targets are fixed
in [the verifier](../src/sos.py). A different valid Gram matrix for the
same target passes, as the [quartic test](../tests/test_sos.py) demonstrates.

Sparse polynomial terms store an exponent vector and a reduced rational
coefficient. Terms appear in lexicographic order of exponent vectors. Gram
bases use increasing total degree, then decreasing exponent of $x$, then
decreasing exponent of $y$. They omit unused monomials. The table gives the
identities used to construct the first five witnesses.

| Record | Weighted squares |
| --- | --- |
| quartic-one | $(x^2-x+1)^2+(x+2)^2/3$ |
| sextic-one | $(x^3-2x+1)^2+2(x^2-1)^2+(x+1)^2/5$ |
| quartic-two | $(x^2+y^2-1)^2+(xy-x+y)^2/2$ |
| quartic-three | $(x^2+y^2-z^2)^2+2(xy-z^2)^2+(yz+zx)^2/3$ |
| quartic-cyclic | $[(xy-yz)^2+(yz-zx)^2+(zx-xy)^2]/2$ |

The last two are homogeneous ternary quartics, examples of the case
$n=3$, $d=4$ in Hilbert's classification. These certificates establish
nonnegativity for the listed forms only.

## Motzkin is nonnegative

Write $M=x^4y^2+x^2y^4-3x^2y^2+1$. The arithmetic mean of $x^4y^2$,
$x^2y^4$ and $1$ is at least their geometric mean $x^2y^2$. The
motzkin-positive record also certifies the polynomial identity

$$
(x^2+y^2)M=[xy(x^2+y^2-2)]^2+[x(y^2-1)]^2+[y(x^2-1)]^2.
$$

The multiplier is positive off the origin, and $M(0,0)=1$. For a rational
function SOS, replace each square $q^2$ on the right by the two squares
of $xq/(x^2+y^2)$ and $yq/(x^2+y^2)$. Their sum over all three terms
equals $M$ wherever the denominator is nonzero.

## Why an ordinary SOS is impossible

The motzkin-obstruction record contains two independent contradictions.
Both apply over the reals. In any nonzero sum of polynomial squares, the
largest total degree of a summand before squaring is half the degree of
the sum. Its top terms produce a sum of squares of nonzero leading forms,
which cannot vanish identically over the reals. Thus the polynomials
in a putative degree-six SOS have degree at most three.

### Forced negative diagonal

The same leading-form argument works for any integer weights on the two
variables, even negative weights. Maximal weighted degrees of the candidate
monomials $x^i y^j$ are bounded by half the maximal weights on the support
of $M$. The verifier checks the three supporting lines and enumerates
the lattice points satisfying

$$
-2i+j\le 0,\qquad i-2j\le 0,\qquad i+j\le 3.
$$

The surviving monomials are $1,xy,x^2y,xy^2$. A second calculation starts
with the full ten-monomial cubic basis. The missing $x^6,y^6$ coefficients
force the diagonals for $x^3,y^3$ to vanish. A zero diagonal in a PSD
matrix forces its entire row and column to vanish by the order-two
principal minors. The missing $x^4,y^4$ then eliminate $x^2,y^2$, and
the missing $x^2,y^2$ eliminate $x,y$. The checker verifies at each step
that exactly one diagonal contributes to the missing coefficient.

On the remaining support only $(xy)^2$ contributes to $x^2y^2$. Its
diagonal entry must equal $-3$, contradicting positive semidefiniteness.

### A separating functional on all cubics

Let $\ell$ be linear on polynomials of degree at most six, invariant under
swapping $x,y$ and zero on monomials with any odd exponent. Its nonzero
values, up to the swap, are

| $p$ | $1$ | $x^2$ | $x^4$ | $x^2y^2$ | $x^6$ | $x^4y^2$ |
| --- | --- | --- | --- | --- | --- | --- |
| $\ell(p)$ | 3 | 5 | 15 | 2 | 171 | 1 |

The record stores all 28 values in Gram basis order. The verifier
reconstructs $H_{ab}=\ell(v_a v_b)$ on the full cubic basis and checks
its ten-dimensional factorization. All ten pivots are strictly positive.
Hence $\ell(q^2)\ge 0$ for every cubic $q$, including those of lower
degree. Yet $\ell(M)=1+1-3\cdot 2+3=-1$. This separates $M$ from the
SOS cone independently of the Newton support calculation.
