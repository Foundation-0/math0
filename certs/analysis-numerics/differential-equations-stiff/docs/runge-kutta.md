# From a tableau to a stability certificate

## Order

Let $A$ be the stage matrix, $b$ the step weights and $c$ the stage
abscissae. First check $c=A\mathbf1$. Put $C=\operatorname{diag}(c)$
and interpret powers of $c$ componentwise. The eight rooted trees
through order four require these moments.

| Order | Expression multiplied on the left by $b^\top$ | Target, in the same order |
| --- | --- | --- |
| 1 | $\mathbf1$ | $1$ |
| 2 | $c$ | $1/2$ |
| 3 | $c^2,\ Ac$ | $1/3,\ 1/6$ |
| 4 | $c^3,\ CAc,\ A(c^2),\ AAc$ | $1/4,\ 1/8,\ 1/12,\ 1/24$ |

Each record contains all eight values, including the failures beyond
the attained order. In particular, explicit midpoint and Heun have the
same scalar stability function and different values of $b^\top c^2$.
The scalar defect below rules out an order higher than four for the two
order-four entries.

## Padé identity

For $y'=\lambda y$, let $z=h\lambda$. Applying the matrix determinant
lemma at the stage solve gives

$$
R(z)=1+z b^\top(I-zA)^{-1}\mathbf1
=\frac{\det(I-zA+z\mathbf1 b^\top)}{\det(I-zA)}
=\frac{P(z)}{Q(z)}.
$$

Python expands each determinant as a signed sum over permutations. It
then checks both polynomials against the normalized $[m/n]$ Padé pair
for the exponential. With $r=m+n$, the coefficients on their respective
degree ranges are

$$
P_k=\frac{\binom{m}{k}}{k!\binom{r}{k}},\qquad
Q_k=\frac{(-1)^k\binom{n}{k}}{k!\binom{r}{k}}.
$$

For any $k\ge0$, take $P_k=0$ above degree $m$. The exact Taylor
coefficient of the residual is

$$
D_k=[z^k](Q(z)e^z-P(z))=
\sum_{j=0}^{\min(n,k)}\frac{Q_j}{(k-j)!}-P_k .
$$

The records include $D_0$ through $D_8$. They verify $D_0=\dots=D_r=0$
and $D_{r+1}\ne0$. Since $Q(0)=1$, this last number also leads the
error $e^z-R(z)$. The eight tree conditions establish the lower bound
on nonlinear order.

## The entire left half-plane

For each nonconstant denominator the verifier computes the leading
Hurwitz minors of $Q(-s)$, normalizing its leading coefficient to be
positive. If $a_0,\dots,a_n$ are the resulting coefficients in descending
order, the matrix has entries $a_{2j+1-i}$ for zero-based $i,j$, with
out-of-range indices set to zero. Strictly positive minors place the
zeros of $Q(-s)$ in the open left half-plane by Routh–Hurwitz. Thus no
zero of $Q(z)$ lies in the closed left half-plane.

| Method | Leading minors | $E(y)$ |
| --- | --- | --- |
| Backward Euler | $1$ | $y^2$ |
| Gauss midpoint and trapezoidal | $1$ | $0$ |
| Radau IIA, two stages | $2/3,\ 2/3$ | $(y^2/6)^2$ |
| Lobatto IIIC, two stages | $1,\ 1$ | $(y^2/2)^2$ |
| Lobatto IIIC, three stages | $1/4,\ 7/48,\ 7/48$ | $(y^3/24)^2$ |

Here $E(y)=Q(iy)Q(-iy)-P(iy)P(-iy)$. The displayed rational squares
give $\lvert R(iy)\rvert\le1$ everywhere. For $\deg P\le\deg Q$,
the map $w\mapsto R((w-1)/(w+1))$ extends holomorphically across
$w=-1$. It is analytic on the closed unit disk, with boundary magnitude
at most one by continuity. The maximum modulus principle proves
A-stability. A strictly smaller numerator degree gives limit zero at
infinity and hence L-stability. The equal-degree examples here have
limit $-1$.

The nonnegative-coefficient test is sufficient. A negative coefficient
alone would not decide the sign. Each explicit method instead has a
specific violation at $y=4$. The verifier requires a negative value
there before recording failure for any of these methods.

## Algebraic stability and contractivity

Set $B=\operatorname{diag}(b)$ and $M=BA+A^\top B-bb^\top$. All weights
in the catalogue are nonnegative. For each positive semidefinite $M$,
the record stores a rational unit lower triangular $L$ and a nonnegative
diagonal $D$ with $M=LDL^\top$. A zero pivot requires a zero remaining
column of the Schur complement. For every indefinite or negative case,
a coordinate vector $v$ already gives $v^\top Mv<0$.

Consider two steps at the same times with initial difference $e$,
stage differences $E_i$, derivative differences $F_i$, and final
difference $e_+$. Expanding the squared norm and using
$E_i=e+h\sum_j a_{ij}F_j$ gives

$$
\lVert e_+\rVert^2-\lVert e\rVert^2
=2h\sum_i b_i\langle E_i,F_i\rangle
-h^2\sum_{i,j}M_{ij}\langle F_i,F_j\rangle .
$$

For a dissipative field $\langle u-v,f(t,u)-f(t,v)\rangle\le0$,
the first term is nonpositive for $h>0$. The second sum is nonnegative
by the factorization. This proves B-stability whenever the stage
equations are solved. It does not guarantee convergence of a nonlinear
solver.

A failed matrix test alone would leave contractivity open. For the
four explicit entries the dissipative scalar test at $z=-100$ expands
distances. For the trapezoidal method take the nonincreasing function
$f(u)=-4\max(u,0)$ and $h=2$. The two initial values $1,2$ advance to
$-3,-6$ because $y=x+f(x)+f(y)$. The equation has a unique solution
since $y-f(y)$ is strictly increasing onto the real line. The distance
triples. Implicit midpoint preserves contractivity despite having the
same $R(z)$ on the scalar linear problem.

## Independent C calculation

The native verifier contains its own tables of integers with a common
denominator $d$ per method. It takes powers of $H=dA$ and uses Newton
identities for the coefficients $q_k$ of $Q(dt)$,

$$
q_0=1,\qquad kq_k=-\sum_{j=1}^k q_{k-j}\operatorname{tr}(H^j).
$$

Multiplying $Q(dt)$ by the series with constant term one and coefficients
$(db)^\top H^{j-1}\mathbf1$ for $j\ge1$ recovers $P(dt)$ through the
stage count. Both determinant degrees are at most that count.
C checks every principal minor of $d^2 M$ and uses the explicit
Routh–Hurwitz inequalities through degree three. It forms $E$ by
squaring real and imaginary parts separately.

The native output uses powers of $d$ to clear denominators. Order-$k$
moments and polynomial coefficients scale by $d^k$, the coefficient of
$y^{2k}$ scales by $d^{2k}$, and $D_k$ scales by $k!d^k$.
The differential test compares all these integers to the rational
derivation and also solves the stage equations at nine rational points.
The fixed C tables have at most four stages and $d\le12$. The integer
bounds apply to those entries only.
