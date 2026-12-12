# Certificate arguments

The derivations below hold in arbitrary degree where indicated. Each stored
operator identity is checked over $\mathbb Q$. Each polynomial comparison
uses coefficients or more distinct points than the degree bound.

## Bernstein coordinates and Marsden's identity

Write $v=(1,t,\ldots,t^n)^T$ and $b=(b_{0,n},\ldots,b_{n,n})^T$. The
convention in [the basis records](data/bezier.jsonl) is $b=M_nv$, with

$$
(M_n)_{ij}=(-1)^{j-i}\binom ni\binom{n-i}{j-i},
\qquad
(M_n^{-1})_{ij}=\frac{\binom ji}{\binom ni}\qquad(i\le j).
$$

Both matrices vanish below the diagonal. The first formula expands
$b_{i,n}=\binom ni t^i(1-t)^{n-i}$. For the second, summing
$\binom ji b_{j,n}$ over $j\ge i$ gives $\binom ni t^i$ by the binomial
theorem. In particular both inverse products are the identity and
$\det M_n=\prod_i\binom ni>0$. For a **column of coefficients**, conversion
from powers to Bernstein uses $M_n^{-T}$. The determinant of that coefficient
map is the reciprocal.

The same expansion gives $\sum_i b_{i,n}=((1-t)+t)^n=1$ and

$$
\sum_i b_{i,n}(t)(a-1)^i a^{n-i}
= \big((1-t)a+t(a-1)\big)^n = (a-t)^n.
$$

The checker compares every coefficient of $a^{n-j}t^k$, including the zeros
off the diagonal. Nonnegativity on $[0,1]$ gives a convex-hull certificate
for every control net.

## Subdivision, derivatives and sign changes

Start with $D_i^0=P_i$ and set $D_i^{r+1}=(1-t)D_i^r+tD_{i+1}^r$.
Pascal's identity gives $D_i^r=\sum_j b_{j,r}(t)P_{i+j}$ by induction.
Thus $D_0^n=B(t)$. At a split $u$, set $L_i=D_0^i(u)$ and
$R_i=D_i^{n-i}(u)$. The coefficient of $P_j$ in the left curve is

$$
\sum_{i=j}^n b_{i,n}(s)b_{j,i}(u)
= \binom nj (su)^j \big(1-s+s(1-u)\big)^{n-j}
= b_{j,n}(us).
$$

Reverse the net and substitute $1-u,1-s$ to obtain the right parameter
$1-(1-u)(1-s)=u+(1-u)s$. This proves both identities for every rational
cut in $(0,1)$. For the recorded cuts the checker also verifies the full
operator equations $G_nL=A(0,u)G_n$ and $G_nR=A(u,1-u)G_n$, where
$G_n=M_n^T$ and column $j$ of $A(a,h)$ expands $(a+hs)^j$.
Here $L,R$ act on arbitrary control columns.

Evaluating the endpoint basis vectors gives $P_0,P_n$. Differentiation
gives $B'(t)=n\sum_{i=0}^{n-1} b_{i,n-1}(t)(P_{i+1}-P_i)$ for $n>0$,
so the endpoint derivatives are $n(P_1-P_0)$ and $n(P_n-P_{n-1})$.
For $n=0$ the derivative vanishes.

For an affine functional $\ell$, write $z=t/(1-t)>0$ on the open interval.
Then $\ell(B(t))=(1-t)^n\sum_i\binom ni\ell(P_i)z^i$.
Unless every coefficient vanishes, Descartes' rule bounds positive roots
with multiplicity by the sign changes of $\ell(P_i)$ after deleting zeros.
Each change between ordered nonzero samples forces a distinct interior
root. An identically zero section has zero sign changes. This argument
permits tangencies, reversals and self-intersections.

## Degree elevation and a Hausdorff bound

Multiply each basis term by $(1-t)+t$. Collecting coefficients gives
$Q_i=(iP_{i-1}+(n+1-i)P_i)/(n+1)$ with zero-weight terms omitted.
For this matrix $E$, $G_{n+1}E$ is $G_n$ with a final zero row.
Thus elevation preserves the whole polynomial.

Let $F$ be the polygon interpolating $P_i$ at the **integer** indices.
For $n\ge2$ put $D=\max_i\|\Delta^2P_i\|_2$, with
$\Delta^2P_i=P_{i+2}-2P_{i+1}+P_i$. Choose $i$ with $i\le nt\le i+1$
and set $r=nt-i$. Extend this edge to the line
$H(k)=P_i+(k-i)(P_{i+1}-P_i)$. Summing second differences on either side
of the edge gives

$$
\|P_k-H(k)\|_2 \le \tfrac12 D(k-i)(k-i-1)
$$

for integer $0\le k\le n$. Indeed, for $k=i+m$, $m\ge1$, the sum has
weights $m-1,\ldots,1$. For $k=i-m$, $m\ge0$, they are $m,\ldots,1$.
For a binomial variable $K$ of parameters $n,t$, the expectations of
$P_K,H(K)$ are $B(t),F(nt)$. The variance is $nt(1-t)$. Therefore

$$
\|B(t)-F(nt)\|_2 \le \tfrac12 D\big(nt(1-t)-r(1-r)\big) \le nD/8.
$$

This pairing covers both images and bounds the symmetric Hausdorff distance.
Direct substitution gives

$$
(n+1)\Delta^2Q_i=i\Delta^2P_{i-1}+(n-1-i)\Delta^2P_i.
$$

The new bound is at most $(n-1)D/8$, strictly smaller for $D>0$.
Iteration from degree $n$ to $m$ reduces the bound by a factor at most
$(n-1)/(m-1)$. The records use squared norms throughout.

The actual distance need not strictly decrease. For affine controls both
images coincide. For the controls $(-1,0),(0,1),(1,0)$ the curve has
$y=2t(1-t)\le1/2$. The middle vertex is at least $1/2$ from the curve,
attained at $t=1/2$. The bound is also $1/2$ and drops to $1/4$ after
one elevation, certifying strict improvement of the distance in this case.

## Cox–de Boor and Boehm insertion

Use nondecreasing clamped knots $u_i$, degree $p$ and half-open spans,
taking the left limit at the final endpoint. Start with the span indicators.
The degree-$d$ recursion is

$$
N_{i,d}(t)=\frac{t-u_i}{u_{i+d}-u_i}N_{i,d-1}(t)
+\frac{u_{i+d+1}-t}{u_{i+d+1}-u_{i+1}}N_{i+1,d-1}(t).
$$

A zero-width term contributes zero. Induction confines the support to
$[u_i,u_{i+d+1}]$. On its support each parent is split in nonnegative
proportions summing to one. This preserves partition on the clamped domain.

For a proof of insertion, fix $t$ off the knots. Write $[U]f$ for a divided
difference, using derivative limits for repeated nodes. With $f(x)=(x-t)_+^p$,

$$
N_{i,p}(t)=(u_{i+p+1}-u_i)[u_i,\ldots,u_{i+p+1}]f.
$$

For degree zero this is the difference of two step values. For the induction
step, apply the divided-difference recursion at the outer nodes, then the
product rule to $(x-t)(x-t)_+^{p-1}$. Taking the linear factor at the
first node of the left list and the last node of the right list cancels
the two common interior differences and gives the recursion above.

Insert $v$ after $u_k$, with $u_k\le v<u_{k+1}$ and previous multiplicity
$s\le p$. For a local list $U$ with extremes $a<b$ straddling the insertion,
sort $U$ together with $v$ and call the lists obtained by dropping the
last or first entry $U_L,U_R$. Then

$$
(b-a)[U]f=(v-a)[U_L]f+(b-v)[U_R]f.
$$

Indeed, for distinct nodes the differences $[U]f-[U_L]f$ and
$[U_R]f-[U]f$ equal $b-v$ and $v-a$ times the same next divided difference.
Take limits for repetitions. Normalize each term by its new support width.
Together with unchanged spans this gives
$N_{i,p}=\alpha_i N'_{i,p}+(1-\alpha_{i+1})N'_{i+1,p}$, where

$$
\alpha_i=
\begin{cases}
1 & i\le k-p,\\
(v-u_i)/(u_{i+p}-u_i) & k-p<i\le k-s,\\
0 & i>k-s.
\end{cases}
$$

Collecting control coefficients gives the inserted net
$Q_i=(1-\alpha_i)P_{i-1}+\alpha_iP_i$. Ignore absent zero-weight terms.
Equality on the open pieces extends to every selected one-sided value.
The checker independently reconstructs each degree-$p$ piece from $p+1$
interior de Boor values, compares coefficients on the common refinement,
then directly compares nine rational evaluations per refined span.

A knot of multiplicity $k$ contributes derivatives of the truncated power
through order at most $k-1$ in the divided difference. The lowest possible
power there is $p-k+1$. Thus derivatives through order $p-k$ agree
when $k\le p$. At $k=p+1$ even a value jump is allowed. The checker finds
a nonzero basis jump in the first unrestricted derivative and computes
the curve jump separately. Special control nets can be smoother.

For a simple knot at $2/5$, the corner examples first refine to multiplicity
$p$ without a derivative jump. Now each side is a Bézier piece. Adding 1
to the first ordinate after the join changes only the right tangent there,
by $(0,p/(1-2/5))$. The squared jump is $25p^2/9$. Both horizontal
derivatives are 1. For $p=1$ the simple knot already has multiplicity $p$.

## Rational arcs and the polynomial obstruction

Lift each point to $(wx,wy,w)$. With controls $(1,0),(1,1),(0,1)$
and weights $(1,1,2)$ the quadratic lift is

$$
(X,Y,W)=((1-t)^2+2t(1-t),2t(1-t)+2t^2,(1-t)^2+2t(1-t)+2t^2)
=(1-t^2,2t,1+t^2).
$$

The denominator is positive and $(1-t^2)^2+4t^2-(1+t^2)^2=0$.
Reflections and parameter reversals join two or four such pieces using
double knots at equal intervals. The common endpoint weights match.
The checker expands all five residual coefficients per span. Insertion
preserves the three homogeneous polynomials, hence their rational projection.

For real polynomials $x,y$ let $d$ be the largest degree present. If
$d\ge1$, let $a,b$ be their coefficients at degree $d$, allowing one zero.
The coefficient of $t^{2d}$ in $x^2+y^2-1$ is $a^2+b^2>0$.
Vanishing on any interval would force a polynomial identity, a contradiction.
The same argument applies piece by piece to polynomial splines. A continuous
such curve on the circle must be constant. The obstruction concerns circles
and their invertible affine images. A parabola admits polynomial coordinates.
One stored degree-seven net represents a degree-one curve to exercise
leading cancellations.

## Singular and regular cubics

With $z=2t-1$, the cusp $(z^2,z^3)$ has zero velocity at $1/2$ and
independent second and third derivatives. The loop $(z^2,z^3-z/4)$
visits $(1/4,0)$ at $1/4,3/4$ with velocities $(-2,1),(2,1)$.
Both control polygons have crossing first and last edges. After deleting
zeros, the ordinates at $0,1/3,2/3,1$ have one and three sign changes
respectively, each bounded by three for the controls.

For $z=2(t-a)$, the regular cubic $(z,z^3)$ has
$\det(C',C'')=48z$, with a simple sign reversal at $a$. The records
use $a=1/3,1/2,2/3$. Checking $\det(C',C''')\ne0$ at each zero
distinguishes these inflections from a stationary point.
