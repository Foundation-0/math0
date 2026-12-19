# Certificate arguments

Throughout, $A$ is a symmetric zero-diagonal matrix with entries in
$\{0,1\}$ and all row sums $d$. The order is $n$, $J$ is the all-ones
matrix and $\lambda_1=d\ge\lambda_2\ge\cdots\ge\lambda_n\ge-d$.
The degree bounds follow by looking at a largest absolute coordinate
of an eigenvector. All subset edge counts are ordered, including when
the subsets overlap.

## Graph identities

The checker compares every upper-triangular entry with its family rule,
then uses symmetry. Vertices are numbered from zero.

* The complete graphs have orders 4 and 6. Petersen has an outer pentagon,
  spokes and an inner pentagram. The complete bipartite graph has parts of
  size four. Disjoint consists of two cliques of size five. Dumbbell deletes
  edges $(0,1),(6,7)$ from two cliques of size six and inserts $(0,6),(1,7)$.
* Paley graphs join field elements whose difference is a nonzero square.
  The orders are 5, 9, 13, 17 and 29. At prime orders the verifier uses
  Euler's criterion. At order 9 it uses the two coordinate axes, since the
  four nonzero squares in $\mathbb F_3[i]$ with $i^2=-1$ are $\pm1,\pm i$.
  The label of $a+bi$ is $a+3b$.
* Cyclic11 uses steps $\pm1,\pm3$ modulo 11. The other circulants use
  $\pm1,\pm2$ modulo 16 and 48. Cubes use Hamming distance one.
* PSL5 is the right Cayley graph of $\mathrm{PSL}_2(\mathbb F_5)$ with
  all 15 involutions. For determinant-one matrices take the smaller of
  $M,-M$ in row-major lexicographic order modulo five and sort the 60
  representatives. The first nonzero entry is 1 or 2. Generation multiplies
  matrices. Verification tests $\operatorname{tr}(g^{-1}h)=0$.
  Indeed a traceless determinant-one matrix squares to $-I$. Conversely a
  nonscalar matrix squaring to $\pm I$ must have trace zero by its
  characteristic equation. This is one finite Cayley example.
* The two configuration graphs have $(n,d)=(12,3),(14,4)$. In trial $t$
  sort stubs $i=0,\ldots,nd-1$ by the SHA-256 digest of the ASCII string
  "n/d/t/i" with decimal substitutions. Pair consecutive stubs, giving
  stub $i$ to vertex $\lfloor i/d\rfloor$. Starting at zero, the first
  simple trials are 21 and 54. The verifier also rules out earlier trials.

## Exact spectrum

The producer counts walks to obtain power sums and uses Newton's identities.
The checker borders a trailing principal submatrix $B$ with neighbor column
$r$. For a zero diagonal entry the new determinant is

$$
\det(xI-B)\left(x-\sum_{j\ge0}r^TB^jr\,x^{-j-1}\right).
$$

This follows from the Schur complement as a formal Laurent series. Keeping
the nonnegative powers suffices. The recursion starts with determinant 1.

Let $p(x)=\det(xI-A)/(x-d)$. Removing one constant direction leaves
$\lambda_2$ as the largest root of $p$ even in the disconnected case.
For $p(x)=E(x^2)+xO(x^2)$ of degree $m$, form

$$
q(y)=(-1)^m\big(E(y)^2-yO(y)^2\big)
    =\prod_{j=2}^n(y-\lambda_j^2).
$$

Its largest root $\Lambda^2$ controls mixing. For a connected bipartite
graph, divide $p$ by $x+d$ before the square transform to get the
Ramanujan radius $\rho^2$. In the remaining cases $\rho^2=\Lambda^2$.

Remove repeated factors by dividing by the polynomial gcd with the
derivative. Starting with this square-free polynomial and its derivative,
append negative remainders. Clear denominators and remove positive content
at each step. At $a/b$ with $b>0$, evaluate a degree-$k$ member $f$ by
the integer $b^k f(a/b)$. Sign variations ignoring zero entries, less
variations at positive infinity, count distinct roots strictly above the
query. A zero of the first member with no root above it gives equality.
Displayed open intervals enclose one root each. All threshold tests use
the exact comparison.

### Family checks and obstructions

For Paley order $q\equiv1\bmod4$ and quadratic character $\chi$, put
$C_{xy}=\chi(x-y)$ with $\chi(0)=0$. Then $C=2A-J+I$ and $C^2=qI-J$.
The diagonal entries of $C^2$ are $q-1$. For $x\ne y$, substitution
$u=(z-x)/(z-y)$ bijects $z\ne y$ with $u\ne1$ and gives the sum $-1$
because $\chi(-1)=1$. Thus the two restricted eigenvalues are
$(-1\pm\sqrt q)/2$. Trace zero for $C$ gives equal multiplicities.
The squared bound reduces to $2\sqrt q\le7q-25$, true for $q\ge5$ by
squaring. The checker also matches each full restricted polynomial to
$(x^2+x-(q-1)/4)^{(q-1)/2}$.

For a hypercube, each character $(-1)^{u\cdot x}$ has eigenvalue
$d-2|u|$. These orthogonal characters span, giving multiplicities
$\binom d{|u|}$. For $d\ge2$ the nontrivial squared radius is $(d-2)^2$.
Its excess over $4(d-1)$ is $d^2-8d+8$, negative for $2\le d\le6$
and positive for all $d\ge7$. The one-coordinate character works for
every such failure.

The [four stored obstructions](README.md#results) use balanced sign
vectors. The verifier checks orthogonality to the constant and, where
present, to the bipartite sign vector, then tests

$$
(v^TAv)^2>4(d-1)(v^Tv)^2.
$$

For PSL5 the restricted eigenvalues are $-5,0,3$ with multiplicities
$18,16,25$. For Petersen they are $-2,1$ with multiplicities $4,5$.
Both factorizations are checked against their determinants.

## Walk counts and Alon–Boppana

A walk of length $2k$ returning to its starting vertex in the regular tree
has a Dyck path of distances. With $r$ excursions from zero the number
of distance paths is $r\binom{2k-r}{k}/(2k-r)$, the coefficient of
$z^{k-r}$ in the $r$th power of the Catalan series $C=1+zC^2$.
Each excursion starts with $d$ choices and each other rise has $d-1$.
Consequently

$$
W_{2k}=\sum_{r=1}^k\frac{r}{2k-r}\binom{2k-r}{k}
             d^r(d-1)^{k-r}
\ge \frac{\binom{2k}{k}}{k+1}(d-1)^k.
$$

The checker independently propagates counts by depth through $k=64$
for each degree. No returning path of length at most 128 needs greater
depth. The rooted tree of non-backtracking paths covers the graph. A
projected walk has a unique lift from the root, so tree returns inject
into graph returns. For each vertex and $k=1,\ldots,8$ the checker sums
squared entries of its row of $A^k$ and tests this bound. With $b$ removed
trivial modes, it verifies

$$
n W_{2k}\le\operatorname{tr}(A^{2k})\le b d^{2k}+(n-b)\rho^{2k}.
$$

To bound the second *largest* eigenvalue, shift by $dI$. The eigenvalues
then lie in $[0,2d]$. The odd traces, computed by row inner products of
successive powers, are nonnegative. With $W_0=1$ the verifier checks

$$
n\sum_{j=0}^k\binom{2k}{2j}d^{2k-2j}W_{2j}
\le\operatorname{tr}((dI+A)^{2k})
\le(2d)^{2k}+(n-1)(d+\lambda_2)^{2k}.
$$

Both upper tests actually use rational **lower** endpoints for the relevant
largest roots, giving sufficient inequalities. For fixed $d\ge2$, put
$R=2\sqrt{d-1}$. The largest binomial coefficient is at least the average,
so $W_{2j}\ge R^{2j}/((k+1)(2k+1))$ for $0\le j\le k$.
The even binomial sum contains half the sum of $(d+R)^{2k}$ and
$(d-R)^{2k}$. Divide by $n$ and let $n\to\infty$ at fixed $k$. This gives

$$
d+\liminf\lambda_2\ge
\frac{d+R}{[2(k+1)(2k+1)]^{1/(2k)}}.
$$

Letting $k\to\infty$ proves the usual lower bound $R$. The finite checks
instantiate the walk inequalities. The limit argument applies to any
sequence of fixed-degree graphs of increasing order.

## Mixing over every pair

For $s=|S|,t=|T|$ write $u=n1_S-s\mathbf1$, $w=n1_T-t\mathbf1$.
The square-free part $f$ of the mixing polynomial $q$ is checked on
every column of $f(A^2)(nI-J)=0$. Those centered columns span
$\mathbf1^\perp$. Since $A^2$ is symmetric, its eigenvalues there are
roots of $f$, so $\|Aw\|^2\le\Lambda^2\|w\|^2$ for every centered $w$.
Now $u^TAw=n(ne(S,T)-dst)$ and $\|u\|^2=ns(n-s)$.
Cauchy–Schwarz yields the cleared inequality for all pairs

$$
(ne(S,T)-dst)^2\le\Lambda^2 st(n-s)(n-t).
$$

Empty and full sets give zero. For fixed $S,t$, taking the $t$ largest
entries of $A1_S$ maximizes $e(S,T)$. Complementing $T$ reverses the
deviation and preserves its squared normalization. Complementing $S$
does the same. The direct search therefore takes every nonempty $S$
omitting one fixed vertex and all $1\le t<n$ through order 17. At larger
orders it uses all singletons, two-element sets, neighborhoods and the
certified cut alongside the universal operator check.

The stored nondegenerate equalities include a three-vertex transversal
in Paley9 and a four-vertex independent set in Petersen, paired with
their complements. Both centered indicators have eigenvalue $-2$.
The four failure pairs exceed the envelope obtained by replacing
$\Lambda^2$ with $4(d-1)$. They still obey the mixing inequality.

## Conductance

For $0<s\le n/2$ the cut size equals $1_S^T(dI-A)1_S$. Projecting away
the constant direction gives at least $\mu_2s(n-s)/n\ge\mu_2s/2$,
where $\mu_2=d-\lambda_2$. Thus $h\ge\mu_2/(2d)$ for the minimum
boundary divided by $ds$. Each stored cut attains the certified minimum.

* For $n\le17$, count all cuts up to complementation. The generator
  toggles one vertex at a time. The verifier counts outside loads directly.
* For the larger cubes a coordinate half attains $1/d$. For PSL5 take
  matrices whose image of infinity is 0, 1 or 2 on the projective line.
  These 30 vertices have 180 outgoing edges. The ratio $2/5$ meets the
  lower bound, as do the cube cuts.
* For Paley29, write $a=1_S^TA1_S$ and $b=14s-a$. The verified identity
  $A^2=7I-A+7J$ gives $\|A1_S\|^2=7s(1+s)-a$. Among $m$ integers with
  sum $mq+r$, $0\le r<m$, the minimum sum of squares is
  $B(m,mq+r)=mq^2+r(2q+1)$ by balancing any pair differing by at least
  two. Hence $B(s,a)+B(29-s,b)\le7s(1+s)-a$. Enumerating $1\le s\le14$
  and even $0\le a\le s(s-1)$ under this constraint gives
  $b/(14s)\ge22/49$. Removing 3 and 12 from the interval 0 through 15
  attains it.
* For Circulant48, the step-one cycle contributes at least two edges,
  or $2s$ when all selected vertices have the same parity. Each of the
  two step-two cycles contributes at least two if partially occupied.
  Checking the possible parity counts gives $h\ge1/16$, attained by an
  interval of length 24.

Finally the checker compares $\lambda_2$ with the two rational thresholds
$d-2dh$ and $d-dh^2/2$. The required signs give $\mu_2\le2dh$ and
$dh^2\le2\mu_2$ even when the gap is irrational.

## Lazy walks

The scaled states $x_0=e_0$, $x_{t+1}=dx_t+Ax_t$ have mass $(2d)^t$.
The checker scatters each state's mass along outgoing edges and verifies
the rational squared distance from $\pi=\mathbf1/n$ at every step.
With $P=(I+A/d)/2$, the centered eigenvalues lie in
$[0,(d+\lambda_2)/(2d)]$. For every probability vector $x$,

$$
\|P^tx-\pi\|_2^2\le
\left(\frac{d+\lambda_2}{2d}\right)^{2t}\|x-\pi\|_2^2.
$$

The finite tests use the lower endpoint for $\lambda_2$ again.
On each connected bipartite example the checker constructs a balanced
sign vector $z$ and verifies $Az=-dz$. The ordinary walk alternates
$(\mathbf1+z)/n$ and $(\mathbf1-z)/n$. Laziness kills this mode in one
step and the remaining centered norm is strictly below one. The
disconnected example retains norm one.
