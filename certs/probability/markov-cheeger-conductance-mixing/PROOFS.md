# What a cut tells us about a walk

## Flow, symmetry and circulation

Use row distributions and column functions. Let $P$ be a finite stochastic
matrix and $\pi$ a strictly positive probability law. Write $D=\operatorname{diag}(\pi)$
and $Q=DP$. If $Q_{ij}=Q_{ji}$, then

$$
(\pi P)_j=\sum_i Q_{ij}=\sum_i Q_{ji}=\pi_j.
$$

Both the row and column sums of $Q$ are then $\pi$. The matrix
$S=D^{1/2}PD^{-1/2}$ has entries $Q_{ij}/\sqrt{\pi_i\pi_j}$ and is
symmetric. The checker verifies stationarity, detailed balance and equality
of the squares of opposite entries of $S$. All entries are non-negative,
so the last comparison is exact even for irrational square roots.

Expanding a square gives

$$
\mathcal E(f,f)=\frac12\sum_{i,j}Q_{ij}(f_i-f_j)^2
=\langle f,(I-P)f\rangle_\pi \ge 0.
$$

On a finite connected graph equality forces $f$ to be constant. Since $S$ is
symmetric, the eigenvalues are real. The maximum absolute coordinate of
an eigenvector of $P$ shows that $|\lambda|\le1$. In descending algebraic order
$1=\lambda_1>\lambda_2\ge\cdots\ge\lambda_n\ge-1$. Removing the constant
component gives

$$
g=1-\lambda_2=\min_{f\ \mathrm{nonconstant}}
\frac{\mathcal E(f,f)}{\operatorname{Var}_\pi f}.
$$

Stationarity alone permits a circulating current. On the directed triangle
$0\to1\to2\to0$, uniform mass returns to itself after one step, but the
forward flow on each edge exceeds the reverse flow by $1/3$. For either
root of $z^2+z+1=0$ the vector $(1,z,z^2)$ has eigenvalue $z$. The
certificate represents $a+bz$ by the pair $(a,b)$, checks multiplication
by $z$ as $(-b,a-b)$ and records the discriminant $-3$.

## The two sides of Cheeger's inequality

Write $Q(A,A^c)=\sum_{i\in A,j\notin A} Q_{ij}$. Minimise
$\Phi(A)=Q(A,A^c)/\pi(A)$ over $0<\pi(A)\le1/2$, obtaining $\Phi$.
If $A$ attains the minimum, its indicator has energy $Q(A,A^c)$ and
variance $\pi(A)(1-\pi(A))$. Consequently

$$
g\le R(\mathbf 1_A)=\frac{\Phi}{1-\pi(A)}\le 2\Phi.
$$

For the other direction choose a real eigenfunction $f$ at $\lambda_2$
and choose its sign so the support of $h=\max(f,0)$ has mass at most
one half. Orthogonality to constants ensures $h$ is nonzero. Monotonicity
and the Lipschitz bound for the positive part give

$$
\mathcal E(h,h)\le \langle h,(I-P)f\rangle_\pi
=g\langle h,h\rangle_\pi.
$$

Integrating the flows across the level sets $A_s=\{i:h_i^2>s\}$ and
using reversibility gives

$$
\Phi \lVert h\rVert_\pi^2
\le \int_0^\infty Q(A_s,A_s^c)\,ds
=\frac12\sum_{i,j}Q_{ij}|h_i-h_j|(h_i+h_j).
$$

Cauchy–Schwarz bounds the square of the last expression by
$\mathcal E(h,h)\cdot 2\lVert h\rVert_\pi^2$, since
$(h_i+h_j)^2\le2(h_i^2+h_j^2)$. Cancelling yields $\Phi^2/2\le g$.

### Finite certificates

In the simple walk on an undirected graph each oriented edge carries
$1/W$, where $W$ is the sum of the degrees. For a subset of degree
volume $v$ and edge boundary $b$, the mass is $v/W$ and the exit ratio
is $b/v$. The search visits every nonempty proper mask, including both
sides at equality $2v=W$. A vertex belongs to the set when its bit is set,
starting at bit zero. Among ties the smallest mask supplies the witness.

The two Python programs have separate graph constructors and arithmetic.

1. [The oracle](oracle.py) counts edges directly. With $d$ a common
   denominator, it applies the Faddeev–LeVerrier recurrence to $dP$ and
   checks the final zero matrix. It also computes the characteristic
   polynomial of $d(I+P)$ and checks the shift at $n+1$ points. Dividing
   coefficient $k$ by $d^k$ in descending order recovers $\det(xI-P)$.
2. The polynomial gcd with the derivative removes one copy of each
   distinct root. Repeating this operation gives square-free layers.
   On each layer a Sturm chain counts roots in $(a,b]$ by the drop in
   sign variations, ignoring zeros. Bisection separates the roots and
   the layer counts give their multiplicities. Rational roots of the
   monic integer polynomial are integers and receive singleton intervals.
   After rescaling, all brackets have width at most $2^{-48}$.
3. [The independent calculation](crosscheck.py) adds one vertex to a
   smaller mask and subtracts twice its number of neighbours already
   inside. It evaluates $\det(xD_{\rm deg}-A)$ by fraction-free elimination
   at $n+1$ integer arguments, where $A$ is adjacency and $D_{\rm deg}$
   contains degrees. Dividing by the degree product gives the polynomial
   above. It counts roots to the right of each endpoint by shifting the
   polynomial and counting sign changes. Descartes' rule is exact here
   because all roots are real. After stripping zero roots, the variation
   counts for the two signs of the variable sum to at most the degree,
   and each bounds the corresponding number of roots from above.

For the second largest eigenvalue in $[a,b]$ the check is the rational chain

$$
\Phi^2/2\le 1-b\le 1-a\le R(\mathbf 1_A)\le 2\Phi.
$$

The reciprocal interval $[1/(1-a),1/(1-b)]$ encloses the relaxation
time defined by the algebraic gap. This quantity alone cannot control
a negative mode of modulus one. The lazy gap is $g/2$, the lazy
relaxation time $2/g$. The lazy conductance is $\Phi/2$ because holding
contributes nothing across a cut.

## Parity and total variation

On any bipartite graph with no isolated vertices, give the two colours
values $+1$ and $-1$. Every neighbour has the opposite value, so
$Pf=-f$ and the lower spectral endpoint is $-1$. A stationary law gives
the colours equal mass. A walk from a vertex stays entirely on its
prescribed colour at each time, hence its total variation distance
from stationarity is at least $1/2$ forever.

For any stochastic matrix and signed row $u$,

$$
\sum_j\left|\sum_i u_iP_{ij}\right|
\le\sum_i |u_i|\sum_jP_{ij}=\sum_i|u_i|.
$$

Taking $u=\mu-\pi$ for a stationary law $\pi$ and dividing by two proves
TV monotonicity. For a reversible chain the lazy walk $L=(I+P)/2$ maps every eigenvalue to $(1+\lambda)/2\in[0,1]$,
annihilating the parity mode. On a finite connected graph it also
contracts TV strictly over a block. For diameter $r$ every ordered pair
has a path of at most $r$ edges and holding fills the unused steps. Thus
$m_j=\min_i (L^r)_{ij}>0$. Removing this common row from $L^r$ leaves a
non-negative matrix whose rows sum to $\rho=1-\sum_j m_j<1$. The common
part cancels on any difference of probability laws. The same triangle
inequality yields

$$
\|\mu L^r-\nu L^r\|_{\rm TV}\le\rho\|\mu-\nu\|_{\rm TV}.
$$

The certificate stores every $m_j$. Strict decrease after a single step
can fail. Move the stationary mass at vertex 3 of $C_6$ to vertex 0.
The excess and deficit still have disjoint supports after the first
lazy step. The first four distances are $1/6,1/6,1/8,3/32$.

## A lower bound from one bridge

Join two copies of $K_m$ by one edge. Each side has volume
$H=m(m-1)+1$. Start at $\mu=\pi(\cdot\mid A)$ on the left half.
As $\mu\le\pi/\pi(A)$ entrywise, stationarity preserves this domination
at every step. Each step has probability at most $\Phi(A)$ of crossing
from left to right. A union bound on crossings gives

$$
\|\mu P^t-\pi\|_{\rm TV}\ge \mu P^t(A)-\pi(A)
\ge 1/2-t\Phi(A).
$$

By convexity at least one point start is at least this far from
stationarity. The exit rate is $1/H$ for the simple walk and $1/(2H)$
for the lazy walk. At $m=8$ both bounds give $29/114>1/4$, at times
14 and 28 respectively. The worst-start mixing times to tolerance
$1/4$ are therefore at least 15 and 29. These are lower bounds.
The checker also evolves the conditioned law at every intervening step.

## Where the rounding changes the winning cut

Take a symmetric three-state chain with off-diagonal probabilities
$P_{01}=3/128$, $P_{02}=25/128$ and $P_{12}=25/128+u$, where $u=2^{-24}$.
Complete the diagonals to one. Every entry is exactly representable in
binary32. With uniform stationary mass only singleton cuts are eligible.

Advance the three basis distributions, rounding every multiplication
and addition separately to nearest with ties to even in increasing
coordinate order. Through time four the exact powers favour vertex 0.
At the fourth step the stored row sums, evaluated exactly, are
$1+u/2$, $1-7u/4$ and $1$. The exact exit difference between vertices
1 and 0 is positive. In the stored rows it is $-u/4$ and after rounding
the two off-diagonal sums it is $-u/2$.

The rounded array has lost stochasticity. Its exit sums would select
vertex 1 if treated as transition probabilities. Dividing each stored
exit by its own row mass restores the ordering in this example. There
is no claim that such a repair generally restores reversibility.
One step later the middle row sums to $1-3u$ with left association
and $1-2u$ with right association. [The exact trace](certs/examples.json)
records both. The integer rounding calculation covers zero and the
positive normal dyadics encountered here.
