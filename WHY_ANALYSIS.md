# Why do these certificates fit together?

Imagine receiving an exact answer from a solver whose internal decisions
are unavailable. What can the solver supply that makes the answer easy to
check? For an optimum, one attaining object and a bound on **every**
competitor suffice. For a subdivision or a region count, a point in each
reported cell gives only a lower bound. A completeness argument must also
exclude missing cells. These two obligations guide the design.

## Why does a maximum encode geometry?

For a finite nonempty list and $h>0$,

$$
m \le h\log\sum_i \exp(s_i/h) \le m+h\log n,
\qquad m=\max_i s_i.
$$

Transport positive addition through the scaled logarithm and take $h$
down to zero. The displayed bound gives maximum, while multiplication
becomes ordinary addition. This is the elementary Maslov dequantization
limit. Order reversal $s\mapsto-s$ exchanges maximum and minimum and
swaps the infinite sentinels. The software starts with the limiting
operations and evaluates no logarithm.

Why retain multiple optimizers if $a\oplus a=a$? Idempotency discards
multiplicity. Two equal-weight assignments collapse to one scalar, as do
four affine forms tied at a vertex. Singularity and face incidence depend on
the optimizing **set**, so the certificate restores information lost by the
scalar operation.

## Why do linear inequalities certify a global optimum?

Let $K$ be a finite-dimensional polytope and $\iota_K$ its indicator
in convex analysis, zero on $K$ and $+\infty$ elsewhere. Then

$$
\iota_K^*(c)=\sup_{z\in K}\langle c,z\rangle.
$$

This Legendre–Fenchel conjugate is a support function. The optimizing set
is the exposed face in direction $c$. If $K=\{z\ge0:Bz=b\}$ and
$B^\top y\ge c$, then $c^\top z\le y^\top b$. One equality proves
optimality. LP strong duality gives matching prices for a feasible finite
optimum. The alternative between a feasible linear system and a separating
linear combination is the content of Farkas' lemma. **Checking** a supplied
pair needs only weak duality.

### Why a cycle and one price per vertex?

Take $K$ to be the nonnegative circulations of total edge mass one.
A positive flow can be followed to a cycle. Subtract its minimum flow
around that cycle and repeat until no arc remains. Normalizing the cycles
by length makes the original circulation a convex combination. Its support
function in direction $w$ is the largest cycle mean.

The conservation prices $x_i$ and mass price $\lambda$ give the inequalities
$w_{ij}\le\lambda+x_i-x_j$. Sum around any cycle to cancel the prices.
One attaining cycle supplies the reverse inequality. This argument needs
one scan of the edges after the witness is read. An acyclic graph instead
admits a strictly increasing rank and has no normalized circulation.

**How the witness is found.** For max-plus, let $F_k(i)$ be the best
weight of a length-$k$ walk from $i$ to any endpoint, with $F_0(i)=0$.
Karp's formula in this convention is

$$
\lambda=\max_{i:F_n(i)>-\infty}\min_{0\le k<n}
\frac{F_n(i)-F_k(i)}{n-k}.
$$

To see why the free endpoint handles reducible graphs, write $\mu$ for
the true maximum mean. Subtract $\mu$ per edge. Removing a repeated
vertex from an $n$-step walk deletes a nonpositive closed walk. Thus
$p_i=\max_{k<n}(F_k(i)-k\mu)$ dominates the normalized $n$th row and is
a feasible potential by prepending one edge. This gives the upper bound
on the displayed formula. Every edge of an optimal cycle is tight.
Take a walk attaining $p_i$ at a cycle vertex $i$ and prepend enough
edges along that cycle to make length $n$. Tightness gives equality at
the new start and hence the reverse bound. The producer uses the resulting
mean in the formula for $p$. Negating the weights solves the min-plus case.

**Why check reachability after tightness?** A tight bridge can connect
two optimal cycles in only one direction. A tight arc is critical exactly
when it has a tight return path. In a cyclic tight component, choose path
lengths $d_i$ from one root. The gcd of $d_i+1-d_j$ on its arcs divides
every cycle length by telescoping. Conversely, append the same return path
to the two root-to-$j$ walks. Both closed lengths are sums of cycle lengths,
so their difference is divisible by the cycle gcd. Taking the lcm across
components gives the critical graph's cyclicity. This convention makes
no claim about an eventual transient length.

**Why does the star terminate?** If all cycles have nonpositive weight,
deleting them leaves paths of at most $n-1$ edges without decreasing
weight. Include the zero-length paths. Otherwise, repetition gives an
explicit unbounded family. For a finite row of the max-plus star the
Bellman inequalities $D_{sj}\ge D_{si}+w_{ij}$ give upper bounds, and a
tight path from $s$ attains each finite bound. A disconnected zero loop
can support a false finite fixed point, so reachability matters here too.
Python checks the bounds and paths. C eliminates intermediate vertices.

### Why two price vectors for a permutation?

For the assignment polytope each row and each column has mass one.
Every such matrix is a convex combination of permutation matrices.
Indeed, unit row and column sums imply the support satisfies Hall's
condition. Subtract the smallest matched entry times a perfect matching
and renormalize any remaining mass. Each iteration removes a positive
entry. The support function is therefore the tropical permanent.
The prices are $u_i,v_j$ and the bound is $\sum_i u_i+\sum_j v_j$.

Two distinct attaining permutations certify the tie locus of this
tropical polynomial. To prove a strict gap, partition the search by
which selected edge is absent, allowing the classes to overlap. Every
rival lies in at least one class. A dual upper bound for each deletion
and one rival attaining the largest allowed score pin down the second
score exactly. The verifier never reruns the Hungarian algorithm.

## Why do ties define a subdivision?

Put $g(\alpha)=-c_\alpha$ on the support and $+\infty$ elsewhere.
Then $g^*(x)=\max_\alpha(c_\alpha+\langle\alpha,x\rangle)$, equivalently
the support function of the lifted hull evaluated at $(x,1)$.
The maximizing indices specify its exposed upper face. Their projected
convex hull is a cell of the regular subdivision and the subdifferential
of the tropical polynomial at $x$.

Counting tied indices can overstate rank. A full-dimensional marked cell
requires $d$ independent exponent differences. Solving for equal values
on a basis gives a candidate dual vertex. Comparing **all** terms supplies
the actual mask. Every maximal cell contains a basis, which makes exhaustive
basis testing a completeness proof. C solves the systems anew. Python checks
missing bases by the sign of a lifted determinant. Distinct cells are
adjacent when their common marks span a facet, giving the bounded part of
the Viro dual graph. A unit determinant certifies a unimodular simplex.

In the [mixed example](examples/mixed.cert), the two color classes are
copies of the standard triangle with heights $(0,0,0)$ and $(0,-1,-2)$.
At the middle Cayley slice a point is $(a+b)/2$ with one point from
each color face. Doubling recovers their Minkowski sum. Masks 15, 30 and
60 give a triangle, a parallelogram and a triangle of areas $1/2,1,1/2$.
Mask 30 selects edges with directions $(-1,1)$ and $(1,0)$. Their absolute
determinant is 1. These areas describe the planar mixed subdivision.
Each of the three lifted tetrahedra has normalized volume 1.

## Why does an arrangement count affine regions?

For $\ell_k(x)=a_k^\top x+b_k$, distribute ordinary addition over maximum
separately on positive and negative output weights. For example,

$$
F(x)=\max_{S\subseteq\{k:w_k>0\}}\ \sum_{k\in S}|w_k|\ell_k(x).
$$

The analogous negative group gives $G$, so $N=F-G$. This uses the
tropical representation of piecewise-linear networks studied by Zhang,
Naitzat and Lim. The serialized forms allow rational signed slopes.
To recover ordinary lattice polynomials, choose a common positive slope
denominator $L$ and add the same integral linear form to $F(Lz)$ and
$G(Lz)$ to make all slopes nonnegative. Subtract and set $z=x/L$.

Why can the number of activation patterns mislead? A negative output
weight can cancel the gradient jump across another unit's line. For
$\ell=pL$ with canonical line $L$, the identity
$\max(0,-L)=\max(0,L)-L$ gives a hinge coefficient $w|p|$ and a possible
affine correction. Sum these coefficients on each line. A zero jump removes
the boundary completely. Each remaining line separates two distinct local
gradients along every open segment away from crossings. An open affine
region cannot cross even at an intersection, since any neighborhood there
contains such segments.

Each feasible strict sign mask defines one open convex chamber. Insert
the distinct effective lines one at a time. A line with $r$ distinct
intersections with earlier lines has $r+1$ segments, each splitting a
different chamber by convexity. Thus the count is
$1+l+\sum_p(m_p-1)$, where $m_p$ counts incident lines at each finite
intersection. This is the planar arrangement formula and gives the
Zaslavsky bound $1+l+\binom l2$. Strict witnesses for that **exact**
count of distinct masks prove completeness, including parallel and
concurrent cases. The producer finds them by sweeping vertical strips.

## Where the reduction stops

A difference of convex functions need not be convex. One conjugate
cannot generally retain all of its bends. The proof uses two support
functions and checks cancellations separately. Idempotency explains why
ties need witnesses, LP duality supplies prices, and arrangement
combinatorics supplies completeness. None implies the others.

**N0** covers the classical mathematics, including Karp's cycle-mean
characterization, Hungarian duality, regular subdivisions, the Cayley
construction and the arrangement count. **N1** denotes the engineering
contribution here, a single exact proof format with a rational producer,
independent C checker, explicit coverage tests and reproducible mutation
experiments. No priority or new-theorem claim is made.

## Further reading

* R. M. Karp, “A characterization of the minimum cycle mean in a digraph,”
  *Discrete Mathematics* 23 (1978), 309–311.
* H. W. Kuhn, “The Hungarian method for the assignment problem,”
  *Naval Research Logistics Quarterly* 2 (1955), 83–97.
* D. Maclagan and B. Sturmfels, *Introduction to Tropical Geometry* (2015).
* J. A. De Loera, J. Rambau and F. Santos, *Triangulations* (2010).
* T. Zaslavsky, *Facing Up to Arrangements*, Memoirs of the American
  Mathematical Society 154 (1975).
* L. Zhang, G. Naitzat and L.-H. Lim, “Tropical Geometry of Deep Neural
  Networks,” ICML (2018).
