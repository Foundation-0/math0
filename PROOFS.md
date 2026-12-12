# Proofs and data conventions

## The crossing alternative for every rectangle size

Use vertices $(x,y)$ with $0\le x\le n$ and $0\le y<n$. Only horizontal
edges and vertical edges with $0<x<n$ enter the trial space. A left–right
path can start at its last visit to the left side and stop at its first
visit to the right. Thus deletion of the two boundary columns of vertical
edges preserves the event.

Put the dual vertices at $(x+1/2,y-1/2)$ for $0\le x<n$ and $0\le y\le n$.
Each dual bond crosses a single retained primal bond and is available
exactly when that primal bond is closed. A left–right and a top–bottom
path must intersect in the rectangle, so both crossings cannot occur.

Suppose the primal crossing fails. Mark every vertex reachable from the
left side by open bonds. Every left vertex is marked, every right vertex
unmarked. Take the dual edges crossing a change of mark. Their primal
bonds are closed. Around each square the number of changes is even,
including at boundary squares since the omitted side edges have equal
marks at their ends. The top row has an odd number of changes from left to
right, as does the bottom row. Identify the dual endpoints above the top
row to a single vertex and those below the bottom row to another. Those
are the only odd-degree vertices. They must lie in the same component,
since the degree sum in every component is even. A simple path between
them lifts to a closed dual crossing. This also works for one row.

Swapping the dual coordinate indices produces the original graph.
Consequently the complementary event has probability $f_n(1-p)$, and
$f_n(p)+f_n(1-p)=1$ for every size. The identity extends to all rational
arguments as a polynomial identity.

### Reconstructing the four tables

Bit $e$ of state $s$ is one if bond $e$ is open. In each column $x$
from $0$ through $n-1$, list the $n$ horizontal bonds starting at $x$
in row order, then the $n-1$ verticals at $x+1$ if that column is interior.
Bit $s$ of the little-endian truth table records a crossing. The final
byte has zero padding where necessary. `table_sha256` hashes these bytes.

- [Union–find](union_find.py) wires each terminal side separately and
  branches over every bond. It reuses identical connectivity partitions
  on the remaining vertices, concatenating both halves of the truth table
  even when a union changes nothing.
- [Breadth-first search](crossings.py) constructs the unwired primal and
  geometric dual directly. Each integer bit represents one configuration.
  For each block, it checks equality with the union–find bits and XOR with
  the closed dual bits. Weight histograms agree in both orientations.
- [Path reconstruction](path_proof.py) enumerates simple crossing paths
  and restricts their disjunction by fixing bonds. It recovers the digest,
  all counts and each pivotal row without calling the generator.

For $m$ independent trials, a count vector $c$ uses the unnormalised
Bernstein basis

$$
B_m(c;p)=\sum_{k=0}^{m} c_k p^k(1-p)^{m-k}.
$$

There is no extra binomial multiplier. The all-states vector is
$u_{m,k}=\binom{m}{k}$. Complementarity gives $c_k+c_{m-k}=u_{m,k}$.
The `power` and `derivative` fields instead use ascending ordinary powers.
For example $f_2(p)=2p^2+2p^3-5p^4+2p^5$.

### Russo's formula

With a distinct parameter for each edge the event probability is affine
in each parameter separately. Differentiating in one coordinate subtracts
the conditional probability with that edge closed from the one with it
open. For an increasing event the difference equals the probability of
pivotality. The chain rule on the diagonal sums these partial derivatives.

The entry `pivotal_by_edge[e][k]` counts settings of the other $m-1$
bonds with $k$ open for which flipping $e$ changes the outcome. The search
checks all $m2^{m-1}$ such pairs and rejects any downward change. If
$d_k$ sums these entries over edges, direct differentiation gives

$$
f'_n(p)=B_{m-1}(d;p),\qquad d_k=(k+1)c_{k+1}-(m-k)c_k.
$$

Both ordinary and homogeneous coefficients agree. The independent reader
also checks the identities at $m+1$ distinct rational points, sufficient
for polynomials of degree at most $m$. Each pivotal row is nonnegative
and nonzero, so the derivative is positive throughout $(0,1)$. At half
the slope is $\sum_k d_k/2^{m-1}$. The finite slope comparison makes no
asymptotic growth claim.

## Critical surfaces and the star–triangle law

The infinite-volume input is [Grimmett and Manolescu, Theorem 1.1](https://arxiv.org/pdf/1105.5535#page=5).
For an independent bond process the critical surfaces for square,
triangular and hexagonal lattices are respectively the zero sets of

$$
a+b-1,\qquad T(a,b,c)=a+b+c-abc-1,\qquad -T(1-a,1-b,1-c).
$$

[The algebraic generator](thresholds.py) specialises these surfaces to
equal parameters. The square equation gives $2p-1=0$. For the independent
infinite-volume argument see also [Bollobás and Riordan on the Harris–Kesten theorem](https://arxiv.org/abs/math/0410359).

Set $q=1-p$. Enumerating the eight bond subsets on each three-terminal
network gives the following probabilities.

| Terminal partition | Triangle with bond probability $p$ | Star with spoke probability $q$ |
|---|---:|---:|
| Three singletons | $q^3$ | $p^3+3p^2q$ |
| A specified pair and one singleton | $pq^2$ | $q^2p$ |
| All joined | $3p^2q+p^3$ | $q^3$ |

Each of the three labelled pairs agrees identically. The other two
differences are $C(p)=p^3-3p+1$ and $-C(p)$. Thus equality of the entire
law is equivalent to $C(p)=0$. Under reflection,
$H(q)=-C(1-q)=q^3-3q^2+1$. The two homogeneous critical surfaces are
$-C$ and $-H$.

For either cubic $F$, the Sturm chain is $F,F',2x-1,9/4$. The sign
variations at $0$, the lower endpoint, the upper endpoint and $1$ are
$2,2,1,1$ after zeros are skipped. The triangular root lies strictly between
$25025339783499302/2^{56}$ and $25025339783499303/2^{56}$. Reflecting
the interval gives the hexagonal bracket. Both have width $2^{-56}$
and contain the unique root in $(0,1)$. The polynomial substitution and
uniqueness give exact sum one.

For $s=\sin(\pi/18)$ we have $0<2s<1$ and
$C(2s)=8s^3-6s+1=1-2\sin(\pi/6)=0$ by the triple-angle formula.
Thus the two roots are $2s$ and $1-2s$, approximately $0.3472963553$
and $0.6527036447$. The [independent reader](review_thresholds.py)
checks the algebra, the Sturm divisions and the reflected brackets.

For the separate triangular **site** experiment, add the northwest to
southeast diagonal in every square of an $n\times n$ array. The two
colours seek occupied left–right and vacant top–bottom paths.
[Parallel propagation](generate.py) and [scalar floods](verify.py) check
the alternative for all 66,066 colourings over the four sizes.
The infinite site value uses [Beffara and Duminil-Copin's account](https://www.unige.ch/~duminil/publi/2013lecture_notes_percolation.pdf).

## Association, disjoint occurrence and domination

The four events are left–right, top–bottom and the two opposite corner
connections. Each path includes its endpoints. `K4` uses a two-by-two
array with both diagonals. The full grids are $2\times3$ and $3\times3$.
The reduced grids are $2\times3$ and $3\times4$ as defined above, with
the boundary vertices kept distinct. The triangular patch adds parallel
northwest to southeast diagonals to the full $2\times3$ grid. The
hexagonal patch uses the horizontal edges of a $2\times5$ array and
verticals only in columns 0, 2 and 4.

[Event enumeration](events.py) checks 20,912 states. For an increasing
event every witness can be replaced by its open trials alone, because
making all other trials closed gives the least possible completion.
Disjoint witnesses can absorb unused open trials. Testing every ordered
split of each open set therefore computes disjoint occurrence exactly.
The 2,938,194 splits agree with a second construction from disjoint
minimal simple-path witnesses. Bonds can share vertices in a bond
witness pair. Site witnesses must be vertex-disjoint.

Let $a,b,j,h$ be the count vectors of $A,B,A\cap B,A\circ B$. Products of
homogeneous polynomials correspond to coefficient convolution $*$.
The two stored degree-$2m$ gaps are

$$
j*u_m-a*b,\qquad a*b-h*u_m.
$$

Every coefficient is nonnegative, proving Harris–FKG and BK for all
$p\in[0,1]$ on the stated events. To compare bond and site probabilities,
raise both to degree $D$, the larger trial count, by convolution with
$u_{D-m}$. All bond-minus-site gaps have nonnegative coefficients and at
least one positive coefficient. This proves strictness on the open interval.
The reader packs each coefficient vector as digits in base $2^{D+1}$
for the result degree $D$. Each product coefficient and gap is bounded by
$\binom{D}{k}$, so even sums of two such digits cause no carry.

The general weak threshold inequality follows by exploration on a
connected, locally finite graph. Condition a source site to be occupied.
Explore its site component in breadth-first order. When a neighbour is
first tested, assign its site the state of the edge used for discovery.
Each such bond is fresh and independent of the exploration so far.
Untested sites can be completed independently. Every discovered occupied
site has an open bond path to the source. Hence positive site survival
implies positive bond survival and $p_c^{\rm bond}\le p_c^{\rm site}$.
Strict finite gaps need not yield distinct thresholds.

On two edges, the even and odd parity events both reverse direction on
the chain `00 < 01 < 11`. Their probabilities are $(1-p)^2+p^2$ and
$2p(1-p)$ and their intersection is empty. The covariance is strictly
negative for $0<p<1$.

## Trees, the line and finite precision

Write $d=z-1$ and $t=1-p+pq$. Iterating $F(q)=t^d$ from zero gives
extinction by successive generations and converges to the least fixed
point in $[0,1]$. The initial vertex has extinction probability $t^z$.
The factorisation

$$
F(q)-q=(1-q)\left(1-p\sum_{i=0}^{d-1}t^i\right)
$$

has a second factor strictly decreasing in $q$ for $d\ge2,p>0$, from
$(1-p)^d$ to $1-dp$. A real fixed point in $[0,1)$ exists exactly when
$p>1/d$ in this case. At $p=0$ extinction is certain. If $d=1$, the
factor is $1-p$. At $p=1$ every point is fixed and the least is zero.
Thus $p_c=1/(z-1)$ for all $z\ge2$. The stored degrees give
$1,1/2,1/3,1/4,1/5$. At $z=4,p=1/2$, the fixed-point equation reduces
to $(q-1)(q^2+4q-1)=0$. Its least solution in $[0,1]$ is $\sqrt5-2$, which is irrational.

A length-$L$ interval on the line has bond crossing probability $p^L$.
For $0<p<1$ and positive rational $\varepsilon$, `line_length` returns

$$
L=\max\left(1,1+\left\lfloor(1/\varepsilon-1)p/(1-p)\right\rfloor\right).
$$

Bernoulli's inequality gives $p^{-L}\ge1+L(1-p)/p>1/\varepsilon$.
A smaller rational tolerance suffices for any real tolerance. Every
fixed ray therefore has probability zero of being open when $p<1$,
including the trivial case $p=0$. An infinite component contains one of
countably many such rays. At $p=1$ the line is connected almost surely.

Binary32 rounds $1-10^{-8}$ to one. Its hundredth power loses the
entire decrement. Genuine underflow occurs separately at $2^{-150}$,
half the least positive subnormal, which rounds to zero under ties-to-even.
The generator checks both powers against the complement of the exact
Bernstein failure probability. The reader reconstructs rounding with
rational step sizes.

## Native bounds and fault tests

For $p=a/b$ in lowest terms, the native numerator is
$\sum_k c_k a^k (b-a)^{m-k}$. Each numerator is at most $b^m$.
The crossing residual is $b^m-X-Y$. The association and disjoint
residuals are $Jb^m-XY$ and $XY-Hb^m$. Their products fit signed 64 bits
by checking $b^{2m}$ first. When $b-a\ge1$, nonnegative Horner partial
sums are bounded by the final numerator. At $p=1$ the partial sums reduce
to individual coefficients. The vector kernels split a 64-bit multiplicand
into two 32-bit halves. No 64-bit vector multiply extension is required.

The four crossing denominator caps are 32, 64, 28 and 5. The full
$2\times3$ and $3\times3$ bond grids use caps 22 and 6 for the six
unordered pairs from left–right, top–bottom and northwest–southeast.
All reduced fractions in $[0,1]$ through each cap are included.
These checks complement the polynomial identities for the full interval.

Faults include changed primal and dual bits, missing dual bonds, corrupted
pivotal rows, reused witnesses, incorrect interval endpoints, invalid
fixed points, rounded values, false inequality gaps and missing native
records. The native checks compare every output lane with independent
breadth-first traversal or direct monomial summation. They run again under
both sanitizers.
