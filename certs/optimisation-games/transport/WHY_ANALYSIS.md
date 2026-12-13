# Why a transport witness can be small

Suppose the solver has disappeared and all that remains is a matrix
of shipments. Each unit has been paid for once. What would let a reader
establish, from the same file, that **every possible rearrangement**
costs at least as much?

The answer starts with two prices per shipment, one attached to each
endpoint. There are only $m+n$ prices to supply. The reader still has
to check every entry of the cost matrix, including those where no
shipment was made.

## Why the Kantorovich relaxation changes the feasible set

A Monge map chooses one target $T(i)$ per source. It gives
$\pi_{ij}=\mu_i\,\mathbf{1}_{T(i)=j}$. If some source has mass $1/2$,
moving part of it to a second target is forbidden. Choosing a convex
combination of two different maps generally breaks that restriction.

Allowing splitting leaves only linear constraints,

$$
\pi\geq 0,\qquad \pi\mathbf{1}=\mu,\qquad \pi^\top\mathbf{1}=\nu.
$$

Call this set $\Pi(\mu,\nu)$. It contains the product coupling and
is bounded and closed. Thus the Kantorovich problem attains its minimum,

$$
W_C(\mu,\nu)=\min_{\pi\in\Pi(\mu,\nu)}\sum_{i,j}C_{ij}\pi_{ij}.
$$

For general atomic marginals this relaxation can extend *beyond the
convex hull of feasible maps*. Two source halves can only produce target masses in multiples
of $1/2$. With demand $(1/3,2/3)$, the unit off-diagonal cost has
minimum $1/6$. The excess $1/6$ in the first row must move across,
and moving exactly that much suffices. No map realises those demands.
The deterministic minimum over the empty set is $+\infty$ in the
extended reals. This gives no finite gap.

A second example isolates the strict **finite** gap. Place masses
$(1/2,1/4,1/4)$ at $(1,0,2)$ and demand equal halves at $(0,2)$.
With squared distance the middle atom costs one per unit whichever
way it goes. Sending half of that atom to each target lets both endpoint
atoms stay put. The cost is $1/2$. Under either feasible map the
middle atom fills one whole target, forcing one endpoint quarter to
move distance two. This adds exactly $1$. Every feasible map costs
$3/2$. Counting all eight labelled assignments makes the comparison
independent of the LP solver.

## Why Kantorovich prices decide the optimum

Introduce multipliers $f,g$ for the two sets of marginal equations.
The coefficient of $\pi_{ij}$ in the Lagrangian is
$s_{ij}=C_{ij}-f_i-g_j$. Minimisation over unconstrained nonnegative
entries has a finite lower bound precisely when each $s_{ij}\geq 0$.
For any feasible coupling the difference between cost and bound is

$$
\langle C,\pi\rangle-\langle f,\mu\rangle-\langle g,\nu\rangle
=\sum_{i,j}\pi_{ij}s_{ij}.
$$

All terms are nonnegative. A zero sum therefore forces equality at
every occupied entry. The converse follows by the same identity.
This is complementary slackness.
Unused entries may also be tight. Adding a constant to every $f_i$
and subtracting it from every $g_j$ leaves the proof unchanged.

The constructor starts with row minima and zero column prices. From
an unsatisfied row it grows a tree of tight forward arcs and occupied
reverse arcs. Raising the prices of reached rows and lowering those
of reached columns by the least outgoing slack preserves all support
equalities. It adds a new column. On reaching unsatisfied demand an
alternating path carries as much additional mass as the supply,
demand and reverse capacities allow. Clearing the marginal denominators
gives a common mass unit. Every augmentation adds at least one such
unit, establishing termination without a numerical stopping rule.
This bound can be large. Verification does not replay the search.

## Why all support cycles reduce to a graph test

A supported pair $(i,j)$ permits a refund arc $j\to i$ of weight
$-C_{ij}$. Every possible pair permits a purchase arc $i\to k$ of
weight $C_{ik}$. A closed walk pays the sum of the new costs minus
the sum of the old ones. Any negative closed walk contains a negative
simple cycle. Moving the minimum refunded mass along that cycle gives
a feasible strict improvement.

Conversely, if there is no negative cycle, add a free source to every
vertex and take shortest distances $d$. The inequalities

$$
d(y_j)-d(x_i)\leq C_{ij},\qquad
d(x_i)-d(y_j)\leq -C_{ij}\quad\text{on the support}
$$

give exactly the dual prices $f_i=-d(x_i)$ and $g_j=d(y_j)$.
Their rationality follows from finite sums of rational edge costs.
This constructs the other direction of the equivalence and covers
walks with repeated atoms. Alternatively, summing the tight prices
along a supported cycle and permuting its targets cancels the price
terms, leaving the $c$-cyclical monotonicity inequality
with $j_{L+1}=j_1$,

$$
\sum_{k=1}^L C_{i_k j_k}\leq\sum_{k=1}^L C_{i_k j_{k+1}}.
$$

Python relaxes the bipartite graph by Bellman–Ford. C contracts each
refund and purchase into a target-to-target arc of weight

$$
D_{jk}=\min_{i\,:\,\pi_{ij}>0}(C_{ik}-C_{ij})
$$

and uses Floyd–Warshall. Empty minima give absent arcs. Keeping the
cheapest parallel arc preserves negative cycles because each retained
arc has an actual support pair as a witness.

For the crossed two-point plan, exchanging its two halves saves 4.
The stronger obstruction to local reasoning is

$$
C=\begin{pmatrix}1&0&3\\3&1&0\\0&3&1\end{pmatrix},
\qquad \pi_{\rm bad}=I/3.
$$

Each swap replaces a pair of ones by zero and three. Yet the cyclic
shift replaces all three ones by zeros. Its per-unit cycle weight
is $-3$ and moving $1/3$ saves 1. Pairwise monotonicity alone fails.

## Why sorted quantiles work, and where they fail

For $x\leq x'$ and $y\leq y'$, convexity of $h$ makes
$h(t+(y'-y))-h(t)$ nondecreasing in $t$. Applying this at $x-y'$
and $x'-y'$ gives

$$
h(x-y)+h(x'-y')\leq h(x-y')+h(x'-y).
$$

If the northwest entry has less than the minimum of the remaining
first-row and first-column masses, both a shipment to its right and
one below it exist. Exchange the smaller available amount to fill
the corner or exhaust one of those shipments. The inequality prevents
any increase in cost. Repeating fills the corner, removes a row or
column and continues on a smaller matrix. The resulting masses are
the lengths of intersections of successive cumulative intervals.
For $h(t)=|t|$ and $h(t)=t^2$ the respective minima are $W_1$
and $W_2^2$. The two files use the same marginals and certify values
$67/72$ and $431/432$ by both methods. Absolute cost can have other
optima.

The nonnegative distance penalty $\sqrt d$ is concave and subadditive.
For equal halves on $(0,9)$ and $(9,25)$ the four distances are
$9,25,0,16$. The square-root cost matrix is
$\left(\begin{smallmatrix}3&5\\0&4\end{smallmatrix}\right)$.
Matching in order costs $7/2$. Crossing costs $5/2$. The nonnegative
root checks use squaring, and the dual witnesses the lower value.
The reversed inequality locates the failed convexity assumption.

## Why the discrete Brenier potential gives convex cells

Expanding the square makes the normalisation important. The stored
prices $f,g$ certify the **full** squared cost. If $f^{(1/2)}=f/2$
denotes the price for half the cost, define

$$
\psi_i=\tfrac12\|x_i\|^2-f^{(1/2)}_i,\qquad
a_j=\tfrac12(\|y_j\|^2-g_j).
$$

Then $\psi_i+a_j-x_i\cdot y_j=s_{ij}/2$. Set
$\psi(x)=\max_j(x\cdot y_j-a_j)$. This convex function equals
$\psi_i$ on every positive source atom by support equality. Its
subdifferential there is the convex hull of the active slopes.
Positive target masses ensure each plane touches somewhere, hence
$\psi^*(y_j)=a_j$ by Fenchel–Legendre duality. Equivalently, the
active index minimises $\|x-y_j\|^2-g_j$, defining a Laguerre cell.
This is the finite convex construction behind Rockafellar's
cyclical monotonicity criterion. Atomic sources can land on cell
boundaries, so uniqueness needs a separate strict check.

In the planar example the full target weights are $(0,3,-1)$.
The point $(7/4,0)$ is closer to the origin than to $(4,0)$, yet
the latter wins after weighting. The smallest off-map Fenchel slack
is $1/2$, so the chosen subgradient is unique at all five atoms.
All other optimal couplings would have to use exactly these cells.
The cost is $19/15$.

There are two meanings of crossing. For two supported pairs,
$(x-x')\cdot(y-y')\geq 0$ precludes distinct source paths meeting
at the same interior interpolation time. Their straight segments
can still intersect at *different* times. For example,
$(0,0)\to(10,0)$ and $(3,1)\to(12,-1)$ pass through $(15/2,0)$
at times $3/4$ and $1/2$. With equal masses the prices
$f=(100,45)$ and $g=(0,40)$ certify the assignment strictly.
This is a negative control for an **additional** requirement in
the planar file. Python solves for two interior parameters and C
tests orientation signs. Both exclude proper transverse intersections
and allow shared endpoints and collinear contacts.

## Why the Birkhoff–von Neumann decomposition stays sparse

For a doubly stochastic matrix, changing the signs of one set of
marginal equations gives a directed bipartite incidence matrix. In
any square submatrix a column with at most one nonzero allows
determinant expansion. If every column has two nonzeros, the rows
sum to zero. Induction gives determinants in $\{0,1,-1\}$, the
total unimodularity responsible for integral vertices with integral
margins. At unit margins such a vertex is a permutation matrix.
Scaling rational transport to integer masses likewise yields integral
*units*, which can still split a whole source atom.

A constructive proof starts with a residual having the same row and
column sum $s>0$. Each set of $k$ rows sends $ks$ to its neighbour
columns, each of capacity $s$. Hall's condition gives a positive
perfect matching. Subtract its smallest entry times its permutation
matrix. All margins decrease by that entry, and at least one formerly
positive coordinate becomes zero.

The affine dimension is $n^2-(2n-1)=(n-1)^2$ since one margin equation
is redundant and the barycentre is strictly positive. After each
nonfinal subtraction the normalised residual lies on a proper face of
the previous minimal face. It retains all previous zeros and gains
one at a coordinate that used to be positive. Thus at most $(n-1)^2$
such steps precede the final permutation. The weights telescope to one.
This gives the Marcus–Ree bound $(n-1)^2+1$ for these successive
subtractions. Carathéodory’s theorem gives the same size guarantee
for existence from the dimension alone.

The dense examples add small signed rectangles to the barycentre to
break matching ties. At orders 3 through 8 the returned lengths are
$5,10,17,26,37,50$. The checker reconstructs every entry from the
weights and permutations, independently of the matching order.
A different factorisation might be shorter.

## Why Sinkhorn regularisation gives a positive floor at fixed temperature

Use uniform marginals on $n$ atoms, zero diagonal cost and penalty
$\Delta>0$ elsewhere. The unregularised optimum is zero. Write
$U=\mu\otimes\nu$ and choose the convention

$$
F_\varepsilon(P)=\langle C,P\rangle+
\varepsilon\,\mathrm{KL}(P\Vert U),\qquad
\mathrm{OT}_\varepsilon=\min_{P\in\Pi(\mu,\nu)}F_\varepsilon(P).
$$

Choose a rational $0<r<1$ and define
$\varepsilon=\Delta/\log(1/r)$. This specifies the temperature
exactly, even when it is irrational. With $Z=1+(n-1)r$, the Gibbs
matrix $G$ has diagonal entries $1/(nZ)$ and all others $r/(nZ)$.
Symmetry gives the two marginals directly. Substituting
$\log(G_{ij}/U_{ij})=\log(n/Z)-C_{ij}/\varepsilon$ yields

$$
F_\varepsilon(P)=\varepsilon\log(n/Z)
+\varepsilon\,\mathrm{KL}(P\Vert G).
$$

Nonnegativity of relative entropy and its equality condition make
$G$ the unique minimiser. This proves optimality without performing
a floating-point iteration. Every entry is positive, so off-diagonal
mass is unavoidable at this temperature. The **linear** excess is

$$
\langle C,G\rangle-W_C=\frac{\Delta(n-1)r}{1+(n-1)r}>0.
$$

| $n$ | $\Delta$ | $r$ | $G_{ii}$ | $G_{ij}$ for $i\ne j$ | Linear excess | $\mathrm{OT}_\varepsilon$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 1 | 1/3 | 3/8 | 1/8 | 1/4 | $\log(3/2)/\log 3$ |
| 3 | 3/2 | 1/4 | 2/9 | 1/18 | 1/2 | $3/4$ |

The objective is strictly positive because $n/Z>1$. Store the exact
factor $A=\exp(\mathrm{OT}_\varepsilon/\varepsilon)=n/Z$ instead of
rounding a logarithm. Define the Sinkhorn divergence by

$$
S_\varepsilon(\mu,\nu)=\mathrm{OT}_\varepsilon(\mu,\nu)
-\tfrac12\mathrm{OT}_\varepsilon(\mu,\mu)
-\tfrac12\mathrm{OT}_\varepsilon(\nu,\nu).
$$

Exponentiating twice this identity in temperature units gives

$$
\exp(2S_\varepsilon(\mu,\nu)/\varepsilon)
=\frac{A_{\mu\nu}^2}{A_{\mu\mu}A_{\nu\nu}}.
$$

For self-comparison all three factors coincide and the ratio equals
one. Both checkers verify each factor and the product equality, so
even three identical wrong factors fail. This gives exact zero
self-divergence despite the positive self-cost. Changing the entropy
convention can add a constant and change the sign of a raw self-cost.
The explicit KL convention matters.

The floor here is for a **fixed** $r$ and nonzero penalty. As
$\varepsilon$ tends to zero, $r$ tends to zero and so does the excess.
Constant costs can have zero linear bias even at positive temperature.
Debiasing the diagonal neither sparsifies the plan nor generally
recovers unregularised transport between different measures.

## Scope and novelty

**N0.** Finite LP duality, the cycle criterion, convex conjugacy,
quantile matching, the permutation polytope and the Gibbs identities
are classical. The proofs above stop at exact linear inequalities,
incidence determinants, convexity and nonnegativity of relative entropy.

**N1.** No research priority is claimed. The local engineering work
combines a checkable file format, paired arithmetic implementations,
explicit counterexamples and indexed source mutations. The tests
establish behaviour on the specified inputs. No external novelty
search or formal proof assistant was used.
