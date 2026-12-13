# Moore degrees, strongly regular graphs and friendship graphs

All graphs here are finite, simple and undirected. Write $A$ for adjacency, $J$ for the
all-ones matrix and $I$ for the identity. Vertex numbers start at zero. Bit $j$ of mask
$i$ records adjacency between $i$ and $j$.

## Matrix and spectral certificates

Let $n,d,\lambda,\mu$ denote order, degree and the common-neighbor counts on adjacent
and nonadjacent pairs. Counting length-two walks gives

$$
A^2 = u A + v I + \mu J, \qquad
u = \lambda - \mu, \quad v = d - \mu.
$$

Each `srg-graph` row gives $n,d$ and all $n$ masks. The verifiers reconstruct and
compare the graph, then check symmetry, diagonal, degree and the equation at every
ordered pair. They multiply once more to verify the annihilator $(x-d)(x^2-ux-v)$ and
compute the four traces from $I$ through $A^3$.

The all-ones vector has eigenvalue $d$. On its orthogonal complement the two possible
eigenvalues are $(u \pm \sqrt{\Delta})/2$ with $\Delta=u^2+4v$. Symmetry gives a real
eigenbasis. In every example $d^2-ud-v=\mu n>0$, so the principal eigenvalue is simple.
Trace zero and the dimension fix the remaining multiplicities by

$$
m_+ + m_- = n-1, \qquad
\sqrt{\Delta}(m_+-m_-) = -2d-u(n-1).
$$

Python divides by the exact square root or checks cancellation for an irrational root. C
enumerates integral counts, checks the squared equation and matches signs. Both
multiplicities are positive on the five graphs below, so each cubic is minimal. An
`srg-proof` row records $n,d,\lambda,\mu$, edge count, number of matrix entries,
$u,\Delta,m_+,m_-$, the four traces and the cubic coefficients in ascending power order.

| Graph | $(n,d,\lambda,\mu)$ | Edges | $(m_+,m_-)$ | Traces |
| --- | --- | --- | --- | --- |
| Cycle | $(5,2,0,1)$ | 5 | $(2,2)$ | $(5,0,10,0)$ |
| Petersen | $(10,3,0,1)$ | 15 | $(5,4)$ | $(10,0,30,0)$ |
| Hoffman–Singleton | $(50,7,0,1)$ | 175 | $(28,21)$ | $(50,0,350,0)$ |
| Clebsch | $(16,5,0,2)$ | 40 | $(10,5)$ | $(16,0,80,0)$ |
| Schläfli | $(27,16,10,8)$ | 216 | $(6,20)$ | $(27,0,432,4320)$ |

### Constructions

- The first graph is the cycle on $0,1,2,3,4$.
- In the Hoffman–Singleton graph use $P_{i,j}=5i+j$ and $Q_{k,l}=25+5k+l$, where all
  subscripts range from zero through four. Inside each fixed first index take steps of
  one in $P$ and two in $Q$ modulo five. Join $P_{i,j}$ to $Q_{k,ik+j}$ modulo five. The
  Petersen graph uses just the first cycle and first star, with the latter numbered from
  five.
- Clebsch vertices are even subsets of five points. Four bits specify the first four
  points and parity determines the fifth. Adjacency means symmetric difference of size
  four.
- For Schläfli, take two cliques $A_i$ and $B_i$ of size six, with matching $A_i B_i$.
  Add a vertex for each two-element subset of the six indices. Join it to vertices of
  both cliques whose index lies outside the subset. Two different subsets are adjacent
  when they intersect. C constructs the same masks by orthogonality in the diagonal form
  $(1,-1,-1,-1,-1,-1,-1)$ on coordinates $H,E_0,\ldots,E_5$. The corresponding vectors
  are $E_i$, $2H-\sum_{j\ne i} E_j$ and $H-E_i-E_j$.

For Hoffman–Singleton this gives the spectrum $7^1,2^{28},(-3)^{21}$ with minimal
polynomial $(x-7)(x-2)(x+3)$. In all three Moore examples an adjacent pair has no common
neighbor and a nonadjacent pair has exactly one. Thus there are no triangles or
four-cycles, every pair has distance at most two and there are nonedges. The verifiers
exhibit the cycle on vertices zero through four, giving girth five.

For Petersen and Hoffman–Singleton the `srg-flip` rows give the order, endpoints, new
adjacency bit, number of failed matrix entries and a triangle's third vertex or $-1$.
Adding the edge $0,2$ makes the triangle $0,1,2$ and breaks 16 and 32 entries
respectively. Deleting $0,1$ breaks 12 and 28 entries respectively. Edge deletion alone
cannot create any cycle.

## Why the Moore degree list is finite

A graph of maximum degree $d$ and diameter two has at most $1+d+d(d-1)=d^2+1$ vertices
by counting paths from any root. At equality, every root has degree $d$ and every
available second step reaches a distinct nonneighbor. Hence $\lambda=0$, $\mu=1$ and
$A^2+A-(d-1)I=J$. The spectral equations reduce to

$$
m_\pm = \frac{1}{2}\left(d^2 \pm \frac{d(d-2)}{\sqrt{4d-3}}\right).
$$

For positive degree the numerator vanishes only at $d=2$, accounting for the cycle with
two equal multiplicities. Otherwise $s=\sqrt{4d-3}$ is rational as a ratio of integers.
Its square is integral, so writing it in lowest terms gives denominator one. Then $s$
divides $d(d-2)$ and the polynomial identity

$$
16d(d-2) - (4d-3)(4d-5) = -15
$$

forces $s$ to divide 15. The `moore-identity` row contains the coefficients of $4d-3$,
$d(d-2)$, the multiplier 16 and the constant remainder padded through degree two. Python
multiplies polynomials and C checks three distinct evaluations of an identity of degree
at most two.

The `moore-divisors` row enumerates every positive divisor $1,3,5,15$ of 15. Recovering
$d=(s^2+3)/4$ gives $1,3,7,57$. Each `moore-degree` row checks $d,n,4d-3,m_+,m_-$.
Degree one corresponds to $K_2$ of diameter one. The candidates for diameter two are
$2,3,7,57$. The degree-57 row certifies only spectral feasibility at order 3250 with
counts 1729 and 1520. It supplies no graph.

## Friendship graphs

Assume $n\ge 3$ and each distinct pair has exactly one common neighbor. Every
neighborhood induces a perfect matching, since each neighbor has exactly one neighbor
within that neighborhood. In particular all degrees are even. If there is a universal
vertex, its neighborhood consists of the remaining vertices and their matching, giving a
windmill of triangles and odd order. Conversely, the hub and an outer vertex share that
vertex's partner, and any two outer vertices share only the hub.

For the diagonal degree matrix $D$ the equation is $A^2=J+D-I$. Commuting with $A$ gives

$$
(1-A_{ij})(d_i-d_j)=0.
$$

Thus nonneighbors have equal degrees. In a nonregular graph the complement must be
disconnected. Different components of the complement have all possible edges between
them in the graph. If every component had at least two vertices, two vertices in one
component would have at least two common neighbors in another. Consequently some
component is a singleton, giving a universal vertex.

In the regular case $A^2=J+(d-1)I$ and row sums give $n=d^2-d+1$. Connectivity and even
degree imply $d\ge 2$. On the orthogonal complement of the all-ones vector the
eigenvalues are $\pm\sqrt{d-1}$. Trace zero gives $(m_- - m_+)\sqrt{d-1}=d$, so $d-1$
divides $d^2$. But

$$
d^2 - (d-1)(d+1)=1.
$$

This forces $d=2$ and $n=3$, giving $K_3$. In particular the Moore discriminant $4d-3$
plays no role here.

The `friendship-identity` row records coefficients of the order, radicand, division
remainder and degree commutator for adjacency bits zero and one. Both verifiers check
the row-sum and remainder polynomials and both degree coefficients for each adjacency
bit. The `windmill` rows record order, number of triangles, edge count and adjacency
masks. They test the matching parity and full matrix equation on eight examples. The
argument for every order uses the commutator, component argument and divisibility
identity above. No search cutoff on the order is needed.
