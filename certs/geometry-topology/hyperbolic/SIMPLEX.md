# Certifying the simplex census

A diagram of rank $r$ has one node per facet in dimension $n=r-1$.
A missing edge has order 2. The integer 0 encodes infinite order, hence a
zero dihedral angle. Every other edge has order at least 3.
We count diagrams up to permutations of their nodes.

## Why deletions decide volume

Take the unit-normal Gram matrix $G$ with off-diagonal entries
$-\cos(\pi/m_{ij})$. Write $G=I-B$. The symmetric matrix $B$
is nonnegative and is irreducible for a connected diagram. Two consequences
of Perron–Frobenius are useful throughout.

* A connected singular positive semidefinite (PSD) block has corank one
  with a strictly positive null vector $u$. Adjoining a neighbor makes
  the form indefinite. On $(u,t)$ the new quadratic form is
  $2t b^\top u+t^2$ with $b^\top u<0$.
* In a connected diagram with every one-node deletion PSD, **every
  principal submatrix of size at most $r-2$ is positive definite**.
  Otherwise a singular connected component and one neighbor already give
  an indefinite proper submatrix. In particular, a singular deletion must
  itself be connected.

For an indefinite connected diagram with all deletions PSD, interlacing
allows only one negative eigenvalue. A nonzero kernel vector would let us
shift a negative vector to have a prescribed zero coordinate at a nonzero
entry of the kernel vector. That contradicts PSD of the corresponding
deletion. The resulting inertia is $(r-1,1,0)$. A disconnected indefinite
diagram retains an indefinite component upon deleting a vertex outside it.

A nondegenerate hyperbolic simplex has independent facet normals, since
its projective vertices and opposite facets form dual bases up to scale.
Sylvester's law of inertia therefore forces the Lorentzian signature.
Conversely, realize a Lorentzian $G$ by independent spacelike
vectors $e_i$ and intersect the half-spaces $\langle x,e_i\rangle\le0$.
A positive Perron vector $p$ of $B$ gives a timelike interior vector
$t=\sum p_i e_i$ since $Bp=\rho p$ with $\rho>1$. Call its sheet
future. The extreme rays of the linear cone have generators $w_i$ dual to
the normals with sign reversed. Thus

$$
\langle w_i,e_j\rangle=-\delta_{ij},\qquad
\langle w_i,t\rangle=-p_i,\qquad
\langle w_i,w_i\rangle=(G^{-1})_{ii}
  =\frac{\det G_{\widehat i}}{\det G}.
$$

The denominator is negative. A positive definite deletion gives a finite
vertex and an affine deletion gives an ideal vertex. With all deletions PSD
the projectivized cone is a simplex in the closed ball. Distinct future
causal rays have timelike positive combinations, so the only boundary
contacts are its ideal vertices. Move one such vertex to infinity in the
upper half-space. The incident facets become vertical planes. Their
Euclidean normals span dimension $n-1$ and have a positive dependence by
the affine Gram test. Their horospherical intersection is bounded, since
a recession direction would be orthogonal to every normal. Its cusp volume
is bounded by a constant times $\int_H^\infty y^{-n}\,dy$, finite for
$n\ge2$.

Conversely an indefinite deletion spans a subspace containing a timelike
vector, hence is nondegenerate of index one. The opposite generator is
spacelike. Perturb it toward $t$ to obtain a spacelike vector satisfying
all inequalities strictly. A segment from there to $t$ crosses the light
cone strictly inside the inequalities. This gives an open ideal patch and
infinite volume, as seen by integrating $y^{-n}$ down to zero over a
small horizontal ball. This also explains why a **timelike** feasible
vector by itself is insufficient evidence for infinite volume.

## What was enumerated

For triangles the entire family has an angle-sum description. Orders
$p,q,s$ give a hyperbolic triangle exactly when
$1/p+1/q+1/s<1$, with $1/\infty=0$. Compactness means all three
orders are finite. The function `triangle` uses this rule for arbitrary
integer orders. There are infinitely many such triangles. The finite
matrix census in dimension two uses precisely
$\{2,3,4,5,6,\infty\}$.

In rank at least four the same alphabet suffices for **all** finite-volume
Coxeter simplices. Any edge lies next to another edge by connectivity.
If the first has cosine $c>\sqrt{3}/2$, the second has cosine at least
$1/2$. The vector $(c,1,1/2)$ on this three-node path gives quadratic
form at most $1-c^2-1/4<0$, even when there is an extra edge. This
excludes all orders above 6 and infinity by the proper-submatrix test.

Both implementations start at the one-node diagram. Every connected
diagram can lose one vertex while staying connected, for instance a leaf
of a spanning tree. In the desired diagrams the remainder is PSD. All
connected PSD diagrams must also be generated, since each can serve as
a parent at the next rank.

* **Python** appends one row and column to each parent. Each unfinished
  border forms a principal submatrix on a prefix of the parent plus the
  new node. Such a matrix must be PSD, and strictly positive definite if
  its size is at most $r-2$. The completed matrix receives an
  exact inertia test, followed by deletion tests for Lorentzian candidates.
  Repeated refinement partitions nodes by the sorted edge labels into
  each color class. Individualizing every possible
  node in a chosen tied class and taking the least resulting edge string
  gives permutation-invariant keys. Equal strings exhibit an isomorphism.
* **C** deletes the first vertex $v_0$ of a longest simple path for its
  existence argument. All neighbors of $v_0$ lie on the path, so the
  remainder is connected. No cycle on at most $r-2$ vertices is possible,
  since the all-ones vector there gives nonpositive quadratic form. If
  $r\ge5$ and the endpoint has neighbors at positions $1<i<j$ as well
  as position 1, the cycle ending at $v_i$ forces $i\ge r-2$. Then
  $v_{r-2}$ and $v_{r-1}$ form a forbidden triangle with $v_0$. Trying every
  attachment by one or two edges suffices from rank five on. Lower ranks
  try all degrees. Deletion components must match earlier PSD entries,
  whose inertia was evaluated exactly. Incident label counts prune a
  recursive search that verifies a full label-preserving bijection.
  Every surviving new class receives its own inertia test. Storage
  exhaustion fails the check.

Removal and extension prove completeness inductively. The following counts
come from the two searches. The first two numeric columns count connected
parents at the indicated rank. In the last two, compact means Lannér and
cusped means quasi-Lannér.

| Rank | Spherical | Affine | Compact | Cusped |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 4 | 1 | 0 | 0 |
| 3 | 3 | 3 | 24 | 20 |
| 4 | 5 | 3 | 9 | 23 |
| 5 | 3 | 5 | 5 | 9 |
| 6 | 4 | 4 | 0 | 12 |
| 7 | 4 | 5 | 0 | 3 |
| 8 | 4 | 5 | 0 | 4 |
| 9 | 3 | 5 | 0 | 4 |
| 10 | 3 | 4 | 0 | 3 |
| 11 | 3 | 4 | 0 | 0 |

## Why all higher ranks are excluded

The zero at rank 11 alone would leave open a recurrence at larger rank.
Here is the remaining argument for $r\ge12$. A path in brackets lists
successive edge orders. A triple of arm lengths counts edges outward
from a central vertex, with all orders 3 unless stated otherwise.
A connected small obstruction with nonpositive form on a positive vector
is still an obstruction if we add edges or increase their orders.

1. The star with four leaves is affine, so the maximum degree is three.
   The star with three leaves and orders $(3,3,4)$ is affine, so every
   branch vertex has only edges of order 3. Both tests follow by
   eliminating the leaves and subtracting the sum of squared cosines
   from 1. The path $[6,3]$ is affine by the same test.
2. A cycle has length at least $r-1$. A spanning cycle has no chord,
   since a chord cuts off a cycle of length at most
   $\lfloor r/2\rfloor+1$. It is affine if all orders are 3, since twice
   its Gram matrix is the cycle Laplacian. A heavier edge yields at least
   the affine path $[3,4,3,3]$ around it. On a cycle of length $r-1$
   the remaining vertex has exactly one attachment. Two attachments would
   give a cycle of length at most $\lfloor(r-1)/2\rfloor+2$. The
   attachment and three edges in each direction exhibit the affine
   three-arm diagram $(1,3,3)$.
3. In a tree, cutting any edge gives two rooted components. Their depths
   sum to at least three, since otherwise binary branching bounds their
   total size by $1+7=8$. Every nonpendant edge therefore lies inside a
   five-node path with at least one more edge on each side. Order 4 or
   higher there contains the obstruction $[3,4,3,3]$ up to reversal or
   increased labels. Any pendant edge of order at least 5 yields at least
   $[5,3,3,3]$, which is indefinite. Thus only pendant edges of order 4
   can differ from 3.
4. Suppose two nearest branch vertices are distance $d$ apart. Their
   connecting path and the two other neighbors at each end give an affine
   diagram of size $d+5$. A positive null vector takes value 2 along the
   path and 1 on the four leaves. Therefore $d+5\ge r-1$. Equality to
   $r$ gives an affine whole tree. With one extra vertex, $d\ge6$.
   Attaching it on the connecting path either raises the degree to four
   or gives a closer pair of branch vertices. Attaching it at one of the
   leaves gives at least the affine obstruction $(1,2,5)$.
5. With a single branch, sort the three arm lengths increasingly. The
   affine obstructions $(2,2,2)$, $(1,3,3)$ and $(1,2,5)$ leave only
   $(1,1,c)$ at these ranks. For an order-3 arm of length $a$, eliminating
   the arm subtracts $a/(2(a+1))$ from the central diagonal. This follows
   from the path determinant $D_k=(k+1)/2^k$ on $k$ vertices, by
   $D_k=D_{k-1}-D_{k-2}/4$ with $D_0=D_1=1$. Hence the central pivot
   for three simple arms is
   $(\sum_a 1/(a+1)-1)/2$. It vanishes for all three obstructions and
   is positive for $(1,1,c)$. A terminal 4 on the long arm changes its
   contribution to $1/2$, giving an affine tree. Indeed a path of
   $k\ge2$ nodes ending in a single 4 has determinant $2^{1-k}$
   by the same recurrence with final coefficient $1/2$.
6. With no branch the tree is a path. The same determinants give positive
   definiteness with zero or one terminal 4. Two terminal 4s give zero
   final pivot and all previous pivots positive.

Both verifiers also check the small obstructions by inertia. For the two
five-node paths an independent calculation uses the recurrence
$D_j=D_{j-1}-\cos^2(\pi/m_{j-1})D_{j-2}$, with $m_i$ the order on
edge $i$. The last four leading determinants of $[3,4,3,3]$ are
$3/4,1/4,1/16,0$. Those of $[5,3,3,3]$ are
$(5-\sqrt5)/8,(3-\sqrt5)/8,(7-3\sqrt5)/32,(2-\sqrt5)/16$.
The first four nodes in this second path are positive definite, as are
the last four. Every interior deletion splits into subpaths of these.

These cases exclude every higher rank. Both bounds are attained. The path
$[5,3,3,3]$ has positive definite deletions and inertia $(4,1,0)$.
The diagram $(1,2,6)$ has ten nodes. Its central pivot is
$(1/2+1/3+1/7-1)/2=-1/84$, and shortening the longest arm by one
produces the affine $(1,2,5)$. Its other deletions are positive definite.
This gives a cusped simplex in dimension nine.

## Reflection words

In the basis of the normals the reflection is
$s_i x=x-2e_i\langle e_i,x\rangle$. This preserves the Gram form,
fixes the timelike directions perpendicular to $e_i$, and preserves
the future sheet. Its coefficients are algebraic integers since
$-2G_{ij}$ for distinct nodes is one of
$0,1,\sqrt{2},(1+\sqrt5)/2,\sqrt3,2$.
The integral structure here uses the simple-root basis with form $G$.

Python applies the words to every basis vector. C restricts the product
to the span of $e_i,e_j$, where putting $b=-2G_{ij}$ gives

$$
 P=\begin{pmatrix}b^2-1&-b\\b&-1\end{pmatrix}.
$$

For finite order this plane is positive definite and its orthogonal
complement is fixed pointwise. Checking the first return of the plane
matrix to the identity certifies the exact order on the whole space.
For infinite order, $P-I\ne0$ and $(P-I)^2=0$ on the invariant plane,
so $P^k=I+k(P-I)$ never returns for positive $k$. Discreteness and
the fundamental chamber follow from the reflection case of the Poincaré
polyhedron theorem applied to the realized Coxeter simplex. The matrix
word checks establish the local relations directly.
