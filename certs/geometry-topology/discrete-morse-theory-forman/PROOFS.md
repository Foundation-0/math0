# Proofs and certificate format

All five results below hold for finite non-empty simplicial complexes.
We use ordinary homology and omit the empty face. For the geometric
formulation see Robin Forman,
[A User's Guide to Discrete Morse Theory](https://www.mat.univie.ac.at/~slc/wpapers/s48forman.html),
especially the discussion of gradient paths and the Morse complex.
The arguments here use only the face order and integer chain operations.

## Boundary, ranks and Euler characteristic

Orient each simplex by its increasing vertex list. In positive degree
let $d$ delete each vertex in turn, awarding sign $(-1)^j$ to deletion
at position $j$ starting at zero. On vertices let $d=0$. Deleting
positions $i<j$ in the two possible orders gives signs $(-1)^{i+j-1}$
and $(-1)^{i+j}$. Thus every coefficient of $d^2$ vanishes in the
integers.

Write $f_p$ for the number of $p$-simplices and $r_p$ for the rank of
$d_p$ over a field, with $r_0=r_{\dim K+1}=0$. Since the image of
$d_{p+1}$ lies in the kernel of $d_p$, rank-nullity gives

$$
b_p=f_p-r_p-r_{p+1},\qquad
\sum_p(-1)^p b_p=\sum_p(-1)^p f_p=\chi(K).
$$

Each rank cancels between adjacent degrees. [Column elimination](morse.py)
uses the smallest occupied row as pivot, cancelling against a normalised
column or recording a new one. The pivot row strictly increases at
each cancellation. The stored columns have distinct leading positions
and span the processed columns, so their count is the rank. The two
calculations use exact fractions and residues modulo two respectively.

## Acyclic matching criterion

Match only covers in the face order, with at most one partner per
simplex. Direct matched covers upwards and all other covers downwards.
A directed cycle has equal numbers of up and down steps. Two consecutive
up steps are impossible, including across the join of the cycle.
Consequently it alternates in two dimensions and is exactly a non-trivial
closed $V$-path, up to the choice of starting cell.

For a discrete Morse function, a cover $a<b$ is exceptional when
$F(a)\ge F(b)$. By definition there is at most one exception above
and one below a given cell. They cannot occur together. If
$a<s<b$ and $F(a)\ge F(s)\ge F(b)$, the other intermediate face $t$
would have to satisfy both $F(t)>F(a)$ and $F(t)<F(b)$. Thus the
exceptions form a matching. Along its arrows the function never
increases and decreases strictly on downward steps. This excludes cycles.

Conversely, for an acyclic directed graph number the cells in a
topological order starting at zero. Give each cell the negative of its
position. This integer function decreases strictly along every arrow,
making exactly the matched covers exceptional. The matching condition
therefore gives both discrete Morse axioms. The verifier checks the
order on **every** cover. When the ordering procedure stalls, following
predecessors in the remainder until one repeats exhibits a cycle.

## Integral reduction to critical cells

Call an unmatched cell critical. For a matched pair $(a,b)$ put
$u=d_{ab}=\pm1$, using row then column indices. Define the degree-one
map $s$ by $s(a)=u^{-1}b$ and zero elsewhere. Let $J$ insert the
surviving generators and $Q$ discard the two paired coordinates.
One elementary reduction is

$$
i=(1-sd)J,\quad p=Q(1-ds),\quad
D=Q(d-dsd)J.
$$

In particular each surviving entry changes by
$D_{xy}=d_{xy}-d_{xb}u^{-1}d_{ay}$. The map $1-ds$ kills the
$a$-coordinate and $1-sd$ kills $b$. Using $s^2=d^2=0$ and $sds=s$
gives $ip=1-ds-sd$, $pi=1$ and $D=pdi$. The first identity commutes
with $d$, so $di=iD$, $pd=Dp$ and $D^2=0$.

All the chosen pivots remain units. To see this, stay in two consecutive
degrees. An untouched incidence is a direct downward step except at a
matched pivot. Eliminating a pair adds exactly the routes down to its
lower cell, up the matched cover and onwards from the upper cell.
The correction term above multiplies the two route weights and the
negative inverse pivot. By induction these routes use only already
eliminated pairs internally. They cannot repeat a vertex because the
graph is acyclic. No such detour can change another matched pivot, as
the detour followed by that pivot's upward arrow would be a directed
cycle. Eliminations in neighbouring degrees simply remove the affected
rows or columns. This proves the unit claim in any order.

With all pairs removed, the entry between critical generators is the
sum over alternating paths. A downward arc has its incidence sign and
an upward arc the negative inverse sign. [The generator](chains.py)
composes the reductions. If the maps accumulated so far are $I,P,H$,
the new maps are $Ii,pP,H+IsP$. [The verifier](records.py) checks

$$
dI=ID,\qquad Pd=DP,\qquad PI=1,\qquad IP+dH+Hd=1.
$$

These identities certify a chain homotopy equivalence over the integers,
which persists after changing coefficients. The verifier also propagates
unsigned path counts in topological order, checks the distinct listed
paths and their individual signs, and compares the signed sums with $D$.
This distinguishes cancellation of signs from absence of paths.

## Weak and strong Morse inequalities

Let $c_p$ count critical cells and $t_p$ be the rank of $D_p$ over any
field. The previous result and rank-nullity give $c_p-b_p=t_p+t_{p+1}$.
Both ranks are non-negative. Taking the alternating partial sum gives

$$
c_p\ge b_p,\qquad
\sum_{j=0}^p(-1)^{p-j}(c_j-b_j)=t_{p+1}\ge0.
$$

At the top dimension $t_{p+1}=0$, so the alternating critical count is
$\chi(K)$. The argument applies to every acyclic matching. Each stored
partial sum is checked against the corresponding reduced rank.

## Unique-path cancellation

Let $\beta$ and $\alpha$ be critical in degrees $p+1$ and $p$.
A directed path between them starts and ends downwards and has one
more down step than up steps. As up steps cannot be consecutive, it
alternates. Include a direct incidence as one path.

Reverse all arrows of such a path $P$. Every interior cell trades one
partner for another, the endpoints acquire partners and all other
pairs stay fixed. The number of pairs increases by one and exactly
$c_p,c_{p+1}$ decrease by one each.

If a cycle appears, it uses some reversed arcs. Between successive
runs of these arcs it follows an unchanged directed detour between
vertices of $P$. Any such detour must run forwards in the original
order on $P$, since a backwards detour would already have formed a
cycle. Substituting it in $P$ gives a second original path. Conversely,
a second path must leave $P$ and next rejoin it farther along. That
detour and the reversed intervening segment form a cycle. Thus the
flip preserves acyclicity precisely in the unique case.

On the [disc](certificates/cancellations.json) the three flips are

$$
012\to12\to123\to23,\qquad 13\to1\to01\to0,\qquad 02\to2.
$$

Here a string of digits denotes a simplex. Each new gradient has its
own topological order and integral contraction.

## Five counterexamples

1. **Opposite signs on the circle.** The critical edge $12$ reaches
   vertex $0$ via $1,01$ or via $2,02$. Their signs sum to zero.
   Reversing the first path leaves the cycle
   $0\to01\to1\to12\to2\to02\to0$.
   [Both reversals](certificates/circle_reversals.json) fail.
2. **Rational perfection on the projective plane.** The [two paths](certificates/projective_reversals.json)
   from triangle $012$ to edge $35$ both carry sign $-1$. The reduced
   integral complex has one generator in each degree from zero to two,
   with $D_2=-2$ and $D_1=0$. Hence $H_1=\mathbb Z/2\mathbb Z$ and
   $H_2=0$ integrally. Over $\mathbb Q$ the Betti vector is $(1,0,0)$.
   Modulo two both maps vanish and the vector is $(1,1,1)$. Homology
   is invariant under triangulation, so the weak bounds over this latter
   field force $c_1,c_2\ge1$ for every simplicial discrete Morse function
   on the projective plane.
3. **A unit with three paths.** On the [dunce hat](certificates/dunce_reversals.json)
   the top boundary has coefficient $1+1-1=1$. Algebraic elimination
   is possible. Each of the three single-path flips produces a cycle.
   In fact, every edge has at least two incident triangles. If every
   triangle had a partner, each would have an incoming two-step route
   from a different triangle through its partner. Following these routes
   backwards in a finite set would force a cycle.
4. **Local pairing without a gradient.** Pair vertex $j$ of the
   [square loop](certificates/cyclic.json) with edge $\{j,j+1\}$
   modulo four. Every cell occurs once. The directed cycle uses all
   eight cells. The putative critical chain complex is zero, but the
   circle has Betti vector $(1,1)$.
5. **Loss of rank in binary32.** In the [filled triangle](certificates/binary32.json)
   use the integral bases recorded as columns of $U,V$ in degrees
   zero and one. The verifier checks their determinants have absolute
   value one, $d_1 V=U d'_1$ and $d_2=V d'_2$. The new boundaries are

$$
d'_1=\begin{pmatrix}8193&8192&0\\8192&8191&0\\0&0&0\end{pmatrix},
\qquad d'_2=(0,0,1)^\mathsf T.
$$

All entries are exactly representable. The leading determinant is $-1$.
Eliminating below the largest first-column pivot leaves the second pivot
$-1/8193$. In binary32 the multiplier $8192/8193$ rounds to $8191/8192$,
since their difference $1/(8192\cdot8193)$ is less than half the spacing
$2^{-24}$ in this binade. Multiplication by $8192$ gives exactly $8191$.
The first product rounds to $8192$, so the entire residual row vanishes.

[The emulator](rounding.py) rounds each division, multiplication and
subtraction separately to nearest with ties to even, using exact
fractions. The ranks fall from $(2,1)$ to $(1,1)$ and the inferred
Betti vector rises from $(1,0,0)$ to $(2,1,0)$. Three elementary
collapses certify critical counts $(1,0,0)$. The inferred vector
violates the weak bounds in degrees zero and one. Its Euler sum is
still one, as it must be for any ranks used consistently in both
neighbouring degrees.

## Reading and reproducing the records

In each field record, `cells` lists all non-empty simplices by dimension
then lexicographically. Indices start at zero. Each `pairs` entry is
lower then upper. A `paths` entry is a cell sequence and its orientation
sign. The five matrices `boundary`, `reduced`, `inclusion`, `projection`
and `homotopy` use triples `[row, column, coefficient]` with implicit
zeros and the same indices throughout. Homology vectors start at
degree zero and `slack` contains the strong partial sums.

[The census](census.py) fixes every vertex of each labelled vertex
set of size one to four. It considers higher simplices in increasing
dimension, allowing inclusion exactly when all facets are present.
For each complex, its highest remaining cell is left critical or
matched with one available facet. Removing the chosen cells gives
disjoint exhaustive branches. For each gradient the verifier constructs
the integral contraction, checks its identities and compares its
boundary with the signed paths. Each path flip is looked up in the
complete classification of that complex. The counts in
[the census record](certificates/census.json) are finite checks of
the general arguments above.
