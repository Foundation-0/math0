# A cut near one cycle

Let $g=2k+1\ge9$. Give the vertices of a finite simple graph of odd girth
at least $g$ positive weights of sum $W$, and charge an edge the product
of its endpoint weights. Suppose some cycle $C$ of length $g$ has the
following property. The vertices with fewer than two neighbors on $C$
have total weight at most $W/(2g)$. Then
$$
                    D_2\le W^2/g^2 .
$$
Equality requires a complete blow-up of $C_g$ with all class weights
equal. Such a graph attains equality by [sampling](Packing.md).

A sufficient condition is $\sum_{v\in C}d_v\ge(2-1/(2g))W$, where
$d_v$ denotes weighted degree. Indeed, a vertex sees at most two
cycle vertices, so each exception costs at least its weight in this
sum relative to $2W$. This criterion refers only to a single cycle.
It needs no minimum degree, minor restriction or global density bound.

## Cuts and projected paths

Scale to $W=g$ and let the exceptional mass be $E\le 1/2$.
Label the cycle $c_i$ modulo $g$. Use the classes in
[the placement argument](FractionalStability.md#place-the-exceptional-vertices).
The set $A_i$ consists of vertices seeing $c_{i-1}$ and $c_{i+1}$.
The $A_i$ partition the nonexceptional set $A$. Put a vertex in $J_i$
if it touches both $A_{i-1}$ and $A_{i+1}$, where touching means having
a neighbor there. The $J_i$ are disjoint, contain the corresponding
$A_i$, and admit edges only between consecutive classes. Every vertex
of $J_i$ has walks of length two to $c_{i-2},c_i,c_{i+2}$.
The remaining set $B$ has mass $b\le E$, and each of its vertices
touches at most one class of $A$.

Put $J=\bigcup_i J_i$. Each vertex touches at most two $J$-classes
and if two, their indices differ by two. Orient a pair of distinct
touched indices $i,j$ so their clockwise distance $d$ is odd. Through
the vertex and the two touched neighbors we can form a walk of length
six between any of $c_{i-2},c_i,c_{i+2}$ and any of $c_{j-2},c_j,c_{j+2}$.
For $d=1,3$ we can choose adjacent endpoints. For $5\le d\le g-4$
we can close along $d-4$ cycle edges. Both give short odd closed walks.
Only $d=g-2$ remains, and the step-two cycle has no triangle.

Use all $g$ cuts that alternate on the classes $J_i$ except at one
consecutive pair, called the seam. For each vertex of $B$ at finite
distance from $J$ we will choose a walk of length $\ell$ to a vertex
of $J_i$. Use the color of class $i$ toggled $\ell$ times, with the
same walk in all cuts. A vertex of $J_i$ uses index $i$ and $\ell=0$.
We always project a vertex touching $J$ to an adjacent vertex, giving
priority to a neighbor in $A$. Thus **all edges to $A$ from $B$ are
bichromatic**. For edges to $J\setminus A$ from $B$, the only possible
conflict is if the touched classes two apart are given different colors.
This occurs for just two seams. Their total cost across all cuts is
at most $2b(E-b)$.

For adjacent vertices with indices $i,j$ and lengths $\ell_x,\ell_y$
put $L=\ell_x+1+\ell_y$. Their edge is monochromatic in exactly $p$
cuts, where $p$ is the length of the arc from $i$ to $j$ of the same
parity as $L$ (allow lengths zero and $g$ for equal indices).
Indeed, the parity of the color change along this arc is reversed
precisely when it contains the seam. The complementary arc has length
$h=g-p$ of opposite parity to $L$.

Joining the two projected endpoints to $c_i,c_j$ and closing along
the complementary arc gives an odd closed walk of length $L+4+h$.
Thus $p\le L+4$. For $g\ge15$ and $L\le8$ we have even $p\le L$.
For $h\ge4$, project each endpoint two places inward on the arc, and
close using $h-4$ edges. For $h=0,2$ the two sets of reachable cycle
vertices intersect, and for $h=1,3$ they contain adjacent choices.
These would give odd closed walks of length $L+4$ or $L+5$ below $g$.

## Charging edges inside B

We claim that the walks can be chosen so that the sum of costs inside
$B$ over all $g$ seams is at most $15b^2/4$, strictly less if $b>0$.
For $g\le13$, choose shortest walks, coloring unreachable vertices
arbitrarily. Weighted Mantel gives an upper bound $gb^2/4$. Indeed,
in the induced graph on $B$ each edge has endpoint degrees summing
to at most $b$ by triangle-freeness. Multiplying by edge products
and summing gives $\sum w_v d_v^2\le b\,e$ for the internal edge cost
$e$. Cauchy–Schwarz yields $4e^2\le b^2 e$.

Suppose $g\ge15$. Repeatedly remove a ball in the graph induced on
the remaining vertices of $B$. At each step take a root of minimum
distance $r$ from $J$ in the **original graph**, allowing infinity.
Put $m=\min(r,k)$ and use a radius $a$ with $0\le a<m$, chosen below.
For finite $r$ fix a shortest path of the root to $J$ with the stated
priority when $r=1$. Each vertex of the ball at distance $t$ from
the root in the remaining graph uses the walk via that root, of length
$t+r$. For infinite $r$ simply use distance parity within the ball.
Internal edges are bichromatic, since an edge within a layer would
give an odd closed walk of length at most $2a+1<g$. When $r=1$ the
ball is a singleton, so vertices touching $J$ use the required rule.

For an edge from this ball to a still remaining vertex $y$, its number
of monochromatic occurrences is at most
$$
   q_a=\begin{cases}
     3m+2 & m\le2,\ a=0,\\
     3(m+a+2) & \text{otherwise}.
   \end{cases}
$$
If $r\ge k$ use $g\le3m$. Otherwise the original distance of $y$ to
$J$ is at most $r+a+1$. Its later root therefore has distance
$r'\le r+a+1$, so $\ell_y\le 2r'-1$. Consequently
$L\le r+a+1+2(r+a+1)-1=3(m+a)+2$. Apply $p\le L+4$ or,
if $m\le2$ and $a=0$, apply $p\le L$.

Write $M$ for the remaining mass before removing the ball, $l_i$ for
the mass of layer $i$ and $S_a=\sum_{i=0}^a l_i$. The boundary has
cost at most $S_a l_{a+1}$. Put $T_a=2M-S_a$. There is a radius $a<m$
such that
$$
                 4q_a l_{a+1}<15T_a .
$$
Otherwise $T_{a+1}\le(1-15/(4q_a))T_a$ at each step. For $m=1,2$
the respective products $1-15/20$ and $(1-15/32)(1-15/60)$ are
less than $1/2$, contradicting $M\le T_m\le T_0\le2M$.
For $m\ge3$ use AM–GM on four copies of $1-5x/4$ and one copy of
one, with $x=1/(m+a+2)$. This gives
$$
       T_{a+1}^4(m+a+2)^5\le T_a^4(m+a+1)^5 .
$$
Telescoping forces $(2m+1)^5\le16(m+1)^5$, impossible since
$(2m+1)/(m+1)\ge7/4$. [Lean](CycleCore.lean) proves the radius lemma
for integral masses. The written argument applies to all real masses.

The cost of the boundary over all cuts is now strictly less than
$(15/4)(M^2-(M-S_a)^2)$. Summing as the mass decreases proves the claim.

## Choose the seam

Let $R_i$ be the cost incident to $B$ for seam $(i,i+1)$, and $u_i$
the mass of $J_i$. We have
$$
 \sum_i R_i\le 15b^2/4+2b(E-b)\le 15b/8,\qquad
 R_i\le b(E-b)+b^2/2\le1/8.
$$
The second estimate counts all possible pairs. Were every cut to cost
at least one, we would have
$$
 \sqrt{u_i u_{i+1}}\ge\sqrt{1-R_i}
 =1-\frac{R_i}{1+\sqrt{1-R_i}}\ge1-\frac{40}{77}R_i .
$$
Consequently
$$
     g-b=\sum_i u_i\ \ge\ \sum_i\sqrt{u_i u_{i+1}}
         \ \ge\ g-\frac{75}{77}b.
$$
Thus $b=0$ and equality holds in AM–GM. All $u_i=1$ and each join must
be complete. Conversely on this blow-up the cuts cost exactly one.
Scaling back proves the result.

## Linear edit stability

For unit weights put $\delta=1-g^2 D_2/N^2$. Under the same single-cycle
hypothesis the graph can be made a complete balanced blow-up of $C_g$
(class sizes differing by at most one) in at most $215\delta N^2$ edge
changes. It suffices to consider $\delta\le1/100$ as otherwise changing
all pairs would already cost less. Keep total mass $g$, so each vertex
now has weight $g/N$ and each seam costs at least $1-\delta$.

Write $e_i$ for the actual cost of the join of $J_i$ and $J_{i+1}$,
$v_i=40(\delta+R_i)/77$, $V=\sum_i v_i$. Then
$$
 \sqrt{u_i u_{i+1}}\ge\sqrt{e_i}\ge\sqrt{1-\delta-R_i}\ge1-v_i,
$$
using $1+\sqrt{1-1/100-1/8}\ge77/40$. By summing as before,
$$
 b\le V\le(40g\delta+75b)/77,\qquad b\le V\le20g\delta .
$$
Delete the edges of $B$ to $J\setminus A$ and inside $B$, at cost at
most $b/2$. Place each vertex of $B$ in a class consecutive to the
one it touches in $A$, or freely if there is none. Let the resulting
class masses be $1+x_i$. Their consecutive products are at least $e_i$.
Write $y_i=x_i+x_{i+1}+2v_i\ge0$. Then $\sum y_i=2V$, and the alternating
sum of the $x_i+x_{i+1}$ around the odd cycle gives $|x_i|\le2V$.
The missing cost at join $i$ is at most
$$
 \left(\frac{2+x_i+x_{i+1}}2\right)^2-(1-v_i)^2
 \le y_i(g+2)/4.
$$
This follows by factoring the difference of squares, since the two
class masses sum to at most $g$. Thus the fraction of edits so far
in units of $N^2$ is at most $(b/2+(g+2)V/2)/g^2\le 14\delta$.

As in the [integer rounding argument](FractionalStability.md#round-the-class-sizes),
we may balance by moving a fraction at most $\sum (x_i)_+/g\le V$
of the vertices. The old and new maximum relative degrees are at most
$(2+4V)/g$ and $4/g$ respectively. Counting only pairs touching a moved
vertex charges at most $(6+4V)\min(1,V)/g\le10V/g\le200\delta$.
This proves the stated edit estimate.

## A degree test without finding a cycle

For $g\ge9$ the same sharp cut bound and equality classification hold
if all but $W/g$ weight has degree at least
$(2/g-1/(2g^2))W$. Normalize to $W=1$, write $d_0=2/g-1/(2g^2)$
and let $X$ be the set of vertices of degree below $d_0$. Let $H$
be the graph on the remaining vertices.

If $H$ is bipartite, extend its proper coloring to $X$ independently
and uniformly. The expected cost is at most half the sum of
$w_v d_v$ on $X$, strictly below $d_0/(2g)=(1-1/(4g))/g^2$.
Otherwise take a shortest odd cycle in $H$ of length $g+s$. Every
vertex of $H$ has at most two neighbors there, by minimality in $H$.
Every vertex of $X$ has at most $(s+4)/2$ by the
[odd gap count](Harmonic.md#marking-one-cycle) in the whole graph.
Counting incidences with that cycle gives
$$
    (g+s)d_0\le 2+\frac{s}{2g},
    \qquad (3g-1)s\le g.
$$
Thus $s=0$. Its degree sum in the whole graph is at least
$2-1/(2g)$, so the single-cycle criterion applies.

In particular the degree test holds whenever
$$
     \sum_v w_v(2/g-d_v)_+^2\le \frac1{4g^5}.
$$
Indeed each vertex in $X$ contributes more than its weight times
$1/(4g^4)$. In the unweighted case this gives a larger neighborhood
than the [initial local lemma](Stability.md). Under the degree test,
$\max(215,2g)\delta N^2$ edits suffice. In the bipartite case this
uses $\delta>1/(4g)$ and the trivial bound of $N^2/2$ edits.
