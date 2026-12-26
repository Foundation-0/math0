# Linear stability for fractional covers and cuts pulled back from a target

Fix odd $g\ge5$. Let $G$ be a finite simple graph of order $N>0$.
Use either of the following deficits.

* If $G$ has odd girth at least $g$, take
  $\varepsilon=1-g^2\tau^*(G)/N^2$, where $\tau^*$ is the minimum
  fractional odd-cycle edge cover with unit costs.
* If $G$ maps homomorphically to a finite simple graph $H$ of odd girth
  at least $g$ with no odd $K_5$ signed minor (all edges signed odd),
  take $\varepsilon=1-g^2D_2(G)/N^2$, where $D_2$ is the minimum number
  of monochromatic edges in a two-coloring.

Both deficits are nonnegative by the [fractional bound](Harmonic.md)
and [its cut consequence](Packing.md). In either case, the number of
unordered edge insertions and deletions needed to obtain a complete
$C_g$ blow-up on the same vertices, with class sizes differing by at
most one and empty classes allowed, satisfies
$$
  \mathrm{ed}(G)\le 2g^2\varepsilon N^2 .
$$
For $\varepsilon\le1/(4g^2)$ we get the stronger estimate
$$
  \mathrm{ed}(G)\le
  \begin{cases}
    5\varepsilon N^2 & g\ge7,\\
    44\varepsilon N^2 & g=5.
  \end{cases}
$$
The proof before rounding also gives a weighted statement below.
The second case uses integrality only on the target. It does not require
integrality of the covering polyhedron of $G$.

**An integral consequence without a minor hypothesis.** For $g\ge7$,
if the first deficit is at most $1/(4g^2)$, then
$$
     D_2(G)\le N^2/g^2,\qquad
     \mathrm{ed}(G)\le 5\big(1-g^2D_2(G)/N^2\big)N^2 .
$$
Thus any counterexample to the sharp cut bound at these odd girths
must have fractional optimum strictly below
$(1-1/(4g^2))N^2/g^2$. For the cut bound itself in a graph of odd
girth at least $g$, it suffices to find a $g$-cycle on which all but
at most $N/(2g^2)$ vertices have two neighbors.

At $g=5$ a known density theorem already implies the integral bound
throughout this near-equality range. In fact $z_e=1/5$ for every edge
is a feasible fractional cover, so $|E|\ge5\tau^*$. If
$\varepsilon\le1/100$, then $|E|\ge0.198N^2>0.3197\binom N2$.
Apply [Balogh, Clemen and Lidický, Theorem 2(b)](https://arxiv.org/pdf/2103.14179#page=2)
to a sufficiently large uniform blow-up, and sample representatives to
pass the bound back to the original graph. This gives $D_2\le N^2/25$.
Our $g=5$ edit estimate in the fractional case still uses the fractional
deficit.

## A uniform gap for longer cycles

Normalize vertex weights to sum to one. In any graph of odd girth at
least $g$, every odd cycle $C$ of length $L>g$ satisfies
$$
   2\sum_{v\in C}1/d_v\ \ge\ g^2+4/9,
   \qquad d_v=\sum_{u\sim v}w_u .
   \tag{1}
$$
Zero degrees give an infinite left side. We record the slack in the
[marking proof](Harmonic.md), using its notation. Each admissible $p$
gives a lower bound $(\sum_v\sqrt{p_v})^2$ by Cauchy–Schwarz.

* For the constant vector with $s=L-g>0$, the excess over $g^2$ is
  $s(8g+4s-g^2)/(s+4)$. When nonnegative this is at least $7/3$,
  since $s\ge2$ is even and the parenthesis is $7$ modulo eight.
* In the case of at least three odd neighbor gaps, $g\ge9$ and
  $\sqrt6(g-3)/2+\sqrt3-g>2/33$ by $\sqrt6>22/9$ and
  $\sqrt3>19/11$. Squaring gives excess greater than one.
* For $h\ge g$ use the mark indicator. If $h>g$ its square-root sum
  already suffices. For $h=g$ apply Cauchy–Schwarz on the marks alone,
  then add at least two to the left side of (1) for an unmarked vertex
  because $d_v\le1$.
* For $h=g-1$, the squared bound exceeds $h^2+4(r+1)\ge g^2+3$
  since $r\ge h/2$. For $h=g-2$, the excess is
  $4(s-g+5)+16/s\ge8$ since $s\ge g-3$.
* For odd $t=g-h\ge7$ or even $t\ge12$, the excess in the
  square-root sum is $\sqrt6 J-t>2/9$ by $\sqrt6>22/9$ and
  $J=\lfloor(t-1)/2\rfloor$. This suffices after squaring.
* In the six remaining rows of the table, for $s\ge20$ the squared
  bound exceeds $g^2+P(s)/(81s)$ by expanding with $B>g-D/9>0$
  and $g\le s-c$. The table gives $P(20)\ge720$, $P'(20)\ge36$
  and positive leading coefficient, so $P(s)\ge36s$.
  For $s\le20$ put $U=\sqrt{h^2+4R^2/s}$ and $V=h+D/9$.
  The table and $h\le s-c-t$ give
  $U^2-V^2\ge Q(s)/(81s)\ge1826/(81\cdot20)>1$.
  Since $g=V+22J/9$, adding $22J/9$ to both $U$ and $V$
  only increases this difference of squares. The square-root sum
  is at least $U+\sqrt6 J$.

## Find a cycle on the target

Allow arbitrary nonnegative weights of total one on $G$ and use edge
costs $w_u w_v$. Remove zero-weight vertices, which affect neither
optimum. Write $F$ for the weighted optimum in the chosen case and
$\varepsilon=1-g^2F$. For unit vertex weights normalized to $1/N$,
these are the deficits above. Assume $\varepsilon\le1/(4g^2)$.

In the fractional case take $H=G$ with the identity map. In the cut
case give each vertex of $H$ the mass of its inverse image and restrict
to positive support. In both cases
$$
      F\le\tau^*(H)\le1/g^2 .
$$
Indeed, a target cut pulls back with no greater cost, and in the cut
case [Guenin's theorem](Packing.md) identifies the target cut optimum
with its fractional optimum.

Some odd cycle $C$ of $H$ has
$$
   2\sum_{v\in C}1/d_v\le g^2/(1-\varepsilon).
$$
Otherwise, since there are finitely many cycles and $F>0$, the minimum
cycle sum of the untruncated harmonic edge lengths would exceed
$1/(1-\varepsilon)$. Dividing the lengths by this minimum would give
a feasible cover of cost below $F$. Here $H$ has an odd cycle because
$\tau^*(H)>0$, and every edge endpoint has positive degree on support.
As $g^2\varepsilon/(1-\varepsilon)\le1/(4-1/g^2)<4/9$, (1) forces
$|C|=g$.

By Cauchy–Schwarz, $\sum_{v\in C}d_v\ge2(1-\varepsilon)$.
Each target vertex sees at most two vertices of $C$, and two such
neighbors differ by two positions, by the odd-gap bound. Thus the
exceptional vertices seeing fewer than two have total mass
$E\le2\varepsilon$. Label $C$ by $c_i$ modulo $g$ and group the
remaining vertices into classes $A_i$ by their neighbors
$c_{i-1},c_{i+1}$. As in the [equality proof](Packing.md), edges
between these vertices run only between consecutive classes. In
particular each $c_i\in A_i$.

## Place the exceptional vertices

Suppose first that $g\ge7$. Say a target vertex touches class $i$
if it has a neighbor in $A_i$. Two distinct touched classes must differ
by two positions. Indeed, orient their indices $i,j$ so their clockwise
distance $d$ is odd. There are walks of length four through the vertex
and its two neighbors between any choices of $c_{i\pm1}$ and
$c_{j\pm1}$. If $d=1$, use the same signs and close by one cycle edge.
If $3\le d\le g-4$, use $c_{i+1},c_{j-1}$ and close along the
$d-2$ cycle edges. In both cases there would be an odd closed walk
shorter than $g$. Only $d=g-2$ remains. The step-two cycle has no
triangle, so at most two classes are touched.

Put each vertex touching both $A_{i-1}$ and $A_{i+1}$ into $J_i$.
This includes $A_i$ itself since $c_{i\pm1}\in A_{i\pm1}$. A vertex of
$J_i$ has walks of length two to each of $c_{i-2},c_i,c_{i+2}$.
Hence edges within the assigned set join consecutive classes only.
Indeed, for an edge violating this rule orient the class distance $d$
to be even, $0\le d\le g-3$. If $d=0,2,4$ the two lists of reachable
cycle vertices intersect, giving a closed walk of length five. For
$d\ge6$ use $c_{i+2}$ and $c_{i+d-2}$ and close along the $d-4$
cycle edges, giving an odd closed walk of length $d+1<g$.

Lift these classes to $G$. Let $B$ be the set of vertices whose images
are still unassigned, of mass $z\le E\le1/(2g^2)$. To bound the
integral optimum $D$ on the original weighted $G$, first alternate
colors on the lifted $J_i$ except at a cheapest join. Color each vertex
of $B$ opposite the original class its image touches, arbitrarily if
there is none. The only extra monochromatic edges can go from $B$ to
the inverse image of the exceptional set, at cost at most $zE$ including
edges inside $B$. If $p_i$ denotes the mass of the lifted $J_i$, then
$$
  F\le D\le\min_i p_i p_{i+1}+zE
  \le (1-z)^2/g^2+zE\le (1-z)/g^2.
$$
Indeed some $p_i+p_{i+1}\le 2(1-z)/g$, and $z+g^2E\le1$.
Any coloring supplies an integral cover, so $F\le D$ also holds
in the fractional case. This proves the integral bound and
$z\le1-g^2D\le\varepsilon$. For $g\ge7$ we may therefore use $F=D$
and reset $\varepsilon=1-g^2D$ for the rest of the proof. The bound
on $E$ remains $1/(2g^2)$ from the original hypothesis.

Now delete all edges from $B$ to the inverse image of the exceptional
set. Assign each vertex of $B$ to a class adjacent to the class its image
touches, or freely if none is touched. Every remaining edge runs between
consecutive classes. Let $e_i$ denote the remaining edge cost between
full classes $i,i+1$. Alternating on the full classes except at that
pair and restoring deleted edges gives
$e_i\ge F-zE\ge F-\varepsilon/(2g^2)$.

For $g=5$, lift the original $A_i$ and assign exceptional vertices
arbitrarily. Delete every edge incident to an exceptional vertex at
cost at most $E\le2\varepsilon$. To estimate $e_i$, alternate on
the original classes except at that pair and color the exceptional
vertices independently and uniformly. Each deleted edge contributes
half its cost in expectation. Therefore $e_i\ge F-\varepsilon$.

## Complete the joins

Write $a_i$ for the mass of each full class, including its assigned
exceptions. Set
$$
  \eta=
  \begin{cases}
   3\varepsilon/2 & g\ge7,\\
   26\varepsilon & g=5,
  \end{cases}
  \qquad
  b=\sqrt{1-\eta}/g,\qquad T=1-gb.
$$
The previous estimates give $a_i a_{i+1}\ge e_i\ge b^2$.
Put $x_i=a_i-b$ and $u_i=x_i+x_{i+1}$. By AM–GM, $u_i\ge0$.
We have $\sum_i x_i=T$ and $\sum_i u_i=2T$. Alternating around
the odd cycle gives
$$
  2x_i=\sum_{j=0}^{g-1}(-1)^j u_{i+j},
  \qquad |x_i|\le T,\qquad
  |a_i-1/g|\le(1+1/g)T.
$$
The cost of completing all consecutive joins is at most
$$
  \sum_i (a_i a_{i+1}-e_i)
  \le \sum_i\big((b+u_i/2)^2-b^2\big)
  \le 2bT+T^2\le T .
$$
Here $2b+T=2(1-T)/g+T\le1$. For $g\ge7$ we have
$\eta\le3\varepsilon/2$ and $\sqrt{1-\eta}\ge7/8$, so
$T=\eta/(1+\sqrt{1-\eta})\le4\varepsilon/5$. For $g=5$ we have
$\eta\le26/100$, so $\sqrt{1-\eta}\ge6/7$, $T\le14\varepsilon$
and $2b+T\le1/2$.

This already proves the **weighted conclusion** for
$\varepsilon\le1/(4g^2)$. With weights summing to one, the graph
can be edited to a complete blow-up of $C_g$ at cost at most
$\varepsilon/(2g^2)+T$ for $g\ge7$, or $2\varepsilon+T/2$ for $g=5$,
with class masses within $(1+1/g)T$ of $1/g$. This keeps vertex
weights intact. For total weight $W>0$, use $F$ equal to the optimum
divided by $W^2$, multiply edit costs by $W^2$ and masses by $W$.

## Round the class sizes

Return to the unweighted graph, measuring sizes in units of $N$ and
edge counts in units of $N^2$. Set
$P=\sum_i(a_i-1/g)_+$, where $z_+=\max(z,0)$. Since $x_i\le T$,
$$
 P\le (1-1/g)\sum_i(x_i)_+
   =\frac{1-1/g}{2}\left(T+\sum_i|x_i|\right)\le gT/2.
$$
Choose balanced integer target sizes, giving the larger sizes to the
largest classes. The fraction $M$ of vertices that must move is at most
$P$. Indeed it equals both total surplus and total deficit relative to
the targets. If all surplus classes have the larger target size, use
the surplus sum. Otherwise some class with the smaller target exceeds
it, so by integrality all classes with the larger target already meet
it. Use the deficit sum on the smaller targets. For $g\mid N$, $M=P$.

For $g\ge7$, the old complete blow-up has maximum relative degree
at most $2/g+2T$. The new one has maximum relative degree at most
$2\lceil N/g\rceil/N\le4/g$, since $N\ge g$ by the positive
target support on the cycle. Only edges incident to moved vertices
can change. The extra edit fraction is at most
$$
    (6/g+2T)M\le 5T
$$
using $M\le gT/2$ and $M\le1$. The total is at most
$\varepsilon/(2g^2)+6T\le5\varepsilon$. For $g=5$ simply count all
pairs touching a moved vertex, at most $M\le5T/2$ in normalized
units. The total is at most $2\varepsilon+3T\le44\varepsilon$.

Finally, if $\varepsilon>1/(4g^2)$, changing at most $N^2/2$ pairs
always suffices. This proves the global bound. The linear dependence
cannot be improved in either setting. Remove one edge from a balanced
complete blow-up with $N=gm$. Both optima fall by at most one since
the edge can be covered at unit cost, and alternating except at the
affected pair achieves $m^2-1$. The graph maps to $C_g$, and exactly
one edit restores the balanced blow-up.
