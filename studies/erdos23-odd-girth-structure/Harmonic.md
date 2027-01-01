# A sharp fractional odd-cycle cover for every odd girth

Let $g\ge5$ be odd. Let $G$ be a finite simple graph of odd girth at
least $g$, with vertex weights $w_v\ge0$, total $W>0$ and weighted
degrees $d_v=\sum_{u\sim v}w_u$.

**Harmonic degree inequality.** On **every** odd cycle $C$,
$$
\sum_{v\in C}\frac1{d_v}\ \ge\ \frac{g^2}{2W}.
$$
Take the left side to be infinite for a zero degree. The inequality is
strict if $|C|>g$.

**Fractional cover.** Set
$$
y_{uv}=\min\left\{1,\frac W{g^2}\left(\frac1{d_u}+\frac1{d_v}\right)\right\}
$$
on each edge. Then $\sum_{e\in C} y_e\ge1$ for every odd cycle, since
the sum before truncation is at least one. If any term is truncated,
it covers that cycle by itself. The cost satisfies
$$
\sum_{uv\in E} w_u w_v y_{uv}
 \le\frac W{g^2}\sum_{v:d_v>0}\frac{w_v}{d_v}\sum_{u\sim v}w_u
 \le \frac{W^2}{g^2}.
$$
Edges incident to a zero degree have zero cost. By
[Guenin's theorem](Packing.md), this gives the sharp cut bound for
graphs without an odd $K_5$ signed minor and their homomorphic preimages.
For general graphs this is a relaxation. An integral cover is a set of
edges to delete. Fractional charges need not specify such a set.

## Marking one cycle

Fix an odd cycle $C$ of length $L=g+s$. We will construct numbers
$p_v\in[0,1]$ supported on $C$ such that
$$
   \sum_v\sqrt{p_v}\ge g,\qquad
   \sum_{v\in N(u)}p_v\le2\quad(u\in V(G)).
   \tag{1}
$$
Then $\sum_{v\in C} p_v d_v\le2W$ by reversing the incidence count,
so Cauchy–Schwarz gives the harmonic degree inequality. We will obtain
a strict first inequality in (1) for $s>0$.

Number the vertices of $C$ clockwise modulo $L$. Every odd gap between
successive neighbors of one vertex $u$ has length at least $g-2$.
Closing through $u$ gives an odd closed walk, which contains an odd cycle.
Every even gap has length at least two. The number of odd gaps is odd
whenever there is a neighbor. Thus every vertex sees at most $q=(s+4)/2$
vertices on $C$. The constant choice $p=2/q$ on $C$ proves (1) if
$$
4L^2-g^2(s+4)=s(8g+4s-g^2)\ge0.
$$
For positive $s$ the factor in parentheses is odd, so this is strict.
We may assume $s>0$ and $8g+4s<g^2$. Hence $g\ge9$, and at $g=9$
only $L=11$ remains.

## Odd distances from a set of marks

For a set $M$ of marks on $C$, write $b(v)$ for the shortest
length of an odd walk in $G$ from any mark to $v$. This is finite
on $C$. Two vertices with a common neighbor have $b$-values
differing by at most two, by appending a two-edge walk.

Suppose the marks have at least three odd gaps between successive
marks and that $b(m)\ge T$ for every mark $m$. For every positive
odd $j<T$ there are at least six vertices of $C$ with $b=j$.
Indeed, on each odd gap, take vertices at offsets $1,3,\ldots$ from
its first endpoint up to the other endpoint. Their values start at
one and end at least $T$, changing by at most two. Starting from
the other end gives a disjoint list since the gap is odd. The vertices
found lie in the interiors of their gaps.

In the case of three or more odd neighbor gaps, use as marks all the
neighbors of that vertex on $C$. Every two marks can be joined by a
walk of length two, so $T=g-2$ works by odd girth. Give weight $1/6$
to exactly six vertices from each positive odd layer below $g-2$,
and $1/3$ to three of the marks. Give zero elsewhere. Every neighborhood
meets at most two layers, and one meeting a mark can meet only the last
chosen layer. The sum of square roots is $\sqrt6(g-3)/2+\sqrt3>g$
for $g\ge9$, proving (1) in this case.

## Choosing marks by traversing the cycle twice

Henceforth there is exactly one odd gap for every vertex with at least
three neighbors on $C$. The other gaps are positive and even, so all these
neighbors lie at even offsets along a common arc of even length at
most $L-g+2$. In particular every vertex has at most
$q=(L-g+4)/2$ neighbors on $C$.

Traverse the cyclic list of indices in steps of two. This visits each
index exactly once since $L$ is odd. Permit an ordinary step or a
forward jump between any two neighbors of the same $u$ in their order
on its common arc just described. Thus each move advances an even
number of original edges, at least two and at most $L-g+2$.

Choose a shortest sequence of moves going once around this list,
allowing any starting position. Equivalently, the advances sum to
$2L$. Mark the starting index of each move and let $h$ be the
number of marks. Since each advance is less than $L$, $h\ge3$.
The marks are distinct since every advance is positive.
Every $u$ sees at most two marks. Otherwise the first and last of
three marked neighbors along its arc could be joined in a single move,
saving at least one move. Here the sequence can be rotated to start at
the first of these marks.

## Two traversals of the original cycle

Realize each advance by a walk of length two in $G$, following $C$
for an advance of two and using the common neighbor for a longer one.
The resulting closed walk has length $2h$. All marked indices occur
at even times. If three consecutive original indices are marked, the
first and third are consecutive in the step-two list, so their middle
vertex also occurs at an odd time. Splitting there gives two odd closed
walks, hence $h\ge g$.

Let $d$ be the minimum odd gap between successive marks in the
original clockwise order. Such a gap exists since $L$ is odd.
Closing each part of the realized walk between these two marked
vertices by that same gap gives two odd closed walks of total length
$2h+2d$. Consequently $h\ge g-d$.

There must be at least three odd gaps between marks. Indeed, if there
were just one, start immediately after it. All marks would lie at even
offsets from the start along the first original traversal. As the
advances are even, none could appear in the second traversal, requiring
a final advance longer than $L$. This contradicts the move bound.
If $d\ge3$, summing the gaps now gives
$$
      L\ge 2h+3(d-2)\ge2g+d-6\ge2g-3,
$$
so this case requires $g\ge11$. In particular, if $h\le g-2$
then $d\ge2$, hence $d\ge3$, $L\ge2g-3$, and $g\ge11$.

## Recovering the last unit

If $h\ge g$ take $p$ to be the mark indicator. For $h=g<L$, mixing
this indicator with a fraction $\lambda>0$ of the constant $2/q$
on $C$ makes the sum strictly larger than $g$ for sufficiently small
$\lambda$, since the gain is of order $\sqrt\lambda$ and the loss at
most $h\lambda$. Suppose
$h=g-1$. Then there are no three consecutive marks and
$3h\le2L$ by counting triples. Set $r=L-h\ge h/2\ge3$
and $a=(q-2)/2=(r-1)/4>0$.
For $0\le z\le1/\sqrt{a+1}$, give marked vertices weight
$1-a z^2$ and other cycle vertices weight $z^2$.
These are convex combinations of the mark indicator and the constant
$2/q$ on the cycle, so the neighborhood bounds in (1) hold.

Choose $z=r/\sqrt{a^2h^2+a r^2}$. This is admissible since
$r\le a h$ by $r\ge3$ and $h\ge6$. Then
$$
   \sum_v\sqrt{p_v}
      =h\sqrt{1-a z^2}+r z
      =\sqrt{h^2+4r^2/(r-1)}>g,
$$
where $4r^2/(r-1)>4(r+1)>2h+1$. This proves (1).

## Longer cycles

It remains to consider $t=g-h\ge2$. Write $s=L-g\ge g-3$ and
$r=L-h=s+t$. If $t=2$, apply exactly the same mixing calculation
with $a=(q-2)/2=s/4$. This time $r=s+2\le ah$, and
$$
 h^2+r^2/a=(g-2)^2+4(s+2)^2/s>g^2
$$
by $s\ge g-3$. Thus (1) holds.

Suppose $t\ge3$. Any odd walk between marks, combined separately with
the two even parts of the realized walk between them, gives two odd
closed walks. Their combined length is at least $2g$, so the odd
walk has length at least $t$. This includes coincident endpoints.
Moreover, if its length is exactly $t$, then both even parts must
have length $h$. Thus for each fixed starting mark there is at most
one possible ending mark for such a walk, the one halfway around the
realized walk.

Apply the layer observation with $T=t$. Keep weight one on each mark,
and assign $1/6$ to six vertices in each positive odd layer
$j\le t-2$, zero elsewhere. Call this vector $p^0$.
A vertex seeing both a mark and a chosen layer vertex gets an odd
walk between marks of length $j+2$ by going through that vertex
from the layer vertex to the mark. Hence $j=t-2$ and there is at
most one marked neighbor, by fixing a shortest odd walk to the chosen
layer vertex and using the uniqueness just proved. Such a neighborhood
receives weight at most two. Neighborhoods without both types satisfy
the same bound by the marking and layer properties separately.

Let $J=\lfloor(t-1)/2\rfloor$. The sum of square roots is
$B=h+\sqrt6 J$.
This exceeds $g$ for odd $t\ge7$ and even $t\ge12$.
In the remaining six cases put
$$
e=t-2J-1,\qquad c=2J-5+4e,\qquad r=6J-t,\qquad R=s-r,\qquad D=9t-22J.
$$
The minimum odd gap satisfies $d\ge t+e$, so $L\ge2h+3(d-2)$ yields
$s\ge g+c$. There are $R$ unused vertices. Use $\sqrt6>22/9$.

Mix $p^0$ with the constant $2/q$ on $C$, giving that constant
coefficient $qz^2/2$ for $0\le z\le\sqrt{2/q}$.
The mixture equals $z^2$ on unused vertices and is at least
$(1-s z^2/4)p^0$ elsewhere since $p^0\le1$. As before, for any
$A>0$ with $R\le As/4$, the maximum of
$A\sqrt{1-s z^2/4}+Rz$ in this range is $\sqrt{A^2+4R^2/s}$.

* If $s\ge20$, then $R\le s\le Bs/4$.
  The interpolated bound $\sqrt{B^2+4R^2/s}$ exceeds $g$, since
  $B>g-D/9$, $g\le s-c$ and
  $P(s)=324(s-r)^2-Ds(18(s-c)-D)>0$.
* If $s\le20$, each chosen layer entry stays at least $1/6$ during mixing,
  because $2/q\ge1/6$. Hence we can keep the contribution $\sqrt6 J$
  and optimize only the marks and unused positions. Here $R\le hs/4$,
  since $h\ge5$ for $t\le6$, and otherwise $h\ge3$ and $R\le s/2$.
  We get $\sqrt6 J+\sqrt{h^2+4R^2/s}>g$, using
  $h\le s-c-t$ and $Q(s)=324(s-r)^2-Ds(18(s-c-t)+D)>0$.

Both quadratics have positive leading coefficient $324-18D$.
The table gives the value and derivative at the lower endpoint for each,
proving the required signs. [Exact integer checks](check_harmonic.py)
recompute all entries.

| $t$ | $J$ | $c$ | $r$ | $D$ | $P(20)$ | $P'(20)$ | $Q(11+c)$ | $Q'(11+c)$ |
|---|---|---|---|---|---|---|---|---|
| 3 | 1 | -3 | 3 | 5 | 52736 | 7171 | 2140 | 1775 |
| 4 | 1 | 1 | 2 | 14 | 13136 | 2032 | 8880 | 1496 |
| 5 | 2 | -1 | 7 | 1 | 47216 | 7687 | 1826 | 1655 |
| 6 | 2 | 3 | 6 | 10 | 4304 | 2512 | 6736 | 1664 |
| 8 | 3 | 5 | 10 | 6 | 720 | 2736 | 5904 | 1800 |
| 10 | 4 | 7 | 14 | 2 | 2384 | 2704 | 4464 | 1904 |

This completes the proof of (1) and the harmonic degree inequality.

## Scope of the formal checks

[Harmonic.lean](Harmonic.lean) verifies the integer inequalities used in
the case split, including the two quadratics on their entire ranges.
`MixWitness` encodes the admissibility and strict gain at a choice of
$z=Z/\sqrt K$ after clearing denominators. The component counting,
selection of marks and the interpretation of these witnesses over
the reals are written arguments.

[MarkCover.lean](MarkCover.lean) verifies the other end of the argument.
`OddGirth.MarkCover.fractionalCover` takes a list $V$ of the graph's
vertices, symmetric Boolean adjacency, integer vertex weights, and
scaled reciprocal degrees $r(v)$ satisfying $r(v)d_v=D$. Use the
positive support without isolated vertices and a positive common
multiple $D$ of its degrees. Isolated vertices cost nothing, and reducing
the total mass by removing them strengthens the bound. An empty graph
needs no cover.

For any listed nonempty cycle the remaining hypothesis is `Marked`.
This is the integer form of (1), using $p_v=a(v)^2/K$ for nonnegative
integers $a(v)$ and $K>0$. When $L=g$, set $a(v)=K=1$ on the cycle.
For longer cycles the strict gain proved above allows rounding all
$\sqrt{p_v}$ down to rationals on one sufficiently fine grid. This
preserves the neighborhood bounds. Clear the common denominator and
take its square as $K$.

Lean proves the weighted incidence count, the reciprocal-degree
Cauchy–Schwarz inequality and the charge sum around each such cycle.
The same charge function works for all marked cycles. Its numerator
on $uv$ is $W(r(u)+r(v))$ over the common denominator $g^2D$.
`orderedCost` counts both orientations, so its bound $2W^2 D$ proves
the required total cost after division by $2g^2D$. This uses the
untruncated lengths. The rational-weight version follows by scaling.
