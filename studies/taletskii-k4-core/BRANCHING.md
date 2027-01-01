# Allowing many degree-five vertices

**Theorem.** Let $G$ be a finite nonempty connected simple graph. Suppose

1. no vertex of degree four is adjacent to a vertex of degree below four, and
2. the degree-five vertices with no neighbor of degree below four induce a triangle-free graph.

Then $\Phi(G)\le1$. Except for a singleton, equality holds exactly for
4-regular graphs. Thus at $m\le2n$ one has $D_4\le i$ with equality exactly
for 4-regular graphs. Condition 2 allows any number of degree-five
vertices, including triangles when at least one vertex on each such
triangle has a low neighbor. Vertices of degree at least six have
no triangle restriction.

## A weighted induction

Write $J$ for a graph with integer allowances $c_v\ge1$ and integer
parameters $l_v\ge0$. Require that the vertices with $(c_v,l_v)=(1,0)$ induce
a triangle-free graph. Require $d_J(v)+l_v\le c_v+4$ except that
$(c_v,l_v)=(1,1)$ also allows degree five. Use the notation of
[the weighted estimate](WEIGHTED.md), in particular
$\lambda_v=2^{-l_v}$ and $t=2^{1/4}$. For an induced graph $S$ let
$w(S)=\sum_{v\in S}(c_v+l_v)$.

**Lemma.** Under these hypotheses

$$F_c(J)\le t^{w(J)} Z_J(\lambda). \tag{3}$$

Equality holds exactly for disjoint unions of L-L edges and O-O-L
triangles, including the empty union, with types as defined below.

The branching argument adapts the unit-allowance pivot from
[math0 PR 352](https://github.com/Foundation-0/math0/blob/cd541778193852ba341c5f17c1a2dfb0cae5b743/studies/taletskii-k3-domination-threshold/PROOFS.md).
The allowance-two branch will require an additional comparison.

**Proof.** Induct on the number of vertices. Use these four types.

| Type | $(c,l)$ | Lower bound on $c+l$ |
| --- | --- | --- |
| O | $(1,0)$ | 1 |
| L | $(1,1)$ | 2 |
| B | $(2,0)$ | 2 |
| C | all remaining types | 3 |

All counts and the right side factor over components, so it suffices
to consider connected graphs at each induction step.
If there are O vertices, choose an O vertex $x$ of minimum current degree
among those vertices. Otherwise choose any L vertex of degree at least two.
If neither is possible, (2) of [WEIGHTED.md](WEIGHTED.md) applies directly
at every vertex. This proves (3) in the base case and gives the necessary
equality condition. An L-L edge alone has $F=4$, $Z=2$, $t^w=2$.

Let $N=N(x)$, $d=|N|$, $R=J-N[x]$, $R_u=R-N(u)$ for $u\in N$. If $x$ is
O and its only neighbor is O of degree one, remove that edge component
directly. Its ratio $4/3<t^2$ gives strictness. Otherwise put

$$
 A=Z_{J-x},\quad I=Z_R,\quad q_u=Z_{R_u}/I,\quad
 b=t^{1+l_x},\quad p=b-1,\quad g=\sum_{u\in N}(c_u+l_u),\quad s=t^{-g}.
$$

Then $0\le q_u\le1$, $Z_J=A+\lambda_x I$, and by counting independent
sets with zero or one chosen vertex in $N$,

$$A/I\ge 1+\sum_{u\in N}\lambda_u q_u. \tag{4}$$

If $N$ consists of two nonadjacent vertices $u,v$, add
$\lambda_u\lambda_v(q_u+q_v-1)_+$ on the right. Indeed the two vacancy
events in $R$ have respective probabilities $q_u,q_v$.

Divide the count $F_c(J)$ by $t^{w(J-x)}I$. The branch omitting $x$
contributes at most $A/I$ by induction. Including $x$ with no neighbor
contributes $f\le s$. The only other possibilities include $x$ and
exactly one neighbor $u$. Denote their respective normalized contributions
by $f_u$. To get strictness it suffices to prove

$$f+\sum_u f_u < p A/I + b\lambda_x. \tag{5}$$

## Bounding the branches

All $f_u\le f$ by removing $u$. When $u$ is O or
L its allowance is exhausted, so $f_u\le s t^{-e_u}q_u$ with
$e_u=|N(u)\cap R|$. We use zero for the lower bound on $e_u$ for L.
For O use $e=\max(0,\#\mathrm{O}\text{ in }N-1)$. Indeed $u$ has degree
at least $d$ and cannot be adjacent to any other O in $N$. Improve this
lower bound to one for a single O neighbor when $d=1$ by the edge-component
exception, and for rows OL or OB when the two neighbors are nonadjacent.
Cases of adjacent neighbors in those two rows are handled below.

For each type B neighbor $u$ we also have

$$f+f_u\le s t^2(1+q_u/2). \tag{6}$$

Apply (3) to $J[R\cup\{u\}]$ after changing $u$ from B to L. Reducing
its allowance from two to one counts exactly the two branches with $x$
included and no neighbor other than possibly $u$ included. Raising $l_u$
to one preserves $c_u+l_u=2$ and changes the independent-set count to
$I+Z_{R_u}/2$. The new L vertex has degree at most five, since it has
lost $x$. This change introduces no new O vertex, so the
triangle hypothesis is preserved.

Deduct the nonconstant terms of (4), multiplied by $p$, from the left
side of (5). Write $h$ for the number of B neighbors. For the combined
contribution from $f$ and all B neighbors, an upper bound is

$$
 \max\left\{s(1+h)t^2/2,\quad
 s+h\max\{s-p(4/t^2-2),s(t^2-1)\}\right\}. \tag{7}
$$

Indeed if $f\le st^2/2$ then $(1+h)f$ suffices. Otherwise, for each B
neighbor maximize $\min(f,st^2(1+q/2)-f)-pq$ over $0\le q\le1$. A
maximum occurs at $q=0$ or $q=4f/(st^2)-2\in[0,1]$. The maximum is convex
in $f$ on $[st^2/2,s]$ as a maximum of two affine functions. After adding
$f$ and summing the neighbor bounds, take the larger endpoint value.
This uses the actual same $f$ in each instance of (6).

Each C neighbor costs at most $s$, discarding its deduction. Each O or L
costs at most $(s t^{-e}-p\lambda_u)_+$ with the specified lower bound
$e$ for its type. For OO and for OL with nonadjacent neighbors, instead maximize

$$
 (s/t-p)q_u+(st^{-e_v}-p\lambda_v)q_v
 -p\lambda_v(q_u+q_v-1)_+
$$

with $u$ an O neighbor and $e_v$ here taken as one for O or zero for L.
The four corners of the unit square suffice since the expression is affine
on each side of the diagonal $q_u+q_v=1$.

### Adjacent OL and OB

Let $x$ have degree two and adjacent neighbors $u$ of type O and $v$
of type L or B. If $e_u\ge1$ and $v$ is B, use the ordinary OB bound,
which needs only $e_u\ge1$. When $v$ is L and both $e_u,e_v\ge1$, the
bound $s+(s/t-p)_++(s/t-p/2)_+$ suffices by the companion check.

In the remaining cases at least two vertices of this triangle have no
outside neighbors. Call those two $y,z$, and the third $z_0$. When $v$
is B, choose $z_0=v$. Put $Q=J-\{x,u,v\}$, $Q'=Q-N(z_0)$,
$q=Z_{Q'}/Z_Q$, and $T=t^{w(Q)} Z_Q$, using the weight sum defined
above. The triangle has total weight four. By independence, $Z_J/Z_Q=1+\lambda_y+\lambda_z+\lambda_{z_0} q$.

If $v$ is L, every vertex of the triangle has allowance one.
Omitting $z_0$ gives four choices at $y,z$. Including $z_0$ alone costs at
most one further copy of $F_c(Q)$. Including it with either $y$ or $z$
forces all neighbors of $z_0$ in $Q$ vacant. Thus
$F_c(J)\le5F_c(Q)+2F_c(Q')\le(5+2q)T$. This last inequality is
strict if $z_0$ has any outside neighbor because $w(Q')<w(Q)$ then.
For $z_0$ of type O the desired upper bound is exactly $(5+2q)T$,
and for $z_0$ of type L it is $(6+q)T\ge(5+2q)T$. The isolated O-O-L
triangle indeed has equality, with $F_c=7$ and $Z=7/2$.

If $v$ is B, let $D$ be the count on $Q\cup\{z_0\}$ with $z_0$ changed
to type L, requiring $z_0$ selected. By (3) on that smaller graph,
$F_c(Q)+D\le t^2(1+q/2)T$, as in (6). Again omission or selection
of $z_0$ alone costs at most $5F_c(Q)$, and its selection with exactly
one other triangle vertex contributes $2D$. Selecting all three is
impossible. Consequently

$$
 F_c(J)\le 3F_c(Q)+2(F_c(Q)+D)
 \le(3+2t^2+t^2 q)T < (6+2q)T=t^{w(J)} Z_J.
$$

### Finite comparisons

The sum of the bounds leading to (5) is strictly below $p+b\lambda_x$
for every ordinary row.
[verify_branching.py](verify_branching.py) checks the 126 multisets of
size zero through five on O, L, B, C for an O pivot and the 52 multisets
of size two through five on L, B, C for an L pivot. It uses the lower
bounds on $c+l$ to upper bound $s$, and brackets $t$ by $1.1892$ and
$1.1893$ using integer powers. All positive occurrences of $s$ use
its upper bound. The smallest certified margin exceeds $104/10000$.
This proves (5) for the ordinary rows. Together with the separately
handled triangles and edge component this finishes the induction.

## Returning to the connected graph

If all vertices have degree below four, $D_4=1$ and the low-edge
deletion argument in [REDUCTIONS.md](REDUCTIONS.md) gives strict
$\Phi<1$ if there is any edge. Otherwise delete low-low edges and
split low vertices into leaves as in that argument. We also allow a
component with no leaves, in case $G$ already had minimum degree four.

Condition on an independent choice of the vertices of degree four in the
resulting component. These vertices have no attached leaves by hypothesis.
For each choice, forbid its neighbors as in [WEIGHTED.md](WEIGHTED.md).
The residual graph meets the hypotheses of (3), since the O vertices
come from degree-five vertices with no low neighbor.
Enlarge the exponent to $C+L$ in the notation of (*) and sum. This gives
$\Phi\le1$ on each component. If there are positive allowances, the empty
choice yields strictness unless the positive vertices
form a disjoint union of L-L edges and O-O-L triangles. In that case
each has at least two degree-four neighbors, and choosing any one of
those gives strictness on enlarging the exponent.
By connectivity and hypothesis 1, either there are positive allowances or
the original graph was 4-regular. This proves the theorem.

The induction genuinely needs a restriction. For an isolated triangle
of O vertices, $F_1=7>4t^3=t^3 i$. A proof for the remaining graphs
must account for such conditional subgraphs or avoid (3).

## Allowing edges between low and degree-four vertices

Here is a sufficient replacement for condition 1. It uses the slack from
forbidden positive vertices in the same induction. Keep condition 2.
Let $P$ and $Z$ be the sets of original vertices of degree above four
and equal to four, respectively. At either kind let $l_v$ count the original
neighbors of degree below four. Write $b_u=d_G(u)-4+l_u$ on $P$.

For each $z\in Z$ with $l_z>0$, set
$r_z=2$ for $l_z=1,2$, $r_z=1$ for $l_z=3$, and $r_z=0$ for $l_z=4$.
A sufficient condition is that each such $z$ can receive $r_z$ units from
its neighbors in $P$ without drawing more than $b_u$ units in total from
any $u\in P$. Fractional units are allowed. Equivalently the usual
capacitated bipartite matching criterion is

$$
 \sum_{z\in A} r_z\le \sum_{u\in P\cap N(A)} b_u
$$

for every subset $A$ of the degree-four vertices having low neighbors.
It is enough to check this on **independent** subsets $A$ for the proof below,
even when a simultaneous allocation is unavailable.

To see this, first perform the low-edge deletions and leaf splitting.
We may work on the whole resulting graph, ignoring isolates from low
vertices since these have potential one. Put $L_Z=\sum_{z\in Z} l_z$
and $B=\sum_{u\in P} b_u$. For an independent set $S$ in $Z$ let

$$
 a_S=Z_{G[P\setminus N(S)]}(2^{-l}).
$$

Equation (3) on the available positive vertices, with $r_z=0$ also
when $l_z=0$, gives the upper bound on the complement count

$$
 \sum_S t^{B-\sum_{u\in P\cap N(S)} b_u}a_S
 \le t^B\sum_S a_S \prod_{z\in S}t^{-r_z}.
$$

On replacing $2^{-l_z}$ by $t^{-r_z}$ in a sum over $S$ with coefficients
$a_S$, the multiplier is at most
$(1+t^{-r_z})/(1+2^{-l_z})$. Indeed the coefficient of the variable is
at most the constant term by deleting $z$ from $S$, which cannot decrease
$a_S$. All other activities can be held fixed and nonnegative.
Here $t^{-r_z}\ge 2^{-l_z}$. For each $l_z>0$,

$$
 (1+t^{-r_z})/(1+2^{-l_z}) < t^{l_z}.
$$

Multiplying gives the bound in (*) with exponent $B+L_Z$, strictly if
$L_Z>0$. If $L_Z=0$, the original proof applies. This proves the same
theorem, including the equality statements, with the replacement.

More generally any nonnegative prices $r_z\le4l_z$ satisfying the
independent-subset inequalities and
$\prod_z(1+t^{-r_z})/(1+2^{-l_z}) < t^{L_Z}$ suffice when $L_Z>0$.
