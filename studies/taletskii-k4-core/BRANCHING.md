# Allowing many degree-five vertices

**Theorem.** Let $G$ be a finite nonempty connected simple graph. Suppose

1. no vertex of degree four is adjacent to a vertex of degree below four, and
2. the graph induced by the vertices of degrees five and six is triangle-free.

Then $\Phi(G)\le1$. Except for a singleton, equality holds exactly for
4-regular graphs. Thus at $m\le2n$ one has $D_4\le i$ with equality exactly
for 4-regular graphs. This covers triangle-free graphs of unrestricted
degrees subject to condition 1, and also allows triangles through degree
four or through vertices of degree at least seven.

## A weighted induction

Write $J$ for a graph with integer allowances $c_v\ge1$ and integer
parameters $l_v\ge0$. Require $d_J(v)+l_v\le c_v+4$ and that the vertices
with $c_v\in\{1,2\}$ induce a triangle-free graph. Use the notation of
[the weighted estimate](WEIGHTED.md), in particular
$\lambda_v=2^{-l_v}$ and $t=2^{1/4}$. For an induced graph $S$ let
$w(S)=\sum_{v\in S}(c_v+l_v)$.

**Lemma.** Under these hypotheses

$$F_c(J)\le t^{w(J)} Z_J(\lambda). \tag{3}$$

Equality requires every vertex to have $(c_v,l_v,d_J(v))=(1,1,1)$.
In fact disjoint edges with these parameters give equality, including
the empty graph.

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
exception, and for rows OL or OB because the two neighbors cannot be adjacent.

For each type B neighbor $u$ we also have

$$f+f_u\le s t(1+q_u). \tag{6}$$

Apply (3) to $J[R\cup\{u\}]$ after reducing the allowance at $u$ from
two to one. This counts exactly the two branches with $x$ included and
no neighbor other than possibly $u$ included. The loss of neighbor $x$
preserves the degree hypothesis, and the set of vertices of allowances one
or two cannot gain a triangle. The independent-set count there is
$I+Z_{R_u}$ since $l_u=0$.

Deduct the nonconstant terms of (4), multiplied by $p$, from the left
side of (5). Write $h$ for the number of B neighbors. For the combined
contribution from $f$ and all B neighbors, an upper bound is

$$
 \max\left\{s(1+h)t/2,\quad
 s+h\max\{s-p(2/t-1),s(t-1)\}\right\}. \tag{7}
$$

Indeed if $f\le st/2$ then $(1+h)f$ suffices. Otherwise, for each B
neighbor maximize $\min(f,st(1+q)-f)-pq$ over $0\le q\le1$. The two
possible maxima occur at $q=0$ or $q=2f/(st)-1$. The maximum is convex
in $f$ on $[st/2,s]$ as a maximum of two affine functions. After adding
$f$ and summing the neighbor bounds, take the larger endpoint value.
This uses the actual same $f$ in each instance of (6).

Each C neighbor costs at most $s$, discarding its deduction. Each O or L
costs at most $(s t^{-e}-p\lambda_u)_+$ with the specified lower bound
$e$ for its type. For the two rows OO and OL, instead maximize

$$
 (s/t-p)q_u+(st^{-e_v}-p\lambda_v)q_v
 -p\lambda_v(q_u+q_v-1)_+
$$

with $u$ an O neighbor and $e_v$ here taken as one for O or zero for L.
The four corners of the unit square suffice since the expression is affine
on each side of the diagonal $q_u+q_v=1$.

The sum of these bounds is strictly below $p+b\lambda_x$ for every row.
[verify_branching.py](verify_branching.py) checks the 126 multisets of
size zero through five on O, L, B, C for an O pivot and the 31 multisets
of size two through four on L, B, C for an L pivot. It uses the lower
bounds on $c+l$ to upper bound $s$, and brackets $t$ by $1.1892$ and
$1.1893$ using integer powers. All positive occurrences of $s$ use
its upper bound. The smallest certified margin exceeds $73/10000$.
This proves (5) and finishes the induction.

## Returning to the connected graph

If all vertices have degree below four, $D_4=1$ and the low-edge
deletion argument in [REDUCTIONS.md](REDUCTIONS.md) gives strict
$\Phi<1$ if there is any edge. Otherwise delete low-low edges and
split low vertices into leaves as in that argument. We also allow a
component with no leaves, in case $G$ already had minimum degree four.

Condition on an independent choice of the vertices of degree four in the
resulting component. These vertices have no attached leaves by hypothesis.
For each choice, forbid its neighbors as in [WEIGHTED.md](WEIGHTED.md).
The residual graph meets the hypotheses of (3), since the original
degrees five and six correspond exactly to allowances one and two.
Enlarge the exponent to $C+L$ in the notation of (*) and sum. This gives
$\Phi\le1$ on each component. If there are positive allowances, the empty
choice yields strictness unless all positive vertices have type L and
residual degree one. In that case each has three degree-four neighbors,
and choosing any one of those gives strictness on enlarging the exponent.
By connectivity and hypothesis 1, either there are positive allowances or
the original graph was 4-regular. This proves the theorem.

The induction genuinely needs a restriction. For an isolated triangle
of O vertices, $F_1=7>4t^3=t^3 i$. A proof for the remaining graphs
must account for such conditional subgraphs or avoid (3).
