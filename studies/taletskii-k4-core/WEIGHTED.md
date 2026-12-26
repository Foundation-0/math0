# A weighted lower bound and a connected case

The [reduction to leaves](REDUCTIONS.md) suggests the following multivariate
version of the clique lower bound. We give a proof because [Theorem 1.7 of
Sah, Sawhney, Stoner and Zhao](https://arxiv.org/pdf/1805.04021#page=3) states
the result for a common activity.

## Independent sets with arbitrary activities

Write $Z_J(\lambda)=\sum_{I\text{ independent}}\prod_{v\in I}\lambda_v$
on a finite simple graph $J$ with degrees $d_v$. For nonnegative real
activities,

$$
 Z_J(\lambda)\ge\prod_v (1+(d_v+1)\lambda_v)^{1/(d_v+1)}. \tag{1}
$$

**Proof.** Minimize the quotient of left and right sides over the compact box
from zero to the desired activities. At a minimizer, denote the current
coordinates by $z_v$ and let $p_v$ be the probability of membership in an
independent set sampled with weights $z$. Put

$$q_v=\frac{z_v}{1+(d_v+1)z_v}.$$

The derivative of the log quotient with respect to a positive $z_v$ equals
$(p_v-q_v)/z_v$. Since decreasing that coordinate is feasible, $p_v\le q_v$.
At zero both are zero.

If the maximum $q_v$ is positive, choose a vertex $v$ attaining it. Its
inclusion probability is $z_v$ times the probability its entire closed
neighborhood is vacant, by inserting $v$. Therefore

$$
 1\le(1+1/z_v)p_v+\sum_{u\sim v}p_u
 \le (1+1/z_v+d_v)q_v=1.
$$

Equality forces every neighbor to attain the same maximum and every
inequality in the union bound to be sharp. The whole connected component
therefore has the same positive $q$. The neighbors of each of its vertices
form a clique, since two nonadjacent neighbors would have positive probability
of simultaneous inclusion. Hence the component is complete, by considering
a shortest path between nonadjacent vertices. Its activities are equal
and its quotient is one. Repeat on the remaining components, which factor
independently. Components with all activities zero have quotient one as well.
Thus the minimum is one. This also proves that equality in (1) holds exactly
when each component is either entirely zero or a clique with equal activities.

## Connected graphs allowing both deficits and surpluses

**Theorem.** Let $G$ be a nonempty connected simple graph with $m\le2n$.
Assume

1. no degree-four vertex is adjacent to a vertex of degree below four, and
2. each degree-five vertex has at most one neighbor of degree at least five
   or at least two neighbors of degree below four.

Then $D_4\le i$ with equality precisely for 4-regular graphs. In particular
the theorem covers arbitrary connected graphs of average degree at most
four with degrees in $\{1,2,3,6,7,8,\ldots\}$, without restrictions on bridges
or maximum degree.

**Proof.** All-low graphs have $D_4=1<i$. Otherwise apply the deletion and
splitting operations in [REDUCTIONS.md](REDUCTIONS.md). They preserve the
degrees of all vertices of original degree at least four. Their numbers
$l_v$ of resulting leaves are the original counts of low neighbors.
Each nontrivial resulting component has leaves in the irregular case.
We prove (*) on each such component.

In the notation of (*) condition on an independent set of the vertices
with $c_v=0$ and exclude its neighbors. By assumption 1, these zero vertices
have $l_v=0$ and so have weight one on both sides. On the remaining graph
$J$ of positive-allowance vertices, put $d_v=d_J(v)$ and retain
$\lambda_v=2^{-l_v}$. We have $d_v+l_v\le c_v+4$. By assumption 2, whenever
$c_v=1$ and $l_v\le1$, we have $d_v\le1$.

Use the same entropy argument as in [REDUCTIONS.md](REDUCTIONS.md), also
marking centers with $c=1,d=3,l=2$. For these use
$a=4-\log_2(2^3+1+3)$ since at most one neighbor can join a selected
center. Inequality (1) now gives the desired comparison
$F_c(J)\le t^{\sum_{v\in J}(c_v+l_v)}Z_J(\lambda)$ from

$$
 1+((d-6)_+-a)/7\le(c+l)/4+\log_2(1+(d+1)2^{-l})/(d+1). \tag{2}
$$

For $l=0$ the prior strict comparisons apply. For $l>0$ and $d\ge7$,
$c+l\ge d-2$ and $1+(d-6)/7\le(d-2)/4$. For $d\le6$ the result is strict
when $c+l\ge4$. Check the remaining rows $c+l\le3$ by integer powers.
Only $(c,l,d)=(1,1,1)$ admits equality in (2).

As before, enlarge each exponent to $C+L$ and sum over the choices at
the zero vertices. If all positive vertices in the empty choice are of
the exceptional type, each has three zero neighbors, since its original
degree was five. Choosing just one of those neighbors excludes that vertex,
so enlarging the exponent gives strict inequality for this choice. There
is at least one positive vertex since a leaf exists and assumption 1 holds.
Thus (*) is strict. This proves the theorem, including equality by the
4-regular complement bijection.
