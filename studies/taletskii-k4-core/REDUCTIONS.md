# High degrees and the reduction to leaves

Use the counts and potential from the [study overview](README.md). All graphs
here are finite and simple.

## A class of cores with arbitrary high degrees

**Theorem.** Suppose every degree is at least four and each degree-five vertex has
at most one neighbor of degree at least five. Then $\Phi\le1$, with equality
exactly for 4-regular graphs. This includes every mixture of degrees in
$\{4,6,7,8,\ldots\}$, with arbitrary bridges.

**Proof.** Fix the intersection of $X$ with the degree-four vertices. It is
independent and forbids all its neighbors. Exactly the same choice and exclusions
apply to an independent set. On the remaining graph $J$ of higher-degree vertices
write $c_v=d_G(v)-4$, $d_v=d_J(v)$. The two conditional counts are
$F_c(J)$, the number of sets inducing degree at most $c_v$ at each selected
vertex, and $i(J)$. We claim

$$F_c(J)\le t^{\sum_{v\in J}c_v}i(J),$$

strictly for nonempty $J$. It suffices that $d_v\le c_v+4$, that all allowances
are positive integers, and that $c_v=1$ implies $d_v\le1$. Allowances stay
fixed under deletions.

Use base-two entropy. Order the vertices and let $h_v$ be the entropy of the
membership bit of $v$ in a uniform admissible set, conditioned on all earlier
bits. Their sum is $\log_2 F_c(J)$. For each vertex of allowance two and current
degree $d=5$ or $6$, mark its closed neighborhood. The number of patterns on
that neighborhood is at most

$$M_d=2^d+1+d+\binom d2,$$

since selecting the center allows at most two neighbors. By the chain rule
and conditioning reducing entropy, the sum of the $h_u$ on the neighborhood
is at most its joint entropy, which in turn is at most $\log_2 M_d$.
Write $a_v=d_v+1-\log_2 M_{d_v}$ for these centers and zero elsewhere.
Each bit belongs to at most $d_v+1$ marked neighborhoods and $0\le1-h_v\le1$.
Consequently

$$\sum_v a_v\le\sum_v(d_v+1)(1-h_v)
\le 7\sum_v(1-h_v)+\sum_v(d_v-6)_+.$$

In particular $\log_2 F_c(J)\le\sum_v [1+((d_v-6)_+-a_v)/7]$.
By the lower bound of [Sah, Sawhney, Stoner and Zhao](https://arxiv.org/abs/1805.04021),
$\log_2 i(J)\ge\sum_v\log_2(d_v+2)/(d_v+1)$, including isolates.
At every vertex we have the strict scalar inequality

$$1+((d-6)_+-a)/7 < c/4+\log_2(d+2)/(d+1).$$

For $d\le6$, check $c=1$ when allowed, $c=2$ and $c=3$. Larger
allowances only improve the last comparison. For $7\le d\le10$, use
$c=d-4$, the smallest possible. For $d\ge11$ even $1+(d-6)/7 < (d-4)/4$.
The integer comparisons are reproduced in the companion verifier.

Summing proves the claim. For each fixed degree-four choice we may enlarge
the exponent to the sum of all positive allowances, $2m-4n$. When there
is any positive allowance, taking no degree-four vertices gives a nonempty
$J$ and strict inequality. Summing over choices proves the theorem.

## What the pinned hypotheses imply

The [pinned declaration](https://github.com/Foundation-0/math0/blob/9f578e68c4e0a492eeeb9e21f6b722c867882bd0/studies/taletskii-general-k-fugacity/connected_k4_lean/ConnectedK4Obstructions.lean#L1807-L1810)
`sssz_min_deg_7_phi_lt_one` assumes $9^n\le i^8$.
For $K_9$ this reads $9^9\le10^8$, which is false. The conditional
declaration is consistent. The degree-dependent product above repairs
the application and handles mixtures. A negative contribution of one degree
in a sum does not by itself justify deleting that vertex.

Likewise `phi_bridge_exact_nat` splits powers for given numbers. The graph
counts can be obtained directly. For the two sides of a bridge let $D_j,i_j$
be the counts before joining, $W_j$ the independent sets containing the
endpoint, $P_j$ the admissible complements avoiding it, and $T_j$ the extra
complements obtained by raising only its allowance by one. Then

$$i=i_1i_2-W_1W_2,\qquad D_4=D_1D_2+T_1P_2+T_2P_1.$$

Indeed the new edge relaxes one endpoint precisely when that endpoint alone
is selected in the complement. If both are selected its internal contribution
cancels the allowance increase. The two smaller potential bounds alone
supply no estimate here for the extra terms. The pinned pendant-clique
elimination additionally assumes the bound after attaching a leaf and
$i(H)\le9W$ on the host side. Degree at most three at the endpoint is
sufficient for the latter condition, though a rooted $K_5$ also has
$i=6\le9W$ with $W=1$.

## A sufficient remaining inequality, including deficient vertices

For a nonempty connected $H$ let $l_v$ be nonnegative integers interpreted as
the numbers of leaves attached at its vertices. Suppose $L=\sum_v l_v>0$
and $c_v=d_H(v)+l_v-4\ge0$ at every vertex. Put $C=\sum_v c_v$.
The following **formerly proposed sufficient inequality** would suffice for the entire original connected problem, including its equality characterization, if it held universally. It is false in general, as described below.

$$
 F_c(H)<t^{C+L}\sum_{I\text{ independent in }H}2^{-\sum_{v\in I}l_v}. \tag{*}
$$

There is no restriction on degrees or bridges of $H$ in the proposed inequality. The leaf weights matter even for graphs with very high minimum degree.
On the decorated graph, the three counts are $D_4=F_c(H)$, $i=2^L$ times
the sum on the right, and $m=|E(H)|+L$. Substitution makes (*) precisely
$\Phi<1$ on that graph.

**Reduction.** Start with a nonempty connected irregular graph with $m\le2n$.
It must have a vertex of degree below four. Call all such vertices low.
First delete every edge between low vertices. Both endpoints are always
absent from admissible complements, so $D_4$ stays fixed. Each deletion
multiplies $i$ by at most $4/3$. Indeed, for each new independent set containing
both endpoints, removing one, the other, or both gives three distinct old
sets and these triples are disjoint. Thus $\Phi$ increases by a factor at
least $9/8$ per deletion.

Next replace each remaining low vertex of degree $d=2,3$ by $d$ leaves,
one at each neighbor. Again $D_4$ and $m$ stay fixed. For a fixed independent
set on the remaining vertices occupying $s$ of those neighbors, the number
of extensions changes from $1+[s=0]$ to $2^{d-s}$, a factor at most
$2^{d-1}$. This is also the increase in $2^n$, so $\Phi$ cannot decrease.
The final components are isolates and decorated components as above.
Every component of the graph induced by the original non-low vertices had
a low neighbor by connectivity. Each such component therefore has a leaf.
An isolate has $\Phi=1$, and potentials multiply over components.

If (*) holds then any graph here having a non-low vertex has $\Phi<1$.
With only low vertices $D_4=1<i$ directly. Regular graphs of degree less
than four satisfy the same strict comparison. Together with the 4-regular bijection, this conditional argument would give the desired equality classification.

**Counterexample to the sufficient condition.** [Math0 #363](https://github.com/Foundation-0/math0/pull/363) supplies a degrees-$\{1,4\}$ graph with 61 vertices and 119 edges, $D_4=16270169344$ and $i=46017455680$. It has $S=-6$ and $2^6D_4^4>i^4$, so $\Phi>1$. Removing the two leaves gives exactly an admissible subquartic $H$ with $c_v=0$ throughout and $l_v=4-d_H(v)$. Thus (*) fails, while $D_4<i$ remains true. The reduction is a valid conditional statement, not a proof that the original connected conjecture reduces to a still-open universal inequality. Any continuation must handle excluded components separately or replace the leaf weighting.

## A false intermediate claim

Even after stripping only degree-four vertices, a candidate conditional
bound $F_1(J)\le t^{|J|}i(J)$ fails for two copies of $K_5$ joined by an
edge, with allowance one throughout. Here $i=35$ and $F_1=232$.
This induced degree-five graph occurs in a bridgeless graph by adding
two degree-four vertices, each joined to a different pair of free vertices
of each clique. The full graph has $D_4=318$, $i=68$ and $\Phi<1$. Conditional
failure does not refute the connected problem.
