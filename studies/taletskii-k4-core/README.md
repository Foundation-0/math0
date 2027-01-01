# The connected four-domination problem

This study addresses the potential in [math0 PR 354, pinned at 9f578e68](https://github.com/Foundation-0/math0/tree/9f578e68c4e0a492eeeb9e21f6b722c867882bd0/studies/taletskii-general-k-fugacity/connected_k4_lean).
It leaves the full connected problem open.

For a finite simple graph with $n$ vertices and $m$ edges, let $i$ count independent sets,
including the empty set. Let $D_4$ count vertex sets whose complement $X$ satisfies
$d_X(v)\le d(v)-4$ at each $v\in X$. Put $t=2^{1/4}$ and

$$\Phi=2^{2n-m}(D_4/i)^2.$$

Thus $\Phi\le1$ means $D_4\le t^{2m-4n}i$. At $m\le 2n$ this would imply
$D_4\le i$, strictly if $m<2n$. The original equality question at $m=2n$
needs a strict bound on irregular graphs. All 4-regular graphs have equality
by complementation.

**[Degree five with arbitrary low neighbors](LEAVES.md).** The original
comparison is strict for all connected graphs with $m\le2n$ and degrees
in $\{0,1,2,3,5\}$. The weighted inequality (*) holds whenever every
allowance is one. This includes arbitrary triangles, bridges and leaf
counts compatible with degree five. The joint interpolation uses a
binary trial for each leaf. It also improves the per-vertex 5-regular
bound below to $4145297/24000000$. The last section extends the argument
to mixed cores by bounding the number of edges leaving a group of
degree-five vertices.

**[The 5-regular case](FIVE_REGULAR.md).** Every nonempty connected 5-regular
graph other than $K_6$ satisfies $\Phi<1$, even with bridges. The proof
integrates a local bound on the number of selected edges. Antisymmetric
corrections cancel on every edge. The exact certificate checks 16,656
boundary cases and works for every order. This addresses a surplus core
in the potential method. The original average-degree condition excludes
5-regular graphs themselves.

**[High degrees and the remaining reduction](REDUCTIONS.md).** The potential
strictly contracts for minimum degree four when there is a higher degree and
every degree-five vertex has at most one higher-than-four neighbor. A
separate reduction replaces low vertices by leaves and isolates. It gives a
formerly proposed sufficient weighted inequality (*) for the original connected question. The inequality is false in general; see the counterexample below. The note also gives two counterexamples to other proposed intermediate bounds.

**[Weighted lower bound and connected case](WEIGHTED.md).** The connected
comparison, including equality, holds if no degree-four vertex has a
neighbor below degree four and each degree-five vertex has at most one
neighbor of degree at least five or at least two below four. The argument
includes a direct proof of a multivariate independent-set lower bound.

**[Triangle-free induction](BRANCHING.md).** The same connected theorem
also holds if no degree-four vertex has a neighbor below degree four and
the degree-five vertices with no lower-than-four neighbors induce a
triangle-free graph. Degrees at least six are unrestricted.
The final section also gives a sufficient allocation condition permitting
edges between low vertices and those of degree four.

**[Degree-four vertices with low neighbors](SITES.md)** and
**[filling leaves](STARS.md).** Keep the triangle condition from the
preceding result. In the graph induced by vertices of original degree
at least four, consider each degree-four vertex with a low neighbor.
It suffices that it has no degree-four neighbor or that its radius-ten
ball is a tree of vertices of original degree four. The first alternative
uses positive association and successive applications of Hölder's
inequality. The second uses a finite graph cover to replace leaves by
degree-four centers.

**[A numerical criterion](CREDITS.md).** For example, with degrees in
$\{4,5,6\}$, the potential bound holds if a set of at most $n_6/11$
degree-five vertices meets every triangle among degree-five vertices.
Here $n_6$ is the number of degree-six vertices. The general criterion
also permits low vertices in unrestricted positions. The narrower $\{4,5,6\}$ example has since been superseded by [#361](https://github.com/Foundation-0/math0/pull/361), which proves the potential bound for every connected $\{4,5,6\}$ graph other than $K_6$.

**[Allowing triangles](K4_FREE.md).** In the 4/5 band it is enough that
the degree-five vertices induce a graph with no four-clique. The proof
bounds the number of sets inducing maximum degree at most one on any
four-clique-free graph of maximum degree five without a triangle component.
It also shows how to combine this with the mixed-degree connected theorem.

**[Clique components](MODULES.md).** For degrees four and five, the potential
bound holds when every component induced on degree-five vertices is a
clique of size at most five or a six-clique minus an edge. This allows
arbitrary wiring among the degree-four vertices.

## The remaining question

The [pinned reductions](REDUCTIONS.md#what-the-pinned-hypotheses-imply)
contain conditional algebraic statements. I could not derive an
exhaustive reduction to bridgeless cores with degrees four through six
from those statements. In particular, the displayed minimum-degree
argument needs a premise that fails on $K_9$. The proof here uses a separate sufficient reduction whose proposed universal inequality is now refuted.

Take any nonempty connected simple graph $H$ with nonnegative integer
leaf counts $l_v$ of positive sum and $c_v=d_H(v)+l_v-4\ge0$. Let
$F_c(H)$ count sets $X$ with $d_X(v)\le c_v$ for every $v\in X$.
The following [strict inequality](REDUCTIONS.md#a-sufficient-remaining-inequality-including-deficient-vertices) was sufficient if universal, but is now known to fail in general.

$$
 F_c(H)< t^{\sum_v(c_v+l_v)}
 \sum_{I\text{ independent in }H}2^{-\sum_{v\in I}l_v}. \tag{*}
$$

Any failure of (*) must have at least one allowance different from one.
By [STARS.md](STARS.md) it must also have at least one of the following.

* A triangle of vertices all with $(c_v,l_v)=(1,0)$.
* A vertex $v$ with $c_v=0$, $l_v>0$ and some neighbor of allowance zero,
  for which the radius-ten ball about $v$ fails to be a tree of
  zero-allowance vertices.

Here the ball is in $H$ before adding the leaves. The [cost test](CREDITS.md)
and [cut criterion](LEAVES.md#cutting-out-a-group-of-degree-five-vertices)
must fail as well. These necessary conditions are compatible with actual failure. [Math0 #363](https://github.com/Foundation-0/math0/pull/363) gives a connected graph $G_{61}$ with degrees in $\{1,4\}$, 61 vertices, 119 edges, surplus $S=2m-4n=-6$, $D_4=16270169344$ and $i=46017455680$. Direct integer comparison gives $2^6D_4^4>i^4$, hence $\Phi>1$. Removing its two leaves gives $H$ with $c_v=0$ and $l_v=4-d_H(v)$, so it is a counterexample to (*) in the proposed subquartic class. The original inequality nevertheless holds for $G_{61}$. In the original connected problem
a graph of maximum degree at most four is easy on its own. Its admissible
complements are the independent sets on the degree-four vertices,
and any lower-degree singleton gives strictness. The extra estimate
in (*) would allow such a component to be used alongside surplus
components after splitting. A failure of (*) alone does not refute the original comparison. A viable continuation needs a stronger reduction using a restricted family of components where (*) can be proved, with a separate bound to handle excluded components including $G_{61}$, or a different leaf weighting whose global product still bounds $D_4/i$. Proving (*) universally is no longer a viable goal.

## Replay

Run from this directory with Python 3.10 or later and the standard library.

```sh
sha256sum -c SHA256SUMS
python3 -I -B -W error verify_five_regular.py
python3 -I -B -W error verify_leaves.py
python3 -I -B -W error verify_reductions.py
python3 -I -B -W error verify_branching.py
python3 -I -B -W error verify_credits.py
python3 -I -B -W error verify_modules.py
python3 -I -B -W error verify_k4_free.py
python3 -I -B -W error verify_sites.py
python3 -I -B -W error verify_stars.py
python3 -I -B -W error validate_five_regular.py
```

An optional [second replay of the leaf certificate](LEAF_AUDIT.md)
uses a C++20 compiler. It checks 560,351 labeled boundaries without
symmetry pruning, builds actual exterior partner vertices, and uses a
separate polynomial calculation. The two implementations share only
the certificate data.

The argument and computations are supplied for review. There is no Lean
formalization or claim of independent acceptance.

[validate_five_regular.py](validate_five_regular.py) builds explicit exterior
graphs for the boundary data and uses integer interpolation as a second
coefficient check. It shares the primary tables. The parallel study
[#355 at 7dca285](https://github.com/Foundation-0/math0/blob/7dca2855bb5286bc3603887ab983a82065477e43/studies/taletskii-connected-k4-search/REGULAR.md)
also obtained the 5-regular conclusion by a different local certificate.
It uses 34 edge statistics on ordinary neighborhoods. Here 28 corrections
suffice by enlarging the neighborhoods that induce a five-clique minus an edge.
The two exact upper bounds on $\log(D_4/i)/n$ are respectively
$2769289/16000000$ and $414689/2400000$.
