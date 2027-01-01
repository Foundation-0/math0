# Arbitrary low neighbors when every other vertex has degree five

**Theorem.** For every nonempty connected simple graph with vertex degrees
in $\{0,1,2,3,5\}$ and $m\le2n$, one has $D_4<i$. There are no triangle,
bridge, or order restrictions. In fact $\Phi<1$ even without the edge
budget, except for a singleton ($\Phi=1$) and $K_6$ ($\Phi=121/98$).

This proves the weighted problem [(*)](REDUCTIONS.md) whenever all
allowances are one. It also gives a second, slightly stronger, estimate
for the 5-regular case. The earlier [5-regular certificate](FIVE_REGULAR.md)
uses fewer edge states.

## A two-parameter estimate

Let $H$ be a nonempty finite simple graph of maximum degree at most five
with no $K_6$ component. Write $n_H=|V(H)|$, $l_v=5-d_H(v)$, $L=\sum_v l_v$.
Then

$$
 \log\frac{F_1(H)}{Z_H(2^{-l})}
 \le \frac{4145297}{24000000}n_H
       +\frac{1270321}{8000000}L
 <\frac{\log 2}{4}(n_H+L). \tag{1}
$$

Here $F_1$ counts vertex sets inducing maximum degree at most one,
and $Z_H$ is the weighted independent-set sum. To deduce the theorem,
delete low-low edges and split low vertices into leaves as in
[REDUCTIONS.md](REDUCTIONS.md). Every nontrivial remaining component
has the form in (1), with $l_v$ attached leaves at $v$. A $K_6$ component
would have exhausted all its degrees in the original connected graph.
The potential strictly contracts by (1) on each such component. Isolates
have potential one. For an all-low graph of order at least two at least
one edge deletion strictly increases the potential to its final value
of one. This gives every claimed case, using the direct $K_6$ counts from
[FIVE_REGULAR.md](FIVE_REGULAR.md).

## A joint interpolation

Call $X$ admissible if it induces maximum degree at most one in $H$.
Write $e(X)$ for its number of edges and $p_v(X)$ for the indicator that
$v$ is matched, meaning incident to a selected edge. For $0\le x\le1$ put

$$
 a=(1+x)/2,\qquad
 F(x)=\sum_{X\text{ admissible}} x^{e(X)}a^{\sum_{v\in X}l_v}.
$$

The endpoints are exactly the denominator and numerator in (1).
Under the probability law proportional to these weights, for $x>0$,

$$
 \frac{F'(x)}{F(x)}=\sum_v\mathbb E g_v,
 \qquad g_v=\frac{p_v(X)}{2x}+\frac{l_v\mathbf{1}_{v\in X}}{1+x}. \tag{2}
$$

Augment this law with $l_v$ binary trials at each vertex. Give a trial
success weight $a$ and failure weight $1-a$. A failed trial forbids
selection of its vertex. The joint weight of a permitted pair of
configurations is $x^{e(X)}$ times all the trial weights. Summing over
trials gives exactly the law above since a selected vertex needs all
successes. Formula (2) remains valid, having been obtained before
introducing the trials.

## Antisymmetric edge corrections

Along an oriented edge $v\to u$ let $c=|N(v)\cap N(u)|$. For the state
at $v$ write $E=X\cap(N(v)\setminus N[u])$. Use the following six states.

| State | Condition |
|---|---|
| 0 | $v$ absent, all trials successful, $E$ empty |
| 1 | $v$ absent, all trials successful, $E$ a single unmatched vertex |
| 2 | $v$ absent, all remaining cases including any failed trial |
| 3 | $v$ selected and unmatched |
| 4 | $v$ matched with $E$ empty |
| 5 | $v$ matched with $E$ nonempty |

A vertex is matched or unmatched in the **final** $X$. The distinction
for the exclusive side with a single unmatched vertex also appears in the
parallel [5-regular study, PR 355](https://github.com/Foundation-0/math0/blob/0254ee880610e3a5f050be21e86d91a52659b7a3/studies/taletskii-connected-k4-search/REGULAR.md).
The trial variables here let missing degrees change both the weights
and the edge states.

Take the tables from [verify_leaves.py](verify_leaves.py). On quarter
$r$ use triple $(A,B,C)$ at index $r=0,1,2,3$ as
$(A+Bq+Cq^2)/10^6$ with $q=4x-r$. At endpoints use the same choice
everywhere. The tables BOUND and LEAF define $h_0(x),h_1(x)$.
For states $i,j$ at $v,u$ respectively in this orientation define
$Y_{vu}$ by FLOW at $(c,i,j)$ when $i<j$, by negating the reversed
lookup when $j<i$, and by zero otherwise. We prove

$$
 \mathbb E\left[h_0(x)+l_v h_1(x)+\sum_{u\sim v}Y_{vu}(x)-g_v\right]
 \ge0 \quad\text{for each }v. \tag{3}
$$

Summing cancels the edge terms for each joint configuration. By (2)
integration gives (1). The checker integrates the two tables exactly
and compares each integral with $421/2430<\log(2)/4$ as in the
5-regular proof.

## Exhausting the local data

Start with the induced graph on $N[v]$. Enumerate all graphs on the
$d$ neighbors for $0\le d\le5$ up to permutation, except $K_5$, which
would give a $K_6$ component. Retain all $5-d$ trials at $v$ for local
summation. In one case enlarge the patch as follows.

When the five neighbors induce $K_5$ minus an edge, its two nonadjacent
endpoints each have one degree slot left. Each slot is either a trial
or another neighbor in $H$. Retain both slots in the patch. The two
trials, one trial and one additional neighbor, one shared neighbor, and
two distinct neighbors with or without an edge exhaust the possibilities
up to exchanging the endpoints. All other original vertices in this
patch already have degree five.

Fix the selected exterior and **all trials other than the retained ones**.
For vertices in the patch subject to this exterior record their type.

* Blocked if any fixed trial failed, or if they have at least two
  selected exterior neighbors or one already matched in the exterior.
* Eligible if they have exactly one selected exterior neighbor, unmatched
  in the exterior, with no failed fixed trial.
* Free otherwise.

Partition the eligible vertices by the identity of that exterior neighbor.
In the ordinary case only the root's neighbors need these types. Those
of degree five within the patch are free. Enumerate types up to the
automorphisms of the neighborhood, then all partitions. In the enlarged
case only the additional vertices need these types. All other patch
vertices have no exterior edges or fixed trials. This list can include
unrealizable types, which only adds tests.

Sum over all outcomes of retained trials and all selected sets inside
the patch. Forbid blocked vertices and those failing a retained trial.
Require internal maximum selected degree one. Selected eligible vertices
must be internally unmatched, and at most one may be selected in each
eligible class. These tests are necessary and sufficient, by checking the
two ends of every selected edge crossing the patch boundary.

The states of the root and each of its neighbors are then determined.
In particular an eligible class whose exterior partner is used by a
selected vertex must contribute a **matched** exterior vertex to the
exclusive side for every other member of that class. The mask
`used` implements this rule. A blocked absent neighbor always has state
two, whether blocked by a trial or by the selected exterior.

## Integer polynomial check

Let $m'$ count selected edges within or crossing the patch. If $s,f$ are
the numbers of local successes and failures, the varying part of the
weight, up to a constant power of two, is

$$x^{m'}(1+x)^s(1-x)^f.$$

Multiply the expression in (3) by this weight and $10^6$, then sum over
the completions just described. A matched root has $m'\ge1$, and a
selected root with $l_v>0$ has $s\ge1$, so the denominators in (2) cancel.
The checker verifies $m'+s+f\le5$ on every completion. The polynomial
has degree at most seven. On each eighth it applies the integer
coefficient transform from [FIVE_REGULAR.md](FIVE_REGULAR.md), namely
$8^7(1+t)^7$ times the polynomial at $x=(k+(k+1)t)/(8(1+t))$, for
$k=0,\ldots,7$ using the corresponding quarter. Every coefficient
is nonnegative. This proves (3) after restoring the fixed factors
and summing over the exterior and the fixed trials.

The coefficients were found by linear programming. Only integer and
rational arithmetic is needed to replay them. Run
`python3 -I -B -W error verify_leaves.py` for 56 patches, 8,943 boundary
cases and 102,462 completions.

## Cutting out a group of degree-five vertices

The two constants in (1) leave some room for edges to other degree
classes. Here is one consequence for the mixed cores, including bridges.

**Cut criterion.** Let $G$ be connected, other than $K_6$. Choose a
nonempty set $S$ of degree-five vertices. Let $b$ count edges from
$S$ to non-low vertices outside $S$, $L_S$ edges from $S$ to low vertices,
and $M$ edges with both endpoints low. Suppose

$$
 b\le |S|/300 + L_S/11 + M/3. \tag{4}
$$

Use the [numerical criterion](CREDITS.md) on the remaining non-low vertices
with their original $c,l$ labels, computing the triangles and components
after removing $S$. If their credits cover their costs, then $\Phi(G)<1$.

For example, on a graph of degrees in $\{4,5,6\}$ this allows any
nonempty group of degree-five vertices with at most one outgoing edge
per 300 vertices, when the remaining degree-five graph is triangle-free.
The group itself can have any triangles or four-cliques.

**Proof.** Form the decorated graph of [REDUCTIONS.md](REDUCTIONS.md).
Let $H$ be its non-low part and $J=H-S$. Keep all original labels.
If $k_v$ counts neighbors of $v\in S$ in $J$, then
$5-d_{H[S]}(v)=l_v+k_v$. The graph $H[S]$ cannot contain a $K_6$
component by connectivity and the degree condition. We have

$$
 F_c(H)\le F_1(H[S])F_c(J),\qquad
 Z_H(2^{-l})\ge Z_{H[S]}(2^{-l-k}) Z_J(2^{-l}).
$$

The first inequality drops the cut constraints. For the second, fix
an independent choice $A$ in $S$. Forbidding its neighbors in $J$ loses
a factor at most two per forbidden vertex, since all activities are
at most one. The number forbidden is at most $\sum_{v\in A} k_v$.
Summing gives the lower bound.

The weighted induction and the zero-vertex summation in
[CREDITS.md](CREDITS.md) give $F_c(J)\le t^{\sum_{v\in J}(c_v+l_v)}Z_J(2^{-l})$.
These arguments only use upper bounds on current degrees and the
retained labels. They do not need connectivity or equality of those
degree bounds. Write $a_0,a_1$ for the two coefficients in (1).
The original log square root of the potential is therefore at most

$$
 (a_0-\log t)|S|+(a_1-\log t)L_S+a_1 b-\tfrac12 M\log(9/8).
$$

The last term retains the gain from deleting low-low edges. Direct rational
comparison gives $a_0+a_1/300<421/2430$ and
$a_1+a_1/11<421/2430$, while $a_1/3<1/18\le\tfrac12\log(9/8)$ by
integrating $1/x$ from one to $9/8$. Hence (4) gives strict negativity.

**Connected corollary.** Suppose $m\le2n$, the maximum degree is five,
and no degree-four vertex has a low neighbor. If at most $n_5/30$ edges
join degrees four and five, where $n_5>0$ counts degree-five vertices,
then $D_4<i$. Indeed take $S$ to be all degree-five vertices. The remaining
vertices of $H$ have zero cost. Each low vertex has degree $d\ge1$, so
$4-d\le3d$. The edge budget gives $n_5\le 3L_S+6M$. Thus
$|S|/300+L_S/11+M/3\ge n_5(1/300+1/33)>n_5/30$, as needed.
