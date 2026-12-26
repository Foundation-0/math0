# Allowing triangles among degree-five vertices

**Theorem.** Let all degrees be four or five. If the graph induced by
the degree-five vertices contains no four-clique then $\Phi\le1$, with
equality exactly for 4-regular graphs. The degree-four vertices can have
arbitrary wiring. This is a bound on the potential, since under the
original average-degree constraint the result in this band would already
follow from 4-regularity. A connected application involving low and higher
degrees follows below.

## The auxiliary estimate

For an arbitrary finite simple graph $J$ of maximum degree at most five
let $F_1(J)$ count vertex sets inducing maximum degree at most one. All
allowances are one even when the degree in $J$ is small.

**Lemma.** Suppose $J$ is nonempty, contains no four-clique, and has no
component isomorphic to a triangle. Then

$$
 \frac{1}{|J|}\log\frac{F_1(J)}{i(J)}
 \le 1378629/8000000 < \frac{421}{2430}<\frac{\log 2}{4}.
$$

Here $|J|$ counts vertices. The triangle exception is necessary because
$7/4>t^3$ for $t=2^{1/4}$. Triangles inside larger components are allowed.

**Proof.** Use the interpolation, the five states and the local inequality
(1) of [FIVE_REGULAR.md](FIVE_REGULAR.md), now in $J$. The interpolating
polynomial has endpoints $i(J)$ and $F_1(J)$. The proof that (1) yields
the integrated bound uses only that selected edges form a matching
and the edge corrections are antisymmetric. Neither property requires
regularity.

Use the new tables in [verify_k4_free.py](verify_k4_free.py), with the
same convention of scaled quadratics in each quarter. Here is the edge
indexing for the new tables. Start with $c$ the number of common neighbors
of the endpoints. Multiply each state by two, then modify as follows.

* For $c=0$, add one to the state at an endpoint if it has degree three
  and its two other neighbors are adjacent and both have degree two.
  Call such an endpoint a tip on this edge.
* For $c=1$, add one to the state at each endpoint of degree two.
  Also replace $c$ by 11 in the lookup if the unique common neighbor has
  degree two.
* For $c\ge2$ no further change is made.

All of these decorations depend only on the graph. Reversal keeps the
first index and interchanges the two states, so the signed lookup still
cancels.

For each root $v$ enumerate the triangle-free graphs on its $d$ neighbors,
for $0\le d\le5$. A triangle here would give a four-clique with the root.
Use the induced patch $N[v]$, with no enlargement. Given an admissible
exterior use the same free, blocked and eligible colors and partitions
as in the 5-regular proof. For each neighbor $u$ with one common neighbor
mark whether $u$ has degree two. If marked it is free. For each $u$ with
no common neighbors mark whether it is a tip. An eligible tip has a
singleton eligibility class because its exterior neighbors have degree
two with both edges accounted for. A neighbor with four common neighbors
must be free. Exclude the case where the root has degree two with two
marked degree-two neighbors forming a triangle, as these three vertices
would form a component.

These data determine all lookups. In particular, on an edge with $c=1$
the common vertex has degree two exactly when it is marked as such among
the neighbors of the root. For $c=0$ the root is a tip precisely when
$d=3$ and the two other neighbors are marked degree-two vertices. Each
then has just one edge inside the neighborhood, which must join them.
The checker enumerates colorings and markings up to permutations preserving
the neighborhood, then enumerates all permitted partitions. Every actual
boundary is represented.

The same explicit completion rules, powers $m\le5$ and degree-seven
polynomial transform as in the 5-regular proof give nonnegative
coefficients on every eighth of the interval. The new certificate has
28 patches, 9,879 boundary cases and 126,771 completions. As before, multiplying by the exterior weight and summing proves
(1). Integrating gives the lemma.

## Cost of newly isolated triangles

Let $H$ be a connected graph of maximum degree at most five containing
no four-clique, other than the triangle itself. Delete a set $A$ of
vertices, each of degree at most four in $H$. We claim

$$
 F_1(H-A)< t^{|H|} i(H-A).
$$

Each triangle component in $H-A$ must have lost at least one edge to
$A$ by connectivity. There are at most $4|A|$ such components. With
$\rho=7/(4t^3)$ we have $1<\rho$ and $\rho^4<t$ by fourth powers.
The preceding lemma and multiplication over components give

$$
 \frac{F_1(H-A)}{i(H-A)}
 \le t^{|H|-|A|}\rho^{4|A|}\le t^{|H|}.
$$

For $A$ nonempty the last inequality is strict. For $A$ empty the
lemma itself is strict relative to $t^{|H|}$.

## Returning to degree four and five

Switch the components of the graph on degree-five vertices to
independence one at a time, as in [MODULES.md](MODULES.md). At a component
$H$ other than a triangle, fix any allowed configuration outside it. The
available graph in the component is $H-A$, where $A$ consists of vertices
forbidden by selected degree-four neighbors. Each such vertex has degree
at most four in $H$. The counts before and after this switch are therefore
in ratio strictly below $t^{|H|}$, even after summing over exteriors.

For an entire triangle component use the small-clique switch from
[MODULES.md](MODULES.md) instead. Its 39 incidence cases give a factor
strictly below $3/2<t^3$ after averaging over the exterior. In particular
this step does not assert the false conditional estimate on a triangle.
Multiplication proves the theorem.

## A connected application with other degrees present

Let $G$ be finite, simple, nonempty and connected. As elsewhere, call
degree below four low. Write $P$ for the vertices of degree at least five
and $O$ for the degree-five vertices without low neighbors. Measure
all degrees and low-neighbor counts in the original $G$.

* For each component of $G[P]$ containing a triangle entirely in $O$,
  require that the whole component is in $O$ and is either four-clique-free,
  $K_4$ itself, or $K_6$ minus one edge. Call these components exceptional.
* Each degree-four vertex with a low neighbor must either have a
  radius-ten ball consisting of a tree of original degree-four vertices,
  or have no neighbor of degree four and no neighbor in any exceptional
  component. Take the ball in the graph induced by the non-low vertices.

Then $\Phi(G)\le1$ with equality only for a singleton or a 4-regular graph,
and equality holds in both cases. Hence for $m\le2n$ the connected
comparison $D_4\le i$ holds with equality exactly in the 4-regular case.

To see this, first delete low-low edges and split low vertices into leaves
as in [REDUCTIONS.md](REDUCTIONS.md). Carry out the rounds of
[STARS.md](STARS.md) for the tree cases before doing any switches.
The comparison for a round uses only the indicated tree neighborhoods,
and preserves the exceptional components up to copying. The other
degree-four vertices with leaves retain their required neighbor exclusions.

Now switch the exceptional components. Their only external neighbors
are degree-four vertices with no leaves. Use the preceding switch for
the four-clique-free case and the individual $K_4$ and $K_6$ minus one edge
switches of [MODULES.md](MODULES.md) for the other two cases. These work
in the presence of other positive components. In particular the
small-clique vacancy bounds use only deletion of selected vertices and
insertion of a degree-four site after deleting its remaining neighbors.
Both properties still hold for the admissible complements in the outside
graph. The switch cost is strictly below $t$ per vertex in geometric mean.

After switching, regard the vertices in these components as having zero
allowance, with no leaf weights. We have already paid for their original
positive allowances. The remaining comparison now follows from
[SITES.md](SITES.md) and [BRANCHING.md](BRANCHING.md), with the switched
vertices included among the zero vertices. More explicitly, the proofs
condition on independent choices of the zero vertices with no leaves and
forbid their neighbors. They do not use a degree bound on those vertices.
All neighbors of zero vertices still bearing leaves are unswitched
positive vertices, so the local bounds of [SITES.md](SITES.md) still use
the original allowances and degree budgets. The residual positive
graph satisfies the triangle hypothesis in the weighted induction.
Thus the post-switch count is bounded by the independent-set sum
times $t$ raised to the remaining exponent. This suffices since any
exceptional component makes the product strict. If there was none,
the equality conclusions follow directly from the cited proofs.

Replay the integer computations with `python3 -I -B -W error verify_k4_free.py`
and `python3 -I -B -W error verify_modules.py`, in addition to the other
checks in the [overview](README.md).
