# Filling deficits along tree neighborhoods

Work in the decorated graph formulation [(*)](REDUCTIONS.md). Write $H$ for
the graph before adding leaves, with $c_v=d_H(v)+l_v-4\ge0$. The radius-ten
ball means the induced graph on all vertices at distance at most ten in $H$.
A vertex with $c_v=0$ is called a zero vertex. A low vertex of the original
graph has degree below four.

**Theorem.** Keep the hypothesis that the original degree-five vertices
with no low neighbor induce a triangle-free graph. Suppose each zero vertex
with $l_v>0$ meets at least one of the two conditions below.

1. It has no zero neighbor in $H$.
2. Its radius-ten ball is a tree of zero vertices.

Then (*) holds on every such decorated component with leaves. Consequently
the connected comparison $D_4\le i$ holds at average degree at most
four, with equality precisely in the 4-regular case. In particular, for
a subquartic $H$ with $l_v=4-d_H(v)$ this proves (*) if the girth is at
least 22 and some vertex has degree below four. The girth condition here
is just a convenient sufficient condition for the local tree hypothesis.
The first alternative above is supplied by [SITES.md](SITES.md).

## Replacing four leaves by a center

Use the ratio

$$
 R=\frac{F_c(H)}{t^{\sum_v(c_v+l_v)}Z_H(2^{-l})}.
$$

Its square is the potential on the decorated graph. It multiplies on
disjoint unions. Let $U$ consist of all zero vertices with $l_v>0$ that
satisfy condition 2. Vertices meeting both conditions can be included
in $U$. Put $M=\sum_{v\in U}l_v$. We track these designated vertices
and their copies until their leaf counts reach zero.

Take four copies. For one designated vertex connect its four copies to a
new center, decrementing each of their leaf counts by one. This keeps
their allowances zero and gives the center degree four with no leaves.
The denominator exponent decreases by four. We can do this for many
vertices at once, subject to a distance condition below.

First consider one operation on four roots $v_1,\ldots,v_4$ of the same
current degree $d\le3$, each having a radius-ten tree of zero vertices.
Suppose the balls are disjoint with no edges between them. In each of
the two models, condition on the configuration outside the four balls
**before** this operation. Use $p_j$ for the conditional occupation
probability of $v_j$ in the uniform admissible-complement model, and
$w_j$ in the independent-set model with weights $2^{-l}$. The exteriors
for these two models need not agree.

Within each ball both models are independent-set models. A zero vertex
forbids all its neighbors if selected. Thus crossing edges can only
force boundary vertices absent, and fixing the exterior makes the four
balls independent. In the first model the conditional count multiplier
is $1+\prod_j(1-p_j)$ by considering the new center absent or present.
In the second model the four activities double. With the center absent
the multiplier is $\prod_j(1+w_j)$, and with it present the contribution
is $\prod_j(1-w_j)$. Including the exponent change, we claim

$$
 2\left(1+\prod_j(1-p_j)\right)
 >\prod_j(1+w_j)+\prod_j(1-w_j). \tag{1}
$$

Since (1) holds for **every pair** of exteriors, averaging in the respective
original measures proves that $R$ strictly increases. This comparison
does not require independence of the exteriors or identical boundary laws.

## Local certificate for (1)

Use a joint enclosure for the two probabilities on each rooted subtree,
with its parent absent. Every boundary pair belongs to $[0,1/2]^2$.
Shorter branches terminating before distance ten have their actual degree.
If an internal nonroot vertex has $k$ children, it has $3-k$ leaves.
For child pairs $(p_i,w_i)$ set $a=\prod_i(1-p_i)$ and
$b=\prod_i(1-w_i)$. At the vertex the pair is

$$
 \left(\frac{a}{1+a},\frac{b}{2^{3-k}+b}\right).
$$

This follows by comparing the choices with and without the vertex,
since the child subtrees separate when it is absent. At the root use
$4-d$ in place of $3-k$.

[verify_stars.py](verify_stars.py) bounds both coordinates in multiples
of $1/500$. Starting at the boundary, nine layers suffice to bound the
children of the root. For an upper bound on a pair use lower bounds on
the child pairs, and conversely. At each layer take all $k=0,1,2,3$
and form products one child at a time, rounding each product and the
final fractions outward. Only coordinatewise dominated bounds are
discarded. This retains an upper pair above and a lower pair below every
actual pair, by induction. The two coordinates always use the same
child count, which matters to the estimate.

The gap in (1) decreases in each coordinate and is affine in each
pair separately. For each $d$, the checker verifies that every upper
pair at the root is dominated by a convex combination of a short list
of pairs. Thus it suffices to check (1) on all four-element multisets
from that list. The smallest gap after multiplication by $500^4$ is
1,264,544,190. The calculation is exact.

## Filling all the designated vertices

Here is a way to make the operations with no bound on the order of $H$
or on the degrees outside the balls. It suffices to reduce the **maximum**
designated leaf count by one in each round. At most four rounds then
suffice. The graph at the start of any round may be disconnected.

Let $s>0$ be the number of designated vertices still having leaves.
Take a finite graph cover of $K_{4,s}$ of girth greater than 24, with
$r$ sheets. A cover here has $r$ copies of each vertex, with a perfect
matching between the fibers of each adjacent pair of vertices.

Such covers exist by an elementary construction. Starting from a finite
graph with edge set $E$, replace each vertex by copies indexed by
$\{0,1\}^E$. Over each edge $e$, join indices differing just in bit
$e$. A simple cycle upstairs projects to a closed walk with no immediate
reversal, so its length is at least the old girth. At equality it must
project to a shortest simple cycle, which cannot return all the bits to
their original values. Thus each iteration strictly raises finite girth,
and composition still gives a cover. A forest needs no change.

Use the $4r$ vertices over the four-element side as labels for disjoint
copies of the current $H$. On the other side, each of the $s$ original
labels corresponds to one designated vertex. Install the $rs$ centers
one at a time. Connect a center to the vertex of its label in each of the
four incident copies, decreasing the leaf counts as above. By the matching
property, each designated vertex in each copy is used once. Thus the
roots for a given operation have the same degree when it is performed.

To check distances, contract the copies of $H$ to the corresponding
labels in the cover. A simple path projects, after suppressing steps
inside copies, to a walk with no repeated edges. This uses that there is
only one joining edge for each incidence. A path of length at most 21
between two proposed roots would therefore close up through the proposed
center to give a nonempty closed trail of length at most 23 in the cover.
This contradicts its girth, so the four balls are disjoint with no edges
between them.

The radius-ten ball of any designated vertex also stays a tree of zeros
throughout the round. Indeed, every shortest path from it of length at
most ten projects to a simple path or a point. For each copy reached,
the projected path to that copy is unique by girth. Thus the part of the
ball in that copy lies in the old radius-ten ball around a single
designated vertex, either the starting vertex or the entry vertex from
the last center. These old balls are trees of zeros and all centers
are zeros. Finally, a cycle in the new ball would give one of length at
most 21 by taking a breadth-first tree and a non-tree edge. It cannot
lie in one old copy, and if it uses a center it projects to a forbidden
short closed trail.

Consequently $R_{\rm new}>R^{4r}$ in every nonempty round by (1).
Undesignated zero vertices with leaves retain condition 1. The vertices
with $c_v=1$ and $l_v=0$ retain their induced graph. When all rounds are
finished, [SITES.md](SITES.md) gives $R\le1$ on every resulting component,
so $R<1$ initially if any operation was needed. If no operation was
needed, the same conclusion for components with leaves follows directly
from that note. The reduction in [REDUCTIONS.md](REDUCTIONS.md) gives
the stated connected theorem and equality.

Run `python3 -I -B -W error verify_stars.py` for the local certificate.
