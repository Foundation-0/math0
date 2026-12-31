---
title: "27/55, 23/47 and n: sharp bounds for union-closed families with two 3-sets, and for the negative square energy of joins"
slug: sharp-extremal-bounds-union-closed-and-square-energy
date: 2026-12-22
category: solve
tags:
  - extremal-combinatorics
  - union-closed-sets
  - spectral-graph-theory
  - square-energy
  - exact-arithmetic
  - lean4
summary: >-
  A union-closed family containing {1,2,3} and {1,2,4} has one of those four
  points in more than 27/55 of its members; with {1,2,3} and {1,4,5} the
  constant is 23/47. Both are best possible. Separately, every graph join with
  no dominating vertex has negative square energy at least n, with equality at
  the 4-cycle. Neither result settles the conjecture it sits under.
status: draft
---

If a finite union-closed family contains $\{1,2,3\}$ and $\{1,2,4\}$, then one of the points $1,2,3,4$ lies in more than $27/55$ of its members, and no larger constant works. If two graphs are joined completely and no vertex ends up adjacent to all the others, then the squares of the negative eigenvalues sum to at least the number of vertices, and the 4-cycle attains it.

These statements share no objects. They share a method: take a conjecture that is hard globally, fix a local structure inside it, and find the exact point where that structure stops helping. Such a boundary needs a proof on one side and a witness on the other.

| | Union-closed families | Square energy |
|---|---|---|
| Global conjecture | some point lies in at least $1/2$ of the members | $\min(s^+, s^-) \ge n-1$ for connected graphs |
| Local structure | two 3-sets sharing two points, or one | a join with no dominating vertex |
| Exact boundary | $27/55$ and $23/47$ | $s^- \ge n$ |
| Witness | explicit families $F_m$, $m \to \infty$ | $C_4$ |
| What blocks more | the $F_m$ defeat every larger constant | $K_4$ minus an edge fails once a dominating vertex is allowed |

## Part 1: two 3-sets in a union-closed family

A family of sets is union-closed if the union of any two members is a member. [Frankl's conjecture](https://en.wikipedia.org/wiki/Union-closed_sets_conjecture) says that some point then lies in at least half of them. **We do not prove that, and we do not improve any universal constant.**

The question here is local: if the family contains certain small sets, how much frequency is forced on the points of those sets? For a single set the answers are Wójcik's ([*Density of union-closed families*](https://doi.org/10.1016/0012-365X(92)90148-9), 1992): a 3-set forces $4/9$ on one of its points, a 4-set forces $2/5$. We use both as controls. The new case is a pair of 3-sets.

**Theorem 1.** Let $F$ be a finite union-closed family containing $\{1,2,3\}$ and $\{1,2,4\}$, with any number of further points. Some $x \in \{1,2,3,4\}$ lies in strictly more than $\frac{27}{55}|F|$ members. The constant is best possible.

**Theorem 2.** Let $F$ be a finite union-closed family containing $\{1,2,3\}$ and $\{1,4,5\}$, with any number of further points. Some $x \in \{1,2,3,4,5\}$ lies in strictly more than $\frac{23}{47}|F|$ members. The constant is best possible.

### Slice, weigh, add up

Take Theorem 1. Group the members of $F$ by what they contain outside $\{1,2,3,4\}$. Each nonempty group, or fibre, is a family $G$ of subsets of $\{1,2,3,4\}$. It is union-closed, and adding $\{1,2,3\}$ or $\{1,2,4\}$ to a member of $G$ gives another member of $G$, because both triples belong to $F$.

There are 2,216 families with these two properties. Writing $f_x$ for the number of members of $G$ containing $x$, [every one of them satisfies](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/union-closed-frontier-27-55/FranklFrontierBounds.lean#L28)

$$31(f_1 + f_2) + 24(f_3 + f_4) \ge 54\,|G|.$$

Sum over all fibres. The weights total $110$, so the largest of the four frequencies in $F$ is at least $54/110 = 27/55$ of $|F|$. The number of extra points never enters, which is why a finite check covers families of every size.

[Figure 1](#figure-1) weighs one fibre at a time. Tap a set to add it, and every union it forces comes with it. From ∅ alone there are 4 members and the inequality reads 282 against 216. Each of the three tight presets brings the two sides level, and no other fibre on these four points does.

:::figure 1 fibre-weigh pair=124 fibre=start
alt: >-
  The sixteen subsets of 1, 2, 3, 4 in rows by size, joined by a line where one point is added.
  Four of them are members of a fibre. Two stacks beside them compare the weighted counts with
  54 times the number of members.

caption: >-
  The subsets of the base points, in rows by size. White sets were chosen and grey ones are
  forced by them. The coloured stack is the weighted count of each point, and the other is the
  constant times the number of members. By the inequality the coloured stack always reaches the
  dashed line. The second button gives Theorem 2, on five points.
:::

Theorem 2 runs the same way on five points. There are 808,154 possible fibres, and each satisfies

$$41 f_1 + 25(f_2 + f_3 + f_4 + f_5) \ge 69\,|G|, \qquad \tfrac{69}{141} = \tfrac{23}{47}.$$

### Why the bounds are never attained

Suppose every base point had frequency at most $\frac{27}{55}|F|$. All weights are positive, so the four frequencies would be equal and every fibre would be tight, meaning equality in the local inequality. There are only three tight fibres, and all three contain the empty set.

| Tight fibre (writing 12 for $\{1,2\}$) | Size | $(f_1, f_2, f_3, f_4)$ |
|---|---:|---|
| ∅, 1, 2, 12, 123, 4, 14, 24, 124, 1234 | 10 | (6, 6, 2, 5) |
| ∅, 1, 2, 12, 124, 3, 13, 23, 123, 1234 | 10 | (6, 6, 5, 2) |
| ∅, 3, 4, 34, 123, 124, 1234 | 7 | (3, 3, 4, 4) |

Let $U$ be the set of all points outside $\{1,2,3,4\}$ that $F$ uses. The fibre over $U$ contains the empty set, so $U \in F$, and taking unions with $U$ puts every other fibre inside this one. No tight fibre contains another, so all fibres are the same family. None of the three has equal frequencies, a contradiction.

For Theorem 2 there are nine tight fibres, and the same nesting argument works. Either every fibre is the one of size 23, where point 1 is rarer than the others, or every fibre is among the remaining eight, where point 1 is more frequent than the average of the other four.

### The witnesses

The table of tight fibres is also the [recipe for sharpness](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/union-closed-frontier-27-55/verify_frankl_frontier.py#L55). Take one copy of each 10-set fibre and five copies of the 7-set fibre: 55 members in total, with every base point in 27 of them.

[Figure 2](#figure-2) goes through these seven fibres. Press Step to finish one fibre at a time: after six of them the counts are 24, 24, 23 and 23, and the seventh brings all four to 27.

:::figure 2 tesseract pair=124
alt: >-
  A rotating four-dimensional cube whose sixteen corners are the subsets of 1, 2, 3, 4.
  Corners light up as members of a family, and four bars show how often each point has
  appeared, ending level at 27 out of 55.

caption: >-
  The 16 subsets of $\{1,2,3,4\}$ are the corners of a four-dimensional cube, and each edge
  adds one point. The lit corners are the members of one tight fibre. After the seven fibres
  of a full period there are 55 members, and each point lies in exactly 27 of them, just short
  of a half. The second button shows the other pair of 3-sets, whose five points give 32
  subsets.
:::

To build $F_m$, take $7m$ extra points $U$. Over each set $U \setminus \{j\}$ place one of the seven fibres, cycling through them. Over $U$ place all 16 subsets of $\{1,2,3,4\}$. Over the empty set place ∅, 123, 124 and 1234. Two different sets $U \setminus \{j\}$ have union $U$, where everything is allowed, so $F_m$ is union-closed. Its counts are

$$|F_m| = 55m + 20, \qquad \text{frequencies } 27m+11,\ 27m+11,\ 27m+10,\ 27m+10.$$

The largest ratio decreases to $27/55$. For Theorem 2 a period of five fibres has 47 members with every base point in 23, and gives $|F_m| = 47m + 36$ with maximum frequency $23m + 19$.

Raise $m$ in [Figure 3](#figure-3) to see which side of a half the largest ratio lies on. At $m=1$ the commonest base point is in 38 of 75 members, at $m=2$ it is in exactly half, and from $m=3$ on it is below a half and falling towards the gold line without reaching it.

:::figure 3 witness-limit pair=124 m=1
alt: >-
  Forty dots falling from left to right towards a gold line at 27/55. The first dot is above a
  dashed line at one half, the second is on it, and the rest are between the two lines.

caption: >-
  The share of the members of $F_m$ that contain its commonest base point, for $m$ from 1 to
  40. The gold line is the constant of the theorem. Tap a dot or move the slider to read the
  counts, and use the second button for Theorem 2.
:::

### What the witnesses obstruct

A common way to attack Frankl's conjecture is to [choose fixed weights on a few points](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/union-closed-frontier-27-55/README.md?plain=1#L16) and show that the weighted average frequency is large. Over these base points, that approach stops at $27/55$ and $23/47$. On $F_m$ any weighted average is at most the maximum, and the maximum tends to the constant. The best weights are the ones above, so the averaging method reaches the exact limit and then has nothing left.

The witnesses are not close to being counterexamples to Frankl. Each extra point of $F_m$ lies in almost every member. The obstruction says that a proof of $1/2$ from this configuration has to look beyond the base points, or use more than the presence of the two triples.

The general principle, that the best local constant is the value of a finite [linear programme](https://en.wikipedia.org/wiki/Linear_programming), is a routine extension of [Poonen's weight criterion](https://doi.org/10.1016/0097-3165(92)90068-6) and Wójcik's single-set constants. One targeted search did not find $27/55$ or $23/47$ in the literature. That is weak evidence of novelty, and the work of [Vaughan](https://combinatorialpress.com/jcmcc-articles/volume-049/three-sets-in-a-union-closed-family/), [Morris](https://arxiv.org/abs/math/0702348) and [Pulaj on 3-sets](https://arxiv.org/abs/1903.02317) is where an earlier appearance would most likely be.

## Part 2: negative square energy of joins

Let $G$ be a graph on $n$ vertices with [adjacency matrix](https://en.wikipedia.org/wiki/Adjacency_matrix) $A$. Its positive square energy $s^+$ is the sum of the squares of the positive eigenvalues, and $s^-$ is the same sum over the negative ones. [Elphick, Farber, Goldberg and Wocjan](https://arxiv.org/abs/1409.2079) conjectured that $\min(s^+, s^-) \ge n-1$ for every connected graph.

A [join](https://en.wikipedia.org/wiki/Join_(graph_theory)) $G_1 \vee G_2$ takes two nonempty graphs and adds every edge between them. A [dominating vertex](https://en.wikipedia.org/wiki/Universal_vertex) is adjacent to all others, and a cone is a graph that has one. **We work with joins and cones only.** The boundary of what was already known is close by:

- **Cones.** Zhang proved $s^- \ge n-1$ for every cone, with equality only for stars and complete graphs ([arXiv:2409.15504](https://arxiv.org/abs/2409.15504), Corollary 1.11).
- **All connected graphs.** A July 2026 preprint by Liu, Tang and Zhang claims the full conjecture ([arXiv:2607.18031](https://arxiv.org/abs/2607.18031)). We have not checked its proof and use nothing from it. If it is correct, it contains the bound $s^- \ge n-1$ for all joins, which we call Theorem B and [prove directly](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/efgw-square-energy-cones-joins/README.md?plain=1#L67).

The result below asks for one more than the conjecture does.

**Theorem C.** If $G = G_1 \vee G_2$ has no dominating vertex, then $s^-(G) \ge n$. The inequality is strict unless $G$ is a [cograph](https://en.wikipedia.org/wiki/Cograph) (a graph with no [induced path](https://en.wikipedia.org/wiki/Induced_path) on four vertices), and $C_4$ attains equality.

The hypothesis cannot be dropped. $K_4$ [minus an edge](https://en.wikipedia.org/wiki/Diamond_graph) is a join with a dominating vertex, and its $s^-$ is about $3.44$.

[Figure 4](#figure-4) starts at $C_4$, with $s^-$ on the line at $n=4$. Tap one of the two dashed pairs and the graph becomes $K_4$ minus an edge. Two vertices now see all the others, and $s^-$ drops below the line. Try other joins: the bar can only fall short of $n$ while some vertex is ringed.

:::figure 4 join-energy graph=c4 a=2 b=2
alt: >-
  The 4-cycle drawn as a join of two pairs of vertices, with a dashed line inside each pair
  where an edge could be added. A bar for the negative square energy ends exactly at the mark
  for n = 4.

caption: >-
  A join of two small graphs. Every edge between the sides is there, and a tap on a dashed pair
  adds an edge inside a side. The bar stacks the squares of the negative eigenvalues, which add
  up to $s^-$, against the number of vertices $n$. A red ring marks a dominating vertex, and
  then Theorem C does not apply.
:::

### Deleting vertices for profit

Write $A = P - N$, where $P$ and $N$ are [positive semidefinite](https://en.wikipedia.org/wiki/Definite_matrix) and $PN = 0$. Then $s^-(G)$ is the squared distance from $A$ to the positive semidefinite matrices. For a set $S$ of vertices, let $\mathrm{cost}(S)$ be the sum of $N_{ij}^2$ over all pairs with $i$ or $j$ in $S$. Restricting $P$ to the other vertices gives

$$s^-(G) \ge s^-(G - S) + \mathrm{cost}(S).$$

So induction works whenever we can delete $S$ at a cost of at least $|S|$ and stay in the same class of graphs. Zhang's lemma supplies single vertices: **if three vertices induce a path $P_3$, deleting one of them lowers $s^-$ by more than 1.** It does not say which one.

For cones this is enough, because the path can be taken away from the dominating vertex. For Theorem C it is not. The lemma may hand us a vertex $u$ that is the only non-neighbour of some $z$. Delete $u$, and $z$ dominates what is left, so the induction leaves the class.

[Figure 5](#figure-5) has this problem on six vertices. Deleting $u$ costs 1.91, more than the 1 that the induction asks for, but $z$ is then adjacent to every vertex that remains.

:::figure 5 deletion-cost graph=path set=u
alt: >-
  A join on six vertices with u deleted and z ringed in red, because z is now adjacent to all
  that remain. Beside it is a six by six grid of squares, with the row and column of u in gold.

caption: >-
  A join with $w_1,w_2$ on one side and, on the other, a vertex $z$ whose only non-neighbour
  is $u$. The grid holds the squares $N_{ij}^2$. The rows and columns of the deleted set $S$
  are gold, and they add up to $\mathrm{cost}(S)$. Tap vertices to choose another $S$, or use
  the buttons for the block $D$ of the next section and the pair $w_1,w_2$.
:::

### The heavy-block lemma

In the [complement](https://en.wikipedia.org/wiki/Complement_graph) of $G_2$, such a $z$ is a leaf attached to $u$. Collect $u$ with all of its leaves into a block $D$. Deleting the whole block never creates a dominating vertex. In [Figure 5](#figure-5) the block is $\{u,z\}$: it costs 3.35 for its two vertices and leaves $C_4$. A [structure lemma](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/efgw-square-energy-cones-joins/README.md?plain=1#L51) then leaves three cases for each side:

1. it has an induced $P_3$ whose vertices are all safe to delete, and Zhang's lemma applies;
2. it is a cograph;
3. it has at least two disjoint blocks $D$ and $D'$.

If both sides are cographs then so is $G$, and a separate induction on twin vertices gives $s^- \ge n$. The third case is the new one. Either some block costs more than its size, so we delete it and continue, or both blocks are cheap.

[**Heavy-block lemma.**](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/efgw-square-energy-cones-joins/README.md?plain=1#L40) Let $W = \{w_1, w_2\}$ be a nonadjacent pair in $G_1$ and let $D$ be a block in $G_2$. Put

$$c = \tfrac14\left(P_{w_1w_1} + P_{w_2w_2} + 2P_{w_1w_2}\right), \qquad \tau_D = 4\sum_{j \in D}\left(1 - \tfrac12(P_{w_1j} + P_{w_2j})\right)^2.$$

If $\mathrm{cost}(D) \le |D|$, then $4c^2 + 2\tau_D > 4$.

A cheap block pushes its cost onto the other side of the join. Convexity gives $\mathrm{cost}(W) \ge 4c^2 + \tau_D + \tau_{D'}$, and the right side is the average of $4c^2 + 2\tau_D$ and $4c^2 + 2\tau_{D'}$. **When both blocks are cheap, two vertices therefore cost more than 4.**

That surplus pays for leaving the class. If $G_1$ is larger than $W$, then $G - W$ is still a join, and Theorem B gives $s^-(G) > (n-3) + 4 = n+1$. If $G_1 = W$, what remains is $G_2$, which becomes a cone after one more deletion, so $s^-(G_2) \ge n-4$ and $s^-(G) > n$.

### Gluing the pieces

Both $s^+$ and $s^-$ are superadditive (Zhang's paper again): over a partition of the vertices, each is at least the sum of its values on the parts. For $s^+$, a join with sides of sizes $a$ and $b$ contains $K_{a,b}$, so $s^+ \ge ab$. That is at least $n-1$ always, and at least $n$ when both sides have two or more vertices.

**Theorem D.** Suppose $V(G)$ can be partitioned into $k$ sets inducing cones (single vertices count) and any number of sets inducing joins with no dominating vertex. Then

$$\min(s^+(G), s^-(G)) \ge n - k.$$

The graph need not be connected. With cones only, and $k$ equal to the [domination number](https://en.wikipedia.org/wiki/Dominating_set), this is Zhang's bound. Each non-dominating join in the partition covers its vertices without adding to $k$, and if $k = 0$ the bound is $n$.

We did not find Theorems C and D in the sources we read, but this was not a full literature review.

## What the machines checked

| | Union-closed families | Square energy |
|---|---|---|
| Exact checks | [1,490, all pass](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/union-closed-frontier-27-55/verify_frankl_frontier.py) | [35,576, all pass](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/efgw-square-energy-cones-joins/verify_efgw_cones_joins.py) |
| Exhaustive part | all fibres: 2,216 for Theorem 1 and 808,154 for Theorem 2 | all joins with $n \le 7$; all joins with no dominating vertex at $n = 8$ |
| Corrupted inputs rejected | [15 of 15](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/union-closed-frontier-27-55/verify_frankl_frontier.py#L135) | [12 of 12](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/efgw-square-energy-cones-joins/verify_efgw_cones_joins.py#L336) |
| [Lean](https://lean-lang.org) | [4.37.1, no imports](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/union-closed-frontier-27-55/FranklFrontierBounds.lean), no `sorry` | [4.36.0](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/efgw-square-energy-cones-joins/SquareEnergyConesJoins.lean) with [Mathlib](https://github.com/leanprover-community/mathlib4), no `sorry` |

The verifiers use integers and exact fractions only. A corrupted input is a deliberately false claim, such as replacing $27/55$ by $28/55$ or asking for $s^- > n$ at $C_4$. Each has to fail at the check designed to catch it.

[**Union-closed families.**](https://github.com/Foundation-0/math0/tree/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/union-closed-frontier-27-55) Lean proves the $27/55$ lower bound [for every number of extra points](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/union-closed-frontier-27-55/FranklFrontierBounds.lean#L275), in the form "at least". It also proves that $F_m$ is union-closed with the stated counts for all $m$, and that $F_m$ [defeats every larger fraction](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/union-closed-frontier-27-55/FranklFrontierBounds.lean#L428). The two halves encode the extra points differently, and the translation between them is not formalised.

Strictness is the hand argument above plus the Python enumeration, and Theorem 2 is not in Lean. The 2,216 fibres of Theorem 1 are confirmed by [brute force](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/union-closed-frontier-27-55/verify_frankl_frontier.py#L112) over all $2^{16}$ candidate families. The 808,154 of Theorem 2 come from a [single enumeration](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/union-closed-frontier-27-55/verify_frankl_frontier.py#L12) in the verifier.

[**Square energy.**](https://github.com/Foundation-0/math0/tree/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/efgw-square-energy-cones-joins) Lean covers the scalar core: the inequality behind the $P_3$ lemma, the [heavy-block inequality](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/efgw-square-energy-cones-joins/SquareEnergyConesJoins.lean#L86) and the induction arithmetic. Graphs, spectra and the structure lemma are not formalised. Theorem C is a [written proof](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/efgw-square-energy-cones-joins/README.md?plain=1#L73) with a machine-checked scalar core, and it relies on written proofs for the cograph cases. Some of the 35,576 checks are samples: they test the lemmas and do not prove them.

## Still open

- **Frankl's conjecture**, and the exact local constants for other small configurations. The same linear programme applies to any of them, but the number of fibres grows quickly: 2,216 on four points became 808,154 on five.
- **Equality in Theorem C.** $C_4$ is the only equality case up to $n = 8$. Any other would have to be a cograph.
- **The true minimum of $s^-$ over these joins.** For $n = 5, 6, 7, 8$ it is attained by $2K_1 \vee (K_1 + K_{n-3})$, with $s^- - n$ about $0.74$, $1.20$, $1.51$ and $1.75$. We have no proof that this family stays extremal.
- **Lean proofs of Theorems 2 and C** in full.
