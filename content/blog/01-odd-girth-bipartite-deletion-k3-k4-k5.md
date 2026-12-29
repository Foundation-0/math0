---
title: "Making graphs of odd girth 7, 9 and 11 bipartite: N^2/49, N^2/81, N^2/121"
slug: odd-girth-bipartite-deletion-k3-k4-k5
date: 2026-12-22
category: solve
tags:
  - extremal-graph-theory
  - erdos-problems
  - flag-algebras
  - max-cut
  - exact-certificates
summary: "A graph on N vertices with odd girth at least 2k+1 can be made bipartite by deleting at most N^2/(2k+1)^2 edges, proved here for k = 3, 4 and 5 by exact rational certificates. The triangle-free case k = 2, Erdős Problem 23, remains open."
status: draft
---

Take a graph with no short odd cycles and ask how many edges must be deleted before no odd cycles are left. Write $D_2(G)$ for that minimum. Equivalently, colour the vertices with two colours and count the edges whose ends agree: $D_2(G)$ is the smallest count possible, which is the number of edges minus the [maximum cut](https://en.wikipedia.org/wiki/Maximum_cut).

The [odd girth](https://mathworld.wolfram.com/OddGirth.html) of $G$ is the length of its shortest odd cycle. A conjecture [attributed to Erdős](https://doi.org/10.1007/BF01788092) (Conjecture 14.12 in the [survey of Füredi and Simonovits](https://arxiv.org/abs/1306.5167)) says that every graph on $N$ vertices with odd girth at least $2k+1$ satisfies

$$D_2(G) \le \frac{N^2}{(2k+1)^2}.$$

The bound cannot be improved for any $k$. Replace each vertex of the cycle $C_{2k+1}$ by $m$ independent copies and each edge by a complete join. This balanced blow-up has $N=(2k+1)m$ vertices and needs $m^2$ deletions, so it meets the bound with equality.

[Figure 1](#figure-1) draws the case $k=5$ with $m=7$, a graph on 77 vertices. Press *Step* in the drawing below to send one vertex across the cut: seven edges leave the gold list, seven others join it, and the count stays at 49. Changing the cycle or $m$ keeps the number of gold edges equal to $N^2/(2k+1)^2$.

:::figure 1 blow-up n=11 m=7
alt: >-
  A rotating ring of eleven columns of seven vertices, each column joined completely to the
  next. Vertices are coloured by the side of a cut. One gold bundle of 49 edges, the ones that
  must be deleted, travels round the ring.

caption: >-
  The extremal graph: each vertex of an odd cycle becomes $m$ copies, joined completely to
  the copies next door. The two colours are the sides of a cut, and the gold edges have both
  ends on one side, so they have to go. A class can cross over one vertex at a time, and the
  count stays at $m^2=N^2/(2k+1)^2$ throughout. Drag to turn the ring.
:::

The [problem numbered 23 in the Erdős collection](https://www.erdosproblems.com/23) is the case $k=2$: triangle-free graphs and $N^2/25$. That case remains open, and nothing below settles it. What we prove is the next three cases, for every finite simple graph and every $N$.

| Hypothesis | Bound | Sharp on |
|---|---|---|
| odd girth at least 7 ($k=3$) | $D_2(G)\le N^2/49$ | balanced blow-ups of $C_7$ |
| odd girth at least 9 ($k=4$) | $D_2(G)\le N^2/81$ | balanced blow-ups of $C_9$ |
| odd girth at least 11 ($k=5$) | $D_2(G)\le N^2/121$ | balanced blow-ups of $C_{11}$ |

## Colouring pairs by walk length

The proofs are [flag algebra](https://doi.org/10.2178/jsl/1203350785) arguments: sample a few random vertices, record the pattern they form, and show that a suitable combination of pattern densities is a [sum of squares](https://en.wikipedia.org/wiki/Sum-of-squares_optimization) plus terms already known to be nonnegative. If the pattern records only edges and non-edges, a missing $C_9$ is invisible to a sample of four or five points.

So we record more. Colour a pair of vertices by the length of a shortest walk of positive length between them if that length is at most $k-1$, and by $0$ otherwise. Colour 1 is an edge. Every graph has this colouring, so no special subclass is being chosen.

Long odd cycles now become rules on three points. If the three pairs have colours 3, 3 and 3, the walks join into a closed walk of length 9, which contains an odd cycle of length at most 9. At odd girth 11 that triple cannot occur. For $k=5$ there are 14 forbidden triples of this kind, counting those that contradict the meaning of the colours.

[Figure 2](#figure-2) lists all 35 triples for $k=5$ and strikes out the 14. Compare 3, 3, 3 with 3, 3, 4: the second closes into a walk of 10 steps, which is even, so it is allowed. The triple 1, 1, 4 shows a contradiction of the other kind, because two edges already make a walk of length 2 and the third pair cannot then have colour 4.

:::figure 2 walk-triple k=5 triple=333
alt: >-
  Three points joined in pairs by walks of three steps each, with a dot walking round the
  closed walk of nine steps. Beside them is a table of the 35 triples of colours, with 14 of
  them struck out in red.

caption: >-
  Three points, each pair joined by a walk as long as its colour. The dot goes round the walks
  that rule the triple out. Choose any triple in the table, and the line under the drawing says
  why it can or cannot occur. The buttons $k=3$ and $k=4$ give the shorter tables.
:::

There is a limit to how few colours can work. A three-point rule using positive colours up to $c$ sees closed walks of length at most $3c$, so it can exclude $C_{2k-1}$ only when $c$ is at least

$$c_{\min}(k)=\left\lceil\frac{2k-1}{3}\right\rceil.$$

[This is sharp](https://github.com/Foundation-0/math0/blob/433237f5e94cfcf996dc2a7d099ee195a2684ce3/studies/erdos23-odd-girth-9-and-stability/REPORT_GIRTH9_AND_STABILITY.md?plain=1#L198): at $c_{\min}(k)$ some triple on $C_{2k-1}$ is already forbidden. The barrier concerns three-point rules in this colouring only, and other proofs may avoid it.

In [Figure 3](#figure-3) the cycle to exclude is $C_9$, and three walks with colours up to 2 leave three of its edges uncovered. Raise the largest colour to 3 and the walks close round it. Then set $k$ to 6: the cycle is $C_{11}$, three walks of 3 fall short by two edges, and colour 4 is needed.

:::figure 3 colour-reach k=5 c=2
alt: >-
  A cycle of nine vertices with three coloured walks of two edges laid end to end along it.
  They cover six edges, and the three that are left are dashed in red.

caption: >-
  The cycle $C_{2k-1}$ that has to be excluded, with three walks of at most $c$ steps laid end
  to end along it. When they close round the whole cycle, a triple of colours is forbidden. The
  red dashes are the edges they cannot reach.
:::

## The certificates for k = 3, 4 and 5

Each proof reduces to a finite list of patterns, taken up to reordering the sampled points (an orbit), and an exact check that a fixed rational combination has the right sign on every one.

| | $k=3$ | $k=4$ | $k=5$ |
|---|---:|---:|---:|
| Bound | 1/49 | 1/81 | 1/121 |
| Sampled points | 5 | 5 | 4 |
| Colours, including 0 | 3 | 4 | 5 |
| Points labelled by a minimum cut | no | no | yes |
| Pattern orbits | 127 | 777 | 1,359 |
| Cut inequalities | 28 | 79 | 260 |
| Positive semidefinite blocks | 8 | 14 | 11 |
| Tight orbits | 32 | 73 | 190 |

The cut inequalities come from random recolourings. Choose root vertices, then let every other vertex pick a side with a probability that depends on its colours to the roots. Whatever cut results, it costs at least $D_2(G)$.

The tight orbits are those where the combination equals zero. In all three cases they are the patterns that occur in the blow-up of $C_{2k+1}$ (for $k=5$, together with a minimum cut), so each certificate is tight only where the extremal graph requires it.

## What broke at k = 5

The barrier gives $c_{\min}(5)=3$, so the four colours $\{0,1,2,3\}$ already exclude $C_9$ through the triple $(3,3,3)$. With four colours and four sampled points, our first floating-point search seemed to pass at $1/120$ and fail at $1/121.5$, which would have placed the threshold almost on top of the conjectured $1/121$.

That reading carried no information. The margins were about $7\times10^{-10}$ and $-6\times10^{-11}$, which is solver noise around zero. The pool of cut inequalities included the minimum cut itself, whose negative was already available as a free term, so the trivial solution with margin $t=0$ was always there. The same code also "passed" at $1/25.5$ for $k=2$, a constant that $C_5$ refutes.

With the redundant row removed, the margin at four colours is positive at $1/101$ and negative at $1/102$. Four colours exclude the right cycle, and at four points they still stop well short of $1/121$. This wall is floating-point evidence, and we have no exact obstruction.

Our guess at the reason is that two vertices of $C_{11}$ are at distance at most 5, and with only four colours the distances 4 and 5 both read as 0. Adding colour 4 separates them. The certificates for $k=3$ and $k=4$ already had this property on $C_7$ and $C_9$.

Five colours $\{0,1,2,3,4\}$ gave clear positive margins up to $1/120.5$. At $1/121$ the problem has to be solved on its tight face, meaning with every pattern of the extremal graph held at exactly zero, and there the first attempt stalled at $t=0$ again.

The missing patterns were split cuts. In a blow-up of $C_{11}$, a class whose two neighbouring classes lie on opposite sides can be divided between the sides at no extra cost. A single $C_{11}$ shows 157 tight orbits; allowing split classes gives 190. With all 190 imposed the face problem became strictly feasible, and the numerical solution could be rounded to exact rationals.

[Figure 4](#figure-4) divides one such class. Every copy moved across takes seven deletions off the edges to one neighbour and adds seven on the other, so the total is 49 wherever the slider stands. Put the neighbours on the same side and every copy moved across costs 14 more.

:::figure 4 split-class where=opposite s=3
alt: >-
  Three columns of seven vertices. The middle column is divided between the two sides of a cut,
  with 28 gold edges to the column before it and 21 to the column after it. A small ring shows
  where this class sits in the blown-up cycle.

caption: >-
  One class of seven copies in the blow-up of $C_{11}$, between its two neighbouring classes,
  with the whole ring beside it. Gold edges have both ends on one side of the cut, $B$ is how
  many there are in the whole graph, and $m=7$. Tap a copy or move the slider to send copies
  across.
:::

## The k = 5 argument

Suppose some graph of odd girth at least 11 has $D_2(G)>N^2/121$. Put probability weights on its vertices and choose them to maximise the cost $F$ of the cheapest cut. Then $F>1/121$, and a random cut shows $F<1/4$. This is an optimisation over one finite graph, so no limiting argument is needed.

At the maximum, some random mixture of cheapest cuts treats all vertices of positive weight equally: on average, each has neighbours of total weight $2F$ on its own side ([Gordan's theorem](https://en.wikipedia.org/wiki/Farkas%27_lemma)). This supplies 42 stationarity identities, alongside 8 identities saying that a minimum cut costs exactly $F$. Together with the cut labels, they let four sampled points do the work that took five before.

These identities contain the unknown $F$, so checking the certificate at $F=1/121$ alone would leave a gap. The combination is affine in $F$. We therefore check all 1,359 orbits at both $F=1/121$, where every value is at most zero, and $F=1/4$, where every value is strictly negative. Everything between is then strictly negative, which contradicts an expectation that must be nonnegative.

The arithmetic uses only integers and fractions. The 11 blocks are certified [positive semidefinite](https://en.wikipedia.org/wiki/Definite_matrix) by 234 positive rational pivots, and [ten deliberately corrupted certificates](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/erdos23-odd-girth-11-k5/verify_erdos23_k5.py#L248) are all rejected.

## Blow-ups and split classes

Passing between a graph and its blow-up $G[m]$ needs $D_2(G[m])=m^2D_2(G)$. One direction is immediate, since a cut of $G$ lifts. The other needs care, because a cut of $G[m]$ may split a class of twins, and a split might in principle be cheaper.

It never is. Take any cut of $G[m]$ with cost $B$ and pick one random representative from each class. The cut this induces on $G$ has expected cost $B/m^2$, so $D_2(G)\le B/m^2$. Hence the scaling is exact, the blow-ups of $C_{2k+1}$ need exactly $m^2$ deletions, and the conjecture for multiples of $2k+1$ is equivalent to the bound for all $N$.

[Figure 4](#figure-4) shows $B/m^2$ for its cut. It is 1, the cost of $C_{11}$ itself, at every split between opposite neighbours, and it rises above 1 with the first copy that crosses between neighbours on the same side.

## Stability for k = 3 and k = 4

Let $n=2k+1\in\{7,9\}$ and let $\varepsilon=1-n^2D_2(G)/N^2$ measure how far $G$ is from the bound. The certificates also [control the degrees](https://github.com/Foundation-0/math0/blob/433237f5e94cfcf996dc2a7d099ee195a2684ce3/studies/erdos23-odd-girth-9-and-stability/REPORT_GIRTH9_AND_STABILITY.md?plain=1#L252):

$$\frac1N\sum_v\left(\frac{d(v)}N-\frac2n\right)^2\le C_n\,\varepsilon,\qquad C_7=650,\quad C_9=2942.$$

It follows that [equality holds only for balanced blow-ups](https://github.com/Foundation-0/math0/blob/433237f5e94cfcf996dc2a7d099ee195a2684ce3/studies/erdos23-odd-girth-9-and-stability/REPORT_GIRTH9_AND_STABILITY.md?plain=1#L232) of $C_n$. Near equality, $G$ can be [turned into a balanced blow-up](https://github.com/Foundation-0/math0/blob/433237f5e94cfcf996dc2a7d099ee195a2684ce3/studies/erdos23-odd-girth-9-and-stability/REPORT_GIRTH9_AND_STABILITY.md?plain=1#L273) (class sizes differing by at most one) by changing $O(\varepsilon^{1/3}N^2)$ edges. We do not claim that the exponent $1/3$ is optimal, and the linear rate $O(\varepsilon N^2)$ is open.

## How the proofs were checked

**k = 3.** The bound and its [sharpness](https://github.com/Foundation-0/math0/blob/8cee03834ed45f8728ea92480e0ea1c59e6d2eff/studies/erdos23-odd-girth-7-sharp/Erdos23EndToEnd.lean#L1965) are checked by the [Lean 4 kernel](https://github.com/Foundation-0/math0/blob/8cee03834ed45f8728ea92480e0ea1c59e6d2eff/studies/erdos23-odd-girth-7-sharp/Erdos23EndToEnd.lean#L1868), and a [separate rational certificate](https://github.com/Foundation-0/math0/blob/92341fd1e8456abdf56422e90db7d8ccd876ad71/studies/erdos23-odd-girth-9-and-stability/probe_erdos23_neighbors.py#L1051) gives the same bound.

**k = 4.** This rests on an [exact rational certificate](https://github.com/Foundation-0/math0/blob/92341fd1e8456abdf56422e90db7d8ccd876ad71/studies/erdos23-odd-girth-9-and-stability/probe_erdos23_neighbors.py#L1123). The [verifier shared by](https://github.com/Foundation-0/math0/blob/92341fd1e8456abdf56422e90db7d8ccd876ad71/studies/erdos23-odd-girth-9-and-stability/probe_erdos23_neighbors.py) $k=3$ and $k=4$ rejects all [57 tampered variants](https://github.com/Foundation-0/math0/blob/92341fd1e8456abdf56422e90db7d8ccd876ad71/studies/erdos23-odd-girth-9-and-stability/probe_erdos23_neighbors.py#L815) in its test suite.

**k = 5.** Here there is an [exact rational certificate](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/erdos23-odd-girth-11-k5/ERDOS23_K5_CERT.json) and a [second verifier](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/erdos23-odd-girth-11-k5/independent_verify_k5.py) sharing no code with [the first](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/erdos23-odd-girth-11-k5/verify_erdos23_k5.py). The second verifier was written by a separate AI agent instructed to break the proof. It worked from the [written argument](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/erdos23-odd-girth-11-k5/README.md) and the certificate, without our project notes, and opened the original verifier only after its own was running.

The audit passed the mathematics and found no gap. Its program reproduced the 1,359 orbits, both endpoint checks, the 234 pivots and the 190 tight orbits.

It also compared the certificate's orbit sums with direct calculation on [23 test cases](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/erdos23-odd-girth-11-k5/independent_verify_k5.py#L483), 6,248,249 ordered quadruples in total, and every case agreed. Eleven cases are [bipartite](https://en.wikipedia.org/wiki/Bipartite_graph) and twelve have odd girth 11 or more, including cycles, a [Möbius ladder](https://en.wikipedia.org/wiki/M%C3%B6bius_ladder), [generalised Petersen graphs](https://en.wikipedia.org/wiki/Generalized_Petersen_graph), a [Cayley graph](https://en.wikipedia.org/wiki/Cayley_graph) and uneven blow-ups.

The disagreements along the way were informative. The auditor's first reconstruction failed 333 endpoint tests, because our write-up had left two indexing conventions implicit. The audit also showed that the stationarity identities can [fail at uniform weights](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/erdos23-odd-girth-11-k5/independent_verify_k5.py#L452): on $C_{11}$ plus an isolated vertex, one of them is off by $-5/15552$. The proof uses them only at the maximising weights, where they hold.

This is still a machine check of a machine-found certificate. It has not been refereed by a person, and it is weaker assurance than a [Lean proof](https://en.wikipedia.org/wiki/Lean_(proof_assistant)).

## Prior work

For triangle-free graphs, [Erdős, Faudree, Pach and Spencer](https://doi.org/10.1016/0095-8956(88)90057-3) proved $N^2/18$. [Balogh, Clemen and Lidický](https://arxiv.org/abs/2103.14179) improved this to $N^2/23.5$ and confirmed $N^2/25$ outside an intermediate range of edge densities. [Erdős, Győri and Simonovits](https://zbmath.org/0785.05052) had treated the dense range.

[Korándi, Roberts and Scott](https://arxiv.org/abs/2004.10685) determine which $K_{r+1}$-free graphs are farthest from being $r$-partite when the number of edges is close to [Turán's maximum](https://en.wikipedia.org/wiki/Tur%C3%A1n%27s_theorem). For $r=2$ this is the same distance $D_2$, in the dense triangle-free setting.

[Beke and Janzer](https://arxiv.org/abs/2309.13027) work with odd cycle blow-ups as extremal graphs for a different quantity, the number of odd cycles of a given length. Neither paper states the deletion bounds above.

Some cases under a minimum degree condition were already within reach. [Messuti and Schacht](https://arxiv.org/abs/1602.03904) show that odd girth at least $2k+1$ and minimum degree above $3N/(4k)$ force a [homomorphism](https://en.wikipedia.org/wiki/Graph_homomorphism) to $C_{2k+1}$. Deleting the edges between the cheapest pair of consecutive classes then gives $N^2/(2k+1)^2$.

We found no earlier proof of the unrestricted bound for $k=3$, $4$ or $5$. We have not searched [MathSciNet](https://en.wikipedia.org/wiki/MathSciNet), so the claim of novelty is provisional, and a pointer to anything we missed would be welcome.

## What remains open

- **k = 2.** Whether $N^2/25$ holds for all triangle-free graphs, which is Erdős Problem 23 itself.
- **k = 5 beyond the bound.** We have not proved that balanced blow-ups of $C_{11}$ are the only equality cases, and we have no stability statement.
- **Formalisation.** Neither $k=4$ nor $k=5$ has a Lean proof yet.
- **k at least 6.** Nothing is proved. The certificates so far use $k$ colours for case $k$, but three cases do not establish a pattern, and the list of patterns grows quickly.

The [Lean development](https://github.com/Foundation-0/math0/blob/8cee03834ed45f8728ea92480e0ea1c59e6d2eff/studies/erdos23-odd-girth-7-sharp/README.md) for $k=3$ is in [pull request 309](https://github.com/Foundation-0/math0/pull/309), and the $k=3$ and $k=4$ [certificates](https://github.com/Foundation-0/math0/blob/92341fd1e8456abdf56422e90db7d8ccd876ad71/studies/erdos23-odd-girth-9-and-stability/README.md) are in [pull request 310](https://github.com/Foundation-0/math0/pull/310). Both are open and not yet merged.

The $k=5$ certificate and its two verifiers are in [pull request 311](https://github.com/Foundation-0/math0/pull/311), which is also open. The certificate has [SHA-256](https://en.wikipedia.org/wiki/SHA-2) `9486070a64a341defddc8e3dd96d457e83449d86e7f29a1ad37bd7678309179a`.
