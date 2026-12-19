# How many critical vertices can a random order produce?

A vertex can be last in several edges and first in several others at the same time. Counting every pair of these edges separately can therefore overstate the probability of a failed colouring. We can bound that probability at each vertex by **splitting repeated occurrences of the other vertices**. There is a cost to concentrating the degrees at the vertices where the resulting bound is weakest, since too many large degrees leave too few pairs of edges meeting in exactly one point.

**Theorem.** For $n=5,6,7,8,9$ respectively, the minimum number $m(n)$ of edges in an $n$-uniform hypergraph without a proper two-colouring satisfies

```math
(m(5),m(6),m(7),m(8),m(9))\ \ge\ (33,67,135,276,565)
```

coordinatewise. The proof uses the rational inequalities verified by [contacts.py](contacts.py). We do not determine these five minima or the asymptotic order in [Erdős problem 901](https://www.erdosproblems.com/901). The equivalent formulation with chromatic number three follows by taking an edge-minimal obstruction. Colour the remainder after deleting one edge, then give a single vertex of that edge a third colour.

## The two necessary inequalities

Fix $n$ and put $m$ one below the claimed lower bound. Suppose there is an obstruction with at most $m$ edges. Take one with the smallest number $v$ of vertices. Any two vertices must lie together in an edge, since otherwise we could identify them, discard duplicate edges and pull back any proper colouring. This reduction is due to Goldberg and Russell. Also $v\ge 2n-1$, since two classes of size at most $n-1$ suffice below that. We may add distinct edges up to $m$ since $\binom{2n-1}{n}\ge m$ in each case. Pair coverage gives

```math
v(v-1)\le mn(n-1),\qquad
d_i\ge d_0=\left\lceil\frac{v-1}{n-1}\right\rceil,
\qquad \sum_i d_i=mn
```

for the vertex degrees $d_i$. These bounds make the remaining calculation finite.

In a uniformly random order call a vertex critical if it is last in one edge and first in another. Every order of an obstruction has a critical vertex by [Pluhár's greedy argument](https://doi.org/10.1002/rsa.20267). Process the vertices in order, using red unless this completes a red edge, in which case use blue. A monochromatic edge must be blue and its first vertex was forced blue by an edge ending there.

Let $w=n-1$ and $\gamma$ count **ordered** pairs of edges meeting in one point. Write $L_k=\binom{k}{w}$ and $R_k=\binom{v-1-k}{w}$. By [Grill and Linzmayer, equation (8)](https://arxiv.org/abs/2403.05674v3),

```math
1\le\sum_{k=0}^{v-1}
\frac{\min\{mnL_k\binom{v-n}{w},\ mnR_k\binom{v-n}{w},\,
                 \gamma L_k R_k\}}
     {v\binom{v-1}{w}\binom{v-n}{w}}. \tag{1}
```

Indeed at position $k+1$ we can count possible last vertices, possible first vertices or both. In the third count the common vertex has probability $1/v$ of occupying that position. Its two disjoint sets of $w$ companions must land on opposite prescribed sides. The first two counts each use $mn$ choices of incident edge and vertex. Taking the minimum at each position bounds the expected number of critical vertices from above.

Let $g$ be the least integer between $0$ and $m(m-1)$ satisfying (1). If none exists this $v$ is impossible. Put $j_i=d_i-d_0$ and $E=mn-vd_0$. The identity that links the two counts is

```math
\sum_i d_i(d_i-1)
=\sum_{e\ne f}|e\cap f|
\le (n-1)m(m-1)-(n-2)\gamma .
```

Each singleton intersection uses only one of the $n-1$ points allowed for distinct edges. Therefore

```math
\sum_i j_i=E,\qquad
\sum_i j_i(j_i-1)\le B
=(n-1)m(m-1)-(n-2)g-vd_0(d_0-1)-2d_0E. \tag{2}
```

Either $E<0$ or $B<0$ rules out the row immediately.

## Splitting at one vertex

Independently label vertices uniformly in $[0,1]$ to generate the order. Given label $x$ at vertex $i$, call each incident edge with $i$ removed a link. Each other vertex is left independently with probability $x$ and right otherwise. Criticality requires at least one wholly left link and at least one wholly right link.

**Splitting lemma.** Replace any vertex in the links by independent copies, partitioning its occurrences arbitrarily among the copies. This can only increase the conditional probability of criticality, allowing equality.

Fix all other signs. Among the links unaffected by the replacement, if both sides already have a witness the event is certain. If neither has one, the event before splitting is impossible because all remaining links need the same vertex. If just one side has a witness, we need the other sign on a vertex for which the rest of some affected link already has that sign. With no eligible link both probabilities are zero. Otherwise the chance changes from $p$ to $1-(1-p)^r$ for $r\ge1$ eligible copies and $p=x$ or $1-x$. This proves the lemma by conditioning. The splitting is local to the probability estimate at $i$. Different vertices can use different splittings.

With $d$ links, separating all occurrences therefore gives the upper bound

```math
p(d)=\int_0^1\big[1-(1-x^w)^d-(1-(1-x)^w)^d
                       +(1-x^w-(1-x)^w)^d\big]\,dx . \tag{3}
```

We can retain some forced intersections. Form a graph on the links by joining two whenever they share a vertex. Its independence number is at most $h=\lfloor(v-1)/w\rfloor$. In each of the following choices, detach every occurrence except those explicitly kept together.

* **Pairs.** A maximal matching leaves at most $h$ unmatched links. Keep $t=\max(0,\lceil(d-h)/2\rceil)$ matched pairs, each sharing one vertex, with all other links separate.
* **Triples.** Remove connected triples of links successively until none remains. For $q$ removed triples the remaining $r=d-3q$ links form a matching and isolated links. If the matching has $s$ edges, $r-s\le h$ by taking one link from each component. Keep $t=\max(0,r-h)$ pairs, one shared vertex each. A connected triple either has a common vertex, which we keep as a star, or has a path through all three links, whose two contacts must then be distinct. Keep just these contacts. Take the maximum over $0\le q\le\lfloor d/3\rfloor$ with $2t\le r$ and over all numbers of stars between $0$ and $q$.

The resulting groups are independent given $x$. In one group let $A(x)$ denote the probability that some link is wholly left and $D(x)$ the probability of witnesses on both sides. With $y=1-x$, inclusion and exclusion give

| Group | $A(x)$ | $D(x)$ |
| --- | --- | --- |
| Single | $x^w$ | $0$ |
| Pair | $2x^w-x^{2w-1}$ | $0$ |
| Star | $3x^w-3x^{2w-1}+x^{3w-2}$ | $0$ |
| Path | $3x^w-2x^{2w-1}-x^{2w}+x^{3w-2}$ | $2x^w y^w$ |

Only the two ends of a path can witness opposite sides within a group. For groups indexed by $l$ the required integral is

```math
\int_0^1\left[1-2\prod_l(1-A_l(x))
   +\prod_l(1-A_l(x)-A_l(y)+D_l(x))\right]\,dx . \tag{4}
```

The factor two uses symmetry **after integration**. Write $p(d)$ for the bound from the chosen rule. In every case the second necessary inequality is $1\le\sum_i p(d_i)$, by the same critical vertex argument.

## A finite dual and its limit with pairs

For each remaining $v$ find $a,b,c$ with $b\ge0$ such that

```math
\begin{aligned}
p(d_0+j)&\le c+aj+bj(j-1)
  &&(0\le j\le\min(E,m-d_0),\ j(j-1)\le B),\\
vc+aE+bB&<1.
\end{aligned} \tag{5}
```

The first line covers every possible integral excess. Summing it and using (2) contradicts the second necessary inequality. Thus these three coefficients give a dual certificate even if the numbers of vertices of each degree are relaxed to nonnegative real variables.

At $n=5,m=32,v=21$ the pair rule loses just enough information to matter. With $\gamma=880$ the degree profile consisting of thirteen fives, one eleven and seven twelves has total degree $160$, satisfies (1) and has $\sum j_i(j_i-1)=324\le358$ using that value of $\gamma$ in (2). Yet

```math
13p_{\rm pair}(5)+p_{\rm pair}(11)+7p_{\rm pair}(12)
=\frac{27395150703507599}{27382523717448900}>1 .
```

This is a feasible profile in the relaxation. We make no assertion that it comes from a hypergraph. It rules out any certificate of form (5) using that pair rule at this vertex count. The triple rule gives $g=879$, $E=55$, $B=361$ and

```math
10^{10}(c,a,b)=(237461198,86389674,630591),\qquad
vc+aE+bB=\frac{9965760579}{10^{10}}.
```

The calculation uses triples only in this row, pairs at $(n,v)=(5,20)$ and for $n=6$, and singles elsewhere. The last column below is the maximum of $10^{10}(vc+aE+bB)$ over the rows needing (5). All entries are strictly below $10^{10}$.

| $n$ | Excluded $m$ | Range of $v$ | Rows needing (5) | Maximizing $v$ | Scaled maximum |
| --- | --- | --- | --- | --- | --- |
| 5 | 32 | 9–25 | 6 | 21 | 9965760579 |
| 6 | 66 | 11–45 | 16 | 32 | 9921568628 |
| 7 | 134 | 13–75 | 29 | 49 | 9876797511 |
| 8 | 275 | 15–124 | 60 | 78 | 9869308940 |
| 9 | 564 | 17–202 | 115 | 113 | 9974239480 |

For reproducibility, `gamma_floor` uses monotonicity of (1) and the integer sentinel $m(m-1)+1$ for failure. The integrals use $\int_0^1 x^k\,dx=1/(k+1)$, with the recurrence $I_d=wdI_{d-1}/(wd+1)$ for $I_d=\int_0^1(1-x^w)^d\,dx$ by integration by parts. The code rounds each upper bound **up** to a multiple of $10^{-10}$, takes $c$ from $j=0$ and uses the upper hull of $((j-1),(p(d_0+j)-c)/j)$ for $j>0$ to choose a slope $b$ and intercept $a$. It then checks (5) point by point, so optimality of the search is immaterial.

## Prior work and scope

[Erdős and Lovász, p. 610](https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2) suggest order $n2^n$. The general bounds remain $\Omega(2^n\sqrt{n/\log n})$ by Radhakrishnan and Srinivasan after Beck's improvements, and $O(n^2 2^n)$ by Erdős. [Cherkashin and Kozik](https://arxiv.org/abs/1310.1368) recovered the lower bound using Pluhár's random order. [Ferber and Shapira](https://arxiv.org/abs/1903.04968) determined the minimum ordered singleton count. The [spread argument](https://github.com/1337isnot1337/solved-conjectures/blob/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-901-property-b/SPREAD.md) in [Cinna Davis's project](https://itsdavis.com/) and its [colourable example](https://github.com/1337isnot1337/solved-conjectures/blob/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-901-property-b/CONTACT-AUDIT.md) motivated keeping track of which contacts can occur together. The finite argument here needs no asymptotic contact theorem.

Seymour and Toft gave the upper bound at four and [Östergård](https://doi.org/10.1016/j.dam.2011.11.035) proved $m(4)=23$. At five, the Abbott–Hanson construction gives $m(5)\le51$ and [Aglave, Amarnath, Shannigrahi and Singh](https://arxiv.org/abs/1602.00218) proved $m(5)\ge29$. The numerical comparison for this theorem is with [Grill and Linzmayer, Theorem 1](https://arxiv.org/abs/2403.05674v3), which gives $(32,64,128,263,538)$ by studying the random order with selected vertices fixed. See also their [2026 overview](https://doi.org/10.1007/978-3-032-18810-6_9).

The [Shanghai Innovation Institute report of 13 November 2026, Table 2](https://www.sii.edu.cn/2026/1113/c54a1358/page.htm) gives the stronger comparison $(35,67,131,267,543)$ and also reports gains for higher uniformities. The first two entries of our calculation are therefore weaker and equal respectively. For $n=7,8,9$ the increases relative to that table are $4,9,22$. These are comparisons with the reported numbers. We have not audited the calculations behind that announcement.
