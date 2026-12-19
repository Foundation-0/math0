# Schrijver and Kneser graphs, Mycielski lifts and symmetric graphs

## All pairs for Schrijver and Kneser graphs

Let $SG(n,r)$ have as vertices the stable $r$-sets of a cyclically ordered $n$-set; two graph vertices are adjacent when their sets are disjoint. A stable set contains no consecutive ground points, including across the wraparound. The Kneser graph $KG(n,r)$ drops the stability condition. We use [Schrijver's theorem](https://ir.cwi.nl/pub/9898): for $n\ge2r$, both chromatic numbers are $n-2r+2$.

**Packing.** Let $r,s,t\ge2$ and $n=2r+s+t-3$. Then $SG(n,r)$ contains vertex-disjoint induced copies of $SG(2r+s-2,r)$ and $SG(2r+t-2,r)$.

**Proof.** Arrange four nonempty consecutive blocks in cyclic order

$$X,\ P,\ Y,\ Q,\qquad |X|=1,\quad |P|=s-1,\quad |Y|=2r-2,\quad |Q|=t-1.$$

Delete $Q$ and close the remaining points into a cycle in their inherited order. Its stable $r$-sets form the first copy. Delete $P$ instead to get the second. Every adjacency of the original ground cycle whose endpoints survive remains an adjacency in the shortened cycle. Thus being stable in a shortened cycle implies being stable in the host. Disjointness of two sets has not changed, so each copy is induced.

A vertex belonging to both copies would be an $r$-set contained in $X\cup Y$. Inside $Y$ it must avoid consecutive pairs. The deletion of $P$ also makes the point of $X$ consecutive to the **first** point of $Y$; deletion of $Q$ makes it consecutive to the **last**. Together these constraints are the edges of the odd cycle $C_{2r-1}$ on $X\cup Y$. Its independence number is $r-1$, so there is no common graph vertex. This works already at $r=2$, when that cycle is a triangle. The two shortened cycles have the claimed lengths. $\square$

Their chromatic numbers are exactly $s$ and $t$. Both copies are also induced in $KG(n,r)$, so assigning the remaining vertices arbitrarily proves the split there as well. Rank one gives complete graphs, which fail the hypothesis $\omega<\chi$; when $n<2r$, no pair of $r$-sets is disjoint and no relevant chromatic number occurs. The argument uses an established chromatic-number theorem; no priority claim is made for the packing consequence. In particular it applies to the triangle-free examples $SG(2r+5,r)$ and $KG(2r+5,r)$ for every $r>5$, not only to examples with an easy four-clique.

## A lift through the ordinary Mycielski construction

Let $M(H)$ consist of original vertices $v$, independent shadows $v'$ adjacent to the original neighbours of $v$, and an apex adjacent to all shadows. Then $\chi(M(H))=\chi(H)+1$: use the original colouring on the shadows and a fresh colour on the apex. Conversely, in any colouring, recolour each original using the apex colour with the colour of its shadow. Those originals were independent, and each shadow sees all the original neighbours, so this gives a colouring of $H$ without the apex colour.

If $H$ splits into thresholds $(s-1,t)$, use the first part, its shadows and the apex for $M(H[A])$, and keep the second part on originals. The thresholds become $(s,t)$. The other coordinate lifts symmetrically. If instead $H$ contains a clique of size $s+t-2$, divide its originals into sets of sizes $s-1$ and $t-1$; each receives one shadow from the other set. This gives disjoint cliques of sizes $s$ and $t$ without using the apex.

Consequently every ordinary Mycielskian at the required chromatic number satisfies $(4,4)$ and $(4,5)$: its base either has a clique of full chromatic number or satisfies the known $(3,4)$ or $(3,5)$ theorem respectively. This does not assert the same lift for arbitrary generalized Mycielski constructions.

## What a general obstruction would require

Write $\mathcal F_j$ for the inclusion-minimal vertex sets inducing chromatic number at least $j$, and call a set meeting every member a *transversal*. At $k=s+t-1$, nonsplitting is equivalent to $\mathcal F_t$ being exactly the family of minimal transversals of $\mathcal F_s$.

Indeed, a transversal $T$ has $\chi(G-T)\le s-1$, so $\chi(G[T])\ge t$ by subadditivity. Conversely, under nonsplitting every set of chromatic number at least $t$ is a transversal. These two upward-closed families therefore coincide, as do their minimal elements. In reverse, equality of the minimal families precludes a disjoint pair. For $(4,4)$ the family must equal its own minimal-transversal family. This is a restriction, not a contradiction: $K_7$ has exactly this property, and is excluded only by the clique hypothesis.

Two consequences for symmetric graphs:

1. If an automorphism interchanges two complementary sets $A,B$, then $\chi(G)\le2\chi(G[A])$. In particular an automorphism all of whose cycles have even length yields an $(s,s)$-split whenever $\chi(G)\ge2s-1$: take alternating points in each cycle. Every Cayley graph on a finite group of even order has such an automorphism, left translation by an involution (in the right-generator convention).
2. In an undirected abelian Cayley graph, both $x\mapsto u+x$ and $x\mapsto u-x$ are automorphisms. If $W$ induces chromatic number at least $s$ and there is no $(s,s)$-split, then $W-W$ and $W+W$ must **each** be the entire group. Otherwise a translated or reflected copy misses $W$. In particular $|G|\le |W|(|W|+1)/2$ from the unordered sums with repetition. A four-clique in such a graph of order greater than 10 therefore gives two disjoint four-cliques.
