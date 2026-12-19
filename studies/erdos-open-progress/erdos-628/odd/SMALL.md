# An elementary addendum for the smaller odd orders

This replaces the small-order catalogue inputs to the [abelian theorem](ABELIAN.md). The argument uses the notation and band lemma of that proof. It is sufficient to treat $n\le47$.

## Orders 15 through 47

Assume nonsplitting and $\chi(G)\ge7$. The proper-subgroup argument already works at every order. For the spanning triangle take $L,g,a,b,D,H,m$ as in the main proof. We have $L\le7$ by $3L^2\le4n\le188$.

**Single-point fibers.** If $g=1$, both $a,b$ are positive. We can lower the band lemma's required width from $2D-1$ to $2D-2$ in this case. It suffices to handle an interval of heights $0,\ldots,2D-2$ after shifting the start. Its bases have heights $0,\ldots,D-2$. On heights $0,\ldots,D-1$ the $D$-move walk from the band proof goes once around all heights. Deleting the point of height $D-1$ leaves a path through all bases, so the color increment $\delta$ of the bases is constant. Both edges of the walk incident to the deleted point still go from a lower base to this point in the positive $e$ or $f$ direction, when oriented upwards. Thus the entire walk, including its two steps incident to this point, has increment $\delta$ per $+e$ move and $-\delta$ per $-f$ move. It closes after $D$ moves since $g=1$, forcing $b-a\equiv0\bmod 3$. As in the band proof the formula holds on all bases and their $e+f$ translates, and the one remaining height $D-1$ is covered by the walk. This works also for $D=2$, when just one base remains.

Here $n\ge4L-1$. For $L\le4$ this follows from $n\ge15$, for $L=5$ from $n\ge75/4$ and integrality, and for $L\ge6$ from $n\ge3L^2/4$. Thus $m\ge2D-1$. The intervals $[0,m-1]$ and $[1,m]$ have disjoint translates individually, so the strengthened band lemma makes $\ell$ proper on both. The coprime positive numbers $a,b$ are congruent modulo three, and $D=a+b\le7$. The possibilities up to interchange are
$$
(a,b)=(1,1),\ (1,4),\ \text{or }(2,5).
$$
For $(2,5)$ we have $L=7$, hence $n\ge37$ and $m\ge18$. In particular $m-4\ge2D-1$ and the punctured-band argument of the main proof applies verbatim.

In the first two pairs, step $1$ occurs. If $m$ is absent the two intervals already certify $\ell$ on $[0,m]$, giving a 6-coloring with the remaining $m$ points. If $m$ occurs, change the unit of cyclic coordinates to $m$. Steps $1,2$ now occur because $2m=-1\bmod n$. Apply the exceptional-case argument of the main proof in these coordinates. Its only size requirement is $m\ge7$, so the punctured interval contains the two pairs of forcing neighbors at distances $2,4$ and the interior consecutive triples force the residue coloring. This again contradicts $\chi(G)\ge7$.

**Multiple-point fibers.** Now $g>1$ is odd, divides $n$, and divides $L\le7$. For $D=1$ one has $H=n/g\ge5$. Indeed $g=3$ gives this directly, $g=5$ gives $n\ge19$ and hence $n\ge25$ by divisibility and oddness, and $g=7$ gives $n\ge37$. Thus $m\ge2$ and the ordinary band lemma on $[0,m-1]$ forces $g(b-a)\equiv0\bmod 3$. Since $|b-a|=1$, this leaves only $g=3$. But then a triangle step has order three by the relation, giving a triangle generating a proper subgroup.

The remaining case has $g=3$, $D=2$ and $a=b=1$. Here $n\ge27$. At $n\ge33$ we have $m\ge5$, hence $m-2\ge2D-1$ and the multiple-point argument of the main proof applies. At $n=27$ we have $m=4$. The ordinary band lemma still applies to $[0,3]$ and $[1,4]$. The label $\ell$ is simply the height modulo three on the representatives in the cylinder, and heights $0,4$ have distinct labels. Therefore it is already proper on $[0,4]$, again giving a 6-coloring.

## Orders at most 13

Assume $\chi(G)=7>\omega(G)$, so a missing nonzero step $d$ exists. Its cycles in the complement have common odd length at least three. Pair consecutive vertices on each cycle leaving just one singleton there. This uses at most $2n/3$ colors for $n\le9$, and six at $n=11$ since there is one cycle.

At $n=13$ the group is cyclic. Any four-clique $W$ has at most ten sums in $W+W$, so a reflection $x\mapsto z-x$ with $z\notin W+W$ gives a disjoint copy. Otherwise $G$ has an independent triple. Indeed any ten vertices have either a four-clique or an independent triple. A vertex among the ten has at least six neighbors or at least four nonneighbors among them. In the first case use the elementary six-vertex triangle or independent-triple theorem on its neighbors (at a vertex, three neighbors or three nonneighbors suffice). In the second case the four nonneighbors form a clique or include a nonadjacent pair.

Choose an origin and a unit of length so the independent triple has coordinates $0,1,r$. Permuting the three points and renormalizing allows $r\mapsto 1-r$ or $r\mapsto r^{-1}$ modulo 13. We can make $r$ even in the range $2,\ldots,12$. For odd $r=3,5,7,9,11$, respectively choose $(1-r)^{-1},r^{-1},r^{-1},(1-r)^{-1},r^{-1}$, giving $6,8,2,8,6$. The three cyclic gaps $1,r-1,13-r$ are now odd. The remaining vertices in each gap can be paired consecutively, and step $1$ is missing. The independent triple and five pairs give a 6-coloring.

This finishes the elementary proof for every odd order.
