# A sharp cut bound from a circular coloring

Let $k\ge 6$, $m=2k-1$ and $g=m+2=2k+1$. Put nonnegative weights $w_v$ of total $W>0$ on a finite simple graph $G$. Write $D_w(G)$ for the minimum, over two-colorings, of the sum of $w_u w_v$ over monochromatic edges $uv$. Unit weights give the usual edge bipartization number $D_2(G)$.

**Theorem.** Suppose the vertices can be placed on a circle of circumference one so that the shorter circular distance across every edge is strictly greater than $(k-1)/m$. Then

$$
D_w(G)\le W^2/g^2.
$$

Equality holds precisely when the graph induced by the positive-weight vertices is a complete blow-up of $C_g$ with weight $W/g$ in each class. In particular, equality for unit weights requires $g$ to divide the order of the graph.

The placement is an extra hypothesis. It implies odd girth at least $g$. Indeed, an edge displacement modulo one differs from $1/2$ by less than $1/(2m)$. Along an odd cycle of length at most $m$, the sum would be both an integer and strictly within $1/2$ of a half-integer. The proof does not assume that every graph of odd girth at least $g$ has such a placement.

## Generalized Andrásfai graphs

In the notation of [Lu and Wang, Section 1](https://arxiv.org/html/2607.04323v1), the graph $F_{\ell,k}$ for $\ell\ge 2$ has $n=m(\ell-1)+2$ cyclically ordered vertices, with edge differences $1+jm$ for $0\le j\le\ell-1$, including both orientations. Put $q=(k-1)(\ell-1)+1$. Since $mq=(k-1)n+1$, multiplication by $q$ modulo $n$ permutes the vertices and sends these differences to $q+j$. Dividing by $n$ gives exactly the grid displacements strictly between $(k-1)/m$ and $k/m$.

Thus every graph mapping homomorphically to some $F_{\ell,k}$ satisfies the theorem. Conversely, any finite placement as in the theorem can be rounded onto a sufficiently fine such grid, since all edge inequalities have positive slack. This includes the cycle $F_{2,k}$ and the Möbius ladder $F_{3,k}$.

## Two rows of columns

Delete vertices of weight zero and rescale all weights so $W=m+2$. Suppose $D_w(G)\ge 1$. We will derive the equality case directly.

Divide the circle into $m$ equal sectors. Perturb the finitely many placed points slightly so that all edges still satisfy the strict bound, no point is on a boundary, and all positions within sectors are distinct. Write a position as $(j+t)/m$ with $0<t<1$ and $j$ an integer modulo $m$. Number the sectors by $i$ so that $j=(k-1)i\pmod m$. This is a permutation since $\gcd(k-1,m)=1$.

In these labels every edge can be oriented from sector $i$ to sector $i+1$ with strictly increasing $t$. Indeed, a clockwise displacement in sector units lies in $(k-1,k)$, so the difference of sector indices $j$ is either $k-1$ or $k$ modulo $m$. Reverse the edge in the latter case. Every sector has positive weight, since an empty sector would leave a graph mapping to a path.

At a common threshold in $t$, call the points below the threshold early and the rest late. Form $m$ columns in cyclic order. Column $i$ contains the early vertices of sector $i$ in its top cell and the late vertices of sector $i+1$ in its bottom cell. Every edge is either a rung between the two cells of one column or a rail edge between consecutive columns in the same row. This follows from increasing $t$, which rules out a late-to-early edge.

Each column votes for its heavier cell, with ties going to the top. As the threshold passes the points one by one, the number of top votes increases from zero to $m$, by at most two each time. Stop the first time there are at least five top votes. There are at most six, and $m\ge 11$, so each row has at least five votes.

Complete all possible rung and rail pairs. In this larger graph all cuts still cost at least one. Represent a column $U$ by its pair of cell weights and write $|U|$ for their sum. We use only cuts constant on each cell.

## What a change of row costs

For any consecutive columns $U,V$, color the top cells alternately around the cycle except that $U,V$ receive the same top color. This works because $m$ is odd. Color each bottom cell opposite to its top cell. The only monochromatic edges are the two rail pairs across $UV$, so

$$
U\cdot V\ge 1,\qquad S_{UV}:=|U|+|V|-2\ge 0.
$$

The second inequality follows from $|U||V|\ge U\cdot V$. Summing the surpluses $S_{UV}$ around the cycle gives $2W-2m=4$. If $S_{UV}=0$, both columns have weight one and all their weight lies in the same row, since equality requires $|U||V|=U\cdot V=1$.

A **change** is a consecutive pair with different votes. At a change, $2U\cdot V\le |U||V|$ by multiplying the two opposite-signed differences of cell weights. Hence each change costs at least $2\sqrt 2-2$ in surplus. The number of changes is positive and even, and six would cost more than four.

At any change, reverse the cyclic direction and exchange the names of the rows as needed to write consecutive columns as

$$
P,\quad A=(x,y),\quad B=(a,b),\quad C=(c,d),\quad D
$$

with $A$ voting for the first row, $B$ for the second and $x\ge b$. Thus $x\ge y$, $b\ge a$ and $x,b>0$. Set $r=y+a$. The three dot products across $PA,AB,BC$ give

$$
x|P|\ge 1,\qquad xr\ge xa+yb\ge 1,\qquad b|C|\ge 1.
$$

Consequently

$$
\begin{aligned}
S_{PA}+S_{AB}+S_{BC}
&\ge 2x+2b+2r+1/x+1/b-6\\
&\ge 2x+3/x+2b+1/b-6\\
&\ge 2\sqrt 6+2\sqrt 2-6.
\end{aligned}
$$

If there were four changes, each row would have two runs of consecutive votes, one of length at least three. A long run of one row meets a long run of the other, since the four runs alternate. At their common change the three pairs in the display contain no other change. Adding the other three changes gives at least $2\sqrt 6+8\sqrt 2-12>4$, impossible.

## Two changes force equality

There are exactly two changes, with both runs of length at least five. At each change use the orientation above. Now $C$ votes for the second row and $d|D|\ge 1$, so $S_{CD}\ge c$.

In the cut with only the rail pairs across $AB$ monochromatic, flip the first cell of $B$. The pair of weight $xa$ becomes bichromatic, while the rung of weight $ab$ and the rail pair of weight $ac$ become monochromatic. Thus

$$
1\le yb+ab+ac=br+ac\le r(b+c).
$$

Add the four consecutive surpluses at this change. The previous inequalities give

$$
\begin{aligned}
S_{PA}+S_{AB}+S_{BC}+S_{CD}
&\ge 2x+2b+2r+1/x+1/b-6+c\\
&\ge (2x+2r+1/x+1/r)+(b+1/b)-6\\
&\ge 2.
\end{aligned}
$$

For the last step put $s=\sqrt{xr}\ge 1$. The first parenthesis is at least $4s+2/s\ge 6$, with equality only at $x=r=1$. The second is at least two, with equality only at $b=1$.

The two lists of four pairs have no pair in common. Each uses its own change and at most two internal pairs from either end of a run, which has at least four internal pairs. Since all surpluses sum to four, equality holds throughout at both changes and all unused pairs have zero surplus.

At each change this gives $x=r=b=1$, $b+c=1/r$, and hence $c=0$. Equality in $x|P|\ge 1$, $b|C|\ge 1$ and $S_{CD}\ge c$ gives $|P|=|C|=|D|=1$ and $d=1$. The pair $CD$ has zero surplus. The pair immediately before $PA$ in this orientation is either unused or the outermost pair $CD$ of the other change, so it too has zero surplus. Thus $P$ also concentrates on a single row. All columns outside the two changed pairs are pure unit columns in their voted rows.

Across $AB$, the two cells of weights $y,a$ together have weight one. Their union is independent, and every vertex in it is joined precisely to the vertices of the two cells of weights $x,b$ in the completion. Group this union into one class. Each change now inserts a single unit class between the two voted cells. The completed graph on positive vertices is therefore a complete blow-up of $C_{m+2}$ with unit class weights.

If any edge of this completion were absent from the original graph, a coloring alternating around the cycle except at that edge's class pair would cost strictly less than one. Thus the original graph contains every such edge. This proves the upper bound and the necessity of the equality description.

## Sharpness

Place class $i$ of a balanced $C_g$ blow-up at $ik/g$ modulo one. Consecutive classes are at distance $k/g>(k-1)/m$. Alternating colors except at one class pair costs $(W/g)^2$. Conversely, in any coloring choose one representative from each class independently, with probabilities proportional to vertex weight. The resulting odd cycle has a monochromatic edge, and its expected number of monochromatic edges is the cost of the coloring divided by $(W/g)^2$. This proves equality.

## A graph outside the hypothesis

Subdivide the edges of $K_4$ so the three pairs of opposite edges become pairs of paths of lengths $2,2,g-4$, respectively. Each triangular face becomes a cycle of length $g$. Every other simple cycle comes from a quadrilateral and has even length.

Suppose there were a circular placement as above. On each directed edge subtract $1/2$ from its clockwise displacement in $[0,1)$. This deviation has magnitude strictly less than $1/(2m)$ and changes sign when the edge reverses. Orient the four faces consistently on the tetrahedron, so adjacent faces traverse their shared path in opposite directions. The sum of the deviations around each face is a half-integer of magnitude less than $g/(2m)<3/2$, hence $1/2$ or $-1/2$. Two faces have the same sum. Their shared path of length $L\ge 2$ cancels, leaving a sum of magnitude strictly less than $2(g-L)/(2m)\le 1$. But the two sums add to $1$ or $-1$, a contradiction.

This rules out obtaining the placement from odd girth alone.

## Scope and related work

[Bedenknecht, Mota, Reiher and Schacht, Lemma 2.1 and Theorem 1.4](https://arxiv.org/pdf/1609.05712#page=4) give the circular representation and prove that every generalized Andrásfai preimage has a set of $\lfloor N/2\rfloor$ vertices spanning at most $N^2/(2g^2)$ edges. For an even-order regular graph, its complement spans the same number of edges by summing degrees, which already gives the cut bound in that case. With unequal degrees, the bound for one half alone leaves the cost in the other half undetermined.

[Heinig](https://arxiv.org/abs/0907.3928) treated ordinary unweighted Andrásfai graphs and posed the question for homomorphic preimages. For $k=2$, [Cinna Davis and OpenAI Codex](https://itsdavis.com/solved-conjectures/results/heinig-andrasfai-bipartification/proof/) give a weighted proof using a split into early and late points in three sectors and the density theorem of [Balogh, Clemen and Lidický](https://arxiv.org/abs/2103.14179). The sector split above adapts that construction. The argument here uses the two long runs available for $m\ge 11$ and requires no density theorem.

For graphs on $N$ vertices of odd girth at least $g$, [Messuti and Schacht](https://arxiv.org/abs/1602.03904) force a homomorphism to $C_g$ at minimum degree greater than $3N/(4k)$. [Lu and Wang, Theorem 1.2](https://arxiv.org/html/2607.04323v1) state that $\delta(G)>4N/(6k-1)$ suffices for a homomorphism to $F_{3,k}$. Applying that preprint gives the cut bound and equality description above in this degree range for $k\ge 6$.
