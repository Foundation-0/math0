# $K_4$-free graphs with triangle-supported degree at most eight

**Theorem.** Let $G$ be a finite $K_4$-free graph in which every vertex has at most eight incident edges lying in a triangle; the number of other incident edges is unrestricted. Then the edges of $G$ lying in triangles admit a red–blue colouring with no monochromatic triangle. Consequently $\tau(G)\le |V(G)|-H(|V(G)|)$.

This is an all-orders result with no finite enumeration. Erdős and Gallai reported being unable to make progress on #151 even for $K_4$-free graphs ([Er88, p. 82](https://www.renyi.hu/~p_erdos/1988-27.pdf#page=2)). The two-centre step is related to the extension strategy of [21ybv, Sections 10–12](https://zenodo.org/records/24753679); the matching argument handles the remaining cubic case directly.

## Minimal counterexample

Take a counterexample to the colouring statement with fewest edges and discard isolated vertices; call it $M$. Subgraphs inherit the hypothesis. Every edge lies in at least two triangles, since an edge in at most one triangle can be coloured last; hence $\Delta(M)\le8$. The graph on $E(M)$ joining two edges lying in a common triangle is connected, since otherwise its components could be coloured separately by minimality.

The link $L_u=M[N_M(u)]$ is triangle-free. If $L_u$ becomes bipartite after deleting at most one edge, colour $M-u$ by minimality, colour the spokes at $u$ by the two classes, and swap the classes if necessary so that the possible internal edge has the colour opposite to both its spokes. This extends the colouring, a contradiction.

## Edges in at least four triangles

Let $uv$ be such an edge and put $C=N(u)\cap N(v)$, $X=N(u)\setminus(C\cup\{v\})$, $Y=N(v)\setminus(C\cup\{u\})$. $C$ is independent by $K_4$-freeness. In $L_u$ every edge not internal to $X$ joins $C$ to $X\cup\{v\}$, so the previous paragraph forces at least two edges inside $X$. As $|X|\le3$ and $X$ induces a triangle-free graph, $X$ induces a path on three vertices and $|C|=4$. Likewise $Y$ induces a three-vertex path.

Colour $M-\{u,v\}$ by minimality. In $L_u-v$ each $c\in C$ sees a nonempty independent subset of $X$ (nonempty because $uc$ lies in at least two triangles): the middle vertex alone, or one or both ends. Hence $L_u-v$ is bipartite. Colour the spokes from $u$ to $X\cup C$ by this bipartition, with a free swap, and do the same independently at $v$ using $Y$.

No monochromatic triangle arises except possibly through $uv$. The ordered pair of spoke colours partitions $C$ into four cells. If some cell is empty, swap the colours on the two sides independently to make the red–red cell empty and colour $uv$ red. If all four cells are nonempty, each is a singleton. Both colours occur on $C$ at $u$, so some $c\in C$ sees only the middle vertex $x$ of $X$. Orient the colours at $u$ and $v$ so that $uc$ and $vc$ both have the colour of the already coloured edge $cx$, and then flip $uc$. The only triangle at $u$ avoiding $v$ and using $uc$ is $ucx$, whose edges $uc$ and $cx$ now differ. The cell formerly containing $c$ is empty, and $uv$ receives the colour of $cx$. This contradiction shows that every edge lies in at most three triangles.

## Matching triangles to edges

In the triangle–edge incidence graph each triangle has degree three and each edge has degree at most three, so Hall's condition holds on the triangle side. Fix a matching assigning to every triangle one of its edges, and form the digraph on $E(M)$ with arcs from each assigned edge to the two other edges of its triangle. It is weakly connected by the connectivity noted above.

If some edge is unassigned, every edge can reach an unassigned one: the set of edges that cannot has no arc leaving it, each of its members has outdegree two and indegree at most two, so counting internal arcs shows no arc enters it either, and weak connectivity makes it empty. Colour by the parity of the directed distance to the unassigned edges. Each assigned edge has an out-neighbour of the other colour, so every triangle is bichromatic.

Thus every edge is assigned, and counting shows that each edge lies in exactly three triangles. For any perfect matching the digraph is strongly connected by the same cut argument, as in- and outdegrees all equal two. It therefore suffices to find a perfect matching whose digraph has a directed even cycle: colour the cycle alternately and give every other edge the colour opposite to a chosen out-neighbour one step closer to the cycle.

## Extending a four-cycle

Every link is now cubic, triangle-free, nonbipartite, with at most eight vertices. A shortest odd cycle is induced. It cannot have length seven: each cycle vertex needs a neighbour off the cycle and there is at most one such vertex. For a five-cycle the five external incidences need three outside vertices, as the link has even order. By cubicity those three span two edges, a path $a,b,c$. Its ends see disjoint independent pairs of the cycle and its middle sees the remaining cycle vertex; numbering the cycle $0,\dots,4$, the middle sees $0$ and the ends see $\{1,3\}$ and $\{2,4\}$. This is the Wagner graph: the cyclic order $0,1,2,c,b,a,3,4$ is an eight-cycle with its four long chords. It has a four-cycle, and after deleting any vertex it stays connected without bridges (deleting position $0$ leaves the path through positions $1,\dots,7$ with chords $15,26,37$, whose cycles cover every edge).

Fix a vertex $x$ and a four-cycle $a_1a_2a_3a_4a_1$ in $L_x$. Prescribe that triangle $xa_ia_{i+1}$ is assigned to $xa_i$ (indices mod 4); this is the directed even cycle sought. Remove these four triangles and four spokes from the incidence graph and suppose Hall fails in what remains: a family $U$ of remaining triangles has a smaller set $W$ of remaining edge neighbours. Of the $3|U|$ incidences of $U$, let $r$ touch removed spokes. Each removed spoke lies in two prescribed triangles and has one incidence left, so $r\le4$. The incidences of $W$ with triangles outside $U$ number
$$
3|W|-(3|U|-r)\le r-3\le1,
$$
so in particular $r\ge3$. Pick an incidence counted by $r$, say the triangle $xa_iz\in U$; then $a_iz\in W$ and $z\ne x$.

In $L_{a_i}-x$ mark the vertices $y$ with $a_iy\in W$; $z$ is marked. A link edge between a marked and an unmarked vertex corresponds to a triangle outside $U$ (its unmarked spoke is still available and not in $W$), and distinct crossings use distinct incidences of $W$ outside $U$. So there is at most one crossing, and since $L_{a_i}-x$ is connected and bridgeless all of its vertices are marked. In particular both four-cycle edges at $a_i$ are in $W$; they lie in two distinct prescribed triangles, both outside $U$, a contradiction. Hall's theorem extends the prescribed matching, which completes the colouring.

## Application to the transversal

Colour every edge outside triangles red as well. The red graph is triangle-free, and every required clique of the $K_4$-free graph $G$ is a lone edge or a triangle and contains a red edge. An independent set of size $H(|V(G)|)$ in the red graph is good.

## A wider condition

Let $s(v)$ count the neighbours joined to $v$ by an edge lying in a triangle of $G$. The same conclusion holds for a $K_4$-free graph satisfying both of the following.

* For every edge in at least four triangles, one endpoint has $s\le7$ or both have $s\le8$.
* The vertices with $s\ge10$ induce a graph of maximum degree at most one.

Choose an edge-minimal non-colourable subgraph $M$ of the fixed host $G$, keeping the original values of $s$; degrees in $M$ are at most these values. For an edge with at least four common neighbours in $M$, the $X,Y$ argument still needs at least two edges inside each of $X$ and $Y$, hence three vertices each, so both endpoints have degree at least eight; by the first assumption both have degree exactly eight and the two-centre proof applies unchanged. In the cubic incidence case every vertex with $s\le9$ has a Wagner link (cubic, nonbipartite, triangle-free, of even order at most nine). Every triangle of $M$ contains such a vertex $x$ by the second assumption. In its link, at most two vertices of a four-cycle have $s\ge10$, since three would contain a path of length two. In the Hall argument the at least three incidences counted by $r$ use distinct removed spokes, so one of them has an endpoint $a_i$ with $s(a_i)\le9$, which supplies the second Wagner link the proof uses.

This wider form is what [REDUCTIONS.md](REDUCTIONS.md#the-k_4-free-case) applies to a least counterexample.

## Where the link argument stops

Without $K_4$-freeness a link containing a triangle can already block extension. On vertices $0,\dots,7$ take only the edges
$$
R=\{04,16,27,37,56\},\qquad B=\{06,15,17,25,36,47\}.
$$
The only triangle is $156$, and it is bichromatic. A new centre adjacent to all eight vertices needs red neighbours forming an independent set in $R$ that meets each of $25,06,36,17,47$. Including $6$ excludes $1$ and $5$ and forces both $2$ and $7$, joined by the red edge $27$; excluding $6$ forces $0$ and $3$, which excludes both $4$ and $7$. This is a failure for one prescribed boundary colouring only, not an obstruction to #151.
