# Construction and checks for girth at least five

Let $f(n)=\operatorname{ex}(n,\{C_3,C_4\})$. This is the largest number of edges in a simple undirected graph on $n$ vertices with no triangle or four-cycle. The [results](FINDINGS.md) give explicit lower bounds for 31 values of $n$.

## Published numbers through 27 December 2026

The [source snapshot](data/sources.json) records the parameters, publication details and numerical entries. For each order the comparison uses the largest explicit count located at that order. The [sequence definition](https://oeis.org/A006856) and [Afzaly and McKay's tables](https://users.cecs.anu.edu.au/~bdm/data/extremal.html) distinguish this problem from forbidding four-cycles alone.

* N. H. Bong, [Some new upper bounds of ex(n;{C3,C4})](https://doi.org/10.1016/j.akcej.2017.03.006), 2017, Table 1 on page 259. The first number in each interval gives the lower bound. Bong cites a preprint by Balbuena, Marshall and Miller.

* J. Goedgebeur, J. Jooken, G. Joret and T. Van den Eede, [Improved lower bounds on the maximum size of graphs with girth 5](https://arxiv.org/pdf/2508.05562v2#page=4), 22 September 2026, Table 1, column “New”. The authors explain on page 8 that they could not obtain the manuscript or graphs behind some of Bong's numbers. The comparison here retains those numbers even where they are higher.

* A. R. Pullagurla, [New bounds and exact values in extremal graph theory, Ramsey theory and combinatorial design](https://doi.org/10.5281/zenodo.25607898), version 3, 24 December 2026. The supplement lists ten additional girth-five entries beyond Table 10. It raises 137 vertices from 711 to 712 edges. The 706-edge graph at 136 vertices ties that supplement and is excluded.

* The public notebook *Extremal girth 5 problem* supplies seven graphs. Its 145-vertex graph has 784 edges and its 163-vertex graph has 949. The snapshot pins the notebook by revision and digest. The 145-vertex count matched the search result, so it is excluded. The comparison script checks the literal edge data for all seven graphs.

Searches covered papers, public repositories and data deposits using the problem name, the sequence number, the paper identifier and individual orders. Priority depends on what is publicly accessible and indexed. The published numbers and the separate computations below have different evidentiary roles.

## Building the graphs

Write the field of nine elements as $F=\mathbb F_3[u]/(u^2+1)$. The code represents $a+bu$ by $a+3b$, with digits in $\{0,1,2\}$. Start with 81 points $(x,y)$ and 81 lines $(j,b)$, all coordinates in $F$. Join a point to a line when $y=jx+b$. This gives 729 edges.

Group the points by $x$ and the lines by $j$. Each of the 18 groups contains nine vertices. Each point group and line group are joined by a perfect matching. Within a group, arrange the vertices in a three by three grid. In each row and each column, join one centre to the two other entries.

For the basic grid the centre in row $i$ is in column $i$. The centre in column $i$ is in row $i+d$, where $d$ is 1 or 2 modulo three. The six permutations of the column labels give twelve choices in total with these two shifts. The line groups multiply the resulting field labels by $1+u$.

There is no triangle in the grid. A square would need two rows and two columns with both row centres and both column centres inside that rectangle. That would give a two-element set invariant under translation by $d$ in $\mathbb F_3$, which is impossible. Each full grid contributes twelve edges.

The incidence graph has no four-cycle since two points lie on at most one common line. Vertices within a group have disjoint incidence neighbourhoods. A short cycle using the matching edges and one internal edge on each side would require equal differences up to sign. The point differences lie along the two coordinate axes and the line differences along the two diagonals. These sets are disjoint.

### Removing vertices

The full graph has $729+18\cdot12=945$ edges. For each group and each of its 512 possible deletion masks, the program keeps the best of the twelve grids on the surviving vertices. Bit $i$ set in a mask means that vertex $i$ of the group is absent. Points precede lines and the remaining vertices keep their relative order.

For a cut of size $t$, let $b$ count incidence edges with both ends deleted. The surviving incidence count is $729-9t+b$. Maximising $b$ while retaining many internal edges is the search problem. At 140 vertices, $t=22$ and $b=39$, leaving 570 incidence edges. The grids supply another 172, for a total of 742.

The search exchanges a deleted vertex with a retained one. It accepts a loss of $c>0$ edges with probability $2^{-\min(32,ac)}$, where $a$ increases from 2 to 6. The fixed seed is 723. After 600 passes it tests every single insertion and deletion from the best cuts until no count increases. This is a heuristic search.

### Adding vertices

For orders 164 through 171 the code replaces one line grid with a different twelve-edge graph. The search for this pattern enumerated relabellings of a nine-vertex grid and tested which point grids could coexist with it. The array `special` gives the selected nine adjacency masks. The first new vertex joins vertices 3, 8, 82 and 85.

Each further vertex joins the three vertices of degree eleven in a different point group. The added vertices themselves use successive induced subgraphs of the nine-vertex graph given by `extra`. With all nine present, the count is $945+4+8\cdot3+12=985$. The explicit cycle checks cover this exceptional pattern independently of the grid argument.

## How much follows from the published graphs?

Deleting vertices means keeping all edges between surviving vertices. The script `compare.py` computes the best such count for each of 137 through 144 vertices inside the published graph of order 145. The cuts in `comparisons.json` give starting examples. The search rules out every smaller loss of edges.

After some deletions, deleting another $r$ vertices costs the sum of their current degrees minus their internal edges. A graph of girth at least five on $r$ vertices has $\sum d_i^2\le r(r-1)$, by counting ordered paths of lengths one and two. Each ordered pair of distinct endpoints occurs at most once.

For a fixed degree sum, the sum of squares is smallest when the degrees differ by at most one. This bounds the possible internal edge count. Subtracting that bound from the sum of the $r$ smallest eligible degrees gives a lower bound on the loss. Branches that cannot improve the current example stop. All remaining choices are explored.

The eight counts exceed these induced maxima by one or two. This test concerns one specified graph and deletion alone. For the other 23 rows, the comparison script constructs graphs of the same sizes from the published examples by deletion or extension. Those equalities are existence checks. They do not require an exhaustive search.

## Verification

The C++ search checks every vertex pair by intersecting bit sets. A separate C++ reader forms the square of the adjacency matrix $A$. It requires $\operatorname{tr}(A^3)=0$ and $\operatorname{tr}(A^4)=2\sum d_i^2-2m$. The right hand side counts the walks that retrace edges. Any four-cycle would add eight walks.

The first Python verifier intersects neighbour sets. The second marks each unordered pair reached by an edge or a two-edge path and rejects any repetition. One reconstructs the Lean integers from the edge lists, the other decodes the integers. Both also check that every pair is at distance at most three. Thus every missing edge would complete a forbidden cycle. A different graph might have more edges.

All six combinations of verifier and interpreter flags passed. They covered 26,571 edges and 272,220 paths of length two. Each graph received a planted triangle and a planted four-cycle in separate tests preserving the edge count. The two verifiers rejected all 372 such cases across the three modes. They also rejected 60 damaged files through their command lines.

Lean stores each neighbour list in 128 bits, with a length byte first. Each auxiliary adjacency mask occupies 192 bits. The row checks require that the two representations agree. The theorem `sound` proves that passing the checks suffices.

For vertex $i$ the scan starts by marking $i$ and its neighbours. For each neighbour it requires that the intersection of its neighbourhood with the marked set be exactly $\{i\}$, then marks its neighbourhood.

This gives symmetry, excludes edges among neighbours and excludes a second common neighbour. Separate checks prove the vertex bounds, absence of loops, distinctness of each list and degree sum $2m$. Kernel evaluation proves all 31 instances. The 63 axiom reports list only `propext`, `Classical.choice` and `Quot.sound`.

Lean proves feasibility and the strict numerical inequalities in the ledger. The literature review, deletion maxima and tests of single edge insertions are separate checks.
