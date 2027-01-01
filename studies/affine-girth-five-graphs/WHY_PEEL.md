# Why removing vertices can leave a dense graph

At order 200, removing 42 vertices from a graph with 242 vertices leaves **959 of its 1,331 incidences**. The key is to remove points and lines that meet each other often. Each incidence between two removed vertices reduces the loss by one.

## Start with points and lines

Work modulo 11. A line has coordinates $(a,b)$ and equation $y=ax+b$. A point has coordinates $(x,y)$. All four coordinates range from 0 through 10. Join each line to its 11 points.

Group the lines by slope $a$ and the points by first coordinate $x$. Each group, also called a fibre, contains 11 vertices. Between any line group and point group, the edges form a perfect matching. That matching sends $b$ to $b+ax$ and preserves differences.

The incidence graph has no four-cycle because two different lines cannot have two common points. Related constructions appear in the work of Abajo, Balbuena, Bendala and Marcote, and in more recent work on affine matchings by Howe and coauthors. The [source notes](sources.json) identify both papers.

## Add edges inside each group

Within a group, label vertices by the second coordinate. The distance between two labels is the smaller of their differences in the two directions around the 11 residues. Use only distances 1 and 3 on the line side and 2, 4 and 5 on the point side. Choose internal graphs that have no triangles or four-cycles.

A cycle crosses between sides an even number of times. A triangle with two crossings would join a vertex to two members of the same opposite group. The matching prevents this. The same argument rules out a four-cycle with both internal edges on one side.

A four-cycle with one internal edge on each side would require the matching to carry an allowed line distance to an allowed point distance. It preserves the distance, and the two lists are disjoint. These arguments still apply after arbitrary deletions.

## Choose which vertices to keep

Each of the 22 groups has only 2,048 possible subsets. For each side, enumerate the internal edge sets in increasing edge order. Skip an edge whenever its ends already have a path of length two or three. Keep the largest count for each set of endpoints. Then allow isolated vertices by taking the best result over all subsets of the retained labels.

This calculation gives 15 and 16 internal edges for the two full groups. The full construction therefore has $1,331+11(15+16)=1,672$ edges. These maxima apply only to the specified distance lists.

For a deleted set $D$, let $I(D)$ count incidences with both ends in $D$. The surviving incidence count is

$$
1,331 - 11|D| + I(D).
$$

The search swaps one retained vertex with one removed vertex. It scores a swap by the change in incidences and the change in the best internal counts of the affected groups. Simulated annealing sometimes accepts a loss, with smaller losses more likely. The search gives no proof that the selected subsets are optimal.

## The 200-vertex example

The retained vertices represent 98 lines and 102 points. The removed vertices account for 90 incidences among themselves. That leaves $1,331-11(42)+90=959$ incidences. The 22 groups contribute 267 internal edges, giving 1,226 in total.

A control calculation fixes the first largest full pattern found on each side and uses it in every group on that side. On the very same 200 vertices, this leaves only 237 internal edges. Across all 35 examples the gain over this fixed choice ranges from 25 to 40 edges.

There is a useful limit to this comparison. If each group may choose its own largest full pattern before deletion, the best restriction matches the internal count in every row. The improvement comes from fitting the pattern to the surviving labels. The two controls compare edge counts and need not produce identical graphs.

## What a regular graph can yield by deletion

Deleting $t$ vertices from a $d$-regular graph on $v$ vertices leaves $vd/2-dt+e(D)$ edges, where $e(D)$ counts the edges among those deleted. For girth at least five, $e(D)$ is at most the corresponding Turán number on $t$ vertices.

Here $t$ never exceeds 40. The exact small values in the [comparison data](baselines.json) come from Afzaly and McKay. For instance, at order 220 the 226-vertex example loses six vertices. They span at most six edges. This gives a ceiling of $1,469-78+6=1,397$ against 1,434 in the new graph.

All 35 graphs clear the ceiling from the 226-vertex example. Through order 203 they also clear the ceiling from Exoo’s 12-regular graph on 203 vertices. Neither comparison bounds graphs that can change their edges after deletion.

## Further comparisons

A separate check used 11,123 graph entries from the four archives of Goedgebeur and coauthors and the girth-five files of Pullagurla, counting repeats. No single vertex addition or deletion reached a new count at a comparable order. The test allows all choices of the neighbours of a new vertex and keeps every existing edge.

For orders above 209, one can also join two graphs at one vertex. Every simple cycle stays in one of the original graphs. Starting with Bong’s reported 1,298 edges at order 209, attach an extremal graph on $n-208$ vertices. The resulting counts appear separately in the data. This argument assumes the reported graph exists.
