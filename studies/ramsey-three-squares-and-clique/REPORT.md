# How the nine classes fit together

The new vertex fits because the black graph can be chosen before searching for the other three colours. Group vertices with identical sets of black neighbours. No edge within a group can be black. Between two groups, either every edge is black or none is.

## The black graph

An earlier 35-vertex colouring had 337 black edges. Adding 21 black edges that preserved the absence of a black clique exposed nine classes. With the names below their sizes were \(7,3,7,3,3,3,3,3,3\). The new construction increases D to four vertices and recolours the remaining edges from scratch.

| Class | Vertices | Classes joined to it in black |
| --- | --- | --- |
| A | 0–5, 33 | C, D, F, G, H, I |
| B | 6–8 | C, E, F, H, I |
| C | 9–14, 34 | A, B, D, E, F, I |
| D | 15–17, 35 | A, C, E, G |
| E | 18–20 | B, C, D, G, H |
| F | 21–23 | A, B, C, H |
| G | 24–26 | A, D, E, H, I |
| H | 27–29 | A, B, E, F, G |
| I | 30–32 | A, B, C, G |

A black clique would use different classes. The table has 15 triangles and no clique of order four. Expanding its classes gives 1,153 black triangles. Each of the 252 remaining edges would create at least nine black cliques if recoloured black.

## Choosing the sizes

A set of classes with no black edges between them can contain at most ten vertices in total. Otherwise the three remaining colours would give a square, since \(R_3(C_4)=11\) by [DS1, Table XII](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=61).

For the search, each class consists of triples and up to two leftover vertices. We allowed at most three leftovers in total. Among the positive size vectors summing to 36, 156 meet these restrictions and the ten-vertex limit.

To rank the vectors, ignore the distinction between red, green and blue. For each pair of vertices count their common neighbours in this combined graph. If there are \(t\), they give \(\binom{t}{2}\) cycles with that pair as a diagonal. Sum over all pairs and divide by two, since a cycle has two diagonals.

The minimum is 5,733 possible cycles. Two vectors attain it, obtained by increasing either D or F in the earlier nine classes. Fewer candidate cycles leave fewer constraints on the colour assignment. The count alone cannot decide whether an assignment exists.

## Rotating the colours

Rotate each consecutive triple from 0 through 32 one step and fix 33, 34 and 35. The fixed vertices lie in A, C and D, which form a black triangle. All 252 edges still to be coloured therefore move in triples. Assign the first edge of each triple a colour, then advance red to green, green to blue and blue to red on successive edges.

For example, vertex 33 sends green, blue and red to 0, 1 and 2. The combined permutation preserves the matrix. It reduces the search to 84 choices with three options each. A colour-preserving circulant graph would have constant black degree. The degrees here are 19, 20 and 23. The construction uses this order-three permutation and needs no field or polarity graph.

## Replaying the search

[search.cpp](search.cpp) orders the triples by their first appearance in the lower triangle, scanning rows from top to bottom and columns from left to right. It seeds `std::mt19937` with 1, draws 84 initial colours, then redraws all 84 at each restart. Restart 38, counting from zero, reaches zero violations on proposal 27,813.

Each proposal changes the starting colour of one triple. With an edge absent, the number of three-edge paths of a given colour between its ends is the number of squares that inserting it would complete. The search updates the three edges in sequence, so it accounts for squares using more than one changed edge.

The search accepts every move that keeps or lowers the count. For an increase of \(d\), it approximates \(\exp(-d\beta)\) with integer arithmetic. For step \(t\) from 0 through 41,999, let \(j=\lfloor256t/42000\rfloor\). Then \(\beta=(13+60j/255)/30\). Only the acceptance rule uses an approximation. All subgraph counts are exact.

## Why a 37th vertex needs a different black graph

Suppose the black edges on the original vertices stay fixed. Mark a class if the new vertex sends no black edge to it. Each black triangle of classes must have a mark. Otherwise one black neighbour in each of its three classes would complete a black clique with the new vertex.

[structure.py](structure.py) tests all 512 subsets. Exactly 201 meet all 15 triangles, and 16 are minimal under inclusion. Each contains at least one of the following six unions of classes.

| Classes | Number of vertices |
| --- | ---: |
| AB, AE, CG, CH | 7 + 3 |
| DFI, DHI | 4 + 3 + 3 |

Each listed union contains ten vertices with no black edge. Together with the new vertex it would give eleven vertices using just the square colours. The published three-colour value excludes this even if every old nonblack edge can be repainted.

For the specific matrix there is also a direct test. In one square colour, two neighbours of the new vertex cannot already share a neighbour of that colour. The script enumerates all sets satisfying this rule. Each colour allows at most five vertices. Fourteen minimal covers require at least 16. The two smaller covers, ABE and CGH, each require 13 vertices and allow at most two per colour there.

These obstructions apply to this black graph. They give no upper bound of 37 for the Ramsey number.

## Exhaustive checks

[check.cpp](check.cpp) tests three undirected four-cycles in each of three colours on each of 58,905 four-sets. This gives 530,145 square tests and 58,905 black clique tests. Neither diagonal of a cycle is constrained.

[oracle_a.py](oracle_a.py) counts pairs of perfect matchings in the same colour. [oracle_b.py](oracle_b.py) counts pairs of common neighbours and visits black cliques in decreasing vertex order. In every square colour 318 pairs have one common neighbour and 312 have none. Both programs compare the complete matrix with the Lean constants.

Changing edge {0, 1} from blue to black creates 109 black cliques. Changing {0, 9} from black to green preserves avoidance but breaks agreement with the formal witness. [test_checks.py](test_checks.py) tests both cases, a square in each colour and five malformed inputs.

## Kernel proof and transfer

[SquareClique.lean](SquareClique.lean) stores each colour as a natural number with bit \(36i+j\) for ordered pair \((i,j)\). The theorem `checked` evaluates the pair tests by kernel reduction. It checks symmetry and membership, at most one common neighbour in each square colour, and no black edge among common black neighbours of a black edge.

The theorem `avoids` derives a contradiction from each forbidden configuration. Restricting the matrix to any initial segment proves `ramsey_lower_bound`. The proof uses only `propext`, `Classical.choice` and `Quot.sound`.

For any positive integer \(r\), take \(r\) copies of the matrix and give every edge between copies the colour black. A square in any of the first three colours would lie inside one copy. A black clique uses at most three vertices from each copy. Thus

\[
R(C_4,C_4,C_4,K_{3r+1}) \ge 36r+1.
\]

The theorem `family_lower_bound` proves the formula for every forcing order. Division by 36 selects a copy and the remainder selects a vertex. The proof counts clique vertices one copy at a time and permits a shorter last copy. The family is a consequence of the construction. No priority claim is made for \(r>1\).
