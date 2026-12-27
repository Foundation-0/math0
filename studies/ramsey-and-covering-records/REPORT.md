# Construction and verification

## A rotation of vertices and colours

Partition vertices 0 through 32 into consecutive triples. Rotate each triple one step and fix vertices 33 and 34. At the same time, rotate red to green, green to blue and blue to red. Black stays black. The matrix is unchanged under this combined permutation.

For example, vertices 33 and 34 both send green, blue and red edges, in that order, to vertices 24, 25 and 26. They have just one common neighbour of each of those colours there. Giving all six edges one colour would create three squares in that colour.

A rotation of order three groups the 594 moving edges into 198 triples. The remaining edge joins the fixed vertices. [search.cpp](search.cpp) gives each triple one starting colour and derives the other two by rotation. The fixed edge is a separate variable. Its final colour is black, as required for the combined symmetry.

## Replaying the search

The score is the number of forbidden copies. Removing an edge subtracts the copies it belonged to. Inserting an edge adds the copies it completes. For a square, count paths of length three between the endpoints while the edge is absent. For a black clique, count black edges between their common black neighbours. Updating edges in sequence handles copies containing several changed edges.

The search uses simulated annealing. It always keeps a move that does not raise the score. At the start, it also accepts some increases. Their acceptance probability falls as the search proceeds. The replay uses integer arithmetic with 60 fractional bits for the inverse temperature. Only the choice of moves uses this approximation. The score is an integer count throughout.

The generator is `std::mt19937` with seed 3351. Skipping 828,220,355 outputs starts the successful restart, number 2236 counting from zero. The replay starts with random orbit colours and reaches zero at proposal 50,339. Its output must match [colouring.txt](colouring.txt) byte for byte.

## Independent counts

[check.cpp](check.cpp) reads the full matrix and checks all 52,360 four-element sets. Each supports three undirected cycles and one possible clique. The checker tests all 157,080 cycles, allowing either diagonal to have any colour.

[oracle_a.py](oracle_a.py) groups the six edges on four vertices into three perfect matchings. Any two matchings form a cycle. [oracle_b.py](oracle_b.py) counts pairs of common neighbours for each possible diagonal and divides the total by two. It counts black cliques with their vertices in decreasing order.

In each square colour, 345 vertex pairs have one common neighbour and 250 have none. For every black edge, its endpoints have between five and ten common black neighbours. There are no black edges inside any such set.

Changing edge {0, 1} from blue to red creates three red squares. Changing it from blue to black creates 71 black cliques. Both tests update both matrix entries. Of the 1,785 possible changes of a single edge, 45 preserve the avoidance conditions. The oracles also compare the input with the formal witness, so a different valid colouring cannot silently replace it.

## Kernel proof

[Quadrilateral.lean](Quadrilateral.lean) imports only `Init`. Each colour has one natural number whose bit at position `35 * i + j` records the ordered pair (i, j). The first oracle reconstructs the four integers from the matrix. The second decodes the integers one row at a time.

The theorem `checked` evaluates a Boolean predicate on every ordered pair by kernel reduction. For distinct endpoints the predicate checks symmetry and membership in the selected colour. In each square colour, the intersection of the two neighbour masks must be zero or a power of two. On a black edge the intersection must induce no black edge.

The lemma `opposite` puts the other two vertices of a square in the common neighbour set of its opposite vertices. The lemma `uniqueBit` rules out two distinct members in a square colour. For a black clique, `noBlackEdge` contradicts the other diagonal.

The theorem `counterexample` exhibits a symmetric colouring avoiding both kinds of obstruction. The diagonal value is immaterial because the four vertices must be distinct. The theorem `restriction` takes the first n vertices for any n at most 35. Thus `ramsey_lower_bound` proves that every forcing order is at least 36.

The proof uses only the standard dependencies `propext`, `Classical.choice` and `Quot.sound`. The search, the extension count and the published upper bound are outside the proof of the lower bound.
