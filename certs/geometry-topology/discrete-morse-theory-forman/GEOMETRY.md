# Triangulations and gradient fields

In [examples.py](examples.py) each facet denotes a simplex together with
all its non-empty faces. The circle and sphere are the boundaries of a
triangle and a tetrahedron. The ball is a disc made of two triangles
sharing the edge `(1,2)`. Its deliberately incomplete matching leaves
room for cancellations in both dimensions.

## Closed surfaces

Split each square of a three-by-three grid along its rising diagonal.
Identify the left and right sides by translation. Identify the top with
the bottom by sending the column index $x$ to $x$ for the torus and to
$-x$ modulo three for the Klein bottle. The latter map reverses the
orientation of the horizontal circle. Each identification respects the
subdivision of the sides. The three rows distinguish the three bands of
triangles, and within each band its three horizontal edges on each side
distinguish all six triangles.

For the projective plane, take a sphere with two poles and two rings of
five vertices $U_i,L_i$, indexed modulo five. Place each $L_i$ halfway
in longitude between $U_i$ and $U_{i+1}$ at the opposite latitude.
Cone each ring to the nearer pole. Triangulate the intervening annulus
with the triangles

$$
U_i U_{i+1} L_i,\qquad L_i L_{i+1} U_{i+1}.
$$

The antipodal map exchanges poles, sends $L_i$ to $U_{i+3}$ and
exchanges the two families of annular triangles. In the quotient the
poles give vertex 0 and $U_i$ gives vertex $1+i$. The five upper cap
triangles and the first five annular triangles give ten distinct facets.
The fifteen edge orbits give the five spokes, five ring edges and five
diagonals. Thus the triangulation realises the antipodal quotient with
no further identifications.

## Dunce hat

Begin with a disc bounded by a nine-sided polygon. Give its boundary
vertices the cyclic labels

```
0 1 2   0 1 2   0 2 1
```

The last side returns to 0. Draw a smaller concentric nine-sided polygon
with vertices 3 through 11. Triangulate the annulus with a diagonal
in each quadrilateral, then cone the inner polygon to vertex 12.
Identify the three outer arcs by matching labels. For the oriented
loop $a=(0,1,2,0)$ the attaching word is $a a a^{-1}$.

Each inner vertex meets only two consecutive boundary vertices, and
their labels differ. Hence the gluing identifies no interior edges.
Each outer edge now has three incident triangles and every other edge
has two. The resulting 27 triangles are distinct and have no free edge.
The attaching map is homotopic to the identity by cancelling the last
two traversals, so its mapping cone is contractible. The absence of a
free edge prevents even the first elementary collapse.

## Pairing by trees

On each closed surface and the dunce hat, grow a spanning tree from
vertex 0 and pair each new vertex with its incoming edge. Grow another
tree from the lexicographically first triangle, crossing only unused
edges with exactly two incident triangles. Pair each new triangle with
the edge crossed to reach it. The construction checks that both trees
span their graphs.

A vertex–edge path follows the first tree towards its root. An
edge–triangle path advances away from the second root whenever it
continues, since each eligible edge has only two incident triangles.
Neither path can close. The two roots are critical and any unused
edges are critical as well.
