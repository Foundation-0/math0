# Which edges can change?

The useful question in these constructions is which old sets would complete a forbidden graph if one more vertex saw them in the same colour. Sometimes every possible new neighbourhood fails. In the two successful constructions, a small set of carefully chosen edges prevents the completion.

## Why the Paley colourings stop

On the integers modulo a prime $p$ congruent to 1 modulo 4, colour the edge $xy$ red when $x-y$ is a nonzero square and blue otherwise. Multiplication by a nonsquare exchanges the colours. Call an $s$-set saturated if its vertices already have $t-1$ common neighbours in the chosen colour.

If a new vertex sends red edges to all vertices of a saturated red set, the set acquires its $t$th common neighbour. The same argument applies to blue. The last column bounds the size of a set containing no saturated set of one fixed colour.

| $p$ | Target | Maximum common neighbours | Saturated sets per colour | Allowed size |
| ---: | --- | ---: | ---: | ---: |
| 37 | $K_{3,6}$ | 5 | 1,998 | 7 |
| 41 | $K_{3,7}$ | 6 | 1,230 | 10 |
| 53 | $K_{3,9}$ | 8 | 689 | 15 |
| 53 | $K_{5,5}$ | 4 | 13,091 | at most 26 |

Both colours have the same limit. Their two neighbourhoods would need to cover $p$ vertices, and twice the last column is always less than $p$. This proves that each fixed colouring resists the addition of a vertex with all old edges unchanged. It gives no upper bound on the Ramsey number.

The [enumeration](explore/obstruction.cpp) records, for each $(s-1)$-set, which final vertices would complete a saturated set. After accepting a vertex, the search deletes those forbidden choices for every newly completed $(s-1)$-set. It stops a branch if adding all remaining candidates could not improve the current bound.

Translation lets a largest set contain 0. For triples the search finds the exact maxima above. For five-sets it suffices to exclude 27 vertices. Give selected vertices weight 1 and the rest weight $-1$. The total is positive. Start just after the last minimum of the partial sums around the original ordering. Every nonempty prefix of the rotation has positive sum.

If the next selected position is $i$ starting at zero, and $k$ vertices have already been taken, the prefix of length $i$ has sum $2k-i$. Thus the search can end the branch when $i\ge 2k$ after the initial zero. This explains the different label on the final line of the [output](explore/obstruction.txt).

## Three colours

For 19 and 31 vertices the colour depends only on the difference modulo the order. The [two rows](explore/cycles.txt) with those orders give the colours at differences 1 through $n-1$. Reversing the difference preserves the colour. In order 19 no pair has three common neighbours of a colour. In order 31 the corresponding statement holds for triples.

For the separate $K_{2,4}$ test, write a point as $(x,a)$ with $x$ a two-dimensional vector over the field of three elements and $a$ a field element. Give distinct points $(x,a),(y,b)$ the colour $x\cdot y-a-b$. For two different first coordinates, subtracting the colour equations leaves a line of three possible first coordinates for a common neighbour.

For a fixed colour, join two points if they have fewer than three common neighbours of that colour. A new vertex must choose a clique in this auxiliary graph as its neighbourhood in that colour. The [structural checks](structure.py) give maximum clique size 3 in each of the three graphs. Nine available places cannot cover the 27 old points.

## Six binary coordinates

The 64 old vertices are six-bit vectors. Read $x_0$ as the least significant bit. The edge $xy$ is red when $Q(x+y)=0$ over the field of two elements, where

$$Q(x)=x_0+x_1+x_0x_1+x_2x_3+x_4x_5.$$

This is the affine polar graph $VO^-_6(2)$ used by Goedgebeur and Van Overberghe. The graph avoids red $J_5$ and blue $J_7$. Its blue graph has 2,304 six-cliques. Write $N(x)$ for the red neighbourhood within the old graph.

For $d=4,16,20$, take
$S_d=N(0)\setminus(N(d)\cup\{d\})$ and
$T_d=N(d)\setminus(N(0)\cup\{0\})$.
These two disjoint sets of 16 contain no red triangle. Each misses 512 blue six-cliques on its own. Together they meet every blue six-clique.

The reason the pair works is visible in the bits. The union consists of the $x$ with $Q(x+d)+Q(x)=1$. Since $Q(d)=0$, this is a linear equation. The endpoints 0 and $d$ are outside the union. For each member of the union there are exactly 16 six-cliques meeting it only there. Removing that member would break the covering property.

Give two new vertices red neighbourhoods $S_d,T_d$ in the old graph. A blue clique using both new vertices cannot take six more vertices from the old graph. The following choices make use of this restriction.

* For $J_5,J_8$, use the first pair and make its internal edge red. A blue $J_8$ using both would need a blue six-clique that misses the union. With at most one new vertex it would contain an old blue $J_7$. The matrix lists the two new vertices first.

* For $J_5,K_8$, use all three pairs. Among the six extra vertices, colour the three pair edges blue and the others red. A blue eight-clique would require both ends of a pair. The same matrix excludes a blue $J_9$.

* For $J_5,K_9$, use the first two pairs and seven vertices with no old red neighbours. The graph on the eleven extra vertices has no blue four-clique. All six of its blue triangles contain a designated pair. A blue nine-clique would need one of those triangles and six old vertices.

* For $J_6,J_7$, use a different pair with a blue edge between them. Their old blue neighbourhoods have size 20. Neither contains a blue five-clique. Each old blue six-clique has at least two red edges to each new vertex.

These observations explain the choices. The proofs check both colours in full, including copies with several extra vertices. The [construction](reconstruct.cpp) specifies the last two graphs by bit masks and the edge colours among the extra vertices.

## A set of 30 edges on 17 vertices

Let $P$ be the Paley graph on 17 vertices. Choose a set $H$ of 30 edges of $P$ that contains no square and meets all 68 triangles of $P$. Of those triangles, 48 meet $H$ once, 18 twice and two three times. The construction lists $H$ explicitly. Multiplying the endpoints by 3 gives a set $3H$ with the same properties in the complementary graph.

A translation-invariant choice of $H$ would fail. Two different undirected steps $a,b$ give the square $0,a,a+b,b$. One step supplies 17 edges. Each lies in three triangles, so they can meet at most 51 triangles. The 30-edge set breaks translation symmetry.

In the 52-vertex colouring, replace each of the 17 vertices by a triangle of colour 2. Between groups use colour 0 on $P$ and 1 on its complement. Give positions 0, 1 and 2 within each group edges of colours 2, 0 and 1 respectively to the extra vertex.

Recolour the edges between copies of position 1 on $H$, and of position 2 on $3H$, to colour 2. Every potential four-clique through the new vertex loses an edge. The recoloured layers are square-free. A square crossing two groups with an internal edge in each would require the same pair of groups in both $H$ and $3H$, which are disjoint.

For 87 vertices use five vertices per group and two extra vertices. The seven rows named `local` in the construction specify each group and its edges to the two extras. Between groups the clique colours are 2 and 3. Recolour position 0 on $H$ and position 1 on $3H$ to colour 0. Recolour position 2 on $3H$ to colour 1.

Both extras see position 0 in colour 2. They see positions 1 and 2 respectively in colour 3. Their mutual edge has colour 0. The two triangle covers therefore suffice again. The full pair counts verify that neither of the two square colours acquires a square.

The auxiliary counts and extension obstructions are finite computations outside the formal proof. The nine lower bounds depend only on the certified matrices.
