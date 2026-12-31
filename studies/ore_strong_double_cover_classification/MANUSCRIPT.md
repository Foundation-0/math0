# Strong edge colouring in double covers of complete bipartite graphs

For positive integers $p,q$, a double cover of $K_{p,q}$ has strong chromatic index $pq$ exactly when its normalized binary sign matrix has rank at most one. At higher rank a nonsingular minor gives a colouring with $pq-1$ colours. Packing $t$ edge-disjoint diagonal triples improves the upper bound to $pq-t$.

## 1. Double covers and switching

Write the parts of $K_{p,q}$ as $u_0,\ldots,u_{p-1}$ and $v_0,\ldots,v_{q-1}$. For $A\in\mathbb F_2^{p\times q}$, the double cover $\widetilde K_{p,q}(A)$ has vertices $(u_i,\sigma)$ and $(v_j,\tau)$ with sheet indices in $\mathbb F_2$. Its edges are
$$
e_{ij}(\sigma)=\{(u_i,\sigma),(v_j,\sigma\oplus A_{ij})\}.
$$

Every lifted vertex has one neighbour above each base neighbour. Thus the projection is a covering map. The cover is simple and bipartite, with $2(p+q)$ vertices and $2pq$ edges.

Any graph has double covers built the same way: two sheets over each vertex, a sign $A_e\in\mathbb F_2$ chosen for each edge $e$, and two lifted edges joining sheet $\sigma$ of one endpoint to sheet $\sigma\oplus A_e$ of the other. The covers of $K_{p,q}$ above are the case of a complete bipartite base graph.

A vertex switch interchanges the two sheets above that base vertex. For row and column switching vectors $f,g$, the new matrix is $A'_{ij}=A_{ij}\oplus f_i\oplus g_j$.

The map $(u_i,\sigma)\mapsto(u_i,\sigma\oplus f_i)$ and $(v_j,\tau)\mapsto(v_j,\tau\oplus g_j)$ is a bijection with inverse given by the same sheet changes. If $\tau=\sigma\oplus A_{ij}$, then $\tau\oplus g_j=(\sigma\oplus f_i)\oplus A'_{ij}$. Hence this map preserves adjacency in both directions.

Taking $f_i=A_{i0}$ and $g_j=A_{0j}\oplus A_{00}$ gives
$$
S_{ij}=A_{ij}\oplus A_{i0}\oplus A_{0j}\oplus A_{00}.
$$

The first row and column are zero. Applying the formula to any $A'$ cancels each switch bit twice, giving the same $S$. The formula fixes every matrix with zero first row and column, so $S$ is the unique such matrix in its switching class. Its rank over $\mathbb F_2$ and the isomorphism class of the cover are both invariant under switching.

A strong edge colouring partitions the edges into induced matchings. Two edges can share a colour if they have distinct endpoints and no edge joins an endpoint of one to an endpoint of the other.

In the line graph, whose vertices are the original edges and whose adjacencies come from shared endpoints, this requires distance at least three, with infinite distance allowed. Equivalently a strong edge colouring is a proper vertex colouring of the square of the line graph.

## 2. The equality classification

**Theorem 1.** For $p,q\ge 1$ and normalized $S$, the equality $\chi'_s(\widetilde K_{p,q}(S))=pq$ holds if and only if $\operatorname{rank}_{\mathbb F_2}S\le 1$. If $\operatorname{rank}_{\mathbb F_2}S\ge 2$, there is a strong edge colouring with $pq-1$ colours.

### Rank zero and rank one

For any sign matrix, give both lifts of each cell $(i,j)$ the colour $iq+j$. Their left endpoints are the two sheets above $u_i$, and their right endpoints are the two sheets above $v_j$. The edges over that cell form a matching between these two fibres, so neither crossed pair of endpoints is adjacent. Every colour class is therefore an induced matching of size two.

At rank zero the cover is the disjoint union of two copies of $K_{p,q}$. Inside either copy, any pair of edges shares a vertex or has a cross edge by completeness. An induced matching uses at most one edge per copy, so its maximum size is two. The $2pq$ edges require at least $pq$ colours.

At rank one, choose a nonzero row $v^\top$. Every row is zero or $v^\top$, so $S=uv^\top$ where $u_i$ records which rows are nonzero. Both $u$ and $v$ contain both bits because the first row and column are zero and the matrix is nonzero.

Partition each side of the lift by its type bit and sheet. Denote the resulting nonempty classes by $U_a^\sigma,V_b^\tau$, where $a=u_i$ and $b=v_j$.

Vertices in two opposite-side classes are completely joined when $\tau=\sigma\oplus ab$. These are exactly the consecutive classes in the cycle
$$
U_0^0,\ V_0^0,\ U_1^0,\ V_1^1,\ U_0^1,\ V_0^1,\ U_1^1,\ V_1^0,\ U_0^0.
$$

Number the consecutive pairs of classes from $0$ to $7$ around the cycle. Two edges in the same pair conflict by completeness. Edges in successive pairs conflict because an endpoint from the common vertex class is adjacent to the outer endpoint of the other edge. For pairs two steps apart, the intermediate complete bipartite graph joins their nearest endpoints.

Thus an induced matching uses pairs whose cyclic distances are at least three. Three such pairs would have three cyclic gaps of at least three summing to eight, which is impossible. The two lifts of a base edge attain size two, and counting edges again gives the lower bound $pq$.

### Diagonal triples

A diagonal triple is a set of three base edges $(r_a,c_a)$ for $a\in\{0,1,2\}$ with distinct rows and distinct columns, satisfying the following conditions. In the column indexed by $c_b$, put
$$
b_{ab}=S_{r_a,c_b}\oplus S_{r_b,c_b}.
$$
Require
$$
b_{ab}=b_{ba}\quad(a\ne b),
\qquad
b_{01}\oplus b_{12}\oplus b_{20}=1.
$$

The first condition says that the rectangle on each pair of matched rows and columns has even parity. The second tests the remaining parity on the three directed column differences. A column switch cancels in each $b_{ab}$. A row switch adds the sum of the two affected row bits to $b_{ab}$ and $b_{ba}$, so it preserves both conditions.

Write $x_a$ for the left sheet of the selected lift over $(r_a,c_a)$ and $y_a=x_a\oplus S_{r_a,c_a}$ for its right sheet. For $a\ne b$, the cross edge from $(u_{r_a},x_a)$ to $(v_{c_b},y_b)$ is absent exactly when
$$
x_a\oplus x_b=1\oplus b_{ab}.
$$

Distinct rows and columns already ensure disjoint endpoints. The equations for the two orientations of a pair agree exactly when $b_{ab}=b_{ba}$. Summing the three equations around the triangle gives the stated odd parity. Conversely, with these parities the choice
$$
(x_0,x_1,x_2)=(0,\ 1\oplus b_{01},\ 1\oplus b_{02})
$$
satisfies all six directed equations.

Complementing the three left sheets gives the other solution, because the two equations involving $x_0$ determine the other sheets. The two solutions partition the six lifts into two induced matchings.

### A witness at every rank of at least two

At rank at least two, choose two linearly independent rows. They have a nonsingular restriction to two columns. Indeed, choose a column with a one in the first of these rows. If the determinant on that column and every other column vanished, the second row would equal a multiple of the first. The two row indices and the two column indices of a nonsingular restriction all differ from zero by normalization.

Adjoin row zero and column zero to this $2\times2$ minor. Regard the three restricted columns as elements of the quotient of $\mathbb F_2^3$ by the span of $(1,1,1)^\top$, so two columns have the same class if they differ by a constant. The three classes are distinct. Their representatives with first entry zero are the zero column and the two distinct nonzero columns of the minor with zero prepended.

The quotient has four elements. Adding the missing class to every column sends the three present classes to the three nonzero classes, since it sends the missing class to zero and permutes all four classes. Implement this addition by switching the three rows according to any representative of the missing class.

Each nonzero class now has a unique representative of weight two. Column switches select those representatives, whose zero coordinates occur in distinct rows. Reorder the columns by the position of their zero. This gives zero on the diagonal and one elsewhere.

The three diagonal edges therefore have sheet-zero lifts forming an induced matching and sheet-one lifts forming another. Switching preserves the diagonal-triple conditions, so the same three base edges form a witness in $S$.

An explicit algorithm scans pairs of nonzero-index rows and columns until the $2\times2$ determinant is one. It adjoins the zero row and column and tries the six assignments of the selected columns to the selected rows until the parity conditions hold.

Give the two induced matchings of the witness two new colours, and use a separate colour for each other base edge and its two lifts. This colours every edge with at most $2+(pq-3)=pq-1$ colours.

Each class has disjoint endpoints and no bridging edge, by the cross-edge equations for the witness and the matching between fibres for the other classes. This proves the converse of Theorem 1.

## 3. Packing diagonal triples

**Theorem 2.** If the base contains $t$ diagonal triples with pairwise disjoint sets of base edges, then $\chi'_s(\widetilde K_{p,q}(S))\le pq-t$.

Apply the sheet construction to each triple and give its two induced matchings colours reserved for that triple. Each remaining base edge gets its own colour on its two lifts. The disjointness condition ensures that this defines a colour for each lift exactly once. The palette contains $2t+(pq-3t)=pq-t$ colours.

Witnesses can share rows, columns, and matrix entries used to test parity. The reserved palettes mean that only pairs within one witness, or within one remaining base edge, can share a colour.

For a witness, every possible bridging edge between endpoints of those lifts is one of the six cross entries already tested in the full sign matrix. For a remaining base edge, the only possible bridging edges are the two absent cross pairs between its fibres.

The bound uses only diagonal triples, and $pq-t$ need not be tight. No exact value of the strong chromatic index is claimed at rank at least two.

### Explicit packings

All coordinates are zero-based. The $3\times3$ example is the normalization of the matrix with zero diagonal and one elsewhere. The $4\times4$ matrix has rows `0000`, `0101`, `0110`, `0000` and uses triples $((0,2),(1,0),(2,1))$ and $((0,3),(1,1),(2,0))$. These share all three selected rows and have disjoint base edges.

For the $5\times5$ matrix with rows `00000`, `01001`, `01010`, `00101`, `01001`, the following triples may be taken in order. The first three and first four give the smaller packings in the table.

| Triple | Base edges |
| --- | --- |
| 1 | $(0,3),(1,0),(2,1)$ |
| 2 | $(0,4),(1,1),(2,0)$ |
| 3 | $(0,0),(1,3),(2,4)$ |
| 4 | $(0,1),(1,4),(2,3)$ |
| 5 | $(0,2),(3,4),(4,3)$ |
| 6 | $(2,2),(3,3),(4,0)$ |

For a family with arbitrarily large packings, assign each row and column one of the types $0,1,2$ and take $A_{ij}$ to be zero for equal types and one otherwise.

For each type $a$, list its equal-type cells in row-major order. Combine the $k$th cell of each of the three lists into one triple. Each triple has a zero diagonal and one elsewhere in its selected submatrix of $A$. Its rows and columns are distinct because their types differ. No cell is reused, so after normalization this gives a packing of size $\min_a p_aq_a$ for row and column type sizes $p_a,q_a$.

Taking two rows and two columns of each type gives four triples in $K_{6,6}$. Taking one row and $t$ columns of each type gives $t$ triples in the asymmetric $K_{3,3t}$ for every $t\ge1$.

| Base | Packing size $t$ | Verified number of colours |
| --- | ---: | ---: |
| $K_{3,3}$ | 1 | 8 |
| $K_{4,4}$ | 2 | 14 |
| $K_{5,5}$ | 3 | 22 |
| $K_{5,5}$ | 4 | 21 |
| $K_{5,5}$ | 6 | 19 |
| $K_{6,6}$ with type sizes $(2,2,2)$ on both sides | 4 | 32 |
| $K_{5,8}$ with type sizes $(2,2,1)$ and $(2,2,4)$ | 4 | 36 |
| $K_{3,12}$ with type sizes $(1,1,1)$ and $(4,4,4)$ | 4 | 32 |

The $K_{4,4}$ row lists the two triples displayed above. The exhaustive record for the same matrix stores a packing of four triples with a verified 12-colouring.

## 4. Exact computational verification

The checker enumerates the free entries in the normalized interior of each dimension below. For rank at most one it computes the induced matching maximum by exhaustive search and checks the $pq$-colouring directly. For higher rank it checks the one-witness, greedy-packing and maximum-packing colourings on the full adjacency matrix.

The maximum-packing search branches on whether to omit the first available triple or take it and discard every intersecting triple. Every packing belongs to one branch, so the recursion is exhaustive.

| Dimensions | Rank 0 | Rank 1 | Rank 2 | Rank 3 |
| --- | ---: | ---: | ---: | ---: |
| $1\times1$, $1\times4$, $4\times1$ (each) | 1 | 0 | 0 | 0 |
| $2\times2$ | 1 | 1 | 0 | 0 |
| $3\times3$ | 1 | 9 | 6 | 0 |
| $3\times4$ | 1 | 21 | 42 | 0 |
| $4\times4$ | 1 | 49 | 294 | 168 |

The independent oracle enumerates row spans to compute rank. It builds the line graph from incident-edge lists, squares it, and searches the complementary graph for maximum cliques at low rank and for all triangles.

A triangle in that graph projects to distinct rows and columns. If two selected lifts use the same row, they must use opposite sheets there, and the right endpoint of any third edge must be adjacent to one of those two left endpoints. The column case follows by interchanging the parts. Thus the triangle projections give the diagonal triples by the cross-edge equations.

The oracle computes the largest packing by accumulating attainable cell unions and keeping one packing for each union. Future choices depend only on the cells already used, and the number of those cells determines the packing size.

Both exact searches find six triples in the displayed $5\times5$ matrix, where each greedy procedure finds five. The oracle checks the stored colour tables against its line graph square as well as checking independently generated colourings.

The checkers order their greedy candidates differently, by row triple then column permutation in the primary and by sorted cells in the oracle. The two orders select different packings on this matrix, and the certificate comparison confirms that the greedy sizes agree on every recorded matrix.

The switching tests construct the sheet relabelling and compare its image with the complete switched edge set. Every lift in the classification is bipartite by projection to the base parts.

A separate test switches the trivial double cover of $C_5$ at vertices $0$ and $2$, checks the full edge-set bijection, and verifies a lifted odd cycle and the five-colour lift-pair colouring. This tests switching on a non-bipartite graph within the general definition of a double cover.
