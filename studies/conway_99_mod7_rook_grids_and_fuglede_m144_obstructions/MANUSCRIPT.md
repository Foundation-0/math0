# Two exact obstruction calculations

## Executive verdict

Throughout the graph part the existence of a simple undirected graph with the specified parameters is a hypothesis. Throughout the cyclic part sets are nonempty and spectra are taken in the dual of the same cyclic group.

| Result | Verdict | Scope | Exact witness or bound |
|---|---|---|---|
| Shifted adjacency code | Proved | Deductive | Hull equals the augmentation-zero part, dimension at most 44 |
| Minimum distance of the full shifted code | Proved | Exhaustive | \(14\le d\le15\). At 14 the signs split \(7+7\) up to scale |
| Integral lifts at 14 | Two necessary support types | Deductive/Exhaustive | Eigenvalue \(-4\) or \(3\). Both pass the specified support tests |
| Nine vertices | Proved | Deductive/Exhaustive | At most 18 edges, equality exactly for the rook graph, no 17 |
| Rooted completion | Proved | Exhaustive | Three sides force the fourth |
| Grids at one point | Proved and refined | Exhaustive | At most **15**, exact count 14 excluded |
| Total grids | Strengthened | Exhaustive | At most **120** |
| Cyclic spectral and tiling equivalence | Proved at 144 | Exhaustive | All 16,384 masks covered, zero non-CM survivors |
| Intermediate count of 527 | Unspecified filter | Open | This proof gives \(4131\to67\to1\to0\) |
| Six elements | Proved | Deductive/Exhaustive | Cyclic example with sixth roots. No cyclic realization of a cube-root Hadamard matrix of order six |
| Existence, attainability, priority | Open here | Open | No construction or nonexistence proof for the 99-graph, no claim that the bounds are attained |

These scope labels distinguish deductive arguments from finite checks and open questions.

| Scope | Meaning |
|---|---|
| Deductive | Calculation conditional on stated hypotheses |
| Exhaustive | Deduction using a finite exhaustive calculation or certificate checked below |
| Open | A question left undecided or a claim with insufficient specification |

**Verification boundary.** The Python program checks the finite cases, numerical identities, witnesses and LP primal and dual inequalities. The reductions to those checks are mathematical proofs given here. This is a computer-assisted proof without a formal proof-assistant translation. No input file, network call, external solver or numerical tolerance is required to verify the finite calculations.

**Attribution.** The integral nine-point obstruction and the idea of counting squares crossing two grids appear in the [degree-sensitive crossing note by Cinna Davis](https://itsdavis.com/solved-conjectures/docs/conway-99-crossings/proof/) and the [Conway project account](https://itsdavis.com/projects/conway-99/). I give the arguments used here in full. In particular the general nine-set exclusion, the local enumeration and the crossing inequality below can be checked independently of any external numerical bound.

## 1. The code and its small words

Let \(A\) be the adjacency matrix and \(J=\mathbf1\mathbf1^t\). Counting walks gives
\[
 A^2=12I-A+2J,\qquad AJ=14J,\qquad J^2=99J.
\]
Over the reals, the two restricted eigenvalues are \(3,-4\) and their multiplicities are \(54,44\) by the dimension and trace equations. Each neighborhood induces seven independent edges since each neighbor has exactly one neighbor in it.

Put \(B=A-3I\) and \(C=\operatorname{im}_{\mathbb F_7}B\), the shifted row code by symmetry. Then \(B^2=21I-7A+2J\equiv2J\), and \(B\mathbf1=11\mathbf1\equiv4\mathbf1\). For \(c=Bu\), write \(s(c)=\mathbf1^tc\). Thus \(s(c)=4s(u)\) in the field and
\[
 Bc=4s(c)\mathbf1,\qquad
 c^tc'=s(c)s(c')\quad(c,c'\in C).
\]
Indeed \(4^2=2\) in the field. The line of ones has norm \(99=1\) there. Consequently
\[
 C^\perp=\ker B,\quad H=C\cap C^\perp=C\cap\mathbf1^\perp
 =B(\mathbf1^\perp),\quad C=\langle\mathbf1\rangle\perp H.
\]
The kernel lies in \(\mathbf1^\perp\) by the nonzero row sum. The dot product on \(H\) is identically zero. Writing \(h=\dim H\), the dimensions of \(C,C^\perp\) are \(h+1,98-h\). Since \(B\) has rational rank 45, reduction of minors gives \(h\le44\). A difference of adjacent columns is a nonzero member of \(H\) of weight \(2+2(14-1-1)=26\). Column weight in \(C\) is 15. The distance statement below is for \(C\). For comparison the **unshifted** row code of \(A\) equals \(\mathbf1^\perp\) with distance two, since \(A(A+I)=12I\) on this hyperplane and \(A\mathbf1=0\) modulo seven.

### 1.1 A parity inequality for all integer lifts

Set \(T=2A+I-J\). Direct multiplication gives
\[
 T^2=49(I+J),\qquad T\mathbf1=-70\mathbf1,\qquad Tc=0\pmod7
\]
where the last identity follows from \(2B+7I-J=T\). Let \(z\) lift any scalar multiple of \(c\), \(t=\sum z_i,\ n=z^tz\), and let \(o\) count the odd coordinates of \(z\). The vector \(y=Tz/7\) is integral, with sum \(-10t\), squared norm \(n+t^2\), and \(y_i\equiv z_i-t\pmod2\). Each odd coordinate contributes at least one to the squared norm. For every integer \(r\),
\[
 n+t^2+20rt+99r^2=\|y-r\mathbf1\|^2
 \ \ge\ \begin{cases}o&t+r\ \text{even},\\99-o&t+r\ \text{odd}.\end{cases} \tag{1}
\]

For weights 1 through 14 enumerate nondecreasing lists of nonzero residues. This loses no case because the test depends only on multiplicities. Of 38,759 lists, 5,537 pass \(\sum c_i^2=(\sum c_i)^2\bmod7\). For each multiplier 1, 2, 3 use centered representatives and let any number in each nonzero residue class be shifted by seven toward the opposite sign. For absolute values 1, 2, 3 the squared norm increments are respectively 35, 21, 7 and the odd-count increments are \(-1,1,-1\). Leave zeros fixed. Test (1) for \(r=-2,-1,0,1,2\). The full surviving list in `words` consists of
\[
 (a,a,a,a,a,a,a,7-a,7-a,7-a,7-a,7-a,7-a,7-a),\qquad a=1,2,3.
\]
These are necessary tests, so even this restricted lift family proves the lower bound. The column proves the upper bound. Every word of weight 14 belongs to \(H\).

### 1.2 Integral rigidity and the remaining gap

A useful fact about an integral \(-4\) eigenvector of squared norm at most 14 is that, if nonzero, it has exactly seven entries of each sign, all of magnitude one. Its sum is zero. Each sign has mass at most seven since \(|a|\le a^2\) for integers. A coordinate of magnitude two or more would require opposite mass at least eight. With \(b\) entries of each sign, every entry needs at least four opposite neighbors. Counting pairs on one side through the other gives
\[
 6b\le 2\binom b2.
\]
Hence \(b=7\), every opposite degree is four, each side is independent, and every same-side pair has both its common neighbors on the other side.

For a weight-14 word use its normalized signed lift \(z\). Now \(t=0\), \(y=Tz/7\) has squared norm 14 and is odd exactly on the support, so it too has only unit entries there and vanishes elsewhere. Since \(Ty=7z\), the vectors \((z+y)/2,(z-y)/2\) are integral with disjoint supports, sum zero, and lie respectively in the \(3,-4\) eigenspaces. If the second is nonzero it uses all 14 positions by the preceding fact. Thus **the lift itself is an eigenvector**.

Write \(P,N\) for the positive and negative sevens. Every exterior vertex has equal numbers of neighbors in them.

* **Eigenvalue \(-4\).** The cross-incidence is a symmetric \(2\text{-}(7,4,2)\) design. Its complement consists of triples covering every pair once. To see uniqueness, fix a point. The three lines on it pair up the other six. Each remaining line chooses one from each pair. After labeling one such line \(000\), the other three must be \(011,101,110\) by pair uniqueness. A model of the original design uses complements of the seven translates of \(\{0,1,3\}\) modulo seven. No exterior vertex can meet a side twice. There are 70 vertices meeting both sides once and 15 meeting neither, called \(Y,Z\) respectively. For a point of \(Z\), the 28 two-step paths to the support force all 14 neighbors into \(Y\). For a point of \(Y\), there are \(28-2=26\) paths, eight through the support itself. Thus it has nine neighbors in \(Y\) and three in \(Z\). The triples on \(Z\) form a simple \(2\text{-}(15,3,2)\) design by the common-neighbor quotas. Repetition would give three common neighbors. The checker supplies a separate model for this design using two disjoint copies of the binary projective triples.
* **Eigenvalue \(3\).** Within either seven, minimum degree is three. In any induced \(s\)-set, summing the internal degrees of the neighbors of a vertex of degree \(d\) gives at most \(d+d+2(s-1-d)=2(s-1)\) by two-step counting. Hence the maximum here is four. The odd order requires a degree-four center. Its four neighbors have degree three and form two matched pairs, since the bound 12 is attained and the center has four adjacent endpoints requiring one common neighbor each. The remaining two vertices see at most two of the four each, so they are adjacent, each sees two, and their degrees are three. Each chooses one from each matched pair by the adjacent-pair quota, and the choices are complementary. Only the two centers have cross-degree one, so they are joined. In labels \(0,\ldots,6\) on either side the edges are \(01,02,03,04,12,34,15,35,26,46,56\). The pairs still needing a common neighbor on that side are \(14,15,23,26,35,46,56\), each needing one. This list is triangle-free, hence no exterior point sees three on a side. Seven exterior vertices see two on each side. The boundary count per side is \(98-22-1=75\), leaving 61 seeing one on each and 17 seeing neither.

**Countercheck to a support-only exclusion.** In the second case pair the listed deficits with the identical list on the opposite side after interchanging entries five and six (one-based). Use a point seeing both pairs for each pairing. In either case fill every remaining opposite-pair deficit with a point seeing just that pair, then pad to 85 exterior points with empty incidences. `support_model` checks the eigen-equation at all 99 positions, all support degrees, every common count between support vertices and the upper quotas already consumed for all other pairs. Exterior edges remain unspecified. Thus these conditions alone admit both models. Neither model establishes extension to an SRG or membership of the reduced vector in the image of \(B\). Elimination of 14 in the full problem remains undecided here.

## 2. Nine vertices

Let \(K=3I-A+J/9\). Multiplication gives \(AK=-4K,\ K^2=7K,\ K\mathbf1=0\). For the indicator \(h\) of any nine-set with \(e\) edges the integral vector \(z=Kh\) satisfies
\[
 \|z\|^2=7(36-2e).
\]
Its entries are \(4-d\) inside and \(1-d\) outside, where \(d\) counts neighbors in the set. Thus \(e\le18\), with equality precisely when internal degrees are four and every exterior point sees one.

At equality every internal pair has its whole quota inside, by equality in the two-step bound of Section 1.2 with \(s=9\). Around any root its four internal neighbors form two matched pairs. The four cross-pairs of neighbors each have one more common neighbor. These are distinct since a nonneighbor of the root sees at most two root neighbors. Label them \(x_{ij}\) by the two choices. Each must see two other corners. The resulting four-cycle must use exactly the sides of the coordinate square. Missing a side would give its endpoints two common corners in addition to their shared root neighbor. This proves the rook characterization. Conversely a rook grid has 18 edges.

If \(e=17\), the norm-14 fact applies. Write \(k\) for the number of internal negatives. The sum of internal entries is \(36-34=2\), so there are \(k+2\) internal positives and \(7-2k\) internal zeros. The degrees at negatives, positives and zeros are respectively 5, 3 and 4. The degree sum over the neighbors of a degree-five vertex is at most 16, so it sees at least four positives. This excludes \(k=1\). For \(k=2,3\), two negatives would share at least \(8-(k+2)>2\) positives.

For \(k=0\) the two positives are independent and cannot share an internal neighbor, since all their common neighbors are negative. Fix their disjoint neighbor triples as \(012,345\) among the other seven. Exactly 11 edges remain on those seven, with degrees \(3,3,3,3,3,3,4\). The exhaustive loop in `nine` takes all \(\binom{21}{11}=352716\) choices. Exactly 810 have the required degrees. Each violates at least one test
\[
 |N_S(i)\cap N_S(j)|\le 2-[ij\text{ is an edge}].
\]
This completes the general exclusion.

At any root, choose two neighborhood edges and form the four corners as above using the global common-neighbor rule. They contribute eight incidences to the four root neighbors, in addition to the six edges of the two triangles. Three side links would give at least 17 edges. The only possible result is therefore 18 and the fourth side is forced. In particular a nongrid patch has at most two corner edges, even counting diagonals.

## 3. The local grid bound

Fix a point \(v\). Call the seven triangles through it axes and index them by \(0,\ldots,6\). Every vertex at distance two sees exactly two root neighbors, on different axes. Hence the 84 such vertices split into 21 four-point blocks \(B_i\), one per unordered pair \(i\) of axes. A block has the two binary coordinates given by these neighbors. Its patch consists of the block, the two axes and the root counted once. A block is complete if its patch is a grid. The complete indices form a simple graph on the seven axes, with \(e_v\) edges. Its complement \(E\) has \(q=21-e_v\) edges. The count \(e_v\) is exactly the number of grids through \(v\).

### 3.1 Deviations

Let \(F\) be the 84 by 21 matrix of block indicators, \(L\) the induced adjacency on the 84 points, and
\[
 D_{ij}=2[i=j]+[i\cap j=\varnothing],\qquad W=LF-FD .
\]
For the patch indicator \(h_j\), the vector \(-Kh_j\) vanishes at the root and on its neighbors. On the 84 points it equals column \(j\) of \(W\), by counting shared axes. In particular
\[
 LW=-4W,\qquad W^tW=-7F^tW. \tag{2}
\]
The second identity follows from \(K^2=7K\) and the vanishing just noted. In particular \(F^tW\) is symmetric.

Each row sums to zero on the indices containing any fixed axis. Indeed, a point of \(B_i\) sees among its distance-two neighbors two incidences with the labels of an axis in \(i\), and four for any other axis. For an axis in \(i\) the adjacent label has one common neighbor with the point, the other label has two, and one of the latter is the adjacent label itself. For an axis outside \(i\) both labels have two common neighbors with the point, all at distance two. These totals agree with the corresponding row of \(D\).

A complete **column** vanishes. Consequently the four rows belonging to a complete block sum to zero, by symmetry of \(F^tW\). Individually those rows may have deviations toward disjoint incomplete blocks. If two distinct blocks intersect in an axis and one is complete, there are no edges between them, because a point of the other block already sees one of its labels. Two disjoint complete blocks are matched bijectively by the one-neighbor rule in both directions.

No vertex of \(E\) can have degree one. The corresponding zero sum would make its unique incident column zero, contradicting incompleteness. Thus a triangle in the full graph belongs to a number of grids different from five, since the number at any of its points is its degree in the complete-index graph.

### 3.2 Excluding the all-complete case

Assume \(q=0\). The block graph joining disjoint indices is the Kneser graph on the two-subsets of seven letters. Write \(N_i\) for the ten indices disjoint from \(i\). The induced graph there is the disjointness graph on pairs of five letters. Each adjacent pair \(i,j\) has three common block neighbors.

Identify two matched squares by their matching, writing \(d_i,d_j\) for the opposite-point involutions in these coordinates. In the block from \(i\) to \(j\), the common-neighbor matrix is \(2J_4-I_4\) because there is no shared root label. Paths through the two endpoint blocks contribute
\((J_4-I_4-d_i)+(J_4-I_4-d_j)\), using permutation matrix notation. Thus the three paths through intermediate blocks, each a permutation, sum to
\[
 I_4+d_i+d_j. \tag{3}
\]
For each triangle of blocks let \(f\) count the fixed points of the matching around it. This is independent of starting point and direction. The permutation check in `all_grids` uses coordinates in each block with opposite map \(x\mapsto x\mathbin{\mathrm{xor}}1\). For a cyclic triple of maps \(a,b,c\), the path \(ba(x)\) must be one of \(c^{-1}(x),c^{-1}(d(x)),d(c^{-1}(x))\) by (3). Enforcing this in the three rotations among \(24^3\) triples gives 704, 896, 576 possibilities with \(f=0,2,4\), respectively, and no others.

Put weight \(f/2\) on each block triangle. At any one block \(i\), each of its four points picks a perfect matching on \(N_i\). Indeed its ten external block neighbors form matched pairs in the point's neighborhood. Its two labels and two internal neighbors are already paired there. The ten points lie in distinct blocks, and a pair must lie in disjoint blocks. Each edge of \(N_i\) occurs in exactly \(f\) of these four matchings. Equivalently the weights form a multigraph of degree two on \(N_i\). Weight-two edges are isolated doubled edges. Along any cycle of weight-one edges, consecutive edges use complementary pairs of the four points. Hence every cycle is even, and the weights split as a sum of two perfect matchings.

The verifier enumerates all six perfect matchings on each \(N_i\), hence 21 unordered sums with repetition. It assigns such sums recursively to the 21 blocks, retaining equality of each triangle's weight at its three corners. Choosing the smallest remaining domain only changes the search order. There are exactly 30 assignments. In every one, each link has a single eight-cycle and one doubled edge. Mark a block edge when it occurs in a weight-one triangle. The numbers of triangles by (weight, marked edges) are
\[
 (1,3):56,\qquad (0,2):42,\qquad (2,0):7.
\]
Every unmarked edge occurs in a weight-zero triangle with two marked edges.

At block \(i\) the eight-cycle therefore specifies a single unordered partition of its four points into pairs, the two alternating sets of fixed points. Across any marked edge the matching transports this partition, because it transports the fixed sets of the two weight-one triangles. Across such an edge, identify the endpoints again. The two weight-one paths are transpositions with complementary fixed sets. On each input one fixes the input and the other switches its partner in the partition. By (3) the third path is a simultaneous swap of two disjoint pairs. Indeed the partition involution agrees at every point with one of \(d_i,d_j\), and different double swaps on four letters disagree everywhere. Removing the identity and this involution from (3) leaves a double swap. Every double swap preserves every unordered pair partition. Around a weight-zero triangle with two marked edges this proves transport on the third edge as well, by composing the two known transports and the loop permutation. All edges now transport the partitions.

Choose on each block a vector with entries \(+1,+1,-1,-1\) according to its partition and zero elsewhere. Either the sign depends on one coordinate (an axis label), or it separates the two diagonals. The span of these 21 vectors is \(L\)-invariant by transport. In this equal-length orthogonal basis the restricted matrix has off-diagonal entries \(\pm1\) for disjoint indices and zero otherwise, and diagonal entries \(0\) for a coordinate and \(-2\) for diagonals.

For each axis \(a\), the vector on the 84 points given by the difference of incidences with its two labels is killed by \(L\), by the label counts in Section 3.1. Its projection to the invariant span has coefficients \(\pm1\) precisely on the blocks using that coordinate. Since \(L\) is symmetric, this projection is killed too. For any block missing \(a\), the number of selected blocks among the four disjoint blocks containing \(a\) must be even. Every four-subset of the six positions occurs. Comparing subsets differing at one position shows all six bits agree. Hence either no axis is selected or one axis occupies its whole six-block star. Two such stars would overlap.

Let \(P\) be the incidence matrix from the 14 labels to the 84 points. The SRG equation gives \(L^2+L=12I+2J-P^tP\). On our span the constant term \(J\) vanishes. The map \(P\) has rank one there in the one-axis case, with its only nonzero direction the projected label difference. That direction is killed by \(L\), and its orthogonal complement has eigenvalues \(3,-4\). The resulting trace would require \(7m=4\cdot20-2\cdot15=50\) for the multiplicity \(m\) of 3, impossible.

With no selected axis, write the matrix as \(-2I+S\). Now \(P\) vanishes there, so \(S^2-3S=10I\). The eigenvalues of \(S\) are among \(5,-2\), with multiplicities 6 and 15 by trace. Thus \(S+2I\) is a Gram matrix of rank six. The six vectors from a star are orthogonal of squared length two. In their orthonormal directions, multiply the remaining vectors by \(\sqrt2\). A vector indexed by \(ab\) on the other six letters has zeros at \(a,b\) and entries \(\pm1\) elsewhere. Two such rows must have absolute inner product two for disjoint pairs and zero for intersecting pairs. Each row may be negated to make its first nonzero entry positive. `gram` tries all eight choices at each of the 15 steps and rejects on the first incompatible inner product. There is no completion. This excludes 21 grids.

### 3.3 The small nonzero complements

Keep **all 84 rows**. Delete the identically zero columns outside \(E\), restoring them as zero whenever convenient. A row \(w\) at a point in block \(i\) prescribes exactly \(n_j=D_{ij}+w_j\) neighbors in block \(j\). For \(1\le q\le7\) the following finite calculation uses only necessary conditions.

1. Enumerate edge sets on seven axes, omitting degree one. Require sorted degrees and suppress copies obtained by permuting vertices within each degree class. Any isomorphism between two sorted presentations preserves those classes. The counts for \(q=1,\ldots,7\) are \(0,0,1,1,2,6,10\).
2. Enumerate integer rows on the retained columns in \([-2,3]\) satisfying the seven zero sums. This range follows from the four available target points, with a sharper bound for an intersecting target because the sum of all neighbor counts over blocks on the shared axis is two. When only one entry in an axis equation is unassigned, force it. Impose \(0\le n_j\le4\), \(w_i\le0\) on incomplete blocks (at most two internal edges), and zero toward an intersecting distinct block from a complete block.
3. In `refine` repeatedly remove a row \(w\) if \(-4w\) cannot be a sum of the prescribed numbers of neighbor rows. Each neighbor row must prescribe positive count back toward the source. Repetition is allowed at this stage. The recursion subtracts one summand at a time, using the coordinate minima and maxima for the remaining summands to prune. This preserves actual rows by (2). If an incomplete block has no remaining row with a negative diagonal entry, reject the case, since its internal degree sum is at most four.
4. Choose an unordered multiset of four rows for each block. For an incomplete block \(i\), the sum \(a_i\) of its four entries in column \(i\) is twice the internal edge count minus eight, hence \(-8,-6,-4\). In the last case the two edges are adjacent or disjoint, giving a sum of squared deviations of six or four. In complete blocks the four rows sum to zero. Require symmetry of the sums \(F^tW\) and the Gram equation (2). `aggregate` adds row outer products separately on complete and incomplete blocks, joining the two tables on the required lower triangle. No placement in the four coordinates is assumed yet.
5. Apply the individual label equations. The full eigenvectors vanish on root neighbors, so for each label the sum of rows on points seeing it is zero. For each incident block its two label classes form a partition into two pairs. The other axis must choose a **different** pair partition of the four positions. There are exactly three partitions, obtained by pairing the first position with each other one. For an axis, the signed differences of the two pair sums must add to zero. The total over all blocks incident with that axis is zero by symmetry of the block sums and the row equations. Together with this total, the difference equation is equivalent to both label sums. `labels` enumerates absolute differences, allowing either sign at each endpoint. A magnitude may be used at both ends only if it occurs at least twice. Any two different partitions cross in singletons, so the binary labels can be oriented independently. Blocks with all differences zero are unrestricted.
6. In `local` test the neighbor-row equation again for each position, this time choosing distinct positions from each fixed target multiset, excluding the position itself. Each chosen neighbor must have positive reverse count. This test permits different source points to make independent choices. It does not enforce a single global adjacency matrix.

The last two checks use the linear encoding obtained by successive multiplication by 128 and addition of each entry. Equality to zero of an encoded difference implies coordinatewise equality whenever every coefficient has magnitude below 128, successively reducing modulo 128. The label test uses at most six differences of four entries of magnitude at most three. The neighbor test uses twelve rows and four times one row. The respective bounds 72 and 48 suffice. Absolute value of an encoded difference simply chooses an orientation.

Only six index graphs reach Step 4. In lexicographic generation order the numbers of Gram-compatible assignments **tested**, stopping at the first success in each graph, are

| \(q\) | Assignments tested per graph | Graphs passing |
|---|---|---|
| 4 | 1 | 0 |
| 6 | 0, 7102, 123 | 1 |
| 7 | 45, 1 | 0 |

Among these nonzero complements of size at most seven, the sole surviving edge set up to relabeling is \(25,26,35,36,45,46\), writing \(ab\) for an edge. Thus **at a point either there are at most 13 grids or there are 15 and the missing pairs form \(K_{3,2}\) plus two isolated axes**. In particular 14 is impossible as an exact count. The incidence and signed-deviation relaxation admits a 15-grid assignment, so this calculation does not prove an upper bound of 14. A successful assignment is a counterexample to exclusion by these tests alone.

## 4. A global crossing bound

An induced square lies in at most one grid. Its side triangles are forced, and the ninth point is the unique triangle completion of the edge between two adjacent tips in the grid. A nonadjacent pair determines its square by its two common neighbors. Thus distinct grids sharing a point and having disjoint pairs of axes there intersect only at that point. There are \(99\cdot84/4=2079\) squares since each point is opposite its 84 nonneighbors. Each grid contains nine squares, obtained by selecting two rows and two columns. The two common neighbors of a nonedge are nonadjacent, since otherwise their edge has two triangle completions.

Let \(g\) count grids, and let \(m_v\) count pairs of disjoint edges in the complete-index graph at \(v\). For each such pair the two far four-cycles are matched bijectively, as already proved. At least two edges of one cycle map to edges of the other, because only two pairs are nonedges. Each gives a crossing square with a distinguished pair of opposite sides, one in each grid. Their triangle tips lie on distinct axes at \(v\), so they are nonadjacent. This square cannot lie in any grid, in which opposite side tips would be adjacent.

A fixed square with a specified pair of opposite sides has at most two possible centers, the common neighbors of the two tips. For each center the two grids are uniquely recovered from the center and a nonadjacent far endpoint in each. Counting the two choices of opposite sides therefore gives
\[
 2\sum_v m_v\le4(2079-9g).
\]
If the seven complete-index degrees are \(d_i\), then \(m_v=\binom{e_v}2-\sum_i\binom{d_i}2\). For the allowed degrees the checker proves
\[
 m_v\ge6e_v-46,
\]
with equality only at \(2,2,2,2,2,6,6\). It generates all 342 graphical degree lists recursively by appending a new vertex adjacent to any subset of the old positions and sorting. Deleting a vertex proves exhaustiveness by induction, since even positions of equal degree can be chosen separately. Discard lists with degree five or more than 15 edges. Summing and using \(\sum e_v=9g\) yields \(72g\le 2\cdot2079+46\cdot99=72\cdot121\).

Here is an exclusion of equality. It uses the structure of the tight list. Call a triangle high if it lies in six grids, low otherwise. The grid count of a triangle is its complete-index degree at each of its three points. In the equality case every point has two high and five low triangles. All pairs containing a high triangle give grids, exhausting the eleven edges there. Every square on an edge of a high triangle belongs to a grid. Indeed the two axes of the square at that endpoint give a grid and the second common neighbor is forced.

In any grid each point therefore belongs to at least one high line of the grid. So an entire parallel class is high, since otherwise a low row meets a low column. If there is a low line, choose a point on it. Through this point choose another grid on the unused high axis and another low axis. The two grids have disjoint axis pairs. At least two far edges of the first give crossing squares. Both must lie on low lines by the preceding square property. They are among the four far edges, two on each pair of parallel lines away from the point. The high parallel class supplies no low lines, so both lines parallel to the original low one are low. Consequently each grid is either entirely high or has one high and one low parallel class.

The grid on the two high axes at each point is now entirely high and unique there. These grids partition the graph into eleven parts. Between any two parts there is a perfect matching by the exterior one-neighbor property. Take a matching edge \(xy\) between parts \(X,Y\). Its triangle is low because both high axes at \(x\) lie inside \(X\). For a neighbor \(x'\) of \(x\) in \(X\), take the grid generated by their high line and the low line \(xyz\). The lines parallel to \(xx'\) through \(y,z\) are high. They are contained in the partition parts of \(y,z\), since all high lines at a point belong to its unique entirely high grid. The grid thus matches \(x'\) to its unique neighbor in \(Y\) and the third vertex of this matching triangle belongs to the same part as \(z\). This third part differs from \(X,Y\) by uniqueness of exterior neighbors. Connectivity in \(X\) shows the third part is constant on the whole matching. These nine triangles also exhaust the matchings of both other pairs of parts by bijectivity. Hence the 55 pairs of parts split into triples of pairs, impossible modulo three. This proves **\(g\le120\)**.

## 5. The cyclic calculation

### 5.1 Definitions and elementary facts

Write \(M=144\), \(G=\mathbb Z/M\mathbb Z\), and \(\widehat f(k)=\sum_x f(x)\exp(-2\pi ikx/M)\). We use \(A\) for a subset here, \(n=|A|\), \(A(X)=\sum_{a\in A}X^a\) with representatives in \(0,\ldots,143\). Tiling means unique addition \(A\oplus B=G\). Spectrality means there are \(n\) characters mutually orthogonal on \(A\), indexed by a set \(\Lambda\). Equivalently every nonzero difference of spectrum elements is a zero of \(\widehat{1_A}\).

The relevant orders are
\[
 \mathcal D=\{2,3,4,6,8,9,12,16,18,24,36,48,72,144\}.
\]
These are the **nontrivial** divisors, including 144 and omitting 1. The mask \(S\) records exactly those \(d\) with \(\Phi_d\mid A(X)\). It records the entire zero set by order, since a primitive root of order \(d\) has minimal polynomial \(\Phi_d\).

For completeness, the cyclotomic facts here follow from \(X^m-1=\prod_{d\mid m}\Phi_d(X)\), grouping roots by order. Monic division inductively gives integer coefficients. If a monic irreducible factor \(f\) over the rationals contains a primitive root \(\alpha\), then it also contains \(\alpha^p\) for a prime \(p\nmid m\). Otherwise another factor \(g\) contains that root and \(f(X)\mid g(X^p)\). Monic factors are integral by Gauss's lemma. Modulo \(p\), \(g(X^p)=g(X)^p\), forcing a repeated factor in \(X^m-1\), contrary to its derivative. Iterating gives all primitive roots, proving irreducibility. For relatively prime orders \(l,q\), the compositum of their root fields is the field of order \(lq\) by Bézout. Multiplicativity of the totient by the Chinese remainder theorem gives relative degree \(\varphi(l)\) over the field of order \(q\). Thus \(\Phi_l\) stays irreducible there.

Let \(P=\{2,4,8,16\}, Q=\{3,9\}\) and \(u=2^{|P\cap S|}3^{|Q\cap S|}\). The distinct prime-power factors in \(S\) divide the mask polynomial jointly. Each \(\Phi_{p^i}\) is the sum of \(p\) monomials in successive multiples of \(p^{i-1}\), so evaluation at one yields \(u\mid n\). Our cyclic CM conditions are
\[
 \text{(T1)}\quad n=u,\qquad
 \text{(T2)}\quad p q\in S\quad(p\in P\cap S,\ q\in Q\cap S).
\]
A bare mask does not prescribe \(n\) for unrestricted sets. For example \(\{0,2,3,4,6\}\) has exactly \(S=\{6\}\) by the Ramanujan-sum check below and violates T1. Elimination is under the spectral or tiling hypothesis.

### 5.2 The two positive functions

A function is admissible for \(S\) if it is constant on elements of each order, equals one at zero, vanishes at nonzero orders outside \(S\), and both it and its Fourier transform are real nonnegative. Write \(\theta(S)\) for the maximum of its sum. Averaging over multiplication by units preserves nonnegativity on both sides and makes a function constant by order. Transitivity follows by lifting units prime by prime. Fourier inversion and Parseval follow by summing geometric series over the characters. In particular a nonnegative transform implies \(|f(x)|\le f(0)\), so the maximum exists.

For admissible \(f,g\) supported on complementary order masks,
\[
 1=\sum_x f(x)g(x)=\frac1M\sum_k\widehat f(k)\widehat g(k)
 \ \ge\ \frac1M\left(\sum_x f(x)\right)\left(\sum_x g(x)\right). \tag{3a}
\]
The transforms are real and the functions even. In either problem there is an admissible function on \(S\) of sum \(n\).

* In the spectral case average the difference counts of \(\Lambda\) divided by \(n\). Their transform is \(|\widehat{1_\Lambda}|^2/n\).
* For a tiling complement \(B\), average \(|\widehat{1_B}|^2/|B|^2\) as a function on the identified dual. Its transform is a positive multiple of difference counts. The tiling convolution gives \(\widehat{1_A}\widehat{1_B}=0\) away from zero, and its normalized squared transform has sum \(M/|B|=n\).

On the complementary mask use the unit average \(g\) of \(|\widehat{1_A}|^2/n^2\). It has sum \(M/n\), is admissible and is strictly positive on every order outside \(S\). Equation (3a) now forces
\[
 \theta(S)=n.
\]
Furthermore, on each complementary order the nonzero squared magnitudes before normalization have geometric mean at least one. Their product over primitive characters equals the squared absolute value of a nonzero integer, the norm of \(A(\zeta_d)\). Indeed multiplication by this algebraic integer on the power basis modulo \(\Phi_d\) has integral matrix and determinant equal to the product of the conjugates. By arithmetic-geometric mean, the average is at least one. Therefore \(g\ge1/n^2\ge1/20736\) on all these orders. If \(\theta_+(S^c)\) denotes the same maximum with this last uniform lower bound, necessarily
\[
 \theta(S)\theta_+(S^c)=144. \tag{4}
\]
This argument uses no general duality assertion about the product of two unrestricted maxima.

### 5.3 Exact linear certificates

For a nonzero order \(d\) let \(x_d\) be the common function value at that order. The character sum there is
\[
 c_d(k)=\sum_{\substack{a\in\{1,2,3,6\}\\a\mid d,\ d/a\mid k}}\mu(a)d/a,\qquad
 \mu(1),\mu(2),\mu(3),\mu(6)=1,-1,-1,1 .
\]
Indeed inclusion-exclusion on divisibility by two and three leaves exactly the primitive elements. Thus \(c_d(0)=\varphi(d)\), and the sum of \(|\widehat{1_A}|^2\) over characters of order \(d\) is \(\sum_{a,b\in A}c_d(a-b)\). For each allowed set of columns \(S'\), put \(R_{td}=-c_d(144/t)\) with \(t\in\mathcal D\), \(d\in S'\).

Use \((L,b_0)=(1,0)\) for the original LP and \((20736,1)\) for the strict complementary LP. Write \(Lx_d=b_0+z_d\). The scaled objective and constraints are
\[
 \max\ C+\varphi^t z,\qquad z\ge0,\quad Rz\le b,\qquad
 C=L+b_0\sum_{d\in S'}\varphi(d),\quad b=L\mathbf1-b_0R\mathbf1.
\]
Divide the result by \(L\). These inequalities exactly test Fourier nonnegativity at all nonzero orders. At zero it is automatic.

`optimum` starts with the positive slack basis. It selects the smallest numbered improving column and breaks exact ratio ties by the smallest basic index. The dictionary uses a shared positive denominator. For pivot numerator \(p\) and old denominator \(h\), the nonpivot entries update by cross multiplication and exact division by \(h\). The new denominator is \(p\). All such divisions are checked. Correctness of the output is independently certified in the original LP. With final denominator \(h\) the script retrieves integer numerators \(Z,Y\) of the primal and dual vectors (the latter from the objective coefficients on nonbasic slacks). It checks
\[
 Z,Y\ge0,\qquad RZ\le hb,\qquad R^tY\ge h\varphi,\qquad
 hC+\varphi^t Z=hC+b^tY.
\]
The inequalities alone imply \(\varphi^tz\le Y^tb/h\) for every feasible \(z\). Thus \(Y\) provides a Farkas certificate against any larger value, and \(Z/h\) attains the bound. The code regenerates and checks both witnesses for each LP, so no transcript of solver claims is trusted.

### 5.4 Exhaustion and residue constraints

Each of 14 bits independently includes one order. The first pass counts 7,313 masks satisfying T2 and 9,071 failing it. The following disjoint first-stage classification uses \(v=\theta(S)\).

| Class | Count |
|---|---:|
| \(v\) fails to be an integer multiple of \(u\) | 10,160 |
| \(v=u\) and T2 holds | 2,093 |
| Remaining non-CM candidates | 4,131 |
| Total | 16,384 |

All 4,131 receive the strict complementary LP. Of these 4,064 fail (4). The other 67 split as follows.

| \(u\) | \(n\) | Before marginal tests | After both |
|---:|---:|---:|---:|
| 1 | 5 | 20 | 0 |
| 2 | 10 | 41 | 0 |
| 2 | 12 | 1 | 0 |
| 12 | 12 | 5 | 1 |

These counts depend on the precise relaxation and filter order. No definition of the proposed 527-case intermediate stage was supplied. This calculation does not reproduce that number. It certifies the terminal answer independently.

Here is the marginal test. Fix \(l=p^i\) and group elements by residue modulo \(l\). For each parent residue modulo \(l/p\), let the \(p\) child counts be \(t_0,\ldots,t_{p-1}\). Then \(l\in S\) exactly when all sibling groups are constant. Indeed a polynomial of degree less than \(l\) vanishing on a primitive root is a multiple of \(\Phi_l\) with multiplier of degree less than \(l/p\). Its coefficient lists repeat across the \(p\) children.

If \(lq\in S\) for a power \(q\) of the other prime, replace each child count by its polynomial \(\sum_{a\text{ in child}}Y^a\) evaluated at a primitive \(q\)-th root. The product of that root and a primitive \(l\)-th root has order \(lq\). Relative irreducibility from Section 5.1 gives equality of these weighted child counts. Thus each difference polynomial is divisible by every such \(\Phi_q\) jointly. At \(Y=1\) this gives
\[
 t_j\equiv t_0\pmod{\prod_{q:\ lq\in S}\Phi_q(1)}. \tag{5}
\]
Only powers of the other prime are included in this product.

For each prime tree separately, start at modulus 16 or 9 with all leaf counts from zero to the residue capacity \(144/l\), truncated at \(n\). At each merge store the total count and a bit set recording all levels at which a nonconstant sibling group has occurred. Try every nondecreasing tuple of child totals, enforce (5), forbid a difference at a required zero, combine the child flags by union and record any new difference. Discard totals above \(n\). The ordering loses nothing because the necessary conditions are symmetric in the children and the unions run over every child state. Induction on the tree includes the state of every possible set. At the root require total \(n\) and flags exactly at the absent prime powers.

The only remaining mask is
\[
 S=\{2,3,12,16,48,72\},\qquad n=12.
\]
The zero at 3 leaves four elements in each residue class modulo 3. Within each such class the two children modulo 16 of each residue modulo 8 have equal counts. To see this, the three differences, one per class modulo 3, sum to zero by order 16 and vanish as a polynomial at a primitive cube root by order 48. Hence they are equal and all zero. In particular the counts modulo 8 within each class modulo 3 are even.

Now compare two sibling counts \(a,b\) modulo 8 within any one class modulo 3. Their difference polynomial over the nine residues modulo 9 vanishes at a primitive ninth root by order 72. Its coefficients repeat three times in each class modulo 3, so \(3\mid a-b\). But \(a,b\) are even and \(a+b\le4\). Thus \(a=b\). This equality in every class modulo 3 forces order \(8\cdot3=24\) by the weighted sibling argument, contrary to the exact mask. **All non-CM cases are eliminated.**

### 5.5 Sufficiency and witnesses

Let \(U=S\cap(P\cup Q)\). Under T1 and T2 form a spectrum by adding one digit from each set
\[
 \{kM/l:0\le k<p\}\qquad(l=p^i\in U).
\]
A nonzero digit difference at the highest differing level for a prime has exactly that prime-power order after adding the lower levels, since its leading numerator is a unit modulo that prime. Orders from the two primes multiply. Thus all digit sums are distinct and all nonzero differences have order in \(S\), giving \(u=n\) orthogonal characters.

For a tiling complement use the omitted prime powers \(l=p^i\) and digits \(k(M/p^{a_p})p^{i-1}\) for \(0\le k<p\), where \(a_2=4,\ a_3=2\). In the corresponding prime coordinate these are ordinary base-\(p\) positions multiplied by a fixed unit, with zero in the other coordinate. They give \(144/u\) distinct sums. Their digit factor vanishes at every character whose order has \(p\)-part exactly \(l\), by the geometric sum of \(p\)-th roots. Every order absent from \(S\) has an omitted nontrivial prime component by T2. The product of transforms consequently vanishes off zero and is 144 at zero. Inversion gives unique tiling.

This proves, for every nonempty subset of this group,
\[
 \boxed{\text{spectral}\ \Longleftrightarrow\ \text{T1 and T2}\ \Longleftrightarrow\ \text{tiles}.}
\]
The 2,093 CM candidates are conditional on size and realizability. No count of realizable exact CM masks is claimed. The verifier checks the two digit constructions for all 64 choices of prime levels, using the selected spatial digits as test tiles.

For size six, take \(A=\{0,\ldots,5\}\), spectrum \(24\{0,\ldots,5\}\) and tiling complement \(6\{0,\ldots,23\}\). The mask is exactly \(\{2,3,6\}\) by the geometric sum. A cube-root Hadamard matrix of order six exists abstractly. Its exponent rows in base \(\exp(2\pi i/3)\) are `000000`, `001122`, `010221`, `012012`, `022101`, `021210`. Every pairwise row difference contains each residue twice.

No such matrix can occur as a cyclic Fourier submatrix here, even up to row and column phases and permutations. Dephase about one row and column. For translated sets \(A',\Lambda'\) containing zero, the entries are now \(\exp(2\pi i ab/144)\) up to conjugation. Cube roots would require \(48\mid ab\) throughout. Set \(g=\gcd(144,A')\), taking the gcd with all row labels. Then \(48\mid gb\) for each column by Bézout. Columns must be distinct modulo \(144/g\), since all row labels are multiples of \(g\). Among those residues at most three satisfy the divisibility condition, as checked for all divisors \(g\), or directly because \(gb\bmod144\) can only be \(0,48,96\). Six orthogonal columns are impossible.

## 6. Exact computational summary

The verifier uses Python 3.9 or newer with standard-library integer operations and `Fraction`. It uses neither exponentiation nor optimization-sensitive assertions. The execution record and hashes are summarised below. Counts of calls to `require` include individual pivot checks and are separate from counts of masks or combinatorial cases.

| Check | Result |
|---|---:|
| Word lists / quadratic survivors / lift survivors | 38,759 / 5,537 / 3 |
| Nine-set edge choices / degree-compatible / surviving | 352,716 / 810 / 0 |
| Compatible block permutation triples / consistent weight assignments | 2,176 / 30 |
| Nonzero complement classes for sizes 1 through 7 | 0, 0, 1, 1, 2, 6, 10 |
| LP certificates with zero primal-dual gap | 20,515 |
| Non-CM candidates after strict LP / marginal / mixed tests | 67 / 1 / 0 |
| Successful explicit checks per run | 2,233,720 |

## 7. Standalone verifier

`verify_conway99_fuglede.py` is the standalone verifier.


```python
"""Exact finite checks for the accompanying report. Python 3, standard library."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import (combinations as pairs_of_size, combinations_with_replacement as multisets,
                       permutations, product)
from math import gcd

checks = 0


def require(condition, tag):
    global checks
    checks += 1
    if not condition:
        raise ArithmeticError(tag)


def pairs(items):
    return pairs_of_size(items, 2)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def mul(x, y):
    # Basis I,A,J
    a, b, c = x
    d, e, f = y
    return (a*d+12*b*e, a*e+b*d-b*e,
            a*f+c*d+2*b*e+14*(b*f+c*e)+99*c*f)


def algebra():
    B = (-3, 1, 0)
    require(tuple(x % 7 for x in mul(B, B)) == (0, 0, 2), "mod seven")
    require(11 % 7 == 4 and 4*4 % 7 == 2 and 99 % 7 == 1, "line")
    require(1+54+44 == 99 and 14+3*54-4*44 == 0, "multiplicities")
    T = (1, 2, -1)
    require(mul(T, T) == (49, 0, 49) and sum(a*b for a,b in zip(T,(1,14,99))) == -70,
            "lift identity")
    K = (27, -9, 1)
    require(mul(K, K) == tuple(63*x for x in K), "projector")
    require(mul(K, (4, 1, 0)) == (0, 0, 0), "eigenspace")
    require(mul(K, (0, 0, 1)) == (0, 0, 0), "augmentation")
    require([7*(36-2*e) for e in (17, 18, 19)] == [14, 0, -14], "edge interval")
    require(4*2 > 7 and 7*6 == 2*21, "short vector saturation")


def lift_ok(c):
    for k in (1, 2, 3):
        z = [(k*x+3) % 7-3 for x in c]
        values = (1, 2, 3, -1, -2, -3)
        for shifts in product(*(range(z.count(a)+1) for a in values)):
            t = sum(z)+7*(sum(shifts[3:])-sum(shifts[:3]))
            changes = [a+b for a,b in zip(shifts, shifts[3:])]
            n = dot(z,z)+dot(changes,(35,21,7))
            odd = sum(x % 2 for x in z)+dot(changes,(-1,1,-1))
            for r in range(-2,3):
                if n+t*t+20*r*t+99*r*r < (odd if (t+r)%2 == 0 else 99-odd):
                    return False
    return True


def words():
    candidates = total = 0
    left = []
    for w in range(1,15):
        for c in multisets(range(1,7), w):
            total += 1
            if (dot(c,c)-sum(c)*sum(c)) % 7:
                continue
            candidates += 1
            if lift_ok(c):
                left.append(c)
    require(total == 38759, "word compositions")
    require(left == [(a,)*7+(7-a,)*7 for a in range(1,4)], "lift survivors")
    require(7*3 % 2 == 1, "a cubic side needs an extra incidence")
    # A local support model and a separate exterior triple design.
    F = [{(i+j)%7 for j in (0,1,3)} for i in range(7)]
    H = [{j for j in range(7) if j not in line} for line in F]
    for side in (H, [{i for i in range(7) if j in H[i]} for j in range(7)]):
        require(all(len(s)==4 for s in side), "four")
        require(all(len(a & b)==2 for a,b in pairs(side)), "saturation")
    require(sum(2-int(j in r) for r in H for j in range(7)) == 70, "paired count")
    require((28-2-8)//2 == 9 and 14-2-9 == 3 and 99-14-70 == 15, "partition")
    lines = {tuple(sorted((a,b,a^b))) for a,b in pairs(range(1,16))}
    require(len(lines)==35 and all(sum(a in l and b in l for l in lines)==1
                                  for a,b in pairs(range(1,16))), "triple design")
    print("words", total, "quadratic", candidates, "survivors", len(left))
    perm = [0,1,2,4,3,5,6,8,7,9,10,12,11,14,15,13]
    design = lines | {tuple(sorted(perm[i] for i in line)) for line in lines}
    require(len(design)==70 and all(sum(a in l and b in l for l in design)==2
                                   for a,b in pairs(range(1,16))), "simple double design")
    require(all(3*d>12 for d in range(5,7)), "same-side degrees")
    require(2*4>7 and 4+3*3>12, "four-neighbour restrictions")
    require(all(2*b*(b-1)<12*b for b in range(1,7)), "short supports")
    cross = [(i,7+j) for i in range(7) for j in H[i]]
    support_model(cross, -4, (15,70,0))
    shape = [(0,i) for i in range(1,5)]+[(1,2),(3,4),(1,5),(3,5),(2,6),(4,6),(5,6)]
    support_model(shape+[(a+7,b+7) for a,b in shape]+[(0,7)], 3, (17,61,7))


def support_model(edges, eigen, expected):
    # Complete all support degrees and common counts, leaving exterior edges unspecified.
    inside = [set() for _ in range(14)]
    for a,b in edges:
        inside[a].add(b)
        inside[b].add(a)
    outside = []
    def deficit(a,b):
        return 2-int(b in inside[a])-len(inside[a]&inside[b])-sum(
            a in block and b in block for block in outside)
    if eigen==3:
        D = [(a,b) for a,b in pairs(AX) if deficit(a,b)]
        require(D==[(1,4),(1,5),(2,3),(2,6),(3,5),(4,6),(5,6)], "same-sign deficits")
        require(all(sum(a in e and b in e for e in D)==deficit(a,b)
                    for a,b in pairs(AX)), "unit deficits")
        require(not any(all((a,b) in D for a,b in pairs(t)) for t in pairs_of_size(AX,3)),
                "triangle-free deficits")
        for i,j in enumerate((0,1,2,3,5,4,6)):
            outside.append(set(D[i])|{x+7 for x in D[j]})
    for a,b in product(AX,range(7,14)):
        outside.extend([{a,b} for _ in range(deficit(a,b))])
    outside.extend(set() for _ in range(85-len(outside)))
    require(len(outside)==85 and tuple(sum(len(b)==s for b in outside)
            for s in (0,2,4))==expected, "exterior sizes")
    require(all(len(s)+sum(i in b for b in outside)==14 for i,s in enumerate(inside)),
            "support degrees")
    require(all(deficit(i,j)==0 for i,j in pairs(range(14))), "support intersections")
    sign = [1]*7+[-1]*7
    require(all(sum(sign[j] for j in b)==eigen*t for b,t in
                zip(inside+outside,sign+[0]*85)), "integral eigen-equation")
    require(all(len(b&c)<=2 for b,c in pairs(outside)), "exterior overlaps")
    require(all(len(s&b)<=2-int(i in b) for i,s in enumerate(inside) for b in outside),
            "mixed quotas")


def nine():
    for k in range(1,4):
        possible = [p for p in range(min(k+2,5)+1) if 3*p+4*(5-p)<=16]
        require(not possible or (k>=2 and 2*min(possible)-(k+2)>2), "degree five")
    # Positive vertices 7 and 8 have disjoint triples among 0,...,6.
    fixed = [(i,7+i//3) for i in range(6)]
    tried = regular = 0
    for edges in pairs_of_size(tuple(pairs(range(7))),11):
        tried += 1
        deg = [0]*7
        for i,j in edges:
            deg[i] += 1
            deg[j] += 1
        if deg != [3]*6+[4]:
            continue
        regular += 1
        adj = [set() for _ in range(9)]
        for i,j in list(edges)+fixed:
            adj[i].add(j)
            adj[j].add(i)
        require(any(len(adj[i]&adj[j]) > 2-int(j in adj[i]) for i,j in pairs(range(9))),
                "17 edges")
    require(tried==352716, "nine coverage")
    grid = list(product(range(3),repeat=2))
    def meets(x,y):
        return x!=y and (x[0]==y[0] or x[1]==y[1])
    adj = [{y for y in grid if meets(x,y)} for x in grid]
    require(all(len(a)==4 for a in adj), "rook degrees")
    require(all(len(adj[i]&adj[j])==2-int(meets(grid[i],grid[j]))
                for i,j in pairs(range(9))), "rook pairs")
    # Four corners have two already specified neighbours in the rooted patch.
    C = list(product(range(2),repeat=2))
    sides = {e for e in pairs(C) if meets(*e)}
    for edges in pairs_of_size(tuple(pairs(C)),4):
        if edges != tuple(sorted(sides)):
            # Diagonals cannot occur in a regular completed patch. Each
            # same-coordinate pair must be adjacent if its two opposite
            # coordinate neighbours are to meet the shared-axis quotas.
            bad = any(sum(x in e for e in edges)!=2 for x in C)
            bad |= any(sum(y in e and x in e for e in edges)==0 and
                       sum(tuple(sorted((x,z))) in edges and tuple(sorted((y,z))) in edges
                           for z in C if z not in (x,y))>=2 for x,y in sides)
            require(bad, "four corners")
    print("nine",tried,"degree-compatible",regular,"17-edge survivors",0)


AX = range(7)
L = list(pairs(AX))
I = range(len(L))
N = [tuple(j for j in I if not set(a).intersection(L[j])) for a in L]


def matchings(S):
    if not S:
        yield ()
        return
    a,*tail = S
    for b in tail:
        if b in N[a]:
            for rem in matchings([x for x in tail if x!=b]):
                yield ((a,b),)+rem


def all_grids():
    # Each block triangle is tested in arbitrary coordinates with the
    # opposite involution x -> x xor 1 in each square.
    perms = list(permutations(range(4)))
    def good(a,b,c):
        return all(
                   b[a[x]] in (c.index(x), c.index(x^1), c.index(x)^1) for x in range(4))
    hist = Counter()
    for a,b,c in product(perms, repeat=3):
        if good(a,b,c) and good(b,c,a) and good(c,a,b):
            f = sum(c[b[a[x]]]==x for x in range(4))
            hist[f] += 1
    require(hist=={0:704,2:896,4:576}, "triangle permutations")
    # A permutation moving x within a pair of complementary fixed sets
    # as specified by the third two-step path must be a double swap.
    for p in perms:
        for q in perms:
            if sum(p[x]==x for x in range(4))!=2 or not all(
                    (p[x]==x)!=(q[x]==x) for x in range(4)):
                continue
            for d in (1,2,3):
                for r in perms:
                    if all(sorted((p[x],q[x],r[x]))==sorted((x,x^1,x^d)) for x in range(4)):
                        require(any(all(r[x]==x^k for x in range(4)) for k in (1,2,3)),
                                "third path")
    B = {}
    for i in I:
        M = list(matchings(N[i]))
        require(len(M)==6, "Petersen matchings")
        B[i] = [Counter(a+b) for a,b in multisets(M,2)]
    def extend(A, options):
        if not options:
            yield A
            return
        i = min(options,key=lambda j:len(options[j]))
        for t in options[i]:
            rem = {}
            for j in options:
                if j==i:
                    continue
                if j not in N[i]:
                    rem[j] = options[j]
                    continue
                common = [k for k in N[i] if k in N[j]]
                rem[j] = [u for u in options[j] if all(
                    u[min(i,k),max(i,k)]==t[min(j,k),max(j,k)] for k in common)]
                if not rem[j]:
                    break
            else:
                yield from extend(dict(list(A.items())+[(i,t)]),rem)
    triangles = [(i,j,k) for i,j,k in pairs_of_size(I,3) if j in N[i] and k in N[i] and k in N[j]]
    count = 0
    for A in extend({},B):
        count += 1
        H = []
        for i in I:
            edges = [e for e,n in A[i].items() if n==1]
            S = set(edges[0])
            for _ in range(8):
                for e in edges:
                    if S.intersection(e):
                        S.update(e)
            require(len(edges)==len(S)==8 and all(sum(a in e for e in edges)==2 for a in S),
                    "one eight-cycle")
            H.append(S)
        types = Counter((A[i][j,k],sum(b in H[a] for a,b in pairs((i,j,k))))
                        for i,j,k in triangles)
        require(types=={(1,3):56,(0,2):42,(2,0):7}, "triangle classes")
        require(all(any(k in H[i] and k in H[j] and A[i][min(j,k),max(j,k)]==0
                        for k in N[i] if k in N[j])
                    for i,j in pairs(I) if j in N[i] and j not in H[i]), "propagation")
    require(count==30, "matching assignments")
    require([m for m in range(64) if all(sum(m>>i&1 for i in s)%2==0
                for s in pairs_of_size(range(6),4))]==[0,63], "axis parity")
    require((42+12-4)%7!=0, "one axis")
    # Gram test on the 15 remaining vectors after fixing a six-vector star.
    edges = list(pairs(range(6)))
    def gram(rows):
        if len(rows)==15:
            return 1
        a,b = edges[len(rows)]
        positions = [i for i in range(6) if i not in (a,b)]
        total = 0
        for signs in product((1,-1),repeat=3):
            row = [0]*6
            for i,v in zip(positions,(1,)+signs):
                row[i]=v
            if all(abs(dot(row,t))==(2 if t[a]*t[b] else 0) for t in rows):
                total += gram(rows+[row])
        return total
    require(gram([])==0, "six dimensional Gram")
    print("full grids",sum(hist.values()),"compatible permutations;",count,"assignments; Gram 0")


def defects(q):
    # Sort axis degrees, then remove repetitions under equal-degree permutations.
    seen = set()
    for E in pairs_of_size(L,q):
        d = [0]*7
        for a,b in E:
            d[a] += 1
            d[b] += 1
        if 1 in d or sorted(d)!=d or E in seen:
            continue
        yield E
        groups = [[i for i in AX if d[i]==j] for j in sorted(set(d))]
        for t in product(*(permutations(g) for g in groups)):
            p = sum(t,())
            seen.add(tuple(sorted((min(p[a],p[b]),max(p[a],p[b])) for a,b in E)))


def null_rows(E):
    axes = [[j for j,e in enumerate(E) if i in e] for i in AX]
    def rec(v):
        for J in axes:
            free = [j for j in J if v[j] is None]
            s = -sum(v[j] for j in J if v[j] is not None)
            if not free and s:
                return
            if len(free)==1:
                if -2<=s<=3:
                    u = v[:]
                    u[free[0]]=s
                    yield from rec(u)
                return
        if None not in v:
            yield tuple(v)
            return
        i = v.index(None)
        for s in range(-2,4):
            u = v[:]
            u[i] = s
            yield from rec(u)
    return list(rec([None]*len(E)))


def refine(E):
    # Keep all 21 row blocks, projecting columns to the incomplete indices.
    V = null_rows(E)
    J = range(len(E))
    U = list(E)+[e for e in L if e not in E]
    base = [[2 if e==f else int(not set(e).intersection(f)) for f in U] for e in U]
    R = [[v for v in V if v[i]<=0 and all(0<=v[j]+base[i][j]<=4 for j in J)] for i in J]
    R.extend([[v for v in V if all(v[j]>=-1 and (base[i][j] or v[j]==0) for j in J)]
              for i in range(len(E),21)])
    while all(any(v[i] for v in R[i]) for i in J):
        def possible(i,v):
            n = [b+(v[j] if j in J else 0) for j,b in enumerate(base[i])]
            T=[]
            for j in I:
                if n[j]:
                    A=[w for w in R[j] if i not in J or w[i]+base[j][i]>0]
                    if not A:return False
                    T+=[A]*n[j]
            T.sort(key=len,reverse=True)
            lo=[[0]*len(J)]
            hi=[[0]*len(J)]
            for a in T:
                lo.append([lo[-1][k]+min(w[k] for w in a) for k in J])
                hi.append([hi[-1][k]+max(w[k] for w in a) for k in J])
            @lru_cache(None)
            def has(k,w):
                if any(x<l or x>h for x,l,h in zip(w,lo[k],hi[k])):return False
                if k==0:return True
                return any(has(k-1,tuple(x-y for x,y in zip(w,u))) for u in T[k-1])
            return has(len(T),tuple(-4*x for x in v))
        reduced = [[v for v in r if possible(i,v)] for i,r in enumerate(R)]
        if reduced==R:return R
        R=reduced
    return None


def aggregate(E,R):
    # Join partial Gram matrices on the required lower triangle.
    J=range(len(E))
    choices=[]
    for i,r in enumerate(R):
        A={}
        for T in multisets(r,4):
            a=tuple(map(sum,zip(*T)))
            if i in J:
                if a[i] not in (-4,-6,-8):continue
                if a[i]==-4 and sum(t[i]*t[i] for t in T)>6:continue
            elif any(a):continue
            A.setdefault(a,[]).append(T)
        choices.append(A)
    def gram(Z):
        return tuple(sum(t[i]*t[j] for T in Z.values() for t in T) for i in J for j in range(i+1))
    def search(A,Z,avail):
        if not avail:
            g=gram(Z)
            if 0 in Z:
                h=tuple(-7*A[i][j] for i in J for j in range(i+1))
                for Y in table.get(tuple(x-y for x,y in zip(h,g)),[]):
                    yield Z|Y
            else:table.setdefault(g,[]).append(Z)
            return
        i=min(avail,key=lambda j:sum(map(len,choices[j].values())))
        for a,opts in choices[i].items():
            if i not in J or all(a[j]==w[i] for j,w in A.items() if j in J):
                for T in opts:
                    yield from search(A|{i:a},Z|{i:T},avail-{i})
    table={}
    list(search({}, {},set(I)-set(J)))
    yield from search({}, {},set(J))


def encode(v):
    # Linear packing. A vanishing sum with digits of absolute value <128 is zero termwise.
    a=0
    for x in v:a=128*a+x
    return a


@lru_cache(None)
def sums(t,s):
    if len(t)==0:return not s
    return any(sums(t[1:],s-a) for a in t[0])


@lru_cache(None)
def opts(t,h,n,k,base):
    S=[encode(u) for b,u in enumerate(t) if h!=b and (k<0 or u[k]+base>0)]
    return tuple(sorted({sum(A) for A in pairs_of_size(S,n)}))


def local(E,Z):
    U=list(E)+[e for e in L if e not in E]
    J=range(len(E))
    for i in sorted(I,key=lambda a:len(set(Z[a]))):
        e=U[i]
        for v in set(Z[i]):
            h=Z[i].index(v)
            B=[]
            s=-4*encode(v)
            for j,f in enumerate(U):
                base=2 if e==f else int(not set(e)&set(f))
                n=base+(v[j] if j in J else 0)
                if n:
                    a=opts(Z[j],h if i==j else -1,n,i if i in J else -1,base)
                    if not a:return False
                    if len(a)==1:s-=a[0]
                    else:B.append(a)
            if not sums(tuple(sorted(B,key=len)),s):return False
    return True


@lru_cache(None)
def diff(B):
    return tuple(sorted(abs(2*encode(B[0])+2*encode(B[j])-sum(map(encode,B))) for j in range(1,4)))


@lru_cache(None)
def distinct(s):
    return tuple(sorted(set(s)))


@lru_cache(None)
def balance(V):
    return [t for t in product(*V) if sums(tuple((a,-a) for a in t),0)]


def labels(E,Z):
    U=list(E)+[e for e in L if e not in E]
    # Each axis chooses a partition of each incident block into two pairs.
    D=[diff(Z[i]) for i in I]
    A=[i for i,d in enumerate(D) if any(d)]
    def rec(S,T):
        if not S:return True
        B=[]
        for a in S:
            F=[i for i in A if a in U[i]]
            V=tuple(distinct(tuple(x for x in D[i] if x!=T.get(i) or D[i].count(x)>1)) for i in F)
            C=balance(V)
            if not C:return False
            B.append((len(C),a,F,C))
        _,a,F,C=min(B)
        return any(rec(S-{a},T|dict(zip(F,t))) for t in C)
    return rec(set(AX),{})


def grids():
    classes = []
    tested = []
    live = []
    for q in range(1,8):
        classes.append(0)
        for E in defects(q):
            classes[-1] += 1
            R = refine(E)
            if R is None:
                continue
            count = 0
            for Z in aggregate(E,R):
                count += 1
                if labels(E,Z) and local(E,Z):
                    live.append(E)
                    break
            tested.append((q,count))
    require(tested==[(4,1),(6,0),(6,7102),(6,123),(7,45),(7,1)], "Gram search sizes")
    require(classes==[0,0,1,1,2,6,10], "class totals")
    require(live==[((2,5),(2,6),(3,5),(3,6),(4,5),(4,6))], "remaining defect types")
    degree_lists = {()}
    for i in AX:
        degree_lists = {tuple(sorted([d[j]+int(j in S) for j in range(i)]+[k]))
                        for d in degree_lists for k in range(i+1)
                        for S in pairs_of_size(range(i),k)}
    require(len(degree_lists)==342, "degree lists")
    tight = []
    for d in sorted(degree_lists):
        e = sum(d)//2
        if 5 not in d and e<=15:
            twice = e*(e-1)-sum(x*(x-1) for x in d)
            require(twice>=12*e-92, "crossing")
            if twice==12*e-92:
                tight.append(d)
    require(tight==[(2,2,2,2,2,6,6)], "tight degrees")
    require(min(sum(((i^j)!=3 and (p[i]^p[j])!=3) for i,j in pairs(range(4)))
                for p in permutations(range(4)))==2, "square matching")
    require(99*84//4==2079 and 2*2079+99*46==121*72, "global grids")
    require(99//9==11 and 55%3!=0, "no triple partition")
    print("defect classes",*classes,"Gram searches",tested)
    print("grids local <=15, 14 excluded, global <=120")


D = tuple(d for d in range(2,145) if 144%d==0)
P = (2,4,8,16)
Q = (3,9)


def ram(d,k):
    return sum((d//a)*m for a,m in ((1,1),(2,-1),(3,-1),(6,1)) if d%a==0 and k%(d//a)==0)


phi = {d:ram(d,0) for d in D}
Rmat = {d:[-ram(d,144//u) for u in D] for d in D}


def optimum(S, scale=1):
    # Maximize scale + sum(phi) * offset + phi.z at R z <= b, z>=0.
    cols = sorted(S)
    offset = int(scale!=1)
    b = [scale-offset*sum(Rmat[d][i] for d in cols) for i in range(14)]
    const = scale+offset*sum(phi[d] for d in cols)
    require(min(b)>0, "slack basis")
    N = cols[:]
    B = [145+i for i in range(14)]
    tab = [[b[i]]+[Rmat[d][i] for d in N] for i in range(14)]+[[const]+[-phi[d] for d in N]]
    den = 1
    while True:
        j = min((j for j in range(1,len(N)+1) if tab[-1][j]<0),
                key=lambda j:N[j-1],default=None)
        if j is None:
            break
        k = None
        for i,r in enumerate(tab[:-1]):
            if r[j]>0 and (k is None or (r[0]*tab[k][j],B[i])<(tab[k][0]*r[j],B[k])):
                k=i
        require(k is not None, "bounded")
        p = tab[k]
        pivot = p[j]
        p[j] = den
        for i,r in enumerate(tab):
            if i!=k:
                v = r[j]
                r[j]=0
                update = [x*pivot-y*v for x,y in zip(r,p)]
                require(all(x%den==0 for x in update), "exact pivot")
                tab[i] = [x//den for x in update]
        den = pivot
        B[k],N[j-1] = N[j-1],B[k]
    # Independent certificate check in the ORIGINAL coordinates.
    primal = dict(zip(B,(r[0] for r in tab)))
    dual = dict(zip(N,tab[-1][1:]))
    z = [primal.get(d,0) for d in cols]
    y = [dual.get(145+i,0) for i in range(14)]
    value = tab[-1][0]
    require(den>0 and all(v>=0 for v in z+y), "signs")
    require(all(sum(Rmat[d][i]*v for d,v in zip(cols,z))<=den*b[i] for i in range(14)),
            "primal feasibility")
    require(all(dot(y,Rmat[d])>=den*phi[d] for d in cols), "dual majorization")
    require(value==den*const+dot(b,y)==den*const+sum(phi[d]*v for d,v in zip(cols,z)),
            "zero gap")
    return Fraction(value,den*scale)


def marginal(S,n,p,levels,other):
    states = {i:{0} for i in range(min(n,144//levels[-1])+1)}
    for l in reversed(levels):
        m = 1
        for q in other:
            if l*q in S:
                m *= 3 if p==2 else 2
        nxt = {}
        for t in multisets(sorted(states),p):
            if sum(t)>n or any((x-t[0])%m for x in t):
                continue
            diff = t[0]!=t[-1]
            if l in S and diff:
                continue
            flags = {1<<l if diff else 0}
            for x in t:
                flags = {a|b for a in flags for b in states[x]}
            nxt.setdefault(sum(t),set()).update(flags)
        states = nxt
    return sum(1<<l for l in levels if l not in S) in states.get(n,set())


def patterns():
    require(len(D)==14 and sum(phi.values())==143, "orders")
    for d in D:
        require(phi[d]==sum(gcd(j,d)==1 for j in range(d)), "totient")
    orders = (1,)+D
    for a,b in product(orders,repeat=2):
        require(sum(ram(a,144//k)*ram(k,144//b) for k in orders)==144*int(a==b),
                "radial inversion")
    stats = Counter()
    passed = Counter()
    last = []
    scale = 144*144
    for mask in range(1<<14):
        S = {d for j,d in enumerate(D) if mask>>j&1}
        v = optimum(S)
        u = 1
        for p in P:
            if p in S:
                u *= 2
        for q in Q:
            if q in S:
                u *= 3
        closed = all(p*q in S for p in P if p in S for q in Q if q in S)
        stats["T2"] += int(closed)
        if v.denominator!=1 or v.numerator%u:
            stats["arithmetic"] += 1
            continue
        n = v.numerator
        if n==u and closed:
            stats["CM"] += 1
            continue
        stats["nonCM"] += 1
        upper = optimum(set(D)-S,scale)
        require(v*upper<=144, "disjoint support")
        if v*upper!=144:
            continue
        passed[u,n] += 1
        if marginal(S,n,2,P,Q) and marginal(S,n,3,Q,P):
            last.append((sorted(S),n))
    require(stats=={"T2":7313,"arithmetic":10160,"CM":2093,"nonCM":4131}, "LP totals")
    require(passed=={(1,5):20,(2,10):41,(2,12):1,(12,12):5}, "positive complement")
    require(last==[([2,3,12,16,48,72],12)], "marginals")
    for S,n in last:
        require(all(d in S for d in (3,16,48,72)) and 24 not in S, "mixed target")
        for a,b in product(range(n//3+1),repeat=2):
            if a+b<=n//3 and a%2==b%2==0 and (a-b)%3==0:
                require(a==b, "forced zero at 24")
    print("LP",16384+stats["nonCM"],"certificates; T2",stats["T2"],"CM candidates",stats["CM"])
    print("non-CM",stats["nonCM"],"strict",sum(passed.values()),"marginal",len(last),"final 0")


def constructions():
    def order(x):
        return 144//gcd(x,144)
    def digits(U,spectrum):
        A = {0}
        for p,levels in ((2,P),(3,Q)):
            for l in levels:
                if l in U:
                    step = 144//l if spectrum else (9 if p==2 else 16)*(l//p)
                    A = {(x+k*step)%144 for x in A for k in range(p)}
        return A
    for mask in range(64):
        U = {d for j,d in enumerate(P+Q) if mask>>j&1}
        Z = U|{p*q for p in P if p in U for q in Q if q in U}
        A = digits(U,False)
        B = digits(set(P+Q)-U,False)
        F = digits(U,True)
        require(len(A)*len(B)==144 and len({(a+b)%144 for a in A for b in B})==144, "tiling")
        require(len(F)==len(A) and all(order(a-b) in Z for a,b in pairs(F)), "spectrum")
        require(all(any(d%p==0 and d%(p*(2 if p in P else 3))!=0 and
                        ((d//p) in (1,3,9) if p in P else (d//p) in (1,2,4,8,16))
                        for p in set(P+Q)-U) for d in set(D)-Z), "complement zeros")
    example = [0,2,3,4,6]
    require([d for d in D if not sum(ram(d,a-b) for a in example for b in example)]==[6],
            "unrestricted non-CM mask")
    A = list(range(6))
    F = list(range(0,144,24))
    require({order(a-b) for a,b in pairs(F)}=={2,3,6} and
            sorted(a+b for a in A for b in range(0,144,6))==list(range(144)), "six")
    H = ["000000","001122","010221","012012","022101","021210"]
    require(all(sorted((int(a)-int(b))%3 for a,b in zip(r,s))==[0,0,1,1,2,2]
                for r,s in pairs(H)), "BH(6,3)")
    for g in (1,)+D:
        require(sum((g*b)%48==0 for b in range(144//g))<=3, "cyclic restriction")
    print("CM digit choices 64; cyclic six yes; BH(6,3) abstract yes, cyclic no")


if __name__=="__main__":
    algebra()
    words()
    nine()
    all_grids()
    grids()
    patterns()
    constructions()
    print("PASS checks",checks)
```
