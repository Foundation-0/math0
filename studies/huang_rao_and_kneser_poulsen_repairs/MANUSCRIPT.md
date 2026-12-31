# Exact repairs for intersecting triples and Kneser-Poulsen geometry

An intersecting family of triples can have five degrees above \(n-2\) on seven points. On eight or more points it cannot. The proof controls the triples through a point by counting pairs that meet the triples avoiding that point.

For expanding ball centres, a joint affine rank bound allows more residual dimensions when the initial affine hull is small. A separate example shows how a wall acquires a radial point mass. A cyclic identity for power differences holds even when the triangle used to interpret its terms degenerates.

## Attribution and contribution scope

Both preceding studies are open and unmerged at the pinned heads. These are sources of reuse, not externally accepted results or proof of worldwide priority. No identified source document for the false hypotheses is available; we state them as hypotheses tested here, not as errors attributed to named authors.

- [Math0 #514, pinned report](https://github.com/Foundation-0/math0/blob/0a58096492a5f303c17a8a7a744bff1446c8490f/studies/hr3519-all-ranks/HR3519_ALL_RANKS_REPORT.md): Appendix A contains the tetrahedron, minimal empty-intersection argument and pair-cover lemma; the main theorem at k=3 and Sections 2 and 9 give the sharp degree threshold including n=8 and the seven-point example. This paper restates those results. Its additions relative to the pinned head are fuller written rank-three arguments and the size-10 link-count table.
- [Math0 #516, pinned report](https://github.com/Foundation-0/math0/blob/29f3b405ce5790e1a055c1a6915881dd1300c627/studies/kp599-wall-local-criteria/KNESER_POULSEN_599_REPORT.md): Proposition C1 gives the residual criterion and linear-section proof (N0, citing Bezdek-Connelly Remark 1); Lemma 3.4 already includes the zero-dimensional point mass; Lemma B2 gives the cyclic identity, degenerate validity and noncollinear barycentric formula (likely classical). This paper restates those results. Its additions relative to that head are explicit five-point and two-ball counterexamples and collinear ownership examples.

This is a comparison against the two pinned studies, not a literature priority search.

## I. Intersecting families of triples

Write \([n]=\{1,\ldots,n\}\). A triple is a three-element subset, and a family is intersecting if any two members meet. A cover meets every member, and \(\tau\) is the smallest cover size. The empty family has \(\tau=0\). Each member of a nonempty intersecting family is itself a cover, so \(\tau\le3\).

The degree \(d(v)\) counts the members through \(v\). A vertex is high when \(d(v)>n-2\). For \(n\ge5\), the fifth largest degree \(d_5\) is at most \(n-2\) if and only if there are at most four high vertices.

### The failed inference

The inference under repair, stated in full: an intersecting family of triples in which every three members share a common point must have a common point overall, so its covering number is one. This is an explicitly stated false hypothesis tested here; no original draft author, URL or hash is available, and we do not attribute the mistake to #514 or an external author. The Helly-type step is false.

The counterexample is the tetrahedron. All four triples of \(\binom{[4]}3\) omit distinct points. Any three omit three points in total and share the fourth. All four together have empty intersection, so there is no singleton cover. Every pair meets every triple, because a pair and a triple cannot be disjoint on four points. The covering number is two.

### The pair-cover lemma

A nonempty intersecting triple family with empty intersection has at most seven pairs that cover it. If there are seven, the family consists of three triples, up to relabelling

\[
\{0,1,2\},\qquad \{0,1,3\},\qquad \{2,3,4\}.
\]

Choose an inclusion-minimal subfamily \(T_1,\ldots,T_s\) with empty intersection. For each \(i\) there is a point \(w_i\) in every \(T_j\) with \(j\ne i\). It must miss \(T_i\). These witnesses are distinct, since \(w_j\in T_i\) for \(j\ne i\). Thus each \(T_i\) contains \(s-1\) distinct witnesses, giving \(s\le4\). Pairwise intersection gives \(s\ge3\).

If \(s=4\), each \(T_i\) is exactly the other three witnesses. The six pairs of witnesses are the pair covers. A pair involving a point outside their union would need its other point to belong to every \(T_i\).

If \(s=3\), let \(X_{ij}=T_i\cap T_j\). The three overlap sets are disjoint, all nonempty, and the sum of any two of their sizes is at most three. Up to permutation the sizes are \((1,1,1)\) or \((2,1,1)\). The union has size nine minus the sum of these sizes.

A covering pair either joins two different overlap sets or joins a point in \(X_{ij}\) to a point private to the remaining triple. Indeed, a pair must contain an overlap point to meet three triples, and the other point must meet the one triple missed by that point. A point outside the union cannot help.

With overlap sizes \((1,1,1)\), the three overlap points form a triangle in the graph of pair covers. Each also joins the private point of the opposite triple. This gives six edges.

With sizes \((2,1,1)\), write \(U=X_{12}\) and let \(V\) consist of the two other overlap points and the point private to \(T_3\). The pair graph is \(K_{2,3}\) on \(U,V\), with one additional edge inside \(V\) between its overlap points.

A triple meeting all six cross edges must contain all of \(U\) or all of \(V\), because omitting a vertex from each side leaves their edge uncovered. To meet the seventh edge it must then equal \(V\) or consist of \(U\) and one end of that edge. These are exactly \(T_1,T_2,T_3\), including on a larger ground set.

If the full family has seven pair covers it has retained all seven and hence contains only these three triples.

### Common-point and two-point-cover cases

For \(\tau=1\), every triple contains a fixed point \(x\). The size and degree at \(x\) are at most \(\binom{n-1}{2}\), attained by the full star. For \(z\ne x\), every triple at \(z\) has the pair \(xz\), so \(d(z)\le n-2\). At most one vertex is high.

For \(\tau=2\), take a cover \(\{x,y\}\). Put \(S=[n]\setminus\{x,y\}\) and \(m=|S|=n-2\). Remove \(x\) from triples containing \(x\) alone to obtain a pair family \(A\) on \(S\). Remove \(y\) from triples containing \(y\) alone to obtain \(B\). Each is nonempty since neither \(x\) nor \(y\) is common. Every edge of \(A\) meets every edge of \(B\).

For \(z\in S\), its degree is \(d_A(z)+d_B(z)+\mathbf 1_{\{x,y,z\}\in\mathcal F}\). If \(n\ge8\) and \(z\) is high, then \(d_A(z)+d_B(z)\ge m\ge6\). One summand is at least three. A pair avoiding \(z\) could meet at most two of three distinct pairs through \(z\). Every edge on the opposite side must therefore contain \(z\).

If three distinct vertices outside the cover were high, two of them would have at least three incident edges on the same side. The opposite family would consist of their pair, since it is nonempty.

At the third vertex that family contributes zero and the other contributes at most \(m-1\), contradicting the required sum \(m\). Thus at most two vertices outside the cover, and at most four overall, are high.

The sharp size bound in this regime for \(m\ge4\) is \(|A|+|B|\le2m-2\), giving \(|\mathcal F|\le3n-8\) after adding at most \(m\) triples containing \(xy\). For \(m=4\), the complements of the edges in \(A\) are distinct forbidden edges of \(B\). This gives \(|A|+|B|\le\binom42=6\).

For \(m\ge5\), if one side is a singleton, the other has at most \(2m-3\) edges meeting that edge. If one side is a star with two edges, the opposite side is contained in the star at their common vertex together with the pair of their other ends. The sum is then at most \(m+2\le2m-2\). If one side is a star with at least three edges, both sides must use its centre, giving at most \(2m-2\).

An intersecting pair family without a common vertex is a triangle. Indeed, two edges \(ab,ac\) force every edge to contain \(a\) or equal \(bc\), and if \(bc\) occurs only the three triangle edges can occur. If one side is a triangle, the other side is also contained in that triangle.

In the remaining case each side contains two disjoint edges, and the opposite side has at most the four pairs joining their endpoints. The sum is at most eight.

For \(m=2,3\) all pairs meet each other, giving the sharp sum \(2\binom m2\). For \(n\ge6\), take a point \(x\) and a triple \(L\) avoiding it. Include \(L\) and every triple through \(x\) that meets \(L\). The family is intersecting, \(\{x,y\}\) covers it for every \(y\in L\), and no single vertex covers it. Its size is \(3n-8\), attained with a singleton on one side of the two-cover decomposition.

In this example \(d(x)=3n-9\), since there are three choices of a pair inside \(L\) and \(3(n-4)\) pairs with one point in \(L\). Each vertex in \(L\) has degree \(n-1\), from the \(n-2\) triples through it and \(x\), and the triple \(L\). The other degrees are three. This attains four high vertices for every \(n\ge8\).

### Covering number three

For any vertex \(y\), the subfamily \(\mathcal G\) avoiding \(y\) is intersecting and has empty intersection. If it were empty, \(y\) would cover the family. If it had a common point \(z\), \(\{y,z\}\) would cover it together with all triples through \(y\). Every pair in the link of \(y\), obtained by deleting \(y\) from a triple containing it, covers \(\mathcal G\). The lemma gives \(d(y)\le7\).

At \(n=8\), a high vertex has degree seven, so \(\mathcal G\) has exactly three triples. The whole family then has ten triples and total degree 30. Five high vertices would require at least 35 incidences.

The equality graph gives more detail. Its five vertices contribute degrees \(5,5,5,5,3\) after combining the link edges with the three triples avoiding \(y\). There is exactly one high vertex. For \(n\ge9\), degree seven is below \(n-1\).

The degree and size bounds in this case are sharp. Take the three triples of the lemma and add \(y\) to each of their seven pair covers. The family is intersecting because the added triples contain \(y\) and their remaining pairs cover the original three.

A pair containing \(y\) cannot cover the original three. A pair omitting \(y\) must be one of the seven edges, and each has a disjoint edge among the seven. Thus the covering number is three.

The sharp size bound is \(|\mathcal F|\le10\) for covering number three on an arbitrary ground set.

Every pair belongs to at most three triples. In fact a triple avoiding that pair must meet all triples through it, and must contain all their distinct third vertices. If the maximum degree is at most four, fix a triple and count the other triples at its three vertices. This gives \(|\mathcal F|\le1+3(4-1)=10\).

Otherwise choose a vertex of degree \(d\ge5\). Its link \(G\) is a \(d\)-edge subgraph of one of the three pair-cover graphs in the lemma proof, using a minimal empty-intersection subfamily of the triples avoiding the vertex. These graphs are \(K_4\), a triangle with a separate pendant edge at each vertex, and \(K_{2,3}\) with one added edge inside its three-vertex side. All have maximum degree three.

Every avoiding triple covers \(G\). Since a single vertex cannot cover five edges of \(G\), a cover triple using a point outside the displayed graph must contain a pair cover of \(G\). Let \(P\) count pair covers, and \(T\) count cover triples inside the displayed graph containing none of those pairs. The global pair bound gives at most \(3P+T\) avoiding triples.

| Pair graph before edge removal | \(d\) | \(P\) | \(T\) | Link choices | \(d+3P+T\) |
|:---|---:|---:|---:|---:|---:|
| \(K_4\) | 5 | 1 | 2 | 6 | 10 |
| \(K_4\) | 6 | 0 | 4 | 1 | 10 |
| Triangle and pendants | 5 | 0 | 5 | 3 | 10 |
| Triangle and pendants | 5 | 1 | 2 | 3 | 10 |
| Triangle and pendants | 6 | 0 | 4 | 1 | 10 |
| \(K_{2,3}\) and added edge | 5 | 0 | 5 | 8 | 10 |
| \(K_{2,3}\) and added edge | 5 | 1 | 2 | 13 | 10 |
| \(K_{2,3}\) and added edge | 6 | 0 | 4 | 6 | 10 |
| \(K_{2,3}\) and added edge | 6 | 1 | 1 | 1 | 10 |
| \(K_{2,3}\) and added edge | 7 | 0 | 3 | 1 | 10 |

For \(K_4\), a pair cover is the complement of a removed edge and all four triples cover the link. For the triangle with pendants, retaining all three triangle edges requires at least two triangle vertices in a cover. When all pendants remain, there are four cover triples and no pair covers.

Removing a pendant leaves just one covering pair, the two remaining attachment vertices. There are five cover triples on the five active vertices, three containing that pair.

If a triangle edge is removed while keeping the three pendants, every cover triple chooses one point from each pendant edge. The centre shared by the two surviving triangle edges gives four choices when selected and one when omitted. The pendant matching rules out pair covers.

In the five-vertex graph there are \(10-d\) cover triples, complements of missing edges. Pair covers are complements of triangles of missing edges.

At most one such triangle exists: two would use at least five missing edges, and equality would put all five on four vertices, whereas the three edges already missing before deletions touch all five vertices.

A pair cover uses three of the \(10-d\) triples, so charging it three preserves the bound.

In the last graph write \(U=\{u_1,u_2\}\) and \(V=\{v_1,v_2,w\}\), with \(v_1v_2\) the added edge. The initially missing edges are \(u_1u_2,wv_1,wv_2\). A missing triangle on \(V\) requires deletion of \(v_1v_2\). With two deletions there are six choices for the second edge, all cross edges.

A missing triangle on both vertices of \(U\) and one vertex of \(V\) requires removing the two cross edges to that vertex of \(V\), giving three choices. A missing triangle on one vertex of \(U\) and two of \(V\) must use a pair already missing in \(V\), and requires removing the two cross edges to that pair. There are four choices. No choices overlap because the missing triangle is unique.

Thus thirteen of the twenty-one two-edge deletions leave a pair cover. With one deletion, only deleting the added edge gives a pair cover. The remaining counts follow from \(10-d\) and removing three from that count when one pair cover is present.

### Threshold and finite verification

In the domain \(n\ge5\) the inequality \(d_5\le n-2\) holds for every intersecting triple family exactly when \(n\ge8\). The cases with fewer than five vertices satisfy the count of high vertices vacuously. For \(n=3\) even the unique triple has no high vertex. For \(n=4\) all four vertices can be high in the tetrahedral example.

For \(n=5,6,7\), all triples on five points give those five points degree six, which exceeds \(n-2\).

For \(n\ge8\) the full star has \(d_5=n-2\), so the degree inequality itself is sharp. At rank two the elementary star-or-triangle argument above also gives \(d_4\le1\) for \(n\ge4\).

The table counts labelled families. The totals include one empty family per ground set. In each covering-number column, the entries give the number of nonempty families, largest size, largest maximum degree, and largest number of high vertices. A column of zeroes means the regime is absent.

| \(n\) | \(\tau=1\) | \(\tau=2\) | \(\tau=3\) | Total |
|---:|:---|:---|:---|---:|
| 3 | \(1,1,1,0\) | \(0,0,0,0\) | \(0,0,0,0\) | 2 |
| 4 | \(14,3,3,1\) | \(1,4,3,4\) | \(0,0,0,0\) | 16 |
| 5 | \(255,6,6,1\) | \(767,9,6,5\) | \(1,10,6,5\) | 1,024 |
| 6 | \(5933,10,10,1\) | \(48937,10,9,5\) | \(4178,10,7,6\) | 59,049 |
| 7 | \(228753,15,15,1\) | \(1017317,13,12,4\) | \(32615,10,7,5\) | 1,278,686 |

The first verifier enumerates every increasing sequence of compatible triples and updates the intersection, pair covers and degrees as it goes. The oracle only counts families containing one fixed triple. For families of size \(s\) in a given regime, multiplying the anchored count by \(\binom n3\) and dividing by \(s\) counts each family once, by counting a family with a marked member in two ways.

Both engines check all minimal-core patterns on eight labels with the first triple fixed. There are 180 cores with six covers and 90 with seven. The union of any such three triples uses at most six labels. An outside label cannot occur in a pair cover, and in the seven-cover graph all covering triples use only its vertices. Both engines also check the tetrahedron and all 43 link selections in the size bound.

For the cross-intersecting sweep, the numbers of nonempty first families with a nonempty compatible opposite family on \(m=2,3,4,5,6\) labels are \(1,7,62,635,5141\). For each first family, taking every compatible opposite edge maximises both size and degrees over its subfamilies. The largest pair sums are \(2,6,6,8,10\) and the largest counts of vertices with link-degree sum at least \(m\) are \(2,3,3,2,2\).

The boundary search fixes the five target vertices by relabelling and runs on seven and eight labels. The first engine branches on including or excluding a still-eligible triple incident to a deficient vertex. Including the triple removes incompatible choices. If too few remaining triples can meet a target degree, that branch is impossible.

The oracle enumerates maximal cliques of the triple-intersection graph. Every family extends to such a clique and degrees can only rise in an extension.

Both boundary searches find a family on seven points and rule one out on eight. The construction checks also include star, two-cover and three-cover examples on \(6,7,8,9,12\) labels. The infinite range follows from the proof.

## II. Expanding centres, wall measures and ownership

### The two-plane residual converse

For paired configurations \(p_i,q_i\in\mathbb R^d\), the joint rank \(j\) is the affine dimension of the points \((p_i,q_i)\), and \(r\) is the affine dimension of the initial points. The equivalence under repair, stated in full: when every pairwise distance strictly increases, some affine map \(A\) has all residuals \(q_i-A(p_i)\) in a fixed two-dimensional linear space if and only if \(j\le d+2\).

This is a false hypothesis tested here, not a claim attributed to #516 or another identified draft. One direction holds in general: if for an affine map \(A\) the vectors \(q_i-A(p_i)\) lie in a fixed two-dimensional linear space, then \(j\le r+2\le d+2\). The converse with bound \(d+2\) can fail even when every distance strictly grows.

Take \(d=3\), \(p_i=(i,0,0)\) for \(0\le i\le4\), and

\[
(q_0,q_1,q_2,q_3,q_4)=((0,0,0),(4,0,0),(0,4,0),(0,0,4),(4,4,4)).
\]

The initial squared distances are \((j-i)^2\) for the pair \(i,j\). Each changed coordinate of the final points contributes 16 to its squared distance.

| \(i,j\) | Initial square | Final square | Increase |
|:---|---:|---:|---:|
| 0, 1 | 1 | 16 | 15 |
| 0, 2 | 4 | 16 | 12 |
| 0, 3 | 9 | 16 | 7 |
| 0, 4 | 16 | 48 | 32 |
| 1, 2 | 1 | 32 | 31 |
| 1, 3 | 4 | 32 | 28 |
| 1, 4 | 9 | 32 | 23 |
| 2, 3 | 1 | 32 | 31 |
| 2, 4 | 4 | 32 | 28 |
| 3, 4 | 1 | 32 | 31 |

The initial rank is one, with minor \(1\), and the final rank is three, with diagonal minor \(4^3=64\). The four joint differences from \((p_0,q_0)\), restricted to the first initial coordinate and all final coordinates, form

\[
M=\begin{pmatrix}
1&4&0&0\\
2&0&4&0\\
3&0&0&4\\
4&4&4&4
\end{pmatrix}.
\]

Subtract the first three rows from the last to get \((-2,0,0,0)\). Expansion in that row gives \(\det M=128\). There are four difference rows, so the joint rank is four, within \(d+2=5\).

For any affine \(A\), the residuals have the combinations \(q_i-iq_1+(i-1)q_0\) for \(i=2,3,4\). The affine terms cancel because \(p_i=ip_1+(1-i)p_0\). The combinations are \((-8,4,0)\), \((-12,0,4)\), and \((-12,4,4)\). Subtracting the first two rows from the last gives \((8,0,0)\), so their determinant is \(8\cdot4\cdot4=128\). They cannot lie in a two-plane.

The minimum dimension of a linear space containing all residuals for some affine \(A\) is \(j-r\). Translate both configurations by their base points and let \(W\) be the span of the joint differences. Projection of \(W\) onto the initial factor has rank \(r\) and a kernel of dimension \(j-r\).

Choose a linear section of the projection, by lifting a basis of its image into \(W\). The section is \(u\mapsto(u,Lu)\) for a linear map \(L\) on the initial direction space. Subtracting it from every joint difference makes the first factor zero, so all residuals of \(A(p)=q_0+L(p-p_0)\) lie in the vertical kernel. Extending \(L\) arbitrarily off the initial direction space defines \(A\) on the ambient space.

Conversely, if all residuals lie in a linear space of dimension \(h\), subtract the residual at the base point.

Each joint difference is the sum of a vector in the graph of the linear part of \(A\) over an \(r\)-dimensional space and a vector in the vertical \(h\)-space.

Thus \(j\le r+h\), giving the opposite bound. The corrected condition for \(j\le d+2\) is \(h\le d+2-r\). When \(r=d\), this is the original two-plane condition.

The volume criterion is applied through the Bezdek-Connelly motion. Put \(u_i=(p_i+q_i)/2\) and \(v_i=(p_i-q_i)/2\). The motion has points \((u_i+c v_i,s v_i)\) for \(c^2+s^2=1\), running from \((c,s)=(1,0)\) to \((-1,0)\) on the upper semicircle. For a pair, the squared distance is \(\|\Delta u\|^2+\|\Delta v\|^2+2c\,\Delta u\cdot\Delta v\).

At \(c=1\) and \(c=-1\) this is the initial and final squared distance, respectively. It interpolates between them with final weight \((1-c)/2\), so expansion gives monotonicity. For \(s>0\) the linear map from the joint configuration into the lifted configuration is invertible. The motion therefore has affine rank \(j\) at interior times.

Before the criterion applies, the moving span must be carried into one fixed space. Write a joint difference in midpoint and half-difference coordinates as \((a,b)\); its lifted image is \((a+cb,sb)\). For \(s>0\) this map is invertible, with inverse \((x,y)\mapsto(x-(c/s)y,y/s)\), so a fixed basis of joint differences stays independent for \(s>0\).

Applying Gram-Schmidt to the images of that basis gives an analytic orthonormal frame, so the moving \(j\)-dimensional affine span is carried analytically into one fixed \(\mathbb R^{d+2}\) whenever \(j\le d+2\). The frame need not extend to the endpoints \(s=0\).

Union and intersection volumes are continuous in the motion parameter, so the criterion applied on the open arc extends to the closed arc by continuity at the endpoints.

The sufficient volume criterion applies to this motion when \(j\le d+2\). It gives nondecreasing union volume and nonincreasing intersection volume. The example satisfies that rank hypothesis and contradicts the asserted two-plane equivalence.

### The radial density fails at a zero-dimensional projection

In ambient dimension \(d=3\) lift to \(D=7\), and use two centres \(p_-=-e_1\) and \(p_+=e_1\). Give both balls squared radius \(2+u\) for a common shift \(u\) near zero. Their powers are

\[
\pi_\pm(X)=\|X\mp e_1\|^2-(2+u).
\]

In these signs \(\pi_-(X)-\pi_+(X)=4X_1\), with normal \((4,0,0,0,0,0,0)\). The separating hyperplane has \(X_1=0\), and on it both powers are \(\sum_{j=2}^7 X_j^2-1-u\). With just two balls the wall is exactly

\[
X_1=0,\qquad \sum_{j=2}^7 X_j^2\le 1+u.
\]

Let \(L\) be the span of centre differences. Here \(L=\mathbb R e_1\) and the radical foot, the point of the centre line on the hyperplane, is zero. The projected space within the wall is \(L_0=L\cap e_1^\perp=\{0\}\). The wall has six free coordinates in \(L^\perp\), and the untruncated projected polyhedron is \(Q=\{0\}\).

The volume lemma under repair, stated in full: in the wall decomposition the radial pushforward \(\mu=(Y\mapsto\|Y\|^2)_*(\mathbf 1_Q\,dY)\) always has a density with respect to one-dimensional Lebesgue measure, so the wall volume is the convolution of the disk kernel with an absolutely continuous radial measure.

For \(a=\dim L_0>0\) the asserted density is the polar formula \(h(s)=\tfrac12 s^{a/2-1}\sigma_{a-1}\{\theta:\|\theta\|=1,\ \sqrt{s}\theta\in Q\}\) for \(s>0\). The universal density hypothesis tested here fails when the projected dimension is zero; no identified external draft is asserted to make this claim.

Zero-dimensional Lebesgue measure gives the singleton mass one. Its pushforward by \(Y\mapsto\|Y\|^2\) is \(\delta_0\), the unit point mass at zero, since the map is constant on \(Q\).

A density with respect to one-dimensional Lebesgue measure would give \(\{0\}\) mass zero. Thus the radial pushforward has no density here, continuous or otherwise, even though the hyperplane defining the wall has a nonzero normal. This contradicts the volume lemma stated above.

Write \(\omega_b\) for the volume of the \(b\)-dimensional unit ball. Slicing the six-ball into three coordinate two-planes gives \(\omega_6=\pi^3/6\). For each of the three planes, integrating over polar angle gives \(\pi\,ds\) for squared radius \(s\). The region in the three squared radii is the simplex \(s_i\ge0,\ \sum_i s_i\le1\), of volume \(1/6\) by three successive integrations.

The wall volume divided by \(\omega_6\) is \((1+u)_+^3\), where \(t_+=\max(t,0)\). Near zero its coefficients in increasing powers of \(u\) are \(1,3,3,1\). The positive part gives zero for a negative disk parameter.

This volume is the convolution of \(s_+^3\) with the radial measure \(\delta_0\), translated by the unshifted disk radius squared, which is one.

The general repair uses a measure. In the wall write a point relative to its foot as \(Y+Z\), with \(Y\in L_0\) and \(Z\in L^\perp\). The power comparisons constrain \(Y\in Q\) and leave \(Z\) free because the comparison normals lie in \(L\).

A projected zero normal imposes an inequality \(0\le c\). This is vacuous for \(c\ge0\) and makes \(Q\) empty for \(c<0\).

For a disk parameter \(t\) and \(b=\dim L^\perp>0\), integrating the allowed \(Z\) fibres gives

\[
m(t)=\omega_b\int_{[0,\infty)}(t-s)_+^{b/2}\,d\mu(s),\qquad
\mu=(Y\mapsto\|Y\|^2)_*(\mathbf 1_Q\,dY).
\]

An empty \(Q\) gives the zero measure. For \(\dim L_0=0\) and nonempty \(Q\), the measure is \(\delta_0\).

For \(a=\dim L_0>0\), polar coordinates with \(s=\|Y\|^2\) give the density

\[
h(s)=\tfrac12 s^{a/2-1}\,\sigma_{a-1}\{\theta:\|\theta\|=1,\ \sqrt{s}\theta\in Q\}
\quad(s>0).
\]

There is no atom at zero in positive projected dimension because \(\{0\}\) has zero \(a\)-dimensional measure.

If \(b=0\) in a wall of positive dimension, the fibre kernel is the indicator of \(t>s\). Equality can be dropped since a sphere has zero measure in that projected space.

### Ownership, cyclic cancellation and the triangle guard

For three centres \(p_i,p_j,p_l\), let \(D_{uv}=\|p_u-p_v\|^2\) and let \(R_u\) be squared radii. Write
\((a,b,c,x,y,z)=(D_{ij},D_{il},D_{jl},R_i,R_j,R_l)\) and use

\[
\Phi(a,b,c,x,y,z)=2a(z-x-b)-(a+x-y)(c-b-a).
\]

For \(a>0\), the radical foot of \(ij\) is \(f=p_i+\frac{a+x-y}{2a}(p_j-p_i)\), found by equating the two powers on their centre line.

At \(p_i\) the power difference \(\pi_i-\pi_l\) is \(z-x-b\). Along the centre line its change at \(f\) is \(2\frac{a+x-y}{2a}(p_l-p_i)\cdot(p_j-p_i)\). The dot product is \((a+b-c)/2\), by expanding \(\|p_j-p_l\|^2\). Thus \(\Phi_{ij|l}=2a(\pi_i(f)-\pi_l(f))\).

Positive \(\Phi\) means the opposite ball has strictly smaller power there. Interchanging \(i,j\) preserves the foot and the equal power, hence the ownership value.

The cyclic substitutions are \((a,b,c,x,y,z)\), \((c,a,b,y,z,x)\) and \((b,c,a,z,x,y)\). Multiplying the two linear factors in each expression gives the following full coefficient table for the monomials appearing in at least one term. All other coefficients vanish.

| Monomial | \(\Phi_{ij|l}\) | \(\Phi_{jl|i}\) | \(\Phi_{li|j}\) | Sum |
|:---|---:|---:|---:|---:|
| \(a^2\) | 1 | 0 | 0 | 1 |
| \(ab\) | -1 | 0 | -1 | -2 |
| \(ac\) | -1 | -1 | 0 | -2 |
| \(ax\) | -1 | 0 | 1 | 0 |
| \(ay\) | -1 | 1 | 0 | 0 |
| \(az\) | 2 | -1 | -1 | 0 |
| \(b^2\) | 0 | 0 | 1 | 1 |
| \(bc\) | 0 | -1 | -1 | -2 |
| \(bx\) | 1 | 0 | -1 | 0 |
| \(by\) | -1 | -1 | 2 | 0 |
| \(bz\) | 0 | 1 | -1 | 0 |
| \(c^2\) | 0 | 1 | 0 | 1 |
| \(cx\) | -1 | 2 | -1 | 0 |
| \(cy\) | 1 | -1 | 0 | 0 |
| \(cz\) | 0 | -1 | 1 | 0 |

The sum is \(a^2+b^2+c^2-2ab-2ac-2bc\). For a triangle the Gram determinant of the two vectors from \(i\) is \(ab-(a+b-c)^2/4\), the square of the parallelogram area.

Multiplying by four gives \(16\Delta^2=2ab+2ac+2bc-a^2-b^2-c^2\), where \(\Delta\) is triangle area. The cyclic sum is therefore \(-16\Delta^2\), including at zero area. It precludes three positive ownership terms.

For a noncollinear triangle the two independent power-equality equations have a unique solution \(C\) in its affine plane. Its barycentric weights \(\lambda_i,\lambda_j,\lambda_l\) are the coefficients expressing \(C\) as an affine combination of the centres with their sum equal to one. The weights are unique because the two edge vectors are independent.

Let \(h\) be the perpendicular component of \(p_l-p_i\) relative to \(p_j-p_i\). In the triangle plane, the radical line for \(ij\) goes through \(f\) in direction \(h\). The perpendicular component in the affine combination for \(C\) shows that \(C=f+\lambda_l h\).

The linear power difference \(\pi_i-\pi_l\) changes by \(2\lambda_l\|h\|^2\) from \(f\) to \(C\), where it vanishes. Since \(a\|h\|^2=4\Delta^2\),

\[
\Phi_{ij|l}=-4a\|h\|^2\lambda_l=-16\Delta^2\lambda_l.
\]

For the planar points \((0,0),(2,0),(0,2)\) with squared radii \(1,1,7\), the radical centre is \((1,-1/2)\). Its weights are \((3/4,1/2,-1/4)\), and \(16\Delta^2=64\). In cyclic order the ownership values are \(16,-48,-32\) and sum to \(-64\). This also checks the sign for ownership by the opposite ball.

For a collinear example use \((0,0),(1,0),(2,0)\) with equal squared radii \(1\). The first centre ties the second at abscissa \(1/2\) and the third at abscissa \(1\), so there is no common radical centre.

The squared distances in the polynomial order are \((1,4,1)\) and the ownership values are \((-4,-4,8)\), which sum to zero. The formula with barycentric weights would give zero for each individual term and so cannot apply.

With the same collinear points and squared radii \(1,2,5\), the origin has power \(-1\) for all three. Its affine weights are still ambiguous, for example \((1,0,0)\) and \((2,-2,1)\). This gives a second reason to require noncollinearity for the barycentric interpretation.

## Reproduction and scope

Run the checks from the bundle directory on a POSIX system with Python 3.10 or later.

~~~sh
python3 -I -B verify_bundle.py --check
python3 -I -B verify_repairs.py --pure-math
python3 -I -B independent_oracle.py --pure-math
~~~

The first engine expands sparse polynomials and uses rational elimination for ranks. The oracle takes coefficients of the homogeneous quadratic by evaluating on unit vectors and their pairwise sums, and computes ranks by searching minors using the permutation formula for determinants.

Each engine derives its result without reading the certificate in pure mathematics mode. In the ordinary mode each compares the complete result with the stored certificate.

The harness applies 16 pairs of mathematical changes, one source change per engine in each pair. The pure mathematics runs must reject for the intended mathematical reason. Separate certificate edits are checked by both engines, and injected exceptions must exit as crashes. The master check verifies the exact-byte inventory and recomputes the receipt. All mathematical computation uses integers and rational numbers.

The degree question is from Huang and Rao. The Erdős-Ko-Rado theorem gives the classical size bound for an intersecting family, and Hilton and Milner give the nontrivial size bound.

The size-ten result for covering number three is also classical. The degree proof and the finite checks here concern rank three. [Huang and Rao, Question 5.1](https://arxiv.org/pdf/2602.01692#page=12), [Erdős, Ko and Rado](https://doi.org/10.1093/qmath/12.1.313), [Hilton and Milner](https://doi.org/10.1093/qmath/18.1.369), [Frankl, Ota and Tokushige, appendix](https://www.renyi.hu/~pfrankl/j79.pdf).

The Kneser-Poulsen conjecture concerns the monotonicity of union and intersection volumes under expansions of centres with radii fixed. Bezdek and Connelly proved the planar case and gave a sufficient motion criterion in higher dimensions.

The geometric results here concern the affine equivalence, the wall measure and the ownership identity. [Bezdek and Connelly, Lemma 1 and Remark 1](https://arxiv.org/abs/math/0108098).
