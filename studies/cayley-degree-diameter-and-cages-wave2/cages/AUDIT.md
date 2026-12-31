# A 20-regular graph of girth seven on 14,204 vertices

The [House of Graphs](https://houseofgraphs.org/meta-directory/cages) listed [14,232](https://houseofgraphs.org/data/cages/k20_g7_n14232.s6) at degree 20 and girth 7. The [new graph](../results/cages/regular_20_7.json) proves **\(n(20,7)\le 14{,}204\)**, a reduction of 28. This comparison concerns the unrestricted upper bound. The graph is provably nontransitive. No minimum order or priority claim follows.

## Live comparison

The page was fetched on 2026-12-29 at 21:06:41 UTC and its [table data](https://houseofgraphs.org/assets/index-C6OSk8-R.js) at 21:06:48 UTC. The [snapshot](../results/cages/table.json) stores both digests and every listed graph link for this range. Bold marks an order the source declares minimal. A dot denotes an empty cell. For example, the source already labels the 90-vertex graph at (7,6) and the 67-vertex graph at (4,7) as minimum.

|Degree / girth|5|6|7|8|9|10|11|12|
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|3|**10**|**14**|**24**|**30**|**58**|**70**|**112**|**126**|
|4|**19**|**26**|**67**|**80**|270|320|712|**728**|
|5|**30**|**42**|152|**170**|1056|1296|2656|**2730**|
|6|**40**|**62**|288|**312**|3248|3456|7780|**7812**|
|7|**50**|**90**|546|630|7644|·|·|·|
|8|80|**114**|755|**800**|·|·|·|**39216**|
|9|96|**146**|1104|**1170**|·|·|·|**74898**|
|10|124|**182**|1560|**1640**|·|·|·|**132860**|
|11|154|240|2376|2574|·|·|·|·|
|12|203|**266**|2823|**2928**|·|·|·|**354312**|
|13|226|336|4004|4290|·|·|·|·|
|14|280|**366**|4612|**4760**|·|·|·|**804468**|
|15|308|456|7102|7360|·|·|·|·|
|16|336|496|7648|8032|·|·|·|·|
|17|434|**546**|8480|**8738**|·|·|·|**2236962**|
|18|466|**614**|10190|**10440**|·|·|·|**3017196**|
|19|498|720|12920|13566|·|·|·|·|
|20|562|**762**|14232|**14480**|·|·|·|**5227320**|

## Construction

Start with the symplectic quadrangle \(W(19)\). Use the grid and cross construction of [Millions](https://zenodo.org/records/24695543), including the [excision criterion](https://doi.org/10.5281/zenodo.24696245). The change is to select inversion parameters independently in **92 individual cells** of the residual grid. The listed construction uses four inversion rows, equivalent to 64 residual cells. The graph here uses the same four crosses.

Take \(u_a=(1,a)\) for \(0\le a<19\), and \(u_{19}=(0,1)\). The outside points
\((u_a,2^x u_s)\), with \(x\in\mathbb Z/18\), have labels \(360a+18s+x\). Each of the 6,840 matrices of determinant \(-1\) over \(\mathbb F_{19}\), in lexicographic order, gives a line on the 20 points \((u_a,Mu_a)\). Label these lines from 7,200. Grid line \((a,s)\) contains the 18 points of its cell and, before excision, the two coordinate points \((u_a,0),(0,u_s)\).

Remove all 40 coordinate points. Remove the four rows and four columns omitted from the ordered lists in the witness, giving 144 deleted lines. Among the remaining \(16^2\) cells, delete exactly the 92 having nonnegative colors in row-major order. Label the 164 retained lines from 14,040 in lexicographic order, and cycle the retained lines of each row in increasing column order. There are four cycles of length seven, eight of length nine and four of length sixteen.

For each deleted cell put a perfect matching on its 18 outside points. Here are the complete rules, with all exponents reduced modulo 18. Write \([a,b]=\det(u_a,u_b)\) and take logarithms to base 2. Index the omitted rows \(r_i\) and columns \(s_i\) separately in increasing order and assign \(d_i=1,3,5,7\), respectively. Write \(\epsilon_d(z)=(-1)^{\lfloor z/\gcd(d,18)\rfloor}\).

* On row \(r_i\), pair \(x\) with \(x+d_i\epsilon_{d_i}(x+\log[s,s_i])\), replacing the logarithm by zero at \(s=s_i\).
* In column \(s_i\) outside the omitted rows, pair \(x\) with \(x+d_i\epsilon_{d_i}(\log[a,r_i]-x)\).
* In a cell of color \(j\), pair \(x\) with \(10j-x\). Replace a fixed point by its antipode \(x+9\).

This leaves \(7{,}200+6{,}840+164=14{,}204\) vertices and \(142{,}040\) edges. Every removed incidence at a surviving vertex is restored. For skew cells \((a,s),(b,t)\) the projection on outside points sends \(x\) to \(\log(-[a,b]/[s,t])-x\). Two colors must avoid summing to twice this logarithm modulo 9. Otherwise a matched pair projects onto a matched pair and forms a six-cycle with the two connecting lines. The search uses this constraint. The girth certificate below tests the actual graph directly.

The [tabu search](grid.cpp) tries colors in buckets indexed by the number of current conflicts. It evicts conflicts when adding a color and temporarily forbids their return. The stored choice appeared at restart 44, step 10,533, counting both from zero, in 700 runs of 85,000 steps with seed 17. At \(q=13\), 200 runs of 50,000 steps found 22 residual deletions with this rule. That falls short of the 25 needed for a strict reduction.

## Metric and routing certificates

[Independent verification](verify.py) checks simplicity, symmetry, the full incidence description and degrees. Every radius-three ball has exactly \(1+20+380+7{,}220=7{,}621\) vertices, excluding all cycles through length six. A retained row cycle realizes length seven. The exact counts of ordered pairs at distances zero through six are

\[
14{,}204,\quad284{,}080,\quad5{,}397{,}520,\quad102{,}552{,}880,\quad
91{,}973{,}778,\quad1{,}530{,}546,\quad608.
\]

The diameter is **6** and the mean over distinct ordered pairs is **347144625/100869706**. Vertices 0 and 200 have respectively 6,392 and 6,581 vertices at distance four. Any automorphism preserves these counts, so no transitive automorphism group exists.

For each ordered pair choose the smallest numbered neighbor one step closer to the destination, recursively. Number ports by increasing neighbor label. Arc loads range from 1,402 to 21,889. The [receipt](../results/cages/quality_20_7.json) gives all twenty port totals and commits to every directed arc load, in vertex order and then port order, as the digest of compact nested arrays. The scalar producer processes one destination at a time in decreasing distance. The independent check computes all reachability balls with destination bit sets and propagates all demands in binary planes. Fourteen mutation checks cover dropped, repeated and loop edges, false parameters, spurious symmetry data, invalid spectral and cut claims, and altered routing receipts.

## Exact spectral endpoints

Write the adjacency matrix in outside point, matrix line, retained grid line order as

\[
A=\begin{pmatrix}E&C&B\\ C^\top&0&0\\ B^\top&0&Z\end{pmatrix}.
\]

Here \(E\) consists of disjoint matchings, and \(Z\) of row cycles. Let \(\theta=\sqrt{2+\sqrt2}\). The second adjacency eigenvalue is the unique root \(z\) in \((6.69760281,6.69760282)\) of

\[
z^3-38z=\theta(z^2-20).
\]

The least eigenvalue is \(-w\), where \(w\in(6.75108949,6.75108950)\) solves \(w^3-2w^2-38w+40=0\). In particular the graph satisfies the Ramanujan inequality \(w<2\sqrt{19}\).

**Proof.** The verifier restores the full \(7240\times7240\) point-line incidence matrix \(M\). Each point shares a line with exactly 380 other points. For each line, all points off that line share a line with precisely one point on it, as verified by coverage and the count \(20\cdot361=7220\). Thus \(MM^\top M=38M+J\), where \(J\) has all entries one. The nonconstant singular values are at most \(\sqrt{38}\). Extension by zeros and restriction give \(\|C^\top x\|^2\le38\|x\|^2\) when \(\sum x=0\).

Let \(F\) be the span of the 400 unit cell indicators, each normalized by \(\sqrt{18}\). On these indicators \(CC^\top\) has diagonal 19, entries 1 between cells in distinct rows and columns, and all other entries zero. The verifier checks this by projecting each outside point to all 361 skew cells. Both \(F\) and \(F^\perp\) are invariant under \(CC^\top,E\) and \(B(zI-Z)^{-1}B^\top\).

For \(z>2\), completing squares in the two line blocks of \(zI-A\) leaves the point form
\[
H_z=zI-E-CC^\top/z-B(zI-Z)^{-1}B^\top .
\]
It suffices for an upper bound on the second eigenvalue to show nonnegativity on \(\sum x=0\), one linear restriction. On \(F^\perp\) the form is bounded below by \(z-1-38/z>0\) times squared norm. On \(F\), write coordinates as \(f_{as}\) with row sums \(R_a\), column sums \(T_s\), and denote the deleted and retained parts by \(f_d,f_r\). On the zero-sum hyperplane the form equals

\[
(z-20/z)\|f\|^2-\|f_d\|^2+
\frac{\sum R_a^2+\sum T_s^2}{z}
-18\langle f_r,(zI-Z)^{-1}f_r\rangle .
\]

Drop the nonnegative column term. Split each row separately into retained and deleted means and fluctuations. The deleted fluctuations have coefficient \(\gamma=z-20/z-1>0\). The retained fluctuations have coefficient at least \(z-20/z-18/(z-\theta)=0\), since the largest nonconstant cycle eigenvalue is \(2\cos(2\pi/16)=\theta\). For a row retaining \(h\) cells with \(7\le h\le16\), the two normalized means have matrix
\[
\operatorname{diag}(z-20/z-18/(z-2),\gamma)
+vv^\top/z,\qquad v=(\sqrt h,\sqrt{20-h})^\top.
\]
The verifier checks positive leading minor and determinant exactly at the lower interval endpoint. The whole form increases with \(z\) by its completed-square formula. Empty rows only need the positive deleted coefficient.

Equality is attained. Put opposite copies of a \(\theta\)-eigenvector of the 16-cycle on rows 3 and 10, whose retained columns coincide, with all other entries zero. Row and column sums vanish. This gives \(H_zx=0\), and the eliminated line coordinates recover an eigenvector of \(A\). Since the graph is connected and 20-regular, the top eigenvalue is 20, proving the second eigenvalue claim.

For \(-A\), use the same completion with \(E,Z\) negated. On \(F\) the matching term now contributes positively to the completed form and the worst cycle eigenvalue of \(-Z\) is 2. The lower coefficient \(w-20/w-18/(w-2)\) vanishes at the stated root. On \(F^\perp\), \(w-1-38/w>0\). Opposite alternating vectors on the same two rows attain equality, giving the least eigenvalue of \(A\).

The rational Sturm calculation isolates \(z\) using \(P^4-4P^2Q^2+2Q^4\) for \(P=X^3-38X,\ Q=X^2-20\). The ratio \(P/Q\) increases through the interval and lies between \(9/5\) and 2, selecting the positive larger cycle root. Separate Sturm counts check \(w\) and the full incidence annihilator \(X(X^2-38)(X^2-400)\). All decimal endpoints are exact rationals.

Applying the Laplacian to a centered set indicator of size \(s\) gives at least \((20-z)s(1-s/14204)\) crossing edges. The edge expansion for \(1\le s\le7102\) is at least **665119859/100000000**, and every bisection has at least **47,237** edges. These are lower bounds.

## Restricted obstructions and other searches

**OBSTRUCTION, residual inversions in \(W(11)\).** Delete the 24 coordinate points and two crosses, i.e. two full rows and two full columns occupying 44 grid cells in all. Consider only inversions on further deleted cells and cycles wholly within retained rows. With exponent modulus 10 each inversion pairs \(x\) with the unique same-parity \(y\) satisfying \(x+y=j\bmod5\), using the antipode at fixed points. The skew-cell projection constraint holds modulo 5. A partly deleted row in the residual \(10\times10\) grid can lose at most three cells. With at most one fully deleted residual row, the total further loss is at most 37.

For at least two fully deleted residual rows, normalize two such rows to \(\infty,0\) and the two omitted columns to \(0,\infty\). This preserves the color constraint. In fact, under independent projective coordinate transformations \(Uu_a=\alpha_a u_{a'}\) and \(Vu_s=\beta_s u_{s'}\), add
\(\log(\det U/\det V)-2\log\alpha_a+2\log\beta_s\)
to the color of each cell. The two color shifts sum to the change of twice the projection logarithm. Here logarithms are to base two in the field of eleven elements.

[Direct enumeration](rows.cpp) and an [independent bit-set check](check_rows.py) agree on 16,355 first rows admitting a second and **30,415 ordered pairs**. For each pair the search tries to delete 18 more cells in at most eight of the ten remaining row positions. It branches on a row, trying zero to three or ten cells and every compatible assignment, removing all now forbidden colors from the remaining domains. A row with fewer than ten available cells has capacity at most three. Prune if the sum of the largest capacities within the remaining row budget falls short. The direct search finished 1,058,265 nodes. The independent replay identifies equivalent domains under column scaling, taking 95,548 nodes. Neither found a completion. This forces order at least \(2928-24-44-37=2823\) within this family. As a further cross-check, normalizing a third full row to 1 leaves 777 pairs admitting a third and 1,919 triples. For each triple the seven largest remaining capacities sum to at most nine.

**OBSTRUCTION, deleting one or two vertices.** For each of 29 downloaded graphs, use the first graph6 entry. Keep every surviving edge and try every simple degree-restoring pairing of the lost incidences. If a deficit vertex is within distance \(g-2\) of its proposed mate, reject the pair, since its new edge would form a short cycle. Recompute after every addition, tracking multiple lost incidences at the same vertex individually. This branches exhaustively on the partner of one fixed remaining incidence. Odd deficit totals are impossible. The [excision counts](../results/cages/excision.csv) total 3,279,855 deletion sets, 3,306,325 recursion nodes and zero solutions. The degree-four girth-nine download contains two graphs. This restriction concerns its first graph only.

A separate check handles all 116,547 deletions for (4,9), (4,10), (8,5), (9,5) and (12,5). For each fixed deletion, the verifier encodes every possible second deletion as a bit position and propagates short paths avoiding both deletions. In every parity-feasible case it finds a deficit vertex already within distance \(g-2\) of every possible mate. These restricted obstructions leave other constructions open.

**Sampled searches.** [Lift trials](../results/cages/lift.csv) sampled 390,000 independent edge labelings on small incidence graphs, including plane and quadrangle bases, using cyclic and noncommutative deck groups. Each trial checks the Moore tree at one lift of a base vertex, rejecting a collision immediately. Every sample failed at the first root. The [two-vertex search](../results/cages/bi.csv) tested 41,670,000 assignments over 4,167 cyclic or split cyclic-by-cyclic presentations. Girth six used cross edges alone, and girth five replaced two cross edges by a loop with inverse on each side. Of these, 21,998,507 passed the simplicity tests. None passed the radius-two tree test at both vertex types, or at one type in the bipartite case where every four-cycle meets both types. These counts imply no impossibility beyond the exhaustive restrictions.

## Reproduction

From the workspace root the following commands check the new witness, certify the inversion obstruction, and rebuild the selected construction and aggregate routing receipt in a temporary workspace. The last command additionally replays the seeded searches and compares the CSV files.

~~~sh
python3 -I -B -W error cages/verify.py
python3 -I -B -W error cages/check_rows.py
python3 -I -B -W error cages/replay.py
python3 -I -B -W error cages/replay.py --all
~~~

The searches use C++17 with optimization for the host processor. Seeded replay uses the local standard library shuffle order. The selected graph and independent proof do not require a specific shuffle implementation. The [source data](../results/cages/bases.json) contain retrieval times, file digests and the compact graph6 entries used. [Table extraction](fetch.py) and [graph retrieval](bases.py) are optional network helpers that print fresh snapshots to standard output.
