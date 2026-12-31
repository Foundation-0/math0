# Vertex-transitive interconnects and a smaller graph of girth seven

**Four directed orders exceed every comparison checked for their cells.** At degree 3 and diameter 6 the affine group AGL(2,3) gives 432 vertices, up from the 360-vertex sibling result in [#471](https://github.com/Foundation-0/math0/pull/471), which this witness supersedes. At degree 4 and diameter 9 the direct product PSL(2,31) × C₃ gives 44,640, up from 42,504. The other gains are 12,600 at (3,10) and 1,440 at (4,6).

**A separate construction proves \(n(20,7)\le14{,}204\)**, reducing the listed cage upper bound by 28. Its vertices have different distance distributions. This is an unrestricted cage result.

The [comparison index](results/comparisons.csv) has **25 N1 rows for 21 distinct witnesses**. N1 denotes a strict numerical improvement over a named table as retrieved on 29 December 2026 UTC. Ten rows concern vertex-symmetric digraphs, nine concern undirected Cayley graphs, five concern general undirected graphs, and one concerns cages. Four graphs qualify in two tables. Six directed orders already appear in a separate public list, so the search falls short of ten directed gains beyond previously reported work. No worldwide priority, general optimality or change to an external table is claimed.

## Directed comparisons

The comparison column takes the largest of the Wiki, the [published updates](https://quantavane.com/achievements/vertex-symmetric-digraphs/) and the supplied prior results. The gain is relative to that column. An equals sign means the order is reproduced. Each linked order opens the complete witness.

|d, D|Wiki|Comparison|N1 order|Gain|Construction|Girth|Mean|
|---|---|---|---|---|---|---|---|
|2, 10|504|660|[660](results/interconnects/d_2_10.json)|=|PSL(2,11)|5|5207/659|
|3, 3|27|30|[30](results/interconnects/d_3_3.json)|=|Petersen line digraph|2|73/29|
|3, 5|165|168|[168](results/interconnects/d_3_5.json)|=|PSL(2,7)|4|674/167|
|3, 6|333|360|[432](results/interconnects/d_3_6.json)|+72|AGL(2,3)|3|2134/431|
|3, 8|2,041|2,184|[2,184](results/interconnects/d_3_8.json)|=|PGL(2,13)|6|14236/2183|
|3, 9|5,115|6,072|[6,072](results/interconnects/d_3_9.json)|=|PSL(2,23)|9|44754/6071|
|3, 10|11,568|12,180|[12,600](results/interconnects/d_3_10.json)|+420|A₇ × C₅|5|102755/12599|
|4, 6|1,378|1,378|[1,440](results/interconnects/d_4_6.json)|+62|S₆ × C₂|4|7173/1439|
|4, 9|42,309|42,504|[44,640](results/interconnects/d_4_9.json)|+2,136|PSL(2,31) × C₃|5|338330/44639|
|7, 3|336|350|[350](results/interconnects/d_7_3.json)|=|Hoffman-Singleton line digraph|2|985/349|

**Four reproducible generating sets.** Permutations below are image lists starting at 0, composed in reading order. At order 432 the point index is \(x+3y\). In each direct product the last block is cyclic. Matrix entries are in row order, reduced modulo 31 with scalar multiples identified. The fifth entry is the offset modulo three.

|Order|Right generators|
|---|---|
|432|012453867, 630174528, 036471825|
|1,440|04123567, 24530167, 25430176, 24350176|
|12,600|\((6,3,1,0,2,4,5;3), (3,1,6,5,4,2,0;0), (5,1,2,6,0,3,4;1)\) with the shift after the seven images|
|44,640|\((1,20,20,5;0), (1,7,26,28;1), (1,1,17,18;0), (1,0,2,1;2)\)|

For the last order the cyclic coordinates of the four letters come in opposite pairs. Conjugation by an involution pairs their projective parts. The search carried the three possible residues as bits in a word at each projective element. The first eight steps reach 38,777 vertices. The remaining 5,863 arrive at step nine. None of the ten directed witnesses improves the unrestricted digraph table.

## Undirected comparisons

Bold Wiki entries are strictly improved. The entry “n/a” means the graph has no Cayley representation. The last column shows the [more recent unrestricted table](https://web.mat.upc.edu/francesc.comellas/delta-d/table_degree_diameter.html), checked at 21:32:13 UTC. The unrestricted Wiki gains are all matched or exceeded there.

|d, D|Cayley|General|N1 order|Construction|Girth|Mean|Current general|
|---|---|---|---|---|---|---|---|
|5, 5|**546**|**624**|[648](results/interconnects/u_5_5.json)|Conder, group (648,279)|7|2743/647|660|
|6, 5|n/a|**1,404**|[1,518](results/interconnects/u_6_5.json)|PSL(2,23) / C₄|6|6565/1517|1,518|
|9, 3|**294**|585|[300](results/interconnects/u_9_3.json)|A₅ × C₅|5|807/299|585|
|9, 4|**1,550**|**1,550**|[1,640](results/interconnects/u_9_4.json)|C₄₁ ⋊ C₄₀|5|5853/1639|1,838|
|10, 3|**406**|650|[420](results/interconnects/u_10_3.json)|C₇₀ ⋊ C₆|4|1148/419|650|
|10, 4|**2,286**|**2,286**|[2,485](results/interconnects/u_10_4.json)|C₇₁ ⋊ C₃₅|5|2248/621|2,708|
|11, 3|**486**|715|[506](results/interconnects/u_11_3.json)|C₂₃ ⋊ C₂₂|4|277/101|744|
|12, 3|**605**|786|[657](results/interconnects/u_12_3.json)|C₇₃ ⋊ C₉|5|453/164|880|
|13, 3|**680**|856|[756](results/interconnects/u_13_3.json)|C₁₂₆ ⋊ C₆|4|2087/755|1,032|
|14, 3|**873**|**916**|[1,053](results/interconnects/u_14_3.json)|C₁₁₇ ⋊ C₉|5|1473/526|1,228|

At diameter three the orders 300, 420, 506, 657 and 756 came from the searches here. The [degree-nine generators](search/sg300.txt) act on two blocks of five points. For degrees 10 through 13, a generator \((j,y)\) takes \((i,x)\) to \((i+j,x+r^iy)\) with coordinate moduli \((b,m)\). The triples \((b,m,r)\) are \((6,70,9),(22,23,5),(9,73,8),(6,126,65)\).

The [diameter-three listing](https://web.mat.upc.edu/francesc.comellas/delta-d/desc_g/desc_g3.html#143) credits Rajiv for 1,053. The [diameter-four listing](https://web.mat.upc.edu/francesc.comellas/delta-d/desc_g/desc_g4.html) credits Comellas for 1,640 and Yugeswardeenoo for 2,485. These use \((i+j,r^jx+y)\), with triples \((9,117,16),(40,41,22),(35,71,2)\). The [diameter-five listing](https://web.mat.upc.edu/francesc.comellas/delta-d/desc_g/desc_g5.html) credits Conder for 648 and Rajiv for 1,518. The latter order was recovered independently on left cosets of the order-four subgroup generated by the projective matrix \((9,9,14,9)\) over the field of 23 elements.

For a right Cayley graph the arcs are \(x\to xs\), and every left translation preserves each generator label. For **right cosets** \(Hx\to Hy\) the condition \(yx^{-1}\in HSH\) is invariant under simultaneous **right** multiplication. Left multiplication applies to **left cosets** \(xH\to yH\) with \(x^{-1}y\in HSH\). Each double-coset union decomposes into blocks of size \(|H|\), so the degree is \(|HSH|/|H|\). The [coset audit](cosets/AUDIT.md) rules out any regular automorphism subgroup for both line digraphs and the order-1,518 graph. A nontrivial stabilizer in the displayed action alone would not suffice.

## Routing, cuts and spectral certificates

Every interconnect file stores ordered adjacency rows, transitive permutations, layers, the mean over distinct ordered pairs, and exact port totals. For Cayley cases it also stores the generating set `S`. Every vertex has exactly \(d\) incoming and \(d\) outgoing arcs, with no loops or repeated arcs. The checker verifies every arc under every supplied permutation, orbit size \(n\), and every product and translation for the Cayley cases. All-pairs BFS uses an integer bit set of destinations per source. After each synchronous union with neighbor rows, the checker counts the bits in every row. Including the cage, 2,411,860,424 distinct ordered source-destination pairs were checked. Girth counts opposite directed arcs as a cycle of length two. For undirected girth, delete the root and find the shortest path joining two different neighbors, adding two. Transitivity makes the rooted minimum global.

Route to each destination by the first shortest word found from 0 in stored port order. Translate the whole tree to each source by the first word reaching it in BFS on the supplied automorphisms. For a Cayley graph, a fixed step of one word uses each possible tail exactly once as the source varies. Hence the total uses of a generator divided by \(n\) give its load on **every** arc of that type. For cosets use the actual transported arcs. The table gives minimum and maximum load per oriented arc. Full ordered port totals are in `port_totals`.

Let \(L\) be the maximum load. A set of size \(s\le n/2\) sends \(s(n-s)\) routes outside, so it has at least \(s(n-s)/L\) outgoing arcs. In an undirected graph this counts crossing edges once. The column \(h\) is a lower bound for the crossing count divided by \(s\). A bisection has \(s=\lfloor n/2\rfloor\). For undirected graphs we also apply \((d-\lambda_2)s(n-s)/n\) from the centered indicator vector. The [line-digraph incidence proof](cosets/AUDIT.md) strengthens both line cuts. Only the 30-vertex bisection is claimed exact.

|Order|Arc loads|h ≥|Bisection|Distinct eigenvalues|Second index|Least index|
|---|---|---|---|---|---|---|
|660|2579 to 2628|55/438|≥ 42||||
|30|17 to 28|15/28|= 11||||
|168|197 to 251|84/251|≥ 29||||
|432|669 to 747|24/83|≥ 63||||
|2,184|4452 to 5101|1092/5101|≥ 234||||
|6,072|13955 to 16120|759/4030|≥ 572||||
|12,600|32162 to 36686|3150/18343|≥ 1082||||
|1,440|1532 to 2034|40/113|≥ 255||||
|44,640|78301 to 93658|11160/46829|≥ 5320||||
|350|97 to 148|175/148|≥ 280||||
|648|490 to 625|649/1024|≥ 206|74|3821|-4097|
|1,518|844 to 1407|247/256|≥ 733|67|4167|-4218|
|300|68 to 106|2187/1024|≥ 321|48|4841|-4971|
|1,640|517 to 865|4089/2048|≥ 1638|59|5126|-5285|
|420|96 to 146|2|≥ 420|52|6143|-6386|
|2,485|728 to 1205|2991901/1272320|≥ 2921|53|5425|-5625|
|506|100 to 159|6201/2048|≥ 767|34|5062|-6512|
|657|114 to 192|2150015/672768|≥ 1049|113|5752|-6145|
|756|114 to 230|7/2|≥ 1323|80|6143|-6836|
|1,053|163 to 278|1419211/359424|≥ 2077|181|6256|-7351|

Each spectral index \(j\) isolates its eigenvalue in \((j/1024,(j+1)/1024]\). For symmetric adjacency \(A\), the producer recovers a candidate monic polynomial \(p\) from closed-walk counts. The checker requires \(p(A)e_0=0\), which gives \(p(A)=0\) by transitivity. Horner evaluation also produces the numerator of the diagonal resolvent with denominator \(p\). Coprimality modulo a prime proves coprimality over the rationals because both polynomials are monic. Consequently \(p\) is minimal, with simple real roots. Successive derivatives form a Sturm chain by strict interlacing. Exact sign variations at each endpoint certify the indices. No numerical eigensolver enters the bounds.

## Cage upper bound and restricted obstructions

At \((20,7)\) the [House of Graphs entry](https://houseofgraphs.org/data/cages/k20_g7_n14232.s6) has order 14,232. The [witness](results/cages/regular_20_7.json) has 14,204 vertices and 142,040 edges. Starting from \(W(19)\), remove 40 coordinate points and the 144 grid lines in four crosses. The search uses 92 further deleted cells with independently chosen inversion matchings, up from 64 in the [published construction](https://zenodo.org/records/24695543). Join surviving lines cyclically within each row. Every radius-three ball has 7,621 vertices, excluding cycles of length at most six. A retained seven-cycle attains the girth.

The diameter is 6 and the mean is **347144625/100869706**. Vertices 0 and 200 have 6,392 and 6,581 vertices at distance four, respectively. This proves that this graph is not vertex-transitive; it does not exclude another vertex-transitive graph of the same order. It qualifies for the unrestricted cage comparison only. Routing by the least numbered neighbor one step closer gives loads 1,402 to 21,889. The [receipt](results/cages/quality_20_7.json) records all twenty port totals and the digest of all 284,080 oriented arc loads. The [proof and exact Sturm calculations](cages/AUDIT.md) give \(6.69760281<\lambda_2<6.69760282\) and \(-6.75108950<\lambda_{\min}<-6.75108949\). Thus edge expansion is at least **665119859/100000000** and every bisection cuts at least **47,237** edges.

* **OBSTRUCTION.** In the two-cross inversion family on \(W(11)\) with retained cycles within rows, exhaustive compatibility tests of 30,415 normalized row pairs bound further deletions by 37. The resulting order is at least 2,823, matching the table floor for that construction.
* **OBSTRUCTION.** For 29 specified first graph6 entries, all 3,279,855 deletions of one or two vertices fail when all surviving edges are fixed and deficits must be paired. The independent quick check covers 116,547 deletions on five of the inputs. The [full replay](cages/replay.py) covers the rest.
* **OBSTRUCTION.** The [voltage audit](lifts/AUDIT.md) rules out improvements to all nine general cubic cells by abelian or generalized dihedral regular covers of the complete graph on four vertices. Its dense-base search enumerates 64,806,721 orbit representatives for 10,573,005,240 normalized assignments. Another 1,849,314 small-deck assignments were tested without pruning.

The [grid audit](search/AUDIT.md) covers 378 table cells. Twenty cells close by Moore ceilings. The other 358 were sampled with 488,933 split-extension trials. Each of 324 candidates surviving the first split-ball test failed full bit-parallel coverage, including orders above seven billion. The separate [double-coset search](cosets/coverage.csv) scored 33,680,702 directed sets and 101,387,108 inverse-closed sets. The cage search also sampled 390,000 voltage lifts and 41,670,000 bi-Cayley assignments. These trial counts allow repetitions and give no general obstruction. No other strict cage reduction was certified.

## Formal and computational verification

[CayleySchreierInterconnects.lean](lean/CayleySchreierInterconnects.lean) compiled cleanly under Lean 4.37.1 with only `import Init`. No proof placeholders, added postulates or native decision procedure occur. The formal results cover the general theorems. The graph instances are independently checked by exact arithmetic.

|Lines|Result|
|---|---|
|52, 62|Left translations and Cayley transitivity|
|86 to 201|Change of representatives, canonical quotient, both translation conventions and transitivity|
|241, 328|Disjoint coset blocks, divisibility and the exact finite degree|
|557, 770 to 870|Trace equality by fraction-free elimination and a positive definite sum of Gram matrices|
|1033, 1091, 1111|Directed Moore bound and strictness when both parameters are at least two|

In the equality case, walk counting forces \(I+A+\cdots+A^D=J\) and constant row and column sums \(d\). Write \(C_i=nA^i-d^iJ\) and \(K=\sum_{i=0}^D A^i(A^i)^T\). The identity \(C_1K=KC_D^T\) and positivity of \(K\) force equal traces. Vanishing diagonal walk counts at lengths 1 and \(D\) then give \(d=d^D\), a contradiction.

The [independent verifier](verify_wave2_interconnects_exact.py) and [offline runner](run_r4_all.py) use only the standard library. The three isolated modes in [parity.sh](parity.sh) yielded byte-identical [receipts](R4.txt). Each rejected **244 of 244** mutations. The 20 interconnects each received eleven tests covering deletion, loops, repeats, nonbijections, intransitive actions, nonautomorphisms, inflated diameter, false girth, mean, load and cut. Ten additional tests altered annihilators. Fourteen cage tests altered structure, claims, symmetry, spectra and routing. No bare assertions are used.

```sh
sha256sum -c SHA256SUMS
python3 -I -B run_r4_all.py
python3 -I -O -B run_r4_all.py
python3 -I -B -W error run_r4_all.py
sh parity.sh
python3 -I -B search/check_grid.py
```

To rebuild the 20 interconnect files, run `python3 -I -B generate.py` from the project root. Run `python3 -I -B sources/index.py` to regenerate the comparison index. The [cage replay](cages/replay.py) rebuilds its graph and receipts in a temporary directory and checks them against the stored files.

Receipt SHA-256 is `6fa3d8777b6e4e3a1998fa4a81d0f468f4a2191d0a8d3b645a9b4f2a699614f4`. The [manifest](SHA256SUMS) covers the reports, proofs, sources, ledgers and every result file.

## Complete live baselines for the requested ranges

All retrievals below are on 29 December 2026 UTC. The [Wiki extracts](sources/tables.json) include response digests and the other displayed cells. The [additional sources](sources/additional.json) include the contemporary unrestricted comparisons.

The [requested undirected vertex-symmetric page](http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_Vertex_Symmetric_Graphs) returned 404 at 21:06:07. The [vertex-transitive page](http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_Vertex_Transitive_Graphs) returned 200 at 21:06:08 without a populated table. Neither supplies a numeric comparator. At 21:06:07 the [secure directed URL](https://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_Vertex_Symmetric_Digraphs) failed hostname validation. The HTTP response supplies the directed entries. Supplementary directed updates were retrieved at 21:06:06.

### [Vertex-symmetric digraphs](http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_Vertex_Symmetric_Digraphs) at 21:06:07 UTC

|d / D|2|3|4|5|6|7|8|9|10|
|---|---|---|---|---|---|---|---|---|---|
|2|6|10|20|27|72|144|171|336|504|
|3|12|27|60|165|333|1152|2041|5115|11568|
|4|20|60|168|720|1378|7200|14400|42309|172800|
|5|30|120|360|2520|5040|40320|86400|362880|1814405|
|6|42|210|840|6720|20160|181440|362880|3628800|11289600|
|7|56|336|1680|15120|60480|604800|1814400|19958400|50803200|
|8|72|504|3024|30240|151200|1663200|6692800|79833600|239500800|
|9|90|720|5040|55400|332640|3991680|19958400|259459200|1037836800|
|10|110|990|7920|95040|665280|8648640|58891840|716485750|3632428800|

### [General digraphs](http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_General_Digraphs) at 21:06:08 UTC

|d / D|2|3|4|5|6|7|8|9|10|
|---|---|---|---|---|---|---|---|---|---|
|2|6|12|25|50|100|200|400|800|1600|
|3|12|36|108|324|972|2916|8748|26244|78732|
|4|20|80|320|1280|5120|20480|81920|327680|1310720|
|5|30|150|750|3750|18750|93750|468750|2343750|11718750|
|6|42|252|1512|9072|54432|326592|1959552|11757312|70543872|
|7|56|392|2744|19208|134456|941192|6588344|46118408|322828856|
|8|72|576|4608|36864|294912|2359296|18874368|150994944|1207959552|
|9|90|810|7290|65610|590490|5314410|47829690|430467210|3874204890|
|10|110|1100|11000|110000|1100000|11000000|110000000|1100000000|11000000000|

### [Cayley graphs](http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_Cayley_Graphs) at 21:06:08 UTC

|d / D|2|3|4|5|6|7|8|9|10|
|---|---|---|---|---|---|---|---|---|---|
|3|8|14|24|60|72|168|300|506|882|
|4|13|30|84|216|513|1155|3080|7550|17604|
|5|18|60|210|546|1640|5500|16965|57840|187056|
|6|32|108|375|1395|5115|19383|76461|307845|1253615|
|7|36|168|672|2756|11988|52768|249660|1223050|6007230|
|8|48|253|1100|5060|23991|131137|734820|4243100|24897161|
|9|60|294|1550|8200|45612|279616|1686600|12123288|65866350|
|10|72|406|2286|13140|81235|583083|4293452|27997191|201038922|
|11|84|486|2860|19500|139446|1001268|7442328|72933102|500605110|
|12|96|605|3775|29470|229087|1999500|15924326|158158875|1225374192|
|13|112|680|4788|40260|347126|3322080|29927790|233660788|2129329324|
|14|128|873|6510|57837|530448|5600532|50128239|579328377|7041746081|

### [General graphs](http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_General_Graphs) at 21:06:08 UTC

|d / D|2|3|4|5|6|7|8|9|10|
|---|---|---|---|---|---|---|---|---|---|
|3|10|20|38|70|132|196|360|600|1250|
|4|15|41|98|364|740|1320|3243|7575|17703|
|5|24|72|212|624|2772|5516|17030|57840|187056|
|6|32|111|390|1404|7917|19383|76461|331387|1253615|
|7|50|168|672|2756|11988|52768|249660|1223050|6007230|
|8|57|253|1100|5060|39672|131137|734820|4243100|24897161|
|9|74|585|1550|8268|75893|279616|1697688|12123288|65866350|
|10|91|650|2286|13140|134690|583083|4293452|27997191|201038922|
|11|104|715|3200|19500|156864|1001268|7442328|72933102|600380000|
|12|133|786|4680|29470|359772|1999500|15924326|158158875|1506252500|
|13|162|856|6560|40260|531440|3322080|29927790|249155760|3077200700|
|14|183|916|8200|57837|816294|6200460|55913932|600123780|7041746081|

### [House of Graphs](https://houseofgraphs.org/meta-directory/cages) at 21:06:41 UTC

The [data bundle](https://houseofgraphs.org/assets/index-C6OSk8-R.js) was retrieved at 21:06:48 UTC. Bold denotes a minimum according to the source. A dot denotes an empty entry. The [snapshot](results/cages/table.json) includes each listed graph link.

|d / g|5|6|7|8|9|10|11|12|
|---|---|---|---|---|---|---|---|---|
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
