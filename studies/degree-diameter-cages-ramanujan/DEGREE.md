# Degree and diameter evidence

## Directed vertex-transitive lower bounds

On 2026-12-29 I compared the [Combinatorics Wiki vertex-symmetric table](http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_Vertex_Symmetric_Digraphs) with [Quantavane's recent improvements](https://quantavane.com/achievements/vertex-symmetric-digraphs/), the [public results list](https://quantavane.com/results/), [Loz and Širáň](https://web.mat.upc.edu/francesc.comellas/delta-d/papers/ajc_v41_p063.pdf), targeted web searches for these orders, and Zenodo searches for [vertex-symmetric digraphs](https://zenodo.org/api/records?q=%22vertex-symmetric%20digraphs%22&size=15) and [Cayley digraphs](https://zenodo.org/api/records?q=%22Cayley%20digraphs%22&size=15). I found three strict improvements in this class. The labels refer to the strongest public comparisons located. Independent priority and optimality remain open.

|Tag|Out-degree, diameter|Wiki|Prior including updates|Here|Gain|Directed girth|Distance layers from each vertex|Mean over distinct ordered pairs|
|---|---|---:|---:|---:|---:|---:|---|---:|
|N1|3, 4|60|60|72|12|3|1, 3, 9, 25, 34|232/71|
|N1|3, 6|333|336|360|24|5|1, 3, 9, 27, 78, 150, 92|1716/359|
|N1|4, 3|60|60|72|12|2|1, 4, 15, 52|190/71|

All three are **Cayley digraphs**. The last row with girth 2 permits opposite arcs as in the table. In the displayed order their generating sets are

* `(5 6 7), (2 3)(4 6 7 5), (1 2 3)(4 6 7)`
* `(4 5 6 7 8), (2 3)(4 5)(6 7 8), (1 2 3)(4 6 7 5 8)`
* `(3 5)(4 6), (2 4 6)(3 5), (1 2 3 6)(4 5), (1 4 5 2 3 6)`

Start at the identity, multiply on the right and compose in reading order. A finite permutation monoid containing the identity is a group because each generator has finite order. Generator BFS in `degree.py:84` closes each subgroup and labels every element. For each edge from x to xs, left translation by h gives the edge from hx to (hx)s. The verifier checks all translation permutations for bijectivity and checks edge preservation on a generating set. It checks a regular subgroup of automorphisms, with no claim about the full automorphism group. Files are `results/degree_diameter/vt_directed_{3_4,3_6,4_3}.json`. Directed adjacency is generally nonsymmetric, so the undirected Ramanujan test does not apply.

## Other live comparisons

The [general digraph table](http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_General_Digraphs) has larger orders in all three cells. Each unrestricted target below has an **N0** Kautz graph, in `kautz_d_D.json` with numerical d and D. Shift a proper word of length D on d+1 letters by appending any symbol different from its last. This gives (d+1)d^(D−1) vertices. See `degree.py:118`.

|Out-degree|Diameters|Unrestricted order verified|Prior vertex-symmetric order|
|---|---|---|---|
|3|4, 5, 6|108, 324, 972|60, 168, 336|
|4|3, 4|80, 320|60, 168|
|5|3|150|120|

The [Comellas table](https://web.mat.upc.edu/francesc.comellas/delta-d/table_degree_diameter.html) covers d up to 16. For d above 16 see the [general Wiki](http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_General_Graphs) and [Leaps in Bounds](https://leapsinbounds.org/families/degree-diameter/). Bold means **N0**, recomputed in this module. Other numbers are reference orders, including cells addressed separately in the main report. Each row goes by increasing d.

|D|Degrees|General orders|
|---|---|---|
|2|10–20|**91**, **108**, 133, **162**, 183, **190**, **216**, 274, 307, 338, 381|
|3|6–16|**126**, **184**, **262**, **585**, **650**, **744**, **880**, **1032**, 1228, 1899, 2304|
|4|4–10|**104**, **252**, **441**, 718, **1100**, 1838, 2708|
|5|3–6|**70**, **364**, **660**, 1518|
|6|3–6|**132**, **760**, 2860, 8112|

The reference data change quickly. For example, the [diameter-four detail page](https://web.mat.upc.edu/francesc.comellas/delta-d/desc_g/desc_g4.html#74) served 702 at degree 7 while the main table served 718. I retained the larger comparison. The [undirected VT page](http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_Vertex_Transitive_Graphs) supplied no populated table. The [Cayley table](http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_Cayley_Graphs) gives 1100 at (8,4), also attained here using [Loz's four voltages](https://web.mat.upc.edu/francesc.comellas/delta-d/desc_g/desc_g4.html#84) and their inverses. Some other Cayley entries are stale, including degrees 18–20 at diameter 2, where [Özdemir](https://zenodo.org/records/23685374) gives 210, 240 and 264. I make no improvement claim for undirected graphs.

* `degree.py:170` constructs Loz's graph on pairs with product (x,y)(u,v) = (x+u mod 20, y·2^u+v mod 55). It checks the action and inverse closure. `degree.py:182` implements the McKay–Miller–Širáň graph over the nine-element field with t² = −1. The other 20 bold entries use published data. Each JSON includes the file URL, original data hash and encoding, with sources in `degree_src/upc/`. See `degree.py:38,206` and the Comellas descriptions, including [Yugeswardeenoo's 126](https://zenodo.org/records/24064364) and [744](https://zenodo.org/records/25387114).
* The [bipartite table](http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_Bipartite_Graphs) gives 80 and 190 at degrees 7 and 11 with diameter 3. [The published argument](https://arxiv.org/abs/1203.3588) establishes optimality at 7. The two **N0** files `haar_7_3.json` and `haar_11_3.json` use six or ten nonidentity voltages plus the identity in a two-vertex base. The groups have orders 40 and 95. For each side the length-two voltages exhaust the group, checked in `degree.py:144`. The order-190 witness also has a regular dihedral action. These computations give no independent proof of optimality.
* The bipartite search targets (7,4) and (6,5) used thresholds 346 and 684. Elsewhere the [more recent Haar constructions](https://quantavane.com/achievements/degree-diameter/) and [2304-vertex deposit](https://zenodo.org/records/25768242) supersede the Wiki at (7,5), (8,5), (9,5), yielding at least 1152, 2304, 2544.

## Search and reproducibility

The main directed search scored **2,287,064,426** generator tuples after symmetry filters, counted in `degree_src/search/coverage.csv:2–15`. Counts are trials, including early pruning and overlapping groups across target cells. `degree_src/smallgroups.g` exported the right regular generators of nonabelian groups using GAP 4.14.0 and SmallGrp 1.5.4. `degree_src/action.h` completes the multiplication table. `triples.c` minimizes the number outside the forward ball at the identity, pruning when even disjoint last-step neighborhoods cannot beat the incumbent. `quartets.c` also uses reversal and per-group trial caps. The metacyclic pilot in `directed.c` did not improve the public orders.

The two-vertex search `degree_src/haar.c` uses tabu tenure 8–23 and samples 32 replacements per step. For D=5, the score counts missing elements of (SS⁻¹)² and (S⁻¹S)². The order-351 group with SmallGroups index 5 reached two missing elements in total, so the 702-vertex attempt failed. For D=4, SS⁻¹S still missed eight elements on group (180,21). `degree_src/difference.c` used 500000 steps per cyclic order for D=3 at d=13,15,16 on orders 138–145, 188–195 and 198–205. The least numbers of missing inverse pairs were 3, 6, 4. Failed searches do not imply obstructions.

Replay the successful selections with no GAP installation or network needed.

```sh
export CUDA_VISIBLE_DEVICES=""
sh degree_src/search/replay.sh | cmp - degree_src/search/hits.txt
python -I -B -W error degree.py
```

The C search returns positive hits in GAP numbering. `degree.py:270` independently closes the regular actions, rechecks the C and Python all-pairs distances of **all** positive nonabelian hits, and matches the top directed witnesses edge for edge after BFS relabelling. For (3,6) the two order-360 hits have girths 5 and 6. I selected the former for the lower mean distance, 1716/359 versus 1718/359. Other same-cell hits do not count as additional records. The full verifier checks the selected witnesses without running the search. The optional network helper `degree_src/show_tables.py` prints the live Wiki and Comellas tables.
