# Exact interconnect, cage and expander records

**Three N1 lower bounds for vertex-transitive digraphs.** The 74 graph files include 71 N0 witnesses or benchmarks. The audit establishes 51 regular undirected spectra, 15 minimum bisections and 15 exact edge-expansion constants. Every graph has a checked balanced cut and an all-pairs hop histogram in [the results table](results/summary.csv). For 59 graphs the minimum bisection remains between the reported bounds.

## 1. Directed records and routing

The comparison date is 2026-12-29. The [vertex-symmetric Wiki](http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_Vertex_Symmetric_Digraphs) is historical. I used the larger of its entries and [Quantavane's published updates](https://quantavane.com/achievements/vertex-symmetric-digraphs/), including **336** in place of 333. N1 means strictly larger than the strongest public order located in this class. The results have no claim to optimality, independent priority or record-keeper acceptance.

|Tag|Out-degree, D|Prior → here|Unrestricted N0|Directed girth|Mean hops|Min crossing arcs|Load per generator|
|---|---|---|---|---|---|---|---|
|N1|3, 4|60 → **72**|108|3|232/71|**52**|81, 78, 73|
|N1|3, 6|336 → **360**|972|5|1716/359|166–232|619, 570, 527|
|N1|4, 3|60 → **72**|80|2|190/71|**68**|35, 51, 53, 51|

These are three different right Cayley digraphs. [DEGREE.md](DEGREE.md) lines 5–19 give the permutations, distance layers and sources. The C search scored 2,287,064,426 generator tuples across cells, including pruned trials (`degree_src/search/coverage.csv:2`). `degree.py:84` closes the permutation groups and verifies regular left translations. `degree.py:270` checks positive hits from the archived group actions. The [unrestricted directed records](http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_General_Digraphs) remain unchanged.

For one unit per distinct ordered pair, each arc of generator j has the displayed load. At x, route to y by the word indexed by x⁻¹y in `results/metrics/vt_directed_*.json`. All words use zero-based generator indices. `routing.py:7` replays every route. The total length equals the sum of all BFS distances, proving every route shortest. Directed cuts count both directions. In/out degrees coincide at each vertex, so the two directional totals agree. Hop counts and unit-capacity cuts are topology metrics. They do not model queues, cables or endpoint injection.

## 2. Live baselines and search scope

**N0.** Each number below is both a reference order and the order of a checked graph, with degrees or diameters increasing left to right. For the remaining general targets see `DEGREE.md:31–45`, including the full comparison grids and mismatched table versions. The [Comellas table](https://web.mat.upc.edu/francesc.comellas/delta-d/table_degree_diameter.html), [Leaps in Bounds](https://leapsinbounds.org/families/degree-diameter/) and [bipartite](http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_Bipartite_Graphs) and [Cayley tables](http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_Cayley_Graphs) informed these comparisons.

|Family|Parameters|Orders|
|---|---|---|
|General|D = 2, d = 10–20|91, 108, 133, 162, 183, 190, 216, 274, 307, 338, 381|
|General|D = 3, d = 6–13|126, 184, 262, 585, 650, 744, 880, 1032|
|General|D = 4, d = 4, 5, 6, 8|104, 252, 441, 1100|
|General|D = 5, d = 3–5 and D = 6, d = 3–4|70, 364, 660 and 132, 760|
|Bipartite|D = 3, d = 7, 11|80, 190|
|Cayley|D = 4, d = 8|1100|
|Kautz|d = 3, D = 4–6, then d = 4, D = 3–4, then d = 5, D = 3|108, 324, 972, 80, 320, 150|

[PolarFly](https://arxiv.org/abs/2208.01695) motivates the polarity graphs. For odd q the witnesses add a perfect matching on the absolute points after deleting loops. For q = 16 they add a second nucleus adjacent to the 17 absolute points, giving the [EFH–Brown order](https://guillermo.com.au/pdfs/NewLargeGraphs%28C%29.pdf) (`expanders.py:70,282`). [Slim Fly](https://arxiv.org/abs/1912.08968) uses the MMS construction. [SpectralFly's comparison with BundleFly](https://arxiv.org/abs/2104.11725) motivates the separate LPS benchmark. LPS diameter depends on the parameters.

**N0 cages.** All 27 orders below were reconstructed from [House of Graphs](https://houseofgraphs.org/meta-directory/cages). They are upper bounds on minimum order. The table identifies (7,6), (4,7), (4,8) and (4,12) as exact. The [2026 cage paper](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i3p48) predates several improvements. The 202 in the [Exoo–Jajcay survey](https://www.combinatorics.org/files/Surveys/ds16/ds16v3-2013.pdf) is a lower bound for (3,13).

|Girth|Degrees|Verified orders|
|---|---|---|
|5|8–16|80, 96, 124, 154, 203, 226, 280, 308, 336|
|6|7, 11, 13, 15, 16|90, 240, 336, 456, 496|
|7|4–9|67, 152, 288, 546, 755, 1104|
|8, 9, 10, 11, 12, 13|4, (4 and 5), 4, 4, 4, 3|80, (270 and 1056), 320, 712, 728, 272|

**N0 QC-LDPC.** At girths 8 and 10 the (3,4)-regular Tanner graphs have 36 and 148 variables. Exact stopping distances and binary minimum distances are respectively **6 and 14**. I used elementary absorbing sets as the trapping-set convention. Minimum (a,b) is (4,4) and (5,5), respectively, or (5,3) and (13,3) when 1 ≤ b ≤ 3. See [CAGES.md](CAGES.md) lines 26–37 for definitions, [source matrices](https://arxiv.org/pdf/1108.0840#page=10) and exhaustive search.

**OBSTRUCTION.** Exhaustion excludes degree-8 girth ≥ 5 Cayley graphs on split cyclic-by-cyclic groups below order 80. It also excludes reducing the supplied 728-vertex generalized hexagon below 712 at girth 11 by smoothing pairwise opposite centers while retaining other edges. See `CAGES.md:39–55` and `cages.py:141`. Bounded searches for other lifts, excisions and voltages found no strict cage or undirected improvement. Their failure gives no general nonexistence result.

## 3. Spectral and cut certificates

**N0 verification.** Of 51 exact spectra, 38 pass and 13 have strict violations. No first-in-literature claim is made for a Sturm calculation. The three directed entries use the **simple undirected projection**, merging opposite arcs. The projections at (3,4) and (3,6) pass. The projection at (4,3) has four eigenvalues strictly below the lower endpoint. Blank spectral cells in the CSV are untested. The following rows all have zero strict tail counts.

|Witness|n|d, D, g|Mean hops|Minimum cut or bounds|Edge expansion h or bounds|
|---|---:|---|---|---|---|
|Haar bipartite|80|7, 3, 4|184/79|80|2|
|MMS over F₉|162|13, 2, 3|309/161|369|41/9|
|MMS over F₁₃|338|19, 2, 3|655/337|1105|85/13|
|EFH–Brown|274|17, 2, 3|529/273|811–913|811/137–913/137|
|Loz metacyclic|1100|8, 4, 5|557/157|926–1100|463/275–2|
|LPS(5,13)|2184|6, 7, 8|10554/2183|956–1402|239/273–701/546|
|Morgenstern SL₂(F₄)|60|3, 5, 9|217/59|16|15/29|
|MSS lift of K₄,₄|16|4, 4, 4|32/15|8|1|
|128-sheet lift of K₁₀,₁₀|2560|10, 6, 4|16819/4265|2560|2|

**Construction.** `expanders.py:28,52` enumerates the [LPS quaternion generators](https://ma.huji.ac.il/~alexlub/PAPERS/Ramanujan%20complexes%20and%20high%20dimensional%20expanders.pdf) and [Morgenstern matrices](https://www.math.ias.edu/~avi/PUBLICATIONS/ViolaWi2018.pdf#page=12). For [MSS interlacing](https://arxiv.org/abs/1304.4132), switching fixes a spanning tree. The code enumerates all 512 residual signings and follows the child with smaller largest root of the conditional average, checking the matching-polynomial start and both child polynomials at each step (`expanders.py:175`). The lifted polynomial is x⁶(x²−16)(x²−4)⁴.

For the larger lift, edge ij adds a seven-bit voltage by XOR. Its low bit is one on two disjoint perfect matchings. The remaining bits are fixed by the explicit matrix `WALSH_7_VOLTAGE` in `expanders.py`, located by the `find_lift` seed search. Every binary character t gives a 10-by-10 matrix B with entries (−1) raised to the parity of t AND the voltage. The 128 mutually orthogonal character spaces exhaust the fibers. Each block contributes det(x²I−BBᵀ), computed by integer Newton identities. Exactly one nontrivial eigenvalue lies at **each** endpoint ±6. The low-bit cut crosses two links per vertex. Its size 2560 meets the spectral lower bound, also proving h = 2.

**Proof format.** `results/ramanujan_sturm/*.json` lists integer factors in ascending coefficient order with multiplicities. For ordinary adjacency, `spectra.py:149–189` compares their power sums with closed-walk counts through min(n,2r), where r is the degree of the product P without multiplicities. The n-moment case follows from Newton identities. Otherwise tr(P(A)²) = 0 forces P(A) = 0 by symmetry. The first r moments including order zero then determine multiplicities by Vandermonde uniqueness. Orbit reductions use verified permutations, Cayley translations or equality of the two Haar-side traces. Exact packed columns have width exceeding the bit index of every possible walk count.

`spectra.py:40–113,219–262` removes the simple +d and, for bipartite graphs, −d. Positive rescaling preserves the signed rational Sturm sequence. At ±√Q with Q = 4(d−1), signs of a+b√Q use integer squares and the operand signs. Variations at −∞, −√Q, √Q, +∞ yield both strict counts with multiplicity, correcting for the lower endpoint. Each sequence is regenerated and hashed as compact JSON, using hexadecimal strings above degree 99. Rational enclosures for λ₂, d−λ₂ and the nontrivial absolute radius use denominator at most 2²⁰. The [Ihara–Bass identity](https://drops.dagstuhl.de/storage/00lipics/lipics-vol093-fsttcs2017/LIPIcs.FSTTCS.2017.46/LIPIcs.FSTTCS.2017.46.pdf) gives χ_H(x) = (x²−1)^(m−n) xⁿ χ_A(x+(d−1)/x). Reversing at grade 2m gives the inverse zeta polynomial. Oriented triangle and square counts independently check traces through four (`spectra.py:191–216`).

**Cut convention.** Bisection fixes s = floor(n/2). Expansion minimizes c(S)/s for 1 ≤ s ≤ n/2. All cuts have explicit sides. `metrics.py:66` applies c ≥ (d−λ₂)s(n−s)/n to the tested regular graph or projection, plus parity where available. The routing bound counts prefix/suffix choices per oriented edge, at most L = Σ(j+1)bʲ for 0 ≤ j < D, with b = Δ−1 or maximum in/out degree for digraphs. Thus c ≥ s(n−s)/L, doubled for directed arcs. The heuristic in `cut_search.c` provides upper witnesses only.

For MMS q = 9,13,17 put b = (q−1)/2. On balanced signs the block-constant modes have eigenvalues b and b−q, with the latter on the layer contrast. The remaining spectrum is ≤ b−1 by the checked factors and quotient (`metrics.py:25`). If one layer sums to a, contrast norm squared is 2a²/q². For |a| ≤ q the squared norm off the blocks is at least 2(q²−a²)/q, by maximizing squared block sums at all but one extreme per layer. Hence the loss from b is at least 2q, also for |a| ≥ q by contrast alone. This yields c ≥ q(q²+1)/2. At q = 5, every entry of (A−2I)x is odd for balanced signs x. The spectrum {7,2,−3} gives 50 ≤ ‖(A−2I)x‖² = 5(4c−250), hence c ≥ 65.

For six harder graphs `bisect_proof.py:12–69` eliminates positive pivots of αI−M+τJ over the rationals. M is A or A+Aᵀ. On signs the form is nα−2m+4c+τ(n−2s)². Each scaled square uses integer square roots and subtracts one error unit per coefficient before squaring the nonnegative residual magnitude. The remaining prefix is rounded down with an extra unit per off-diagonal term. `bisect_proof.c:9` exhausts sign assignments under those lower bounds. For (4,8) any cut ≤34 leaves at least six of 40 points with no crossing edge. Three share a sign, forcing their neighbors. Verified automorphisms reduce all such triples to five cases (`bisect_proof.py:73`). Sizes below half are separately excluded when the spectral or routing bound is insufficient.

## 4. Moore obstruction and replay

**OBSTRUCTION.** Diameter-two equality implies A²+A=(d−1)I+J by the regularity and pair counts. On the complement of constants, the two possible eigenvalues are (−1±√(4d−3))/2. For d ≥ 2 the trace equation gives (4d−3)(a−b)² = d²(d−2)². Since 16d(d−2)+15=(4d−3)(4d−5), the discriminant divides 225. Degree 12 would require (a−b)² = 320. Only 2, 3, 7, 57 survive. Feasibility does not establish existence at 57. In particular N(d,2) ≤ d² for 10–20. See `results/moore_obstruction.json`.

`MooreBounds.lean` compiles under Lean 4.37.1 (`lake build` RC=0) and passes `leanchecker --fresh MooreBounds` (RC=0). It imports only Init and states 44 theorems (21 public, 23 private) with no `sorry`, `admit`, `axiom`, `native_decide` or `unsafe`. Lines 321–395 prove the distance-shell and three upper bounds. Lines 398–496 prove the odd and even cage bounds and the girth-five and girth-six specializations. Lines 562–614 prove the equality counts. Lines 658–703 derive the degree list given the integer multiplicity and squared trace equations. The spectral argument connecting those parts is mathematical prose here, outside the Lean proof.

From this directory, verification needs Python 3 and GCC with 128-bit integer support. `graph_core.py:54–156` compares every distance with `bfs.c:17–68`, using layer collisions in Python and non-tree edges in C. `verify_interconnects_cages_exact.py:67` exercises mutations. `run_r4.py:23` requires byte-identical transcripts for all three modes. The [R4 record](R4.txt) includes the common output.

```sh
export CUDA_VISIBLE_DEVICES=""
python -I -B -W error run_r4.py
sha256sum -c SHA256SUMS
```

To regenerate instead, run `degree.py`, `cages.py`, then `generate.py` with Python's `-I -B` flags. Only fresh polynomial generation uses python-flint 0.9.0. Stored symmetry generators from igraph 1.0.0 are independently checked. The manifest covers delivered sources, archived inputs, results, documentation and R4. It excludes itself and the pre-existing changing session log.
