# Exact extremal graph and Ramsey calculations

**29 December 2026.** The strongest finite conclusion here is
\[
 304\ \le\ \operatorname{ex}(56,K_{2,3})\ \le\ 305 .
\]
The lower endpoint is an exhaustively checked graph. The [upper-bound proof](turan.md) uses vertex degree deficiencies, codegrees and a spectral obstruction to completing a symmetric design. It rules out 306 edges and improves the general upper entry 308 in [Mattheus, §3.4.4, p. 63](https://sammattheus.wordpress.com/wp-content/uploads/2017/04/masterthesis-sam-mattheus1.pdf#page=70). It is a separate mathematical argument, outside the machine verifier. The table's conditional “≤307” concerns how many edges the polarity method might supply. A [second application](turan.md#a-second-application-at-order-37) gives \(162\le\operatorname{ex}(37,K_{2,3})\le164\), compared with 162–166 in that table. Neither global priority nor attainment of 305 is established here.

The [offline audit](R4.txt) checks **14 certificates**, **10 Ramsey colorings**, **164 Turán graphs** and **one weighted construction**. All three Python modes agreed byte for byte and each rejected 34 planted faults. [Replay script](search/replay.sh) gives the commands and data format.

## A. Exact density certificates

The order is the number of vertices used in the expansion. \(H\) counts unlabelled admissible hosts. Graph inducibility uses the probability of an induced copy on a uniform set, and \(M(K_t)\) counts either color. The table reports the locally proved inequality. Comparisons are to the [dated literature and tracker pins](prior_art/flags.md).

| Problem | Order | \(H\) | Exact local result | Numerical status |
|---|---:|---:|---|---|
| Tetrahedron | 5 | 23 | \(\pi\le859614326653/1500000000000\) | N0 |
| Tetrahedron | 6 | 964 | \(\pi\le56166560183/10^{11}\) | N0, below 0.561666 |
| \(K_4^{(3)-}\) | 6 | 106 | \(\pi\le372243787/1250000000\) | N0 |
| \(K_4^{(3)-}\) | 7 | 8,157 | \(\pi\le7378663803/25000000000\) | N0, improves our order six |
| \(F_5\) via cancellative hosts | 5 | 7 | \(\pi=2/9\) | N0, sharp |
| Tight \(C_5^{(3)}\) | 6 | 835 | \(\pi\le46828663633/10^{11}\) | N0 |
| \(M(K_3)\) | 3 | 4 | \(=1/4\) | N0, sharp |
| \(M(K_4)\) | 7 | 1,044 | \(\ge7354547556457/252000000000000\) | N0 |
| \(M(K_5)\) | 7 | 1,044 | \(\ge3524124013/2400000000000\) | N0 |
| Triangle-free \(C_5\) density | 5 | 14 | maximum \(24/625\) in the limit | N0, sharp |
| \(I(K_{1,3})\) | 4 | 11 | \(=1/2\) | N0, sharp |
| \(I(P_4)\) | 7 | 1,044 | \(\le5205405093389/25200000000000\) | N0 |
| \(I(C_5)\) | 7 | 1,044 | \(\le2423142927761/63000000000000\) | N0 |
| Directed triangle, oriented graphs | 5 | 317 | \(\delta^+/N<344359/10^6\) if triangle-free | N0 |

### What the coefficients prove

For an ordinary block \(b\) fix \(t\) ordered roots of labeled type \(\sigma_b\) and put \(k=(n-t)/2\). Choose the root injection and two ordered disjoint \(k\)-sets uniformly. Let \(T\) be the resulting type and \(i,j\) the two flags. Let \(X_b\) be the integer change of coordinates in the file, or the identity. Define
\[
 P_b(H)=\mathbb E\left[\mathbf1_{T=\sigma_b}
 (X_b^\top Q_bX_b)_{ij}\right],\qquad Q_b=L_bD_bL_b^\top .
\]
The expectation divides by \(n!/(k!)^2\), without conditioning on a type match. Each pivot of \(D_b\) is positive. With \(s=1\) for upper bounds and \(s=-1\) for multiplicity lower bounds, the checked equalities are
\[
 s(c-d_H)=\sum_bP_b(H)+\alpha_H,\qquad \alpha_H\ge0 .
\]
Here \(d_H\) is the edge fraction in a 3-graph or the indicated fraction of vertex sets in a graph. Averaging on uniform \(n\)-sets gives the flag identity. Given the roots, sampling the two tails independently instead changes each bounded expression by \(O(1/N)\). Its expectation is then a nonnegative quadratic form in the conditional flag probabilities. Taking the limit proves the inequality. The implication from a certificate to a bound suffices. Optimality of a finite SDP is never assumed.

For directed triangles, [the extra degree terms](search/ch.md) use 105 nonnegative multipliers and leave a strict margin \(12367344913/150000000000000000\). Sampling with replacement proves the finite statement, since cloning vertices preserves directed triangle-freeness.

### Sharp cases

* In an \(F_5\)-free 3-graph, if \(abc,abd,acd\) occur, every neighbor of the pair \(cd\) belongs to \(\{a,b\}\). Delete all edges containing a pair of original codegree at most two. This costs at most \(2\binom N2\) edges and eliminates every \(K_4^{(3)-}\). The [seven-host certificate](certificates/f5_5.json) has three scalar forms with coefficients \(1/18,3/2,3/2\), with slacks zero or \(1/10\). A balanced complete tripartite 3-graph attains the limiting value.
* A pentagon in a triangle-free graph has no chord. Clone each vertex into \(r\) independent twins. Each original pentagon yields \(r^5\) copies, so the asymptotic five-set inequality gives the finite count \(\#C_5(G)\le N^5(24/625)/120=(N/5)^5\). Balanced blow-ups of \(C_5\) give equality at multiples of five. The [local proof](certificates/pentagon_5.json) uses blocks of dimensions \(4,4,5,3\).
* Balanced complete bipartite graphs attain claw density \(1/2\) in the limit. Independent fair edge colors give expected triangle multiplicity \(1/4\).

### Search limits and comparison

[The projector](search/project.py) uses CSDP proposals, exact rational reconstruction on a reduced space for the sharp pentagon proof, or rounding with a diagonal correction and fraction-free elimination. It recomputes the extremum over all hosts after projection. Rank-deficient forms can be written on fewer coordinates with strictly positive pivots. The [seven-vertex search](search/seven.py) for \(K_4^{(3)-}\) decomposes three-root blocks under root permutations and restricts five-root tests to link incidences and counts. It used 25 rounds, ending with 443 selected constraints, then certified all 8,157. Earlier reduced tests using only one and three roots reached approximately \(1/3\). A separate factored least-squares trial stalled above the better cutting-plane result and was stopped.

The six-vertex tetrahedron result is \(0.56166560183\). [Jeong et al., Table 3](https://arxiv.org/pdf/2609.27495v2) report a slightly better six-vertex comparison with degree stationarity and a stronger seven-vertex bound. A full seven-vertex tetrahedron run has 1,295,600 hosts. The generator's single dense array of all ordered five-root placements would take over 52 GB, exceeding the machine's 31 GiB, so this run stopped at six for that problem. [Recent work on \(K_4^{(3)-}\)](https://hexagonmath.org/pdf/2612.00285v2) reports \(2/7\). For the tight five-cycle [the reported value](https://arxiv.org/pdf/2612.00820v1) is \(2\sqrt3-3\), which cannot equal a rational endpoint. The unrestricted graph \(C_5\) upper bound here still exceeds the known [\(1/26\)](https://arxiv.org/pdf/1411.4645v1). The two multiplicity lower bounds trail [the 89a](https://teorth.github.io/optimizationproblems/constants/89a.html) and [89b](https://teorth.github.io/optimizationproblems/constants/89b.html) benchmarks.

## B. Constructions and searches

**Weighted \(K_5\).** On the known 512-part signed refinement, the independent verifier reconstructs the complete degree-six expectation polynomial \(P\) from the matrix. Its exact evaluation at \(q=301369313392/976855355423\) beats the pinned rational evaluation at \(70438/228317\) by about \(9.914\cdot10^{-28}\). The [derivation and attribution](prior_art/weighted_k5.md) explain why \(M(K_5)\le P(q)\). This is a parameter refinement within an already optimized family.

**Ramsey.** [DS1.18 and later sources](prior_art/ramsey.md) give the comparison windows. Nine witnesses are recoded source matrices. The cyclic 29-vertex coloring was regenerated exhaustively. Its target \(R(3,3,4)=30\) was already solved.

| Parameters | Verified lower | Parameters | Verified lower |
|---|---:|---|---:|
| 3,10 | 40 | 4,6 | 36 |
| 3,11 | 47 | 4,7 | 49 |
| 3,12 | 53 | 4,8 | 59 |
| 5,5 | 43 | 5,6 | 59 |
| 3,3,4 | 30 | 3,3,3,3 | 51 |

The [C11 search](ramsey.md) tested 36 one-layer and 17 two-layer cases and ran 9,726,000 heuristic iterations. Its nearest misses included one triangle at order 51 for four colors, two monochromatic \(K_5\)'s at order 43 and three flaws at order 40 for \((3,10)\). Failed searches imply no general impossibility.

**Ordinary Turán numbers.** Each row below gives verified lower bounds, in edges. These are general simple graphs forbidding a single non-induced pattern. A bipartite host with prescribed part sizes or a girth restriction would change the comparison.

| \(n\) | \(C_4\) | \(C_6\) | \(K_{2,3}\) | \(K_{3,3}\) |
|---:|---:|---:|---:|---:|
| 41 | 132 | 108 | 180 | 274 |
| 50 | 181 | 136 | 249 | 392 |
| 56 | 217 | 155 | 304 | 442 |
| 65 | 266 | 183 | 357 | 519 |

The [ledger](prior_art/turan.csv) covers every \(25\le n\le65\). The [source notes](prior_art/turan.md) distinguish 48 matches, one improvement explained by deletion from a known norm graph, and 115 entries lacking a pinned like-for-like benchmark. In particular the [Afzaly–McKay](https://users.cecs.anu.edu.au/~bdm/data/extremal.html) comparisons through orders 49 and 41 for \(C_4,C_6\) are ties.

## Law-4 accounting and audit boundary

* **N1, certificate artifacts only.** The independently generated rational matrices, bases and slacks for the projected pentagon proof and the reduced seven-vertex \(K_4^{(3)-}\) proof are fresh computational outputs. Their numerical results are N0. No historical priority is assigned to the method or bounds.
* **N1, narrow numerical comparison only.** The weighted \(K_5\) rational evaluation is strictly smaller than the identified rational benchmark. It gives no improvement over the continuous minimum already available from the same polynomial.
* **N0.** No Ramsey or ordinary Turán lower-bound record is claimed. All remaining density comparisons are ties or weaker results. The separate upper proofs at orders 37 and 56 are compared with a specific table and left outside the machine-certified N1 count.

[The verifier](verify_flag_turan_exact.py) grows admissible hosts by one vertex at a time and enumerates full relabeling orbits, independently of the generator's edge augmentation. It rebuilds rooted products and sums rational rank-one terms to check 211 blocks, 6,622 positive pivots and 14,614 host rows across the proofs. For Ramsey it partitions cliques by a selected vertex. For \(C_4,K_{2,3},K_{3,3}\) it counts common-neighbor choices. For \(C_6\) it chooses alternating triples and counts distinct intermediates by inclusion-exclusion. It checks the biplane's trace and pair intersections as well. All proof arithmetic uses integers and fractions. All searches were CPU-only, with at most six concurrent CPU threads and no Lean execution.
