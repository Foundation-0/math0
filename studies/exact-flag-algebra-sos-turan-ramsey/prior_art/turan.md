# Ordinary Turán comparators and construction data

Checked on 2026-12-29. [The per-order ledger](turan.csv) records all 164 lower bounds. A blank comparator means no directly comparable published entry or standard construction was pinned in this run. It makes no assertion of novelty or of an unresolved problem. All lower bounds are classified **N0**. There are 48 matches, one improvement over a particular construction explained below, and 115 rows without a numerical comparator. The [separate arguments at orders 37 and 56](../turan.md) concern upper bounds and are outside the graph verification.

## Cycle numbers

The principal data source **AM** is [Narjess Afzaly and Brendan McKay, *Extremal Graphs and Turan numbers*](https://users.cecs.anu.edu.au/~bdm/data/extremal.html), sections for a single forbidden four-cycle or six-cycle. We use the table's edge-count column, which distinguishes exact values from lower bounds. An incomplete list of extremizers is compatible with a known optimum. The [earlier 2016 thesis](https://openresearch-repository.anu.edu.au/bitstreams/19de85cc-5228-4f40-aa0f-910a6436b7c4/download), Appendix A.1, only reached exact four-cycle values through 39. The live table reaches 40.

| Forbidden | Exact range used | Subsequent AM lower bounds | Our results |
|---|---|---|---|
| \(C_4\) | 25–40 | 41–49 give 132, 137, 142, 148, 154, 157, 163, 168, 174 | Match all |
| \(C_6\) | 25–37 | 38–41 give 98, 101, 105, 108 | Match all |

[EventCompute, 50 vertices](https://eventcompute.com/en/challenges/c4-free-50/) reports 181 edges. Extending the AM data here independently reaches the same count. The site's earlier 179-edge target is superseded. At order 57, **polarity7** denotes the standard orthogonality graph on the 57 points of the projective plane over the field of order seven, with eight self-incidences removed, giving 224 edges. We also used the analogous planes over fields of orders five and eight and searched on pruned and extended copies. No record is claimed past the AM tables.

The problems in [Garnick, Kwong and Lazebnik (1993)](https://doi.org/10.1002/jgt.3190170511) forbid triangles as well as squares. [Abajo and Diánez (2010)](https://www.sciencedirect.com/science/article/pii/S0166218X10002659) impose girth conditions. [Damásdi, Héger and Szőnyi](https://real.mtak.hu/13977/1/DHSzFIN.pdf) study bipartite Zarankiewicz problems with specified part sizes. These are different finite optimization domains. Here all graphs may have triangles, and only the single indicated subgraph is forbidden.

## Complete bipartite forbidden graphs

* [Sam Mattheus (2016), §3.4.4, p. 63](https://sammattheus.wordpress.com/wp-content/uploads/2017/04/masterthesis-sam-mattheus1.pdf#page=70) gives the biplane parameters and the general upper bound 308 at order 56. The entry “≤ 307” depends on a polarity and does not give an attained lower bound. The explicit **Mattheus37** comparison at order 37 uses the table's 162 edges. Its upper entry is 166. Our construction joins distinct residues modulo 37 when their sum is a nonzero fourth power.
* The 304-edge order-56 witness comes from [Essert and Marangunić (2005), *Biplanes (56, 11, 2) with a fixed-point-free involutory automorphism*, p. 9](https://hrcak.srce.hr/file/936). The B20 orbit representatives in the [data file](turan_seeds.json) are hexadecimal row masks. Their point \(a_b\) has bit index \(2(a-1)+b\). Swapping consecutive bit positions recovers the partner row. A deterministic search for a symmetric row assignment finds trace eight. The [upper-bound argument](../turan.md) narrows the interval to 304–305 using direct matrix identities. Its comparison is to the cited bound, without a global priority claim.
* **quotient9** and **quotient11** denote evaluations of the standard finite-field quotient method of [Füredi, *New asymptotics for bipartite Turán numbers*](https://www.sciencedirect.com/science/article/pii/S0097316596900679). Our variant takes nonzero vectors of dimension two modulo simultaneous negation and pairs them when \(x_1 y_2+x_2 y_1=\pm1\). For odd \(q\), the order is \((q^2-1)/2\), degrees before removing self-incidences are \(q\), and there are \(q-1\) self-incidences. The resulting counts are 176 and 325. These are construction comparisons.
* For \(K_{3,3}\), see [Alon, Rónyai and Szabó, *Norm-graphs: variations and applications*](https://www.cs.tau.ac.il/~nogaa/PDFS/norm7.pdf) and [Mattheus, Construction 3.12 and Theorem 3.16](https://sammattheus.wordpress.com/wp-content/uploads/2017/04/masterthesis-sam-mattheus1.pdf#page=61). **norm48** takes 16 field elements each with three possible nonzero scalar coordinates from the subfield of order four. Join \((x,a),(y,b)\) when \((x+y)^5=ab\), for 360 edges. **norm51** adds three points at infinity, with adjacency to each finite class when \(ab=1\), reaching 408. A triangle deletion from that graph retains \(408-3\cdot16+3=363\) edges at 48 vertices. This explains why the ledger classifies the increase from 360 as a direct consequence of a known family. The 519-edge construction at order 65 is an unbenchmarked lower bound.

## Replay and provenance

The file [turan_seeds.json](turan_seeds.json) stores the B20 data above and selected sparse6 records from the linked AM files. Keys use the source filenames, including under `extra`. The main batch uses all AM four-cycle graphs for orders 40 to 49, the first six six-cycle graphs per order at 37 to 39 and all at 40 and 41. The extra batch uses the first available graphs for smaller orders. The C11 engine searches by deleting a few edges, choosing a pivot with a short tabu tenure, rebuilding its neighborhood via clique search where applicable, and testing all remaining candidate edges in randomized order. It occasionally accepts smaller graphs and periodically restarts from the best one. The second batch also tests pruned subgraphs and one-vertex unions. The two batches comprise 257 searches of 15,000 steps and 222 of 1,200 steps. A single CPU suffices.

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
out=$(mktemp -d)
gcc -O3 -std=c11 -march=native search/turan.c -o "$out/turan"
python -I -B search/turan_checks.py "$out/turan"
python -I -B search/turan.py "$out/turan" "$out/run"
for g in "$out"/run/*.json; do cmp "$g" "witnesses/${g##*/}" || exit 1; done
```

The 16 positive-count tests use complete graphs on 6, 9, 25 and 65 vertices and exact closed counts. The independent verifier at the project root performs the zero-copy checks on the final matrices.

Downloaded source SHA-256 digests follow. These identify the originals used for data extraction, which are unnecessary at replay time.

| Document | SHA-256 |
|---|---|
| [AM table](https://users.cecs.anu.edu.au/~bdm/data/extremal.html) | `be46a697f39688106c9719d661167cfb862704a7ec19e0b8ef1da0cba7731409` |
| [AM four-cycle archive](https://users.cecs.anu.edu.au/~bdm/data/extremal/c4_all.tar.gz) | `33949dfb39db6cdab417aca744a1ffc39ea3f36cdb78fcf2faddda644d67ea0a` |
| [AM six-cycle archive](https://users.cecs.anu.edu.au/~bdm/data/extremal/c6_all.tar.gz) | `35e1c335baff9e85f8856ff9324a69f487759d3029728f5406a3f3f58b6a3c89` |
| Essert and Marangunić PDF | `c0c9bc29efd47a22b69e493ecf20840b315de32f49045ce059333188353ca125` |
| Mattheus PDF | `81aaceb875c85556d7ddf08e2f6fe694594339c95fadd67100221c7e0f2476ad` |
| Afzaly PDF | `8b8f13e0efea14ad01b39fee42f6ccf7109bfc0ded69c59ea3661da51f24ea85` |
