# Combinatorial layer certificates

Each JSON file in `results/planar` numbers vertices by data sites, then X rows, then Z rows, all from zero. Each layer records a cyclic list of neighboring vertices at every vertex. Empty lists count as isolated vertices. The undirected edges across layers form a partition. Following an edge and taking the previous neighbor at its endpoint permutes directed edges. Its orbits are boundary walks. Capping each walk by a disk gives a closed orientable surface for each connected component. A singleton receives one face by convention. The verifier checks Euler characteristic two **on each component**, which forces genus zero, then checks the sum $V-E+F=2c$. These are separate spherical embeddings. They specify no common geometry, wire lengths, or via costs.

**OBSTRUCTION for one layer.** A simple bipartite planar graph on $V\ge 3$ vertices satisfies $E\le 2V-4$ by Euler's formula and the minimum facial length four for a connected graph with at least three vertices. Separate components can first be joined by bridges, flipping their bipartitions as needed. Every full Tanner graph here violates that inequality. A certificate with two layers proves exact thickness two. Three layers certify only the interval $[2,3]$ here.

## OBSTRUCTION for translation-preserving bilayers at [[150,30,11]]

This proof concerns the order-15 translation advancing each block of 15 vertices by one. It rules out a bilayer whose edge partition and all cyclic neighbor orders respect that translation. It leaves unrestricted thickness open.

1. The quotient Tanner graph is simple bipartite with 18 vertices, 64 edges, ten data vertices of degrees six or seven, and eight check vertices. In the full graph same-type rows meet at most once and opposite-type rows meet at most twice. The independent verifier checks these premises and the translation. Each quotient edge lifts to a matching with a constant additive shift modulo 15.
2. A rotation that respects the translation descends to the quotient. For a connected component of a quotient layer with a nonempty edge set, let $v,e,f$ count vertices, edges and faces. Let $c$ count components above it in the lift, and $s_j$ be the sum of signed shifts on boundary $j$. Face $j$ lifts to $\gcd(15,s_j)$ walks because one traversal adds $s_j$ to the sheet index. Planarity upstairs requires
   $$
   0 < 2c/15 = v-e+f-\sum_{j=1}^f(1-\gcd(15,s_j)/15).
   $$
   The closed orientable quotient therefore has positive Euler characteristic, hence is planar. Isolates descend trivially.
3. Each quotient layer has at most $2\cdot 18-4=32$ edges. The total forces equality for both. Equality here implies connectedness, no leaves or bridges, and all facial boundaries simple four-cycles. Indeed, separate components could be joined, a leaf deleted, or the edge bound applied on both sides of a bridge, giving strict slack in every case. Since each nonzero shift contributes at least $2/3$ to the sum in step 2, each layer has at most two faces with nonzero shift.
4. Every zero-shift square lifts to squares, so its check vertices have opposite types. At a data orbit where one layer has odd degree, its cyclic list cannot alternate X and Z everywhere, forcing a nonzero-shift face. The remaining case has degrees two and four. If both corners in the degree-two layer had zero shift, lift the two faces incident to one copy of this degree-two vertex. Both squares would use the same two check neighbors. The intersection bound forces the same other data vertex on both. A four-cycle facial on both sides is a whole connected component, so the two quotient faces would exhaust a component of size four. This contradicts connectedness on 18 vertices.
5. Thus all ten data orbits demand at least one corner on a nonzero-shift face. The two layers together supply at most four such faces, or eight data corners. This is impossible.

## Layer sizes

Twelve Tanner graphs have exact thickness two. The last layer of the 150-site certificate contains just 42 edges. Its 270 vertices and 228 components give cycle rank $42-270+228=0$, and its maximum degree is two. The residual graph is a disjoint union of paths and isolated vertices. The first two layers accommodate 918 of 960 couplings (95.625%). This is an attainable split. Optimal residual size and unrestricted thickness remain open for that graph.

Each nonempty table entry gives edges, faces and components in that order. Face counts include isolated vertices.

| Code | Vertices | Layer 1 | Layer 2 | Layer 3 | Thickness |
|---|---:|---:|---:|---:|---:|
| [63-13-8](results/planar/63-13-8.json) | 113 | 134 / 23 / 1 | 133 / 24 / 2 | 129 / 20 / 2 | [2, 3] |
| [78-2-10](results/planar/78-2-10.json) | 156 | 195 / 41 / 1 | 195 / 41 / 1 |  | 2 |
| [79-17-7](results/planar/79-17-7.json) | 141 | 213 / 74 / 1 | 217 / 78 / 1 |  | 2 |
| [90-2-11](results/planar/90-2-11.json) | 180 | 225 / 47 / 1 | 225 / 47 / 1 |  | 2 |
| [113-10-9](results/planar/113-10-9.json) | 216 | 297 / 83 / 1 | 296 / 82 / 1 |  | 2 |
| [118-10-11](results/planar/118-10-11.json) | 226 | 245 / 27 / 4 | 244 / 24 / 3 | 246 / 24 / 2 | [2, 3] |
| [120-2-13](results/planar/120-2-13.json) | 240 | 280 / 44 / 2 | 320 / 84 / 2 |  | 2 |
| [122-6-9](results/planar/122-6-9.json) | 238 | 285 / 51 / 2 | 287 / 55 / 3 |  | 2 |
| [128-32-8](results/planar/128-32-8.json) | 224 | 336 / 116 / 2 | 336 / 128 / 8 |  | 2 |
| [132-2-14](results/planar/132-2-14.json) | 264 | 330 / 68 / 1 | 330 / 70 / 2 |  | 2 |
| [136-14-11](results/planar/136-14-11.json) | 258 | 283 / 33 / 4 | 281 / 29 / 3 | 282 / 30 / 3 | [2, 3] |
| [140-20-9](results/planar/140-20-9.json) | 260 | 370 / 112 / 1 | 350 / 94 / 2 |  | 2 |
| [144-12-12](results/planar/144-12-12.json) | 288 | 408 / 122 / 1 | 456 / 174 / 3 |  | 2 |
| [144-18-10](results/planar/144-18-10.json) | 272 | 360 / 90 / 1 | 408 / 140 / 2 |  | 2 |
| [150-30-11](results/planar/150-30-11.json) | 270 | 430 / 162 / 1 | 488 / 222 / 2 | 42 / 228 / 228 | [2, 3] |
| [160-32-10](results/planar/160-32-10.json) | 288 | 456 / 176 / 4 | 440 / 154 / 1 |  | 2 |

## Reproduction

Run `python3 -I -B make_planar.py` with a C++17 compiler. The first search in `planar_search.cpp` anneals cyclic orders and layer assignments. For cyclic instances each move acts on a full orbit of edges. The objective counts lifted face walks with a correction for the number of lifted components.

The 79-site and 150-site searches resume from two partial planar layers stored in `planar_seeds.json`. They were obtained by removing edges along noncontractible dual cycles from positive-genus trial embeddings. Each seed lists the two sets of cyclic dart orders and a pool of unused edges. Edge numbers follow the concatenated X and Z rows and their data indices in file order. Even dart $2i$ leaves the check of edge $i$ and odd dart $2i+1$ leaves its data vertex. The unrestricted search in `planar_route.cpp` inserts a pooled edge through adjacent faces and moves crossed edges back into the pool. It reduces the 79-site pool from three to zero and the 150-site pool from 47 to 42. No translation constraint applies to this stage.

The exported proof consists of expanded rotation systems. Its verification uses only integer arithmetic and requires neither search programs, starting data nor symmetry for the reported thickness bounds.
