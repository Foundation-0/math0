# Dense graphs of girth five on 186 to 220 vertices

This study gives edge lists and proofs for 35 graphs whose shortest cycle has length five. Across orders 186–210, 16 exceed, 6 tie and 3 fall short of the best checked comparator after including the published AlphaEvolve graphs and derived examples. These are comparator-specific results, not worldwide records. Maximum possible edge counts remain open.

## Checked comparisons

The Turán number $\mathrm{ex}(n,\{C_3,C_4\})$ is the largest number of edges in a simple graph on $n$ vertices with neither triangles nor four-cycles. Each linked graph proves a lower bound. The comparison takes the largest of direct published counts, archived adjacent-order tests, valid derived AlphaEvolve graphs, and Bong attachment bounds where available; see [comparison data](baselines.json).

| Vertices | Checked comparator | Source | Edges | Difference |
| ---: | ---: | :--- | ---: | ---: |
| 186 | 1,088 | direct | [1,089](graphs/186.edges) | +1 |
| 187 | 1,095 | direct | [1,098](graphs/187.edges) | +3 |
| 188 | 1,104 | AlphaEvolve delete | [1,107](graphs/188.edges) | +3 |
| 189 | 1,114 | AlphaEvolve delete | [1,117](graphs/189.edges) | +3 |
| 190 | 1,124 | AlphaEvolve delete | [1,127](graphs/190.edges) | +3 |
| 191 | 1,134 | AlphaEvolve delete | [1,136](graphs/191.edges) | +2 |
| 192 | 1,144 | AlphaEvolve delete | [1,146](graphs/192.edges) | +2 |
| 193 | 1,154 | AlphaEvolve delete | [1,155](graphs/193.edges) | +1 |
| 194 | 1,164 | AlphaEvolve delete | [1,165](graphs/194.edges) | +1 |
| 195 | 1,175 | AlphaEvolve delete | [1,175](graphs/195.edges) | +0 |
| 196 | 1,185 | AlphaEvolve delete | [1,186](graphs/196.edges) | +1 |
| 197 | 1,195 | direct | [1,195](graphs/197.edges) | +0 |
| 198 | 1,205 | AlphaEvolve extend | [1,205](graphs/198.edges) | +0 |
| 199 | 1,215 | AlphaEvolve delete | [1,215](graphs/199.edges) | +0 |
| 200 | 1,226 | AlphaEvolve delete | [1,226](graphs/200.edges) | +0 |
| 201 | 1,236 | AlphaEvolve delete | [1,235](graphs/201.edges) | -1 |
| 202 | 1,247 | AlphaEvolve delete | [1,246](graphs/202.edges) | -1 |
| 203 | 1,257 | direct | [1,257](graphs/203.edges) | +0 |
| 204 | 1,268 | AlphaEvolve extend | [1,267](graphs/204.edges) | -1 |
| 205 | 1,274 | AlphaEvolve extend | [1,278](graphs/205.edges) | +4 |
| 206 | 1,282 | AlphaEvolve extend | [1,289](graphs/206.edges) | +7 |
| 207 | 1,286 | AlphaEvolve extend | [1,299](graphs/207.edges) | +13 |
| 208 | 1,293 | AlphaEvolve extend | [1,309](graphs/208.edges) | +16 |
| 209 | 1,302 | AlphaEvolve extend | [1,319](graphs/209.edges) | +17 |
| 210 | 1,311 | AlphaEvolve extend | [1,330](graphs/210.edges) | +19 |

The [pinned AlphaEvolve notebook](https://github.com/google-deepmind/alphaevolve/blob/c42694909d50f92cb01c2d50916f022b1c7e74d1/maths/extremal_girth_5/verification.ipynb) is the same baseline source used by the sibling [girth-five-graphs study](../girth-five-graphs/data/sources.json). Notebook SHA-256 was verified; its 197-vertex and 203-vertex examples have 1,195 and 1,257 edges, respectively. [Derived witnesses](ae_comparisons.json) replay 100 deterministic seeds of greedy vertex deletion and distance-separated extension from both source examples. This is a bounded baseline search, not an exhaustive optimization.

Bong’s table attributes some lower bounds to an unpublished manuscript. Goedgebeur and coauthors explain why they left those values out of their comparison. This study keeps the higher published numbers even where the corresponding edge lists could not be checked.

## Orders without a direct comparison

No explicit table entries surfaced for 211 through 220. The ceiling below applies only to graphs obtained by deleting vertices from a 13-regular graph of order 226 and girth five. Each witness exceeds that ceiling. These ten rows are kept separate from the comparisons above; AlphaEvolve extension counts for them are also recorded in baselines.json.

| Vertices | Deletion ceiling | Edges | Excess |
| ---: | ---: | ---: | ---: |
| 211 | 1,300 | [1,341](graphs/211.edges) | +41 |
| 212 | 1,310 | [1,352](graphs/212.edges) | +42 |
| 213 | 1,321 | [1,361](graphs/213.edges) | +40 |
| 214 | 1,331 | [1,370](graphs/214.edges) | +39 |
| 215 | 1,342 | [1,381](graphs/215.edges) | +39 |
| 216 | 1,354 | [1,392](graphs/216.edges) | +38 |
| 217 | 1,364 | [1,403](graphs/217.edges) | +39 |
| 218 | 1,375 | [1,413](graphs/218.edges) | +38 |
| 219 | 1,386 | [1,424](graphs/219.edges) | +38 |
| 220 | 1,397 | [1,434](graphs/220.edges) | +37 |

## Construction and evidence

The [construction note](WHY_PEEL.md) explains how to remove points and lines while keeping many incidences. At order 200 the surviving incidences supply 959 edges. The choice of edges inside the groups supplies another 267.

The [formal proof](lean/Girth.lean) checks each graph’s order, size, simplicity and exact girth. Three separate programs agree on all 44,042 edges and the counts of five-cycles. Each run rejected all 280 damaged files. The [verification guide](VERIFY.md) gives the commands and explains the tests.

The comparisons cover the public material listed here. An earlier example or another consequence of a general construction could still improve the previous column. The study makes no claim about cages or the separate problems that allow triangles or forbid five-cycles.
