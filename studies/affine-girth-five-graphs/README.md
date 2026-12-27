# Dense graphs of girth five on 186 to 220 vertices

At 200 vertices, a graph with **1,226 edges** improves the previous lower bound of 1,208. This study gives graph theorists the edge lists and proofs for 35 graphs whose shortest cycle has length five.

For every order from 186 through 210, the graph has more edges than the largest explicit count found in the [sources checked](sources.json) on 27 December 2026. The remaining ten graphs improve on a deletion construction. The maximum possible edge counts remain open.

## Direct comparisons

The Turán number $\mathrm{ex}(n,\{C_3,C_4\})$ is the largest number of edges in a simple graph on $n$ vertices with no triangle or four-cycle. Each linked graph proves a lower bound. The previous column takes the largest direct count across the papers, public graph files and catalogues in [the comparison data](baselines.json).

| Vertices | Previous | Source | Edges | Gain |
| ---: | ---: | :--- | ---: | ---: |
| 186 | 1,088 | Goedgebeur et al. | [1,089](graphs/186.edges) | +1 |
| 187 | 1,095 | Pullagurla | [1,098](graphs/187.edges) | +3 |
| 188 | 1,102 | Pullagurla | [1,107](graphs/188.edges) | +5 |
| 189 | 1,108 | Pullagurla | [1,117](graphs/189.edges) | +9 |
| 190 | 1,115 | Pullagurla | [1,127](graphs/190.edges) | +12 |
| 191 | 1,122 | Pullagurla | [1,136](graphs/191.edges) | +14 |
| 192 | 1,130 | Pullagurla | [1,146](graphs/192.edges) | +16 |
| 193 | 1,138 | Bong | [1,155](graphs/193.edges) | +17 |
| 194 | 1,148 | Bong | [1,165](graphs/194.edges) | +17 |
| 195 | 1,158 | Bong | [1,175](graphs/195.edges) | +17 |
| 196 | 1,168 | Bong | [1,186](graphs/196.edges) | +18 |
| 197 | 1,178 | Bong | [1,195](graphs/197.edges) | +17 |
| 198 | 1,188 | Bong | [1,205](graphs/198.edges) | +17 |
| 199 | 1,198 | Bong | [1,215](graphs/199.edges) | +17 |
| 200 | 1,208 | Bong | [1,226](graphs/200.edges) | +18 |
| 201 | 1,218 | Bong | [1,235](graphs/201.edges) | +17 |
| 202 | 1,228 | Bong | [1,246](graphs/202.edges) | +18 |
| 203 | 1,238 | Bong | [1,257](graphs/203.edges) | +19 |
| 204 | 1,248 | Bong | [1,267](graphs/204.edges) | +19 |
| 205 | 1,258 | Bong | [1,278](graphs/205.edges) | +20 |
| 206 | 1,268 | Bong | [1,289](graphs/206.edges) | +21 |
| 207 | 1,278 | Bong | [1,299](graphs/207.edges) | +21 |
| 208 | 1,288 | Bong | [1,309](graphs/208.edges) | +21 |
| 209 | 1,298 | Bong | [1,319](graphs/209.edges) | +21 |
| 210 | 1,271 | Pullagurla | [1,330](graphs/210.edges) | +59 |

**At 210 vertices**, the direct comparison uses the 1,271 edges in Pullagurla’s archive. Adding a leaf to the 209-vertex graph reported by Bong already gives 1,299. The gain over that consequence is **31 edges**.

Bong’s table attributes some lower bounds to an unpublished manuscript. Goedgebeur and coauthors explain why they left those values out of their comparison. This study keeps the higher published numbers even where the corresponding edge lists could not be checked.

## Orders without a direct comparison

No explicit table entries surfaced for 211 through 220. The ceiling below applies only to graphs obtained by deleting vertices from a 13-regular graph of order 226 and girth five. Each witness exceeds that ceiling. These ten rows do not count toward the 25 direct improvements.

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
