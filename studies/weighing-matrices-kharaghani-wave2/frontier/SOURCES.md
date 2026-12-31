# Weighing matrix comparison

All retrievals were on 2026-12-29 UTC. The [weight lists](comparison.csv) cover multiples of four from 104 through 200, and the three larger target orders 216, 232 and 248. Each row includes weight zero. The complement of baseline_gaps in 0 through n is the initial coverage. The column excluded records additional removals before selecting N1 or unrated witnesses. Its subset padded gives the parameters removed in the final padding step. The [residual list](residual.csv) subtracts the verified generators and has one row per remaining search candidate. It makes no claim of an exhaustive literature review. Membership in remaining_weights is a literature and construction screen, with no implication of nonexistence.

## Retrieved data

[Perreault, §8 and Table 3](https://library.arithmoi.org/library/explorations/weighing-matrices-160/read/9/) gives counts. The [source revision](https://github.com/mik-tf/weighing-matrices-160/tree/bf611c29a57fb34a79fbf40717e1a2ff5754daf3) supplies the [lower inventory](https://github.com/mik-tf/weighing-matrices-160/blob/bf611c29a57fb34a79fbf40717e1a2ff5754daf3/data/gs-witnesses-148-176.txt), [upper inventory](https://github.com/mik-tf/weighing-matrices-160/blob/bf611c29a57fb34a79fbf40717e1a2ff5754daf3/data/gs-witnesses-frontier-164-196.txt) and [coverage rules](https://github.com/mik-tf/weighing-matrices-160/blob/bf611c29a57fb34a79fbf40717e1a2ff5754daf3/code/frontier_table.py). Applying these rules to the projected records gives 1,243 classical cells, 307 further four-block witnesses and 280 missing cells. The paper covers all smaller multiples of four through 160. The 168, 176 and 192 rows also have empty complements.

[public.txt](public.txt) contains the parameter projections from the two inventories, [verified coverage at revision d7cc25df7b7867a0bfd763926e13b434b6616fa8](https://github.com/cgaravitoq/weighing-matrices-swarm/blob/d7cc25df7b7867a0bfd763926e13b434b6616fa8/results/112-200/coverage.csv) and green entries of the [Atlas](https://cargo.wlu.ca/AWM/LengthByWeight.html). The latter two give no additional cells among the 280. [Mind37](https://mind37.com/combinatorics/weighing) gives 15 missing weights at 184 in its [snapshot](https://mind37.com/computational-worlds/results/weighing.json) dated 2026-12-01 18:32 UTC−07. Its frontier data give only counts for that order. They cannot certify an individual weight. [fetch.py](fetch.py) includes exact source URLs, revisions and SHA-256 digests for all eight machine-readable inputs. Running it online rechecks those digests and the projection. [table.py](table.py) recomputes the offline comparison.

## Later inventories

* The [order-196 inventory](https://github.com/nakanoh/weighing-matrix-196/tree/2dc21fa5594733cb9567514b307171510196a387) covers that order and 19 additional weights at 180. The [order-200 inventory](https://github.com/nakanoh/weighing-matrix-200/tree/e67fecd16c13613e62ac5ff55c922ad751d3c6ba) covers all 201 weights.
* [Lyle's classification](https://github.com/waydelyle/weighing-matrices-order-180/blob/499e173c62e99017129baccd0a43702bf91bc7e0/README.md#summary-of-order-180-classification) calls 167, 168, 173, 175, 176 and 177 open. It also sets aside 148, 160 and 164 for potential doubling. These three are excluded from N1. We supply all nine directly. The padding argument below also removes 168 and 176 from N1. The remaining 172 cells comprise 97 classical, eight from Perreault, 19 from the order-196 inventory, 42 further explicit quadruples, weight 92 and five elementary products in that classification. In particular the eight weights marked conditional there have explicit quadruples. Their conditional status pertains to the comparison with doubling.
* At 184 we removed the four previously constructed weights 95, 127, 143 and 159. Weight 111 follows from the product of W(4,3) with W(46,37) in the [1999 review, p. 19 of the file](https://documents.uow.edu.au/~jennie/WEB/WEB99/2circ-Wn.pdf#page=19). The skew tests below remove 27 others, leaving seven. No nontrivial direct sum or tensor can account for the 13 N1 parameters at 180 and 184. Each weight exceeds half its order. The finite factor check in table.py even allows every factor weight at orders divisible by four. It requires two squares at orders congruent to two modulo four and a square at odd orders. At odd order d every two rows must share a zero by parity, so the number z of zeros in each row satisfies z(z−1) ≥ d−1 by counting from one row. This last refinement is unnecessary for the 13.

## Deductions from published constructions

For a skew weighing matrix S of weight k, the matrix I + H₂ ⊗ S has weight 2k+1, with H₂ the symmetric two-by-two Hadamard matrix. Its diagonal is disjoint from the tensor and its cross terms cancel. A design of type (1,k) gives S after normalizing the first variable to the identity. The [1997 survey](https://documents.uow.edu.au/~jennie/WEBPDF/1997_05.pdf#page=8) supplies the following rules, always requiring k to be a sum of three integer squares. See also the [three-square necessity theorem](https://onlinelibrary.wiley.com/doi/10.1155/2016/2162849).

| Target order | Source | Range at half order | Exceptions |
|---|---|---|---|
| 184 | Lemma 20 | k ≤ 91 | 61,77,78,82,85,86,89 |
| 216 | Lemma 24 | k ≤ 107 | 61,77,78,82,85,86,89,91,93,94,97,98,99,100,101,102,106 |
| 232,248 | Theorem 15(viii) | k ≤ 99 | 61,77,78,82,85,86,89,90,91,93,94,97,98,99 |

The [1999 review, Table 6](https://documents.uow.edu.au/~jennie/WEB/WEB99/2circ-Wn.pdf#page=18) removes 160 at order 164 and 104,125,128,130,160 at order 188. It also supplies 125 at 216,232,248 and 80 at 90. From W(94,89) we get 178 by ordinary doubling and 180 by zero-diagonal doubling. For the latter, permute columns so a perfect matching of zeros is on the diagonal. This exists by regularity. For X in that form use block rows (I+X,I−X) and (I−Xᵀ,−I−Xᵀ). The [2012 paper, Remark 3](https://documents.uow.edu.au/~jennie/WEB/WEB12/2012_02.pdf#page=3) includes W(94,89), W(54,37), W(58,41) and W(58,53). The [Handbook updates, Table 2.86](https://site.uvm.edu/jdinitz/?page_id=404) also give W(54,41).

For each of the larger target orders n = 216,232,248, W(n/2,k) is available for every k by Perreault. Its direct sum with itself gives all k ≤ n/2, and its tensor with H₂ gives all even weights. Weight n−1 follows from the skew-Hadamard coverage below 276 cited in [Table 3's rules](https://library.arithmoi.org/library/explorations/weighing-matrices-160/read/9/). These deductions define the baseline called derived. The following further products are excluded from the search selection. Each factor is specified by (order, weight).

| Order | Weights | Factors in the same order |
|---:|---|---|
|216|111,123,159|(4,3) times (54,37), (54,41), (54,53) respectively|
|216|143,187|(12,11) times (18,13), (18,17)|
|216|155,165,175|(6,5) times (36,31), (36,33), (36,35)|
|232|123,159|(4,3) times (58,41), (58,53)|
|248|175,183|(8,7) times (31,25), and (4,3) times (62,61)|

The factors W(18,17), W(54,53) and W(62,61) are Paley conference matrices. For (18,13) see Table 6, and for (31,25) see [the circulant catalog](https://dmgordon.org/circulant-weighing-matrices/) or the 1999 review on p. 19.

## Further exclusions by padding

These deductions use the [base sequences of Koukouvinos](https://documents.uow.edu.au/~jennie/SEQUENCES/baseseq.html), the [later constructions through 43](https://arxiv.org/pdf/2506.20296#page=6), and the padding rule in the [1997 survey, p. 96](https://documents.uow.edu.au/~jennie/WEBPDF/1997_05.pdf#page=6). The [input tables and proof](../padding/NOTES.md) include exact values and source locators. At 180 this settles 148, 164, 168 and 176 by length 37, 41, 42 and 44 T-sequences. Weight 160 is already known independently. Of the nine supplied order-180 matrices, four retain N1. At 164, 172 and 188 this step removes another 3, 1 and 46 cells respectively. At 232 it removes 165 and 171, and at 248 it removes 159, 165 and 171.

## Limits

No complete, weight-specific public frontier beyond 200 was located. The resulting 87 cells are therefore labeled unrated. The derived comparison is reproducible and deliberately incomplete. The remaining lists at 164,172,188 are also search candidates. Order closure combines the listed references and supplied certificates. The four prior order-184 witnesses are external inputs and are intentionally absent from the archive.
