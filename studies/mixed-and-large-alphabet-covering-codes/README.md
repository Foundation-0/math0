# Lower bounds for 64 covering codes

A covering code is a set of words such that every word differs from a centre in at most $R$ positions. We prove that 64 entries in Kéri’s tables require more centres than the listed lower bounds. Both arguments allow arbitrary codes.

Of the 64 improvements, 53 concern words with $t$ ternary and $b$ binary positions. The other 11 concern words of length $n$ over a single alphabet of size $q$. Write $K(t,b,R)$ and $K_q(n,R)$ for the respective minimum numbers of centres.

| Minimum | Kéri | Earlier formula or paper | Proved |
| --- | ---: | ---: | ---: |
| $K(11,1,2)$ | 1,436 | 1,436 | 1,441 |
| $K(12,2,2)$ | 6,253 | 6,671 | 6,689 |
| $K(13,1,2)$ | 8,713 | 9,008 | 9,020 |
| $K(13,1,3)$ | 1,076 | 1,174 | 1,186 |
| $K_9(10,5)$ | 481 | 481 | 493 |
| $K_{13}(8,4)$ | 684 | 684 | 706 |
| $K_{16}(8,4)$ | 1,507 | 1,507 | 1,554 |

## Mixed alphabets

A word covered twice has neighbours that cannot be covered just once on the boundary of a ball. If one of its covering centres differs from it in $R$ positions, of which $i$ are ternary, at least $R+i$ neighbours are excluded. This lets us weight each part of the boundary according to $i$.

We evaluated [van Lint and van Wee’s Theorem 5](https://pure.tue.nl/ws/files/1995874/353803.pdf#page=113) on all 260 open intervals in the [mixed table](https://old.sztaki.hu/~keri/codes/mixed_tables.pdf). For 30 of the 53 selected entries the formula already improves the table. Each [mixed result](data/mixed.tsv) exceeds both comparisons.

## Uniform alphabets

Fix a prefix and count how many further matches each centre needs. A centre needing one match can be avoided by deleting one symbol in each remaining position. When three positions remain, the pairs of symbols covered by centres needing two matches can overlap. Counting that overlap gives an inequality that can be applied with four, five or six positions free.

The [uniform results](data/uniform.tsv) improve eleven entries marked $m$ in the [large alphabet table](https://old.sztaki.hu/~keri/codes/6-21_tables.pdf). The old values match [Haas, Halupczok and Schlage-Puchta, Tables 5 to 14](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v16i1r133/pdf/). [Marosi’s Table 2](https://arxiv.org/pdf/2608.19872) does not raise them.

## Scope and verification

The [source register](evidence/sources.json) records the checks made on 27 December 2026. The [published intervals](evidence/baselines.json) retain the upper endpoints as printed. The results concern lower bounds only. They establish neither exact minima nor global priority.

[Leaps in Bounds](https://leapsinbounds.org/families/covering-code/) covers uniform alphabets of sizes two to five. All 64 results lie outside that range. The [scope check](evidence/scope.json) records the exclusion of 116 previously studied uniform cases.

The [proofs](PROOFS.md) explain the inequalities and the [integer weights](data/tree.tsv). The [analysis](WHY_PEEL.md) identifies where each count loses information. The [formal proof](lean/Covering.lean) uses only the initial library. The six general theorems and all 64 instances have no axiom dependencies.

[Reproduction instructions](REPRODUCE.md) cover the two independent arithmetic checks, the comparison with the source tables and the fresh proof replay.
