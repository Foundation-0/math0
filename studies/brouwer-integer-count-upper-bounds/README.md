# Integer counts in bounds for error correcting codes

This study proves 67 upper bounds below the entries in [Brouwer’s tables](https://aeb.win.tue.nl/codes/) fetched on 27 December 2026. Of these, 32 concern binary codes of constant weight. The largest decrease in that group takes the bound for $A(28,6,11)$ from 104,230 to **102,987**.

For the other 35 cells, earlier work already gives 30 stronger bounds and five equal ones. The [results by cell](RESULTS.md) distinguish those comparisons from the gains over the tables. Priority beyond the sources checked remains open.

| Family | Cells improved | Example | Table | Proved |
|:---|---:|:---|---:|---:|
| Binary, constant weight | 32 | $A(30,12,10)$ | 159 | 155 |
| Binary, unrestricted | 2 | $A_2(18,4)$ | 6,551 | 6,550 |
| Ternary | 9 | $A_3(9,3)$ | 937 | 924 |
| Quaternary | 14 | $A_4(8,3)$ | 2,340 | 2,254 |
| Quinary | 10 | $A_5(10,3)$ | 217,013 | 210,100 |

## Why the counts matter

A code is a set of words. The distance between two words counts the positions where their symbols differ. The number $A_q(n,d)$ is the largest possible size of a code on $q$ symbols with length $n$ and distance at least $d$. For $A(n,d,w)$ each word is binary and has exactly $w$ ones.

Consider 156 words of length 30 and weight ten. Each pair of positions lies in some whole number of supports, where the support of a word is the set of positions carrying ones. Each word counted at a pair contributes to eight triples through that pair. This ties the counts for pairs to those for triples.

The [worked example](WHY_PEEL.md) gives a distribution of intersections that passes separate tests for pairs and triples. It fails the joint test. Combining the joint inequality with two inequalities of Delsarte rules out 156 words at distance twelve. Deleting words preserves the distance condition, so 155 is an upper bound.

## Scope and checks

The scan tested 658 open entries with numerical upper bounds. It yielded 42 proofs using one projection size, 19 linking successive sizes and six by shortening. The results concern upper bounds only. They leave a gap above the recorded constructions in every cell.

The [proofs](lean/Records.lean) use only the initial library. The [replay guide](REPLAY.md) covers the exact search, the two independent arithmetic checks and the [kernel audit](evidence/lean.log). The [baseline data](evidence/baselines.json) record the retrieved intervals. A second retrieval matched all five tables byte for byte.
