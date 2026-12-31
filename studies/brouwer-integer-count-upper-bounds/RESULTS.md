# Upper bounds by cell

Each line records one upper bound. The lower column reports the construction size listed on 27 December 2026. The table column gives the upper endpoint that day. In the proof column, D uses one projection size, N links two successive sizes and S shortens a code by one coordinate. The [formal statements](lean/Records.lean) use the namespace `Bounds`.

## Binary constant weight

All entries refer to [Brouwer’s binary constant weight table](https://aeb.win.tue.nl/codes/Andw.html). The arguments require no linearity. Priority beyond the sources checked remains open.

| n | d | w | Lower | Table | Proved | Decrease | Proof | Theorem |
|---:|---:|---:|---:|---:|---:|---:|:---:|:---|
| 20 | 6 | 9 | 832 | 1,363 | 1,359 | 4 | N | `A_20_6_9` |
| 20 | 6 | 10 | 944 | 1,420 | 1,419 | 1 | N | `A_20_6_10` |
| 21 | 6 | 9 | 1,186 | 2,328 | 2,314 | 14 | D | `A_21_6_9` |
| 22 | 6 | 9 | 1,829 | 3,736 | 3,733 | 3 | D | `A_22_6_9` |
| 24 | 6 | 11 | 5,376 | 14,682 | 14,677 | 5 | N | `A_24_6_11` |
| 24 | 6 | 12 | 5,716 | 15,906 | 15,901 | 5 | D | `A_24_6_12` |
| 24 | 10 | 10 | 78 | 170 | 169 | 1 | N | `A_24_10_10` |
| 25 | 6 | 11 | 8,847 | 24,630 | 24,586 | 44 | N | `A_25_6_11` |
| 25 | 6 | 12 | 9,915 | 30,587 | 30,510 | 77 | N | `A_25_6_12` |
| 25 | 10 | 9 | 75 | 157 | 154 | 3 | N | `A_25_10_9` |
| 25 | 10 | 10 | 101 | 262 | 261 | 1 | D | `A_25_10_10` |
| 26 | 6 | 11 | 13,926 | 42,017 | 41,446 | 571 | N | `A_26_6_11` |
| 26 | 6 | 13 | 16,378 | 61,174 | 61,016 | 158 | N | `A_26_6_13` |
| 27 | 6 | 11 | 19,344 | 66,078 | 65,756 | 322 | D | `A_27_6_11` |
| 28 | 6 | 11 | 29,484 | 104,230 | 102,987 | 1,243 | N | `A_28_6_11` |
| 28 | 10 | 13 | 756 | 2,438 | 2,435 | 3 | N | `A_28_10_13` |
| 29 | 12 | 10 | 70 | 126 | 125 | 1 | N | `A_29_12_10` |
| 29 | 12 | 11 | 88 | 197 | 196 | 1 | D | `A_29_12_11` |
| 29 | 12 | 12 | 129 | 298 | 297 | 1 | N | `A_29_12_12` |
| 30 | 12 | 10 | 101 | 159 | 155 | 4 | N | `A_30_12_10` |
| 30 | 12 | 11 | 120 | 268 | 266 | 2 | N | `A_30_12_11` |
| 30 | 12 | 12 | 190 | 492 | 490 | 2 | S | `A_30_12_12` |
| 31 | 12 | 10 | 109 | 197 | 194 | 3 | D | `A_31_12_10` |
| 31 | 12 | 11 | 186 | 380 | 379 | 1 | D | `A_31_12_11` |
| 31 | 14 | 14 | 75 | 167 | 165 | 2 | N | `A_31_14_14` |
| 31 | 14 | 15 | 80 | 183 | 182 | 1 | D | `A_31_14_15` |
| 32 | 12 | 10 | 123 | 245 | 240 | 5 | N | `A_32_12_10` |
| 32 | 12 | 11 | 217 | 573 | 564 | 9 | S | `A_32_12_11` |
| 32 | 12 | 14 | 900 | 2,140 | 2,139 | 1 | N | `A_32_12_14` |
| 32 | 12 | 15 | 646 | 2,511 | 2,509 | 2 | D | `A_32_12_15` |
| 32 | 12 | 16 | 1,144 | 2,652 | 2,651 | 1 | D | `A_32_12_16` |
| 32 | 14 | 13 | 72 | 183 | 181 | 2 | N | `A_32_14_13` |

## Unrestricted codes

The four comparisons use the [binary](https://aeb.win.tue.nl/codes/binary-1.html), [ternary](https://aeb.win.tue.nl/codes/ternary-1.html), [quaternary](https://aeb.win.tue.nl/codes/quaternary-1.html) and [quinary](https://aeb.win.tue.nl/codes/5ary-1.html) tables. The earlier column gives a result found in the literature check. A smaller upper bound is stronger.

| q | n | d | Lower | Table | Proved | Earlier | Source | Proof | Theorem |
|---:|---:|---:|---:|---:|---:|---:|:---|:---:|:---|
| 2 | 18 | 4 | 6,144 | 6,551 | 6,550 | 6,543 | Tseng and Yu | D | `Q2_18_4` |
| 2 | 19 | 4 | 12,288 | 13,102 | 13,100 | 13,081 | Tseng and Yu | S | `Q2_19_4` |
| 3 | 9 | 3 | 729 | 937 | 924 | 922 | Vander Galien | D | `Q3_9_3` |
| 3 | 10 | 3 | 2,187 | 2,808 | 2,772 | 2,755 | Vander Galien | S | `Q3_10_3` |
| 3 | 11 | 3 | 6,561 | 7,029 | 7,004 | 7,003 | Vander Galien | D | `Q3_11_3` |
| 3 | 12 | 5 | 756 | 1,557 | 1,549 | 1,542 | KΛRMA | D | `Q3_12_5` |
| 3 | 14 | 3 | 118,098 | 153,527 | 153,434 | 153,433 | Vander Galien | D | `Q3_14_3` |
| 3 | 14 | 8 | 123 | 237 | 235 | 234 | Vander Galien | D | `Q3_14_8` |
| 3 | 15 | 3 | 354,294 | 434,815 | 434,719 | 434,718 | Vander Galien | D | `Q3_15_3` |
| 3 | 16 | 5 | 24,057 | 77,217 | 77,198 | 77,067 | KΛRMA | D | `Q3_16_5` |
| 3 | 16 | 9 | 243 | 451 | 449 | 448 | Vander Galien | D | `Q3_16_9` |
| 4 | 6 | 3 | 164 | 176 | 173 | 172 | Vander Galien | D | `Q4_6_3` |
| 4 | 7 | 3 | 512 | 596 | 587 | 586 | Vander Galien | D | `Q4_7_3` |
| 4 | 8 | 3 | 2,048 | 2,340 | 2,254 | 2,252 | Vander Galien | D | `Q4_8_3` |
| 4 | 8 | 4 | 352 | 596 | 587 | 583 | Vander Galien | D | `Q4_8_4` |
| 4 | 9 | 3 | 8,192 | 9,344 | 9,016 | 8,970 | Vander Galien | S | `Q4_9_3` |
| 4 | 9 | 4 | 1,152 | 2,314 | 2,254 | 2,240 | KΛRMA | D | `Q4_9_4` |
| 4 | 10 | 3 | 24,576 | 30,427 | 30,262 | 30,261 | Vander Galien | D | `Q4_10_3` |
| 4 | 11 | 3 | 77,056 | 109,226 | 108,516 | 108,516 | Vander Galien | D | `Q4_11_3` |
| 4 | 11 | 4 | 16,384 | 30,427 | 30,262 | 30,261 | Vander Galien | D | `Q4_11_4` |
| 4 | 11 | 5 | 4,096 | 6,241 | 6,225 | 6,225 | Vander Galien | D | `Q4_11_5` |
| 4 | 12 | 3 | 262,144 | 419,430 | 416,591 | 416,590 | Vander Galien | D | `Q4_12_3` |
| 4 | 12 | 4 | 65,536 | 109,226 | 108,516 | 108,516 | Vander Galien | D | `Q4_12_4` |
| 4 | 12 | 5 | 8,192 | 20,852 | 20,784 | 20,784 | Vander Galien | D | `Q4_12_5` |
| 4 | 12 | 8 | 145 | 240 | 235 | 235 | Vander Galien | D | `Q4_12_8` |
| 5 | 7 | 3 | 1,601 | 2,291 | 2,242 | 2,239 | Vander Galien | D | `Q5_7_3` |
| 5 | 8 | 3 | 7,985 | 9,672 | 9,596 | 9,595 | Vander Galien | D | `Q5_8_3` |
| 5 | 8 | 4 | 1,225 | 2,291 | 2,242 | 2,240 | Vander Galien | D | `Q5_8_4` |
| 5 | 9 | 3 | 31,040 | 44,642 | 43,598 | 43,596 | Vander Galien | D | `Q5_9_3` |
| 5 | 9 | 4 | 4,500 | 9,672 | 9,596 | 9,591 | Vander Galien | D | `Q5_9_4` |
| 5 | 10 | 3 | 125,000 | 217,013 | 210,100 | 210,079 | Vander Galien | D | `Q5_10_3` |
| 5 | 10 | 4 | 18,750 | 44,642 | 43,598 | 43,556 | Vander Galien | D | `Q5_10_4` |
| 5 | 11 | 3 | 468,750 | 1,085,053 | 1,050,500 | 1,050,395 | Vander Galien | S | `Q5_11_3` |
| 5 | 11 | 4 | 78,125 | 217,013 | 210,100 | 210,000 | Vander Galien | D | `Q5_11_4` |
| 5 | 11 | 5 | 15,625 | 44,379 | 43,598 | 43,399 | Vander Galien | D | `Q5_11_5` |

## Literature checks

[Tseng and Yu, Table I](https://arxiv.org/abs/2612.18146v2) gives both binary comparisons. [Vander Galien’s collection](https://doi.org/10.5281/zenodo.25506338) includes the version 1.0 and 1.1 tables. The other comparisons come from the results file in the [KΛRMA release](https://doi.org/10.5281/zenodo.25627414). These figures serve as prior references. The proofs do not depend on their certificates.

[Hashimoto](https://doi.org/10.5281/zenodo.24912280) reports intermediate bounds including 1,556 at (3,12,5) and 2,311 at (4,9,4), in the order (q,n,d). The [three word method](https://ir.cwi.nl/pub/13374/13374D.pdf) of Gijswijt, Schrijver and Tanaka and the [quadruple method](https://arxiv.org/abs/1602.02531) of Litjens, Polak and Schrijver explain several earlier nonbinary entries.

For constant weight, [Kang, Kim and Toan](https://arxiv.org/abs/1108.5104) give 66,078 and 104,230 at lengths 27 and 28 for distance six and weight eleven. [Polak](https://arxiv.org/abs/1703.05171) gives 2,328 at (21,6,9), 573 at (32,12,11) and 492 at (30,12,12). [Chang](https://arxiv.org/abs/2611.00173) treats (19,6,8), outside this list.

The source notes distinguish Smith, Hughes and Perkins from Montemanni and Smith. Their longer tables and the construction updates by Östergård concern different ranges or lower endpoints. The [propagation rules of Chee, Xing and Yeo](https://arxiv.org/abs/1008.1610) concern constructions. Results on ternary constant composition by Chee, Ge and Ling address a different constraint.

The [source register](evidence/sources.json) gives response times and digests. The [cell register](evidence/results.json) joins each result to its baseline, table address and theorem. No search of the literature guarantees priority.
