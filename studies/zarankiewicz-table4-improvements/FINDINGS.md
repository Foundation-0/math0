# Comparison with published bounds

Two entries in [Davies, Gill and Horsley, Table 4, page 14](https://arxiv.org/pdf/2411.18842v2#page=14) improve by one. Three neighbouring constructions attain the printed upper bounds. The paper appeared in [Discrete Mathematics 349 (2026), 114924](https://doi.org/10.1016/j.disc.2025.114924).

The orientation matters. For each entry below, the forbidden rectangle has three rows and five columns. The value is the maximum number of ones. The minimum number forcing a rectangle is one greater.

| Rows | Columns | Exact optimum of the published linear program | Printed upper bound | Proved maximum | Decrease |
|---:|---:|---:|---:|---:|---:|
| 6 | 20 | 558/7 | 79 | **78** | 1 |
| 7 | 12 | 2162/35 | 61 | 61 | 0 |
| 7 | 13 | 2292/35 | 65 | 65 | 0 |
| 7 | 14 | 346/5 | 69 | **68** | 1 |
| 7 | 15 | 2552/35 | 72 | 72 | 0 |

The table gives upper bounds only. The lower bounds in this comparison come from the supplied matrices. The comparison establishes two decreases against that named source. It does not establish that all five entries were open or that the constructions first appeared here.

## What the previous inequalities imply

Roman's bound gives 80 and 70 at the two improved entries. Both are points where equality requires every column to have the same weight and every triple to meet its full allowance. The many-column formula of Čulík, recalled in Section 2 of Davies, Gill and Horsley, starts at 80 and 140 columns respectively. Both widths lie below those thresholds.

[Ankan Sadhu, Theorem B](https://arxiv.org/pdf/2608.07607v2#page=2) uses a positive deficiency from the design threshold. For six rows and 20 columns the threshold is 20, so the deficiency is zero. For seven rows and 14 columns the threshold is 35. The deficiency is 21 and both the point residue and slack vanish. Neither direct substitution gives the two values above.

With six rows and 14 columns the deficiency is 6, the point residue is 1 modulo 3 and the slack is zero. Theorem B gives at most 59 ones. Summing over the seven ways to delete a row gives $6E\le 7\cdot59$, hence $E\le68$. The 68 upper bound therefore follows from earlier work. The supplied construction attains it.

The same implication holds for every seven-row width $14+21q$ in the report. On six rows the threshold becomes $20+30q$ and the deficiency becomes $6+9q$. The point residue stays 1 and the slack stays zero. The resulting bound is $59+90q$ before summing the deletions.

## Why integer column counts alone fall short

The program in Section 4 uses counts of columns of each weight. At 6 × 20 it admits one column of weight three and 19 of weight four. At 7 × 14 it admits two of weight four, 11 of weight five and one of weight six. These integer counts reach 79 and 69. The pair and row restrictions in the [proof](REPORT.md) exclude the corresponding matrices.

The first checker evaluates every constraint of Theorem 1.2 using fractions and matches a feasible objective to a weighted sum of upper inequalities. The second clears denominators and tests integer counts at the printed floors. Both check how the bounds change when a complete set of columns is appended. The paper tabulates the base cases.

For every $q\ge0$, the optimum rises by $60q$ for six rows and $105q$ for seven. Each constraint has constant coefficients on each parity class of $q$. Its right side and the proposed column counts are affine there. The checkers test the starting slack and its change over two steps. The two one-edge gaps against this program persist throughout the corresponding families.

## Scope of the search

The search on 27 December 2026 covered both target shapes, their transposes with the exclusions reversed, and later papers citing the bound.

[Damásdi, Héger and Szőnyi](https://real.mtak.hu/13977/1/DHSzFIN.pdf) tabulate the two by two problem. The appendix tables of [Collins and coauthors](https://arxiv.org/pdf/1604.01257) and [Tan](https://arxiv.org/pdf/2203.02283) use equal forbidden dimensions.

[NumberDB's table notes](https://numberdb.org/T442) describe the same restriction. The [Leaps in Bounds table](https://leapsinbounds.org/families/zarankiewicz/) covers square matrices with square exclusions. Neither table settles the asymmetric cases. Guy's forcing convention also shifts the reported integer by one, as described in [the sequence notes](https://oeis.org/A001198).

No earlier explicit determination of the two target values surfaced in these checks. The strongest candidate for a new upper bound is the six-row result. Priority remains unverified. The formal proof certifies the mathematical equalities independently of that assessment.
