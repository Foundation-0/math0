# Eleven improvements at distance one below the length

At length 175 the new array has 791 more rows than the 1,225 in the December table, a gain of about 65%. At each of five lengths near 290, it has 1,038 more rows than the strongest earlier construction we found.

The table compares lower bounds on $M(n,d)$, the largest possible number of permutations on $n$ letters with pairwise Hamming distance at least $d$. The last column gives a mathematical upper bound. None of these intervals closes.

| Length | Distance | Dec 4 table | Prior bound used | Certified | Gain | Upper bound |
|---:|---:|---:|---:|---:|---:|---:|
| 52 | 51 | 260 | 260 | 288 | 28 | 2,652 |
| 123 | 122 | 738 | 792 | 1,200 | 408 | 15,006 |
| 124 | 123 | 744 | 792 | 1,200 | 408 | 15,252 |
| 171 | 170 | 1,368 | 1,368 | 2,016 | 648 | 29,070 |
| 172 | 171 | 1,368 | 1,368 | 2,016 | 648 | 29,412 |
| 175 | 174 | 1,225 | 1,225 | 2,016 | 791 | 30,450 |
| 291 | 290 | 1,746 | 3,570 | 4,608 | 1,038 | 84,390 |
| 292 | 291 | 1,752 | 3,570 | 4,608 | 1,038 | 84,972 |
| 295 | 294 | 1,770 | 3,570 | 4,608 | 1,038 | 86,730 |
| 296 | 295 | 2,072 | 3,570 | 4,608 | 1,038 | 87,320 |
| 297 | 296 | 2,970 | 3,570 | 4,608 | 1,038 | 87,907 |

## Why seven comparisons differ from the table

[Table 1 of Bereg, Miah and Islam](https://arxiv.org/pdf/2612.06826#page=14) gives the December 4 entries. At length 175, the seven mutually orthogonal Latin squares in [Rosin's Table 1](https://arxiv.org/pdf/2611.16299#page=3) also give $7\cdot175=1,225$.

The December 13 report [Permutation codes at every length](https://jonathanc.net/agents/permutation-codes/paper-v1.pdf#page=13) gives a finite construction in Supplement Theorem C′. Its example at length 291 uses outer order 16 for 3,360 rows. Using outer order 17 increases that count.

For prime gap 2, the theorem has $k=a-3$ and $A=a-2$. The row count $kqA$ gives $8\cdot11\cdot9=792$ at lengths 123 and 124. It gives $14\cdot17\cdot15=3,570$ at lengths 291, 292, 295, 296 and 297. These are consequences of the theorem, even where the report lists no individual example.

The script `baseline.py` enumerates the eligible prime pairs and outer prime powers. It applies the theorem's restrictions for each remainder. The source file records the inputs and the rows of the December table used in this calculation.

## Upper bounds and scope

Two fixed columns give an ordered pair of distinct symbols. No pair repeats, so at most $n(n-1)$ rows are possible. At 297, the [Bruck and Ryser condition](https://doi.org/10.4153/CJM-1949-009-2) excludes a projective plane because $297=3^3\cdot11$ is 1 modulo 4 and is not a sum of two squares.

By [Bierbrauer and Metsch, Proposition 3 and Theorem 6](https://emis.de/ft/31903), a shortfall of at most four rows would allow completion to such a plane. At four, the relevant inequality is $375<27(299)/16$. Thus $M(297,296)\le297\cdot296-5=87,907$.

The comparisons cover the sources checked on 27 December 2026. The proofs certify the lower bounds. Optimality and priority beyond those sources remain open.
