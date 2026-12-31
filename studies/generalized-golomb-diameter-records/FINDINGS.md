# Upper bounds for twelve generalised Golomb rulers

Let $G(g,n)$ be the least diameter of an integer set with $n$ marks and at most $g$ pairs at each positive distance. For every row below, the listed marks prove $G(g,n) \le D$. In a one-based interval of size $N=D+1$, they give a set of size at least $n$ under the same difference constraint.

## Comparison by parameter

The 2021 column comes from Tables 6 and 7 of [Martos Ojeda, Daza Urbano and Trujillo Solarte](https://doi.org/10.1109/ACCESS.2021.3075877). The modular column is a separate computation with the method in [Gupta, Section 7](https://math.colgate.edu/~integers/aa151/aa151.pdf). The saving is the decrease from the 2021 diameter. The last column counts unordered pairs of marks.

| g | n | 2021 | Modular | D | N | Saving | Pairs |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 20 | 162 | 156 | 148 | 149 | 14 | 190 |
| 2 | 21 | 174 | 174 | 166 | 167 | 8 | 210 |
| 3 | 19 | 87 | 87 | 83 | 84 | 4 | 171 |
| 3 | 20 | 116 | 116 | 94 | 95 | 22 | 190 |
| 3 | 21 | 122 | 119 | 105 | 106 | 17 | 210 |
| 3 | 22 | 129 | 129 | 117 | 118 | 12 | 231 |
| 3 | 23 | 144 | 144 | 130 | 131 | 14 | 253 |
| 3 | 24 | 150 | 150 | 145 | 146 | 5 | 276 |
| 3 | 25 | 161 | 161 | 159 | 160 | 2 | 300 |
| 3 | 26 | 189 | 189 | 177 | 178 | 12 | 325 |
| 3 | 27 | 197 | 197 | 191 | 192 | 6 | 351 |
| 3 | 28 | 216 | 216 | 209 | 210 | 7 | 378 |

The largest decrease is 22 at $(3,20)$. At $(2,20)$ and $(3,21)$, the modular comparison already improves the printed values. The new rulers save another 8 and 14 positions respectively.

The two further trials at $(2,22)$ and $(2,24)$ did not improve the published diameters 185 and 231. Here 2 is a multiplicity bound within one ruler. There is no claim about packing two rulers with disjoint marks.

## What the proofs establish

For each row, Lean checks the number and order of the marks, both endpoints, the range of every mark and the bound for every positive distance. It exhibits a distance with exactly $g$ occurrences. For each vacant position, it proves that insertion would give some positive distance more than $g$ occurrences.

The twelve sets contain 276 marks in total. Across the separate rulers there are 3,085 pairs, 1,724 positive shifts through the respective diameters and 1,460 vacant positions. The difference counts restart for each set.

## Status

As of 27 December 2026, the twelve rulers improve every corresponding published diameter I located in the [prior art review](REPORT.md). The inequalities and insertion claims have formal proofs. The literature comparison is subject to the coverage of the search. Global optimality remains open here.
