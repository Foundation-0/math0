# Where the predicted value fails

For the largest eligible deficiency c and m = 4^r, the gap between Sadhu's predicted number of ones and the true maximum satisfies

\[
\Delta=\frac{2}{105}m(m-1)+O(1).
\]

The Lean proof gives the lower bound on the gap for every r ≥ 2. The matching construction for sufficiently large r uses Keevash's theorem. Its proof is in the report. The same rounding method gives gaps of order at least m^(s−1) along an admissible progression for each fixed odd s ≥ 5.

## Ten rows

Here s = 3, t = λ + 1, c = 3q + 2 and n = 30λ − c. The predicted score is 4n + 2q. At λ = 1 the prediction holds for c = 2 and fails at all five later eligible values. The first failure is z(10,25;3,2) = 100 against 102.

| Parameters | Result for all nonnegative i and j |
|---|---|
| n = 52 + 30i + 36j, λ = 4 + i + 3j | z = 252 + 120i + 180j |
| n = 12λ + 1, λ positive | z = 60λ + 2 if and only if 3 divides λ |
| n = 12λ + 4, λ congruent to 2 modulo 3 | z ≤ 60λ + 11 |
| n = 64 + 36j, λ = 5 + 3j | z = 311 + 180j, one below the prediction |

The last row settles the preceding eligible c for every λ congruent to 2 modulo 3 starting at 5. The 64-column seed contains nine columns of size four and 55 of size five.

[The full grid](data/grid.tsv) contains 216 cases for λ from 1 through 8. There are 202 equalities with the prediction and 13 strict failures. The only unresolved case is λ = 2 and c = 29. Its 31-column witness gives 141 ones, and the upper bound is 142.

| λ | c with proven failure | c unresolved |
|---|---|---|
| 1 | 5, 8, 11, 14, 17 | |
| 2 | 32, 35 | 29 |
| 3 | | |
| 4 | 71 | |
| 5 | 86, 89 | |
| 6 | | |
| 7 | 125 | |
| 8 | 140, 143 | |

The grid compares scores even when a design must repeat blocks. A simple quadruple design exists here for λ from 1 to 7. At λ = 8 simplicity is impossible because each triple has only seven extensions to a quadruple. The matrix theorems allow repeated columns at every index.

## Twelve rows

The Witt system has 132 hexads and covers each of the 792 five-subsets once. The entries below are lower bounds on the defect. The exact defects remain open.

| c | n | Prediction | Lean upper bound | Stronger upper bound | Minimum defect |
|---|---|---|---|---|---|
| 78 | 54 | 354 | 352 | 343 | 11 |
| 83 | 49 | 326 | 322 | 313 | 13 |
| 88 | 44 | 298 | 292 | 283 | 15 |
| 93 | 39 | 270 | 262 | 253 | 17 |

The stronger column uses complements and a packing bound proved in the report. The derived 11-point design has even strength. The 24-point system has blocks of size eight. Neither is directly a design of the required odd strength and block size s + 1.
