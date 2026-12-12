# Certificate format

Each line is one ASCII record. A lowercase tag precedes 1 to 18 signed decimal
64-bit integers. Use one space between tokens and one LF at the end. Each line,
including its LF, fits in 512 bytes. Zero is written as `0`. Leading zeros,
positive signs, negative zero, comments and blank lines are invalid.

The full file has 148 ordered records. Both verifiers check the mathematics
and the coverage. The Python verifier regenerates the ordered file after
replay. The C verifier independently checks the expected inputs by position.
Use `--row` for individual proofs without the file order and coverage rules.

## Interval maps

| Tag and fields | Rows | Meaning |
| --- | ---: | --- |
| `logistic a b k p s q m d` | 20 | At parameter a/b, p/q maps to s/q and back. Least period k, return derivative m/d. |
| `threshold j lo hi den` | 3 | Strict bracket (lo/den, hi/den) for stability boundary j in increasing order. |
| `tent p q k m` | 14 | Least period k and signed return derivative m at p/q. |
| `doubling p q k m` | 20 | Least period k and return derivative m at p/q. |
| `critical a b c d e f` | 1 | Tent peak a/b maps to c/d, then to the fixed point e/f. |
| `chebyshev n c0 ... cn` | 5 | Coefficients of the shifted Chebyshev polynomial in ascending order. |
| `fold j a b` | 4 | Both folded shift compositions equal au+b for j/4 ≤ u < (j+1)/4. |

Orbit fractions, parameters and multipliers are reduced with positive
denominators. The logistic bounds are 1 ≤ a,b,q ≤ 160, a ≤ 4b,
0 ≤ p ≤ s ≤ q, −10000 ≤ m ≤ 10000 and 1 ≤ d ≤ 10000. A fixed
point has p=s and k=1. A two-cycle has p<s and k=2. Threshold brackets
use den=1000000 and the closest strict endpoints on that grid.

Tent and doubling require 0 ≤ p < q ≤ 65535 and 1 ≤ k ≤ 16. At zero the
slope is taken from the right. The tent peak has no derivative. The
Chebyshev degrees are 1, 2, 4, 8 and 16. The fold index j runs from 0 to 3.

## Torus and square

| Tag and fields | Rows | Meaning |
| --- | ---: | --- |
| `area a b c d e f g h` | 1 | Cat matrix and its integer inverse, each in row-major order. |
| `split a b d e u v w` | 1 | Eigenvalues (a ± b√d)/e with matching eigenvector slopes (u ± v√d)/w. |
| `cat n p f` | 63 | Grid modulus n, least matrix order p and least Fibonacci pair period f. |
| `baker n total low high` | 6 | Cell count for a 2n by n partition and counts in each image strip. |
| `collision a b c d n x y` | 1 | A nonzero residue pair annihilated by the stated matrix modulo n. |

The cat grid range is 2 through 64. Baker partitions use n in
{1, 2, 3, 4, 8, 16}. The collision concerns the diagonal matrix with
entries 2 and 1 modulo 6. The split uses d=5 and e=w=2 with the expanding
eigenvalue first.

## Numerical and period obstructions

| Tag and fields | Rows | Meaning |
| --- | ---: | --- |
| `collapse p q a b z t` | 3 | Nearest binary64 value a/b to p/q, first zero z and exact replay length t. |
| `reorder w p q i j x y` | 4 | Precision w, seed p/q, first unequal step i, first gap of at least 1/4 at j, raw bits x and y at j. |
| `nonminimal p q claim k` | 2 | Doubling returns at the claimed step but has smaller least period k. |

Step zero is the initial seed. Collapse seeds are 1/7, 2/7 and 4/7.
The replay length is 10002. Reordering uses widths 32 and 64 and seeds
249997/500000 and 1/7. Both bit patterns are the unsigned integer encodings
of positive or zero results, factored form first. Nonminimal rows require
0 < p < q ≤ 65535, 1 ≤ k < claim ≤ 64 and k dividing claim.
