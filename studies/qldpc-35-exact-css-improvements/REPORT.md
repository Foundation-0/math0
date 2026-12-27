# How the 35 distance certificates were obtained

The 230-qubit result comes from removing two qubits from a distance-12 code. The 90-qubit result comes from solving equations for cyclic shifts. The first stores 16 more logical qubits than the previous limit at its budget. The second stores six more. Both comparisons include combinations of smaller codes.

## Which comparisons count

The [public table](https://qecchallenge.com/data/index-boardrows.json) downloaded on 27 December 2026 matched the earlier snapshot byte for byte. Its SHA-256 digest was `b5f18d87aa78c1acb1379ef873a8311f448fe5c86a8299a1a13a23c78e75b140`. The [extraction program](src/board.py) kept the parameters, public code names and distance labels of [all 8,910 entries](data/board.csv).

The board labelled 6,356 distances exact and 2,554 as upper bounds. We credited every entry with its listed distance. We imposed no restriction on layout. The comparison asks how many logical qubits fit under a physical qubit budget and a maximum check weight while meeting a minimum distance.

With those weight and distance limits fixed, let `F(b)` be the largest capacity from eligible entries at budget `b`. Start at zero. Either leave a qubit unused or add a code of length `m` and capacity `j` to an optimal solution at budget `b-m`.

```text
F(0) = 0
F(b) = max(F(b-1), max over eligible m ≤ b of F(b-m) + j)
```

Independent blocks add their lengths and capacities. Their distance is the minimum and their largest check size is the maximum of those of the blocks. Removing the last block proves the recurrence by induction. Reuse is unrestricted.

The [comparison](src/compare.py) repeats the test with [nine earlier codes](data/earlier.csv) and again with every other new code. The [audit](src/audit.py) processes lengths in the outer loop instead and recovers an optimal combination. A code qualifies only if its capacity exceeds every comparison. The 278-qubit shortening that stored 74 at distance 11 tied a listed code and was excluded.

### Budget coverage

The [capacity curves](results/budgets.csv) cover all lengths through 1,000, weight limits five through eight and distance floors five through fourteen. Each row gives an inclusive interval of lengths over which the capacities stay constant. All gains use the same baseline of the board and the nine earlier results, with every listed upper bound credited.

| Blocks allowed in the new combination | Budgets improved |
|:--|--:|
| Only the 35 new codes | 903 |
| New codes and exact-labelled board entries | 964 |
| New codes and every prior block at its listed distance | 1,060 |

Only the first row relies entirely on the proofs here. The last row can depend on upper bounds on both sides. The [interval check](src/coverage.py) repeats the optimisation with a different loop order and gives the actual block lists for the first row. The [block lists](results/coverage.csv) use the code filenames without their extensions.

## Sixteen shortened codes

Use the original numbering in the [parent matrices](data/parents/). Choose disjoint sets A and B. Remove the X rows touching A and the Z rows touching B. Delete the columns in their union from both matrices and keep the remaining columns in order. Every removed column was zero on at least one side of each surviving row pair. All cross overlaps retain their parity.

For the [232-qubit parent](https://qecchallenge.com/codes/232-62-12.html), take A = {0} and B = {1}. Each matrix starts with 87 rows of rank 85. Each loses three rows and one independent constraint. The two remaining ranks are 84, so the dimension is `230 − 84 − 84 = 62`. The following logical operators use the new numbering.

```text
X   0 34 62 66 86 117 131 133 180 219 221
Z   0 36 37 65 83 133 137 145 189 205 229
```

The [first search](src/surgery.cpp) tried cuts on 266 parents, with up to 65 draws per tested length and distance loss. The [input](data/sweep.txt) gives a code name, matrix sizes, maximum weight, rows prefixed by length, then the capacity, listed distance and 24 screening thresholds. The thresholds cover losses zero through two and deletions of 1, 2, 3, 4, 6, 8, 10 or 12 columns.

A separate pass tested two cuts on larger distance-12 codes with redundant checks. Seven improved the distance-11 frontier. For the [distance-14 search](src/deep.cpp), we collected short logical supports on each side and extended candidate deletion sets one column at a time. We required one lost rank per deletion on that side and rejected pairs meeting a common minimum logical support on the opposite side.

For example, the 192-qubit input had 768 weight-14 logical supports per side. After filtering there were 1,728 triples on each side. Removing X rows touching {46,81,94} and Z rows touching {6,31,83} gave `[[186,12,13]]`. The [search log](results/deep.txt) includes two cases that tied the board. The [selected cuts](data/cuts.json) contain only improvements. Each child received a fresh distance proof.

### Further cuts on the two earlier codes

For the two [additional parents](data/bonus/), we tested every assignment of one or two distinct columns to A or B. This gives `2n + 4·binom(n,2) = 2n²` cases. The [enumeration](src/bonus.cpp) searches both sectors at successive weights, stopping at the first logical operator or the parent distance.

| Parent | Single cuts | Double cuts | Largest distance after a cut |
|:--|--:|--:|--:|
| 126, 42, 8 | 252 | 31,500 | 4 |
| 158, 44, 9 | 316 | 49,612 | 6 |

The [counts by dimension and distance](results/bonus.txt) rule out a chain preserving distance eight or nine starting with any such step. They leave open larger simultaneous cuts and changes to the generators.

## Nineteen coupled cyclic codes

Each [seed](data/qc.json) specifies a period `p = n/6` through the length and gives 12 lists of exponents. The first six lists form the top row, the next six the bottom. Split the six columns into two halves A and B. Replace exponent `s` by the permutation taking row `i` to column `i+s` modulo `p`. Addition is binary.

Write the X matrix as `[A B]`. For Z, swap halves and negate all exponents. Writing the latter operation as a star, the product of X with the transpose of `[B* A*]` reduces to `ABᵀ + BAᵀ` over the binary cyclic polynomial ring. The diagonal vanishes because multiplication commutes. The two off-diagonal polynomials are equal.

The [cyclic search](src/coupled.cpp) pairs terms of the off-diagonal polynomial. Each pair requires two exponent sums to agree modulo the period. It propagates these differences from a random offset in each connected component and rejects inconsistent cycles. Every paired coefficient cancels. A further filter removes four-cycles in the graph connecting checks and qubits.

The search retained 32,038,016 paired assignments before the graph filter. Of those, 3,069,964 reached the rank and distance screens. Draws can repeat. At most two passing draws per period and weight were kept in each run. The [selection rule](src/select.py) takes the first seed for each surviving parameter tuple. The final proofs use every qubit as a root, without assuming cyclic symmetry.

For `[[138,46,8]]` the period is 23. Both matrices have rank 46. The two rows below give all the exponents, with a space separating successive blocks.

```text
{8,14} {2} {20}  {16}   {22} {19,5}
{3}    {6} {0,10} {21,4} {13} {21}
```

## Other group constructions

The [group search](src/groups.cpp) used left and right multiplication on the same finite group. They commute by associativity, including for noncommutative groups. With commuting binary matrices A and B, `[A B]` and `[Bᵀ Aᵀ]` have zero cross product. We used one left multiplier sum or a two-by-two matrix of them, with one right multiplier sum on each diagonal block.

The [500,400 draws](results/groups.txt) covered cyclic groups, products of cyclic groups, dihedral groups, the alternating and symmetric groups on four letters and other extensions. The cyclic cases include generalised bicycle codes. The search tested weights five to eight and distance targets through fourteen. All 55 hits tied or lost to direct sums at the tested floors.

## Why the distances are exact

An X logical operator is a vector in the kernel of the Z matrix outside the row span of the X matrix. A Z logical operator exchanges X and Z. The syndrome is the vector of check parities. At a partial support, each odd check needs at least one more incident qubit. Branching on the first available such qubit used by a completion partitions all completions.

When the syndrome vanishes, a vector outside the stabiliser span supplies a logical operator. A nonempty prefix in the span can be removed from any logical completion, leaving a shorter logical operator. Thus no minimum logical operator is lost by stopping there. This also covers supports split into separate components.

The [C++ verifier](src/certify.cpp) uses random column orders only to find an upper bound. It then tests increasing weights from each possible first qubit. Disjoint odd checks need separate flips. Each flip can clear at most as many checks as the largest column weight. When all column weights are odd, every zero-syndrome word has even weight. The [log](results/exact.txt) gives every exclusion and witness.

[Python A](src/exhaust.py) eliminates rows with highest-bit pivots and searches recursively from the smallest qubit of each support. It chooses the highest odd check. [Python B](src/join.py) eliminates columns with lowest-bit pivots. It builds a basis of every dependency space and tests stabiliser membership by orthogonality to that basis. The final column in each dependency distinguishes it from every earlier one.

The second search starts at the largest qubit and chooses a check with few available columns among disjoint odd checks. It joins each prefix to all compatible tails of at most two flips, or three for distance 13. The table retains collisions. Both programs read the matrices independently and verify ranks, row and column weights, commutation, witness weights, zero syndromes and nontriviality.

The [cross-check](results/audit.txt) reconciles all 70 witnesses with the C++ log and both independent rank calculations. C++ visited 587,760,584 nodes across the weight limits. The first Python search visited 658,908,285 nodes. The second processed 107,424,851 prefixes and made 221,995,615 lookups. The counts differ because the searches branch and stop at different points.

## Formal scope

The [proof](lean/Frontier.lean) represents a binary row by a natural number with one bit per qubit. It proves that inserting the reduced rows preserves the span. For a triangular basis it proves independence and that every member reduces to zero. Each concrete rank theorem exhibits a basis of the specified length with exactly the original span.

Kernel evaluation checks every cross overlap, maximum row and column weights, combined degree, dimension and both logical witnesses. Each witness has the claimed weight and zero opposite syndrome. Its nonzero remainder proves exclusion from its own stabiliser span. The lower bounds come from the three exhaustive searches. The proof does not formalise those searches.

The [kernel log](results/formal.txt) lists the axiom dependencies of the 35 sets of theorems. Only the standard principles of propositional extensionality, classical choice and quotient soundness occur. The build and fresh replay both returned zero.

## Provenance

All 18 matrices saved in the parent directory matched the public check lists on download. The [download digests](results/parent-digests.txt) cover the original files before extraction.

The binary elimination proof and the initial search and verifier routines adapt the earlier eight-code study. The two-row search generalises the earlier period-21 construction. The original matrices retain the numbering of the public entries. To inspect a parent on the board, append its file stem and `.html` to the public codes directory.
