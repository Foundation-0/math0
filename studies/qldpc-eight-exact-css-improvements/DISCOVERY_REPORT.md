# Choosing which qubits to remove

A check can disappear when a qubit leaves a code. If the remaining checks lose enough independent constraints, the shorter code can still store the same number of logical qubits. The risk is that a logical operator becomes too short. We used the shortest operators of each original code to select deletions, then checked each resulting code from scratch.

## Board and search

The [published CSS table](https://qecchallenge.com/data/index-boardrows.json) supplied 8,910 codes on 27 December 2026. The [extraction script](src/board.py) retained all 2,604 rows with at most 192 qubits and check weight at most eight. Of those, 2,372 had an exact distance label. The downloaded table had SHA-256 digest `b5f18d87aa78c1acb1379ef873a8311f448fe5c86a8299a1a13a23c78e75b140`.

The [challenge rules](https://github.com/unitaryfoundation/qldpc-challenge/blob/main/TRACKS.md) treat lower check weight as a separate advantage. The weight-seven comparisons use that limit within the weight-eight board. We place no restriction on layout. The table shows the largest listed number of logical qubits at several distance floors.

| Qubit limit | Weight limit | d ≥ 8 | d ≥ 9 | d ≥ 10 | d ≥ 11 | d ≥ 12 |
|---:|---:|---:|---:|---:|---:|---:|
| 144 | 6 | 24 | 18 | 12 | 12 | 12 |
| 160 | 7 | 40 | 32 | 22 | 16 | 16 |
| 96 | 8 | 26 | 14 | 14 | 10 | 10 |
| 108 | 8 | 30 | 22 | 18 | 10 | 10 |
| 120 | 8 | 34 | 24 | 24 | 18 | 18 |
| 144 | 8 | 48 | 28 | 28 | 24 | 24 |
| 160 | 8 | 52 | 44 | 44 | 32 | 26 |
| 168 | 8 | 52 | 46 | 46 | 32 | 28 |
| 180 | 8 | 60 | 48 | 48 | 36 | 30 |
| 192 | 8 | 64 | 52 | 52 | 38 | 38 |

The [group search](src/groups.cpp) sampled 903,000 two-block and lifted product codes. The groups included cyclic and direct products, dihedral and dicyclic groups, semidirect products and products with the alternating group on four letters. Cyclic and two-factor abelian examples cover generalised and bivariate bicycle codes.

For 21,344 samples, the rank allowed a gain at a tested distance from 5 through 11. Random column orders exposed short logical operators. The remaining tests used exact branching. No sample passed. The search skipped weight eight at 126 qubits. The [group log](results/groups.txt) gives counts by length, weight and construction.

The [cyclic lift search](src/lifts.cpp) sampled 13,100,000 shift assignments on two known templates. Of these, 56,081 passed the common divisor and four-cycle filters. None reached the requested floor for its run. The [lift log](results/lifts.txt) records draws after each filter. Repeated draws are possible. These runs give no impossibility result.

The templates use the pairing rule of [Okada and Kasai](https://arxiv.org/abs/2607.14091). The shift bases come from the earlier study of the [eight-column](https://qecchallenge.com/codes/248-66-12.html) and [twelve-column](https://qecchallenge.com/codes/348-58-11.html) examples. Each basis file lists the width, check weight and number of coefficients, followed by column indices and one row per coefficient.

## Construction

The [original matrices](data/parents/) preserve the row order and qubit numbering from the linked entries. The [deletion lists](data/cuts.json) give the original code name, the two sets of qubits and the target distance. The last column counts minimum logical supports in each original code. The counts agree for X and Z.

| Original entry | New length | Original minimum supports per side |
|---|---:|---:|
| [120, 8, 12](https://qecchallenge.com/codes/120-8-12.html) | 116 | 1,080 |
| [124, 10, 12](https://qecchallenge.com/codes/124-10-12.html) | 118 | 2,728 |
| [144, 12, 12](https://qecchallenge.com/codes/144-12-12.html) | 138 | 1,884 |
| [126, 12, 12](https://qecchallenge.com/codes/126-12-12.html) | 120 | 63 |
| [160, 16, 12](https://qecchallenge.com/codes/160-16-12.html) | 152 | 270 |
| [96, 26, 8](https://qecchallenge.com/codes/96-26-8-b.html) | 94 | 915 |
| [100, 16, 10](https://qecchallenge.com/codes/100-16-10.html) | 96 | 745 |
| [160, 44, 10](https://qecchallenge.com/codes/160-44-10.html) | 158 | 2,284 |

Choose disjoint sets A and B. Discard every X row meeting A and every Z row meeting B. Delete the columns in their union and renumber the rest in increasing order. Each removed column was zero on at least one side of every surviving pair of rows. Every overlap therefore keeps its original parity.

For example, the 158-qubit result drops X rows touching qubit 0 and Z rows touching qubit 1. Both ranks fall from 58 to 57. Subtracting the two ranks from 158 leaves 44 logical qubits. Each side has a logical operator of weight nine.

The [selection program](src/shorten.cpp) prefers a loss of one rank per deletion on the affected side. It limits how often each deletion set meets a minimum logical support on the opposite side. These filters can miss codes. Longer operators can also shrink, so a separate calculation establishes the final distances.

## Exact distance

An X logical operator must meet each Z row evenly and lie outside the binary span of the X rows. The first condition says it triggers no check. The second says it changes the stored state. Exchanging X and Z gives the other test. The smaller of these two minima gives the CSS distance.

The [C++ verifier](src/certify.cpp) first samples 128 column orders on each side for an upper bound. It then searches in order of increasing weight, starting from every possible least qubit. Each step records which checks have odd overlap. Any completion must add a qubit from a chosen odd check.

Branches partition completions by the first available qubit they use from that check. Earlier siblings stay unavailable along a branch. A collection of odd checks with disjoint supports needs at least one remaining qubit per check. A second bound divides the number of odd checks by the largest column weight, rounding up.

At zero syndrome the verifier tests membership in the stabiliser span. A nonempty prefix in the span can be dropped from any logical completion. The remainder is a shorter logical operator, so no minimum logical operator needs that branch. This argument also covers disconnected supports. The final runs use every qubit as a root and impose no symmetry assumption or search cutoff.

The first [Python verifier](src/exhaust.py) uses integer row elimination and chooses odd checks in descending order. It visited 15,306,164 nodes. The second [Python verifier](src/join.py) obtains relations by column elimination, reverses the root order and looks up all tails of size at most two by syndrome. It processed 14,951,187 prefixes. Both distinguish stabilisers from logical operators.

Both programs read the matrices directly. They separately check commutation, ranks, row and column weights, witness weight, zero syndrome and exclusion from the stabiliser span. Every search through one less than the claimed distance excludes all logical operators. The two witnesses attain the bound in each file.

## Formal scope

The Lean proof shows that left and right multiplication commute by associativity. Inverting a group element transposes its action. The two mixed products therefore cancel over the binary field. Taking a product of cyclic groups gives the bivariate case.

For each supplied matrix, Lean verifies all cross overlaps, maximum row and column weights, combined degree, two ranks and the dimension. It proves that the triangular bases are independent and span the original rows. It also verifies the two witnesses and proves that neither belongs to the corresponding row space. The lower bounds rely on the three exhaustive programs.

## Comparing capacities

For every distance and weight limit, [the comparison](src/compare.py) also considers unlimited copies of eligible entries. At budget b, it keeps the best result for b minus one or adds an entry of length m to the best result for b minus m. Starting at zero covers all direct sums by induction on b. All eight gains survive this test.
