# Construction and verification

Each [code file](data/codes/) lists complete binary matrices by their nonzero column indices, starting at zero. The X and Z witnesses use the same numbering. The following calculations reconstruct the matrices and test the distance claims.

## From a public pattern to new matrices

A block with shift s sends row i to column jp + ((i+s) mod p), where j counts column blocks and p is the period. A shared block in an X row and a Z row contributes the difference of its two shifts to the relative positions where the rows meet. Pair equal differences and the overlaps are even.

The [linear solver](src/lifts.py) keeps the pairings in each [source pattern](data/templates.json). It fixes row and column origins along a spanning tree, solves the remaining equations with unit pivots and tests every difference as an integer vector. This last test also covers composite periods.

| Source | Column blocks | Row blocks per side | Free shifts | New periods |
|:--|--:|--:|--:|:--|
| [984, 82, 13](https://qecchallenge.com/codes/984-82-13.json) | 24 | 11 | 4 | 32 |
| [972, 108, 23](https://qecchallenge.com/codes/972-108-23.json) | 18 | 8 | 4 | 44 |
| [210, 42, 11](https://qecchallenge.com/codes/210-42-11.json) | 10 | 4 | 4 | 81 |
| [472, 122, 16](https://qecchallenge.com/codes/472-122-16.json) | 8 | 3 | 6 | 100, 119 |

The [draw record](data/points.json) fixes the generator seed and shift coordinates. The [reconstruction](src/construct.py) repeats the draws through each selected point. It rejects repeated intersections between rows on the same side. In the four-coordinate searches it fixes the first shift to one.

At weight seven, the search allowed at most eight six-cycles per copy on each side. Count paths from one check through two different qubits and a middle check to an end check. For each start, two paths ending together count as a collision. The selected point had 280 collisions across both sides.

At weight eight, the search excluded six-cycles. Take the differences between consecutive X rows in each column, wrapping the third row back to the first. Within each of the three lists take all ordered differences at distinct indices. If h counts occurrences of each residue, the cost is the integer part of Σ h(h−1)/4. The selected costs were 62 and 57.

The [construction transcript](results/construction.csv) records connectivity and the largest number of checks touching a qubit.

The eight-column patterns give three checks of each type through each qubit. Summing all copies of any one row gives the all-ones vector, hence two independent row relations per side. The ranks are 298 at period 100 and 355 at period 119. These relations account for all four extra logical qubits above 2p.

## What certifies the distance?

An X logical has zero Z syndrome and lies outside the X row space. The syndrome records the rows with odd intersection. Exchange X and Z for the other sector. Each verifier checks the displayed operator and rules out every smaller logical weight. The search has no random choices or time cutoffs.

1. Simultaneous translation permutes both check lists. Each program verifies this property and fixes one position in the first occupied block of a hypothetical smallest logical.

2. An odd check forces a further qubit in that row. Branch on the first available choice and exclude it from subsequent siblings. Every completion has a first choice in the row.

3. Pairwise disjoint odd checks require separate qubits. A greedy packing already exceeding the remaining budget suffices to prune. If all columns have odd degree, zero syndrome forces even total weight.

4. At zero syndrome, test membership in the stabiliser space. A nonempty stabiliser cannot be a proper subset of a smallest logical, since removing it preserves the logical action and reduces weight. This also handles disconnected supports.

The [C++17 search](src/linear.hpp) eliminates rows from their lowest set bit, anchors the first position in each block and packs the original row supports. The [discovery run](results/discovery.csv) finds witnesses from the matrices. The [verification run](results/cpp.csv) reads both witnesses and visits 2,034,968,735 nodes below the claimed minima.

The [standard-library Python verifier](src/oracle.py) eliminates columns from their highest bit. Each dependent column supplies a kernel vector with a new largest coordinate. These vectors form a basis. A word lies outside the row space exactly when it pairs oddly with some vector in the kernel.

Python orders blocks by degree, anchors the last position and branches on the highest odd check. Two rows meet at most once on the same side. Removing their unique common qubit makes them disjoint on the remaining choices. The verifier updates those intersections on descent and restores them on return. It indexes all one- and two-qubit endings by syndrome and retains every collision.

The [Python searches](results/python.csv) visited 503,121,176 prefixes. All [three modes](results/modes.csv) agreed on the transcripts and on 111 [negative tests](results/negative.csv). One test permutes two labels everywhere, preserving the abstract code while breaking the claimed translation. Another adds checks to both minimum witnesses. They remain logical, but both engines find shorter ones.

## Capacity and source data

The [index](https://qecchallenge.com/data/index-boardrows.json) includes 6,356 exact entries and 2,554 upper bounds. The [snapshot](data/board.csv) gives every entry its full listed distance.

The [source record](data/sources.json) pins the index and the [challenge schema](https://github.com/unitaryfoundation/qldpc-challenge/blob/main/schema/code.schema.json) by digest. The ordinary limit is 700 physical qubits. The limit rises to 1,000 when w ≤ 8 and d ≤ 40.

A direct sum adds lengths and dimensions, takes the smallest distance and inherits the heaviest check. After filtering by weight and distance, let F(b) be the greatest dimension at budget b. Set F(0) = 0. Either one qubit is unused or there is a final eligible block of length m and dimension j.

```text
F(b) = max(F(b−1), max over m ≤ b of F(b−m) + j)
```

The [comparison program](src/compare.py) checks every budget against a second calculation that processes block types in turn. It rejects repeated (n,k,d) and (n,w,d) triples and any tie with sums that include peers. At weight seven the earlier optimum combines 640 and 162 physical qubits. The two blocks store 128 and 8 logical qubits. The new code stores 162.

## Reproduction

From the study directory, run the following phases separately or run `bash verify.sh` once. The full calculation can take tens of minutes. On the study machine the [slowest Python run](results/timings.csv) for one code took about 10.5 minutes with other jobs active.

| Command | Check |
|:--|:--|
| `bash verify.sh audit` | Reconstruction, comparisons, family identities, export and transcript consistency |
| `bash verify.sh replay` | C++17 at -O3, discovery, exclusion and three rounds of corruptions |
| `bash verify.sh python` | Independent exclusions under all three interpreter modes |
| `bash verify.sh formal` | Lean 4.37.1 build, fresh kernel replay and axiom report |

The [emitter](src/emit.py) regenerates every concrete declaration from the matrix files and the comparison table. The module imports only Init.

It proves even overlap for each row pair, check sizes, a spanning independent basis for each rank, logical dimension, translation invariance and logicality of all 752 witness translates. It checks reduced fractions and integer inequalities against the target and supplied capacities.

The abstract Lean proofs cover branching, disjoint packing, parity, small endings and stopping at a stabiliser. The executables establish that all required branches close and compute the numerical direct-sum optima. The [axiom report](results/axioms.csv) covers every named theorem.

The [formal run](results/formal.txt) used one Lean thread. Sampling the combined resident memory of the build or replay process group every 0.22 seconds gave a peak of 2,328,660 KiB. Of the 132 theorems, 20 use no axioms. The others use subsets of propext, Classical.choice and Quot.sound.

To check new downloads, pass the index file and an output CSV to `src/board.py`. Pass a directory of the four source JSON files to `src/construct.py` to verify hashes and the source expansions. The optional `src/schema.py` takes a schema file and uses the jsonschema package. The distance verifier only needs the standard library. Run `python3 -I -B src/export.py challenge-codes.zip` to recreate the archive.
