# How the 48 codes were constructed and checked

The weight-six result at 384 qubits comes from choosing four independent shift parameters in a pattern of checks. The weight-eight result at 336 qubits uses six independent shifts. In both cases the equations that make the checks commute hold before choosing the block length.

## What counts as a gain

The [public data](https://qecchallenge.com/data/index-boardrows.json) downloaded on 27 December 2026 had SHA-256 digest `b5f18d87aa78c1acb1379ef873a8311f448fe5c86a8299a1a13a23c78e75b140`. The [extractor](src/board.py) preserved the parameters, distance labels and identifiers of [8,910 CSS entries](data/board.csv). Of these, 6,356 distances were labelled exact and 2,554 were upper bounds.

The [prior list](data/prior.csv) adds eight codes from an earlier search, one 126-qubit code and 35 subsequent improvements. Every listed distance counts in full. No layout restriction applies. Each comparison fixes a maximum check weight, a physical qubit budget and a minimum distance.

Independent blocks add their lengths and logical dimensions. Their distance is the smallest block distance and their check weight is the largest block weight. Let F(b) be the greatest number of logical qubits that fit in b physical qubits using eligible blocks. Starting from F(0) = 0, either leave a qubit unused or remove the last block of length m and capacity j.

```text
F(b) = max(F(b-1), max over m ≤ b of F(b-m) + j)
```

The [comparison program](src/compare.py) reconstructs a best combination and checks every budget again by adding one block type at a time. The strict test includes every other new code. The [score comparison](src/scores.py) needs only single blocks because a sum's score is bounded by the length-weighted mean of its block scores.

## Seven patterns of cyclic checks

The [source patterns](data/parents.json) record the first row of each block and a digest of each public matrix file. All seven full check lists matched the public files on download. A pair `[j,s]` in a row of period p puts a one in column `jp + ((i+s) mod p)` in copy i of that row. A code with C column blocks therefore has length Cp.

Take an X row and a Z row sharing a column block. If their shifts are u and v, their copies i and j overlap there when `j-i = u-v` modulo p. Binary commutation requires an even number of overlaps for each difference. Pair blocks with equal differences in the source, then require equality within each pair as an integer equation in the new shifts.

A shift of the origin in each row or column block only permutes rows or physical qubits. The [equation solver](src/lifts.py) sets shifts along a spanning forest of the incidence graph to zero. It eliminates variables with pivots of 1 or −1. The remaining equations vanish for these seven systems. No division by a nonunit is needed for composite periods.

Each shift becomes a linear form in four or six free variables. The solver counts the differences of the coefficient vectors again and checks even multiplicity before evaluating at the [chosen points](data/coordinates.json). This proves cancellation for every period in this family. Choosing different pairings can give other families.

| Board template | Column blocks | Rows per side before expansion | Free variables | New codes |
|:--|--:|--:|--:|--:|
| [154,14,8](https://qecchallenge.com/codes/154-14-8.json) | 22 | 10 | 4 | 5 |
| [192,24,11](https://qecchallenge.com/codes/192-24-11.json) | 16 | 7 | 4 | 3 |
| [204,34,10](https://qecchallenge.com/codes/204-34-10.json) | 12 | 5 | 4 | 10 |
| [210,42,11](https://qecchallenge.com/codes/210-42-11.json) | 10 | 4 | 4 | 6 |
| [232,62,12](https://qecchallenge.com/codes/232-62-12.json) | 8 | 3 | 6 | 5 |
| [238,34,12](https://qecchallenge.com/codes/238-34-12.json) | 14 | 6 | 4 | 2 |
| [240,48,13](https://qecchallenge.com/codes/240-48-13.json) | 10 | 4 | 4 | 12 |

The [search replay](src/search.py) reproduces the first passing point in each successful run. It skips some points related by multiplication by a unit and discards assignments where two checks on the same side share two qubits. These are search choices. The [43 runs](results/discovery.csv) used 50,921 draws and sent 15,542 points to the distance tests. The counts exclude unsuccessful exploratory runs.

### Two weight-six examples

For [216 qubits](data/codes/216-36-10.json), take period 18 in the 12-block template and the point `(8,1,14,14)`. Each matrix has rank 90. That leaves 36 logical qubits. A physical qubit participates in at most five checks across both sides. Both distances are 10.

For [384 qubits](data/codes/384-48-14.json), use period 24 and `(17,7,8,21)` in the 16-block template. Both ranks are 168. The score is `48 × 14² / 384 = 49/2`. These minimum logical operators use the numbering of the expanded matrices.

```text
X    0 18 31 33 48 66 72 109 192 194 246 250 307 357
Z    0 22 31 37 85 120 179 216 238 266 272 286 296 314
```

## Shortening without changing overlap parity

For each parent, remove the X checks touching a selected qubit a and the Z checks touching a different qubit b. Project both matrices away from a and b. No surviving pair had a common one in either deleted column, so every cross overlap keeps its parity. The [construction file](data/patterns.json) uses parent indices for both steps.

| Parent | a | b | Child | New rank per side |
|:--|--:|--:|:--|--:|
| 272,72,12 | 0 | 1 | 270,72,11 | 99 |
| 304,80,12 | 0 | 1 | 302,80,11 | 111 |
| 312,82,12 | 0 | 1 | 310,82,11 | 114 |
| 336,88,14 | 0 | 294 | 334,88,13 | 123 |
| 344,90,14 | 0 | 301 | 342,90,13 | 126 |

The 336-qubit parent uses period 42 and `(12,25,41,15,36,39)`. Each side has 126 rows and rank 124. Removing three rows from each side costs one rank per side. The two lost constraints offset the two lost qubits. Each child retains the parent's logical dimension, loses one unit of distance and still has checks of weight eight.

### Why larger deletions failed

To lower the maximum weight, every row above the cap must disappear or lose enough ones. The [block experiment](src/drop.py) assigned one or two whole column blocks to each side, with disjoint assignments. It retained every row avoiding its own forbidden columns. It also tried merging pairs with identical nonzero restrictions there, since their binary sum vanishes on those columns.

In the 336-qubit parent each qubit touches three checks per side. If r columns are assigned to the X cuts and s to Z, at least 126 − 3r X rows survive. To reach weight six, each must lose two incidences through the s columns. Thus `2(126 − 3r) ≤ 3s`. Swapping r and s and adding gives `504 ≤ 9(r+s)`. Retaining all these rows requires at least 56 deletions.

Across [9,374 assignments](results/drop.csv), no such merge added a new row within the cap in a case where the untouched rows fitted. Of the assignments meeting the cap, 2,164 retained both kinds of checks. Each had a logical operator of weight one or two. The test covers four parents and these block choices. Individual column cuts and larger row combinations remain open.

## Other group constructions

The [group experiment](src/groups.cpp) builds multiplication tables of orders 36 through 160. It checks the identity, inverses and associativity. The samples cover cyclic groups, products of two or three cyclic groups, dihedral and dicyclic groups, semidirect products, and direct products of a cyclic group with A₄, S₄ or SL₂ over the field with three elements.

Left and right multiplication commute by associativity. Let A be a binary sum of left actions and B a sum of right actions. The two check matrices `[A B]` and `[Bᵀ Aᵀ]` have cross product `AB + BA = 0`. The lifted product version replaces A by a two-by-two matrix of left actions and repeats B on the diagonal. Weight-six trials use three terms on each side.

The [run log](results/groups.txt) records 225,840 draws across 746 tables, including 133,320 trials at weight six. The first distance floor that could beat a single prior code was tested from eight through fourteen at weight six and through eleven otherwise. Eight draws passed that screen. All eight tied or lost to direct sums at the tested floors. No exact record here rests on those screens.

## Proof of the distances

For an X logical operator, the Z checks must all be even and the vector must lie outside the X row space. Exchange X and Z for the other side. An explicit operator gives an upper bound. The lower bound must exclude every lighter operator with these properties.

A partial support makes some checks odd. Every completion must add a qubit from each odd check. Branching on the first available qubit of one such check partitions possible completions. A set of disjoint odd checks needs at least as many new qubits as checks. If all columns have odd weight, a word with zero syndrome must have even weight.

At zero syndrome, a nonzero support in the stabiliser span can be removed from any larger logical completion. What remains would be a shorter logical operator, so a minimum logical cannot have this prefix. This argument also covers disconnected supports.

For a cyclic code, translating each block by one permutes both check lists. Any minimum operator can therefore be translated so that a chosen qubit in its first occupied block is first in that block. A reverse search can instead put a qubit last in the last occupied block. Each verifier checks the permutation. Every shortened code uses period one and all roots.

The [C++ search](src/certify.cpp) tests both sides independently with a binary row basis and increasing weight limits. Its [transcript](results/exact.txt) contains 1,062 exclusions and 96 witnesses. A [second pass](results/roots.txt) repeats all 96 searches with every physical qubit eligible as a root. It visited 10,423,320,391 nodes without using cyclic symmetry or sector exchange. All 96 witnesses matched.

The two Python programs read the matrices separately and share no implementation. They use different elimination methods and branch orders.

* [Oracle A](oracle_a.py) reduces rows at their highest set bit. It starts with the smallest occupied qubit, selects the highest odd check and recurses. It indexes single columns for the last step.

* [Oracle B](oracle_b.py) uses column dependencies with lowest-bit pivots. It tests row membership by orthogonality to this kernel basis. It starts at the largest qubit and matches remaining syndromes to all tails of at most two qubits, retaining collisions.

For 14 codes the data supply a qubit permutation exchanging the X and Z checks. It preserves weight, syndromes up to check order and stabiliser membership across the exchange. Each oracle verifies the permutation and both witnesses. A searches X and transfers the exclusion to Z. B verifies an involution, searches Z and transfers to X. For the remaining 34 codes each program searches X and Z independently.

The [audit](results/audit.csv) reconciles each code with all three implementations. The first C++ pass visited 1,136,404,581 nodes. A visited 445,611,868. B processed 352,628,965 prefixes and made 109,750,076 lookups. The totals differ because the methods stop at different stages.

The [negative tests](src/tamper.py) include valid logical representatives made heavier by adding stabilisers. Only the exclusion search detects the overstated minimum in that case. Each oracle rejects all 126 altered inputs under all three interpreter modes. The C++ tests reject a false period and two single-entry matrix changes for each code.

## Formal scope

The [Lean proof](lean/Frontier.lean) uses a natural number as a binary row. Bit j is qubit j and XOR adds rows over the binary field. The general lemmas show that elimination preserves the span and a triangular basis is independent. A nonzero remainder excludes a vector from that span. The generator compares every encoded matrix and witness to its JSON source.

For each code the kernel checks commutation, row and column maxima, combined degree, dimension, ranks and both logical witnesses. The score statement uses positive denominators, a reduced fraction and cross multiplication. The lower bounds rely on the exhaustive programs. The Lean development does not formalise the traversal.

The [axiom audit](results/formal.txt) covers 491 theorems. The 48 ratio theorems require no axioms. The remaining proofs use only propositional extensionality, classical choice and, in some cases, quotient soundness.

The elimination lemmas and the three distance verifiers adapt the earlier CSS studies. The cyclic equations here use the seven public patterns above. The group sample and failed block deletions do not establish limits on other constructions.
