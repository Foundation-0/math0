# How to reproduce the results

Each [matrix file](data/codes/) specifies the physical and logical qubit counts, the two check matrices and both logical operators. Use the zero-based column numbers as the support of each binary vector. The two lists of checks need no further expansion to run the distance tests.

## Comparison data

The [public index](https://qecchallenge.com/data/index-boardrows.json) had SHA-256 digest `b5f18d87aa78c1acb1379ef873a8311f448fe5c86a8299a1a13a23c78e75b140` on 27 December 2026. The [extractor](src/board.py) retained all 6,356 exact listings and 2,554 upper bounds in the [snapshot](data/board.csv). The [additional list](data/prior.csv) contains earlier groups of 8, 1, 35, 48 and 15 codes.

A direct sum adds physical counts and logical counts. It inherits the smallest component distance and the largest check size. At a fixed minimum distance and maximum check size, discard every block that misses either limit.

Let F(b) be the largest number of logical qubits fitting in b physical qubits. From F(0) = 0, a solution either leaves a physical qubit unused or ends with an eligible block of length m and dimension j. Thus

```text
F(b) = max(F(b−1), max over eligible m ≤ b of F(b−m) + j).
```

The [comparison program](src/compare.py) checks the recurrence against a second calculation that inserts each block type in turn. The results must agree at every budget. The program rejects a repeated (n,k,d) or (n,w,d) and requires a positive gain even when all other new codes are eligible.

In the [results](results/comparison.csv), `board_sums` uses the public data alone. The column `prior_sums` adds the earlier list and `other_sums` adds the other thirteen new codes. A plus sign joins components of a best combination. A single block can also be optimal.

The earlier score column admits all distances at the same length and weight limits. Replacing each component distance by the minimum can only lower the mean score weighted by length. A direct sum therefore cannot beat its highest scoring component.

## What proves the minimum?

An X logical operator has zero Z syndrome and lies outside the X row space. The syndrome marks checks with odd overlap. The definition for Z exchanges the two sides. Each program first validates the two displayed witnesses and the algebra of the code.

To prove a lower bound of d, each program searches for a logical support of size at most d−1. Suppose a smallest such support exists.

* Translating every block by one position permutes both lists of checks. The programs verify this symmetry. Translate a chosen qubit in the first occupied block to a prescribed position, then try all possible first blocks.

* A partial support with an odd check must add a qubit in that check. Partition completions by the first available qubit used there. After exploring one choice, exclude it from later branches.

* Pairwise disjoint odd checks require distinct new qubits. Prune if even a greedy selection needs more qubits than remain. If every column has odd degree, the sum of all checks also excludes odd total weight.

* If the syndrome vanishes, test whether the support is a check combination. A nonempty such combination cannot be a proper subset of a smallest logical support. Removing it preserves the logical action and gives a shorter support.

These rules also cover disconnected supports. There is no time limit, random sampling or decoder estimate in either distance calculation.

The [C++17 verifier](src/prove.cpp) uses [row elimination](src/linear.hpp) with the lowest bit as pivot. It starts at the first position in a block, branches on the lowest odd check and uses the original row intersections for the packing bound. The [discovery run](results/discovery.csv) reconstructs the witnesses. The [exclusions](results/cpp.csv) check the supplied supports and visit 888,090,200 nodes.

The [Python verifier](src/oracle.py) reads the challenge files directly. It eliminates syndrome columns at their highest bit. Each dependency contributes a kernel vector with a new largest coordinate. These vectors form a basis. A support lies outside the row space exactly when it overlaps some vector of that basis oddly.

This search places low-degree blocks first, anchors their last position and branches on the highest odd check. A table stores every one-qubit and two-qubit tail by syndrome, retaining all collisions. The [transcript](results/python.csv) records 222,333,356 visited prefixes and 6,173,154 tail lookups.

## Why can the second search pack more checks?

For these codes, two distinct checks of the same type share at most one qubit. The second program verifies this condition before using it. If that qubit has already been selected, neither check can use it again. The two rows are disjoint on the remaining positions.

The search removes just these intersections when descending a branch and restores them on return. It also removes intersections through blocks excluded by the root order. It may retain intersections through unavailable sibling choices. Retaining them can weaken the bound but cannot discard a valid completion.

The [three interpreter modes](results/modes.csv) produced byte-identical transcripts for all 28 minima and all 174 corruptions.

The two searches share no implementation code. The [negative tests](results/negative.csv) cover dimension and distance changes, deleted entries, repeated columns, invalid supports and stabilisers presented as logical operators. Six cases add stabilisers to valid witnesses in both sectors. These operators still have the right syndrome and logical action. The searches reject their claimed minimality.

## Formal scope

The [formal source](lean/CyclicChecks.lean) imports only Init. Each natural number encodes a binary row. Clearing the lowest set bit counts the weight. Every pair of opposite rows is checked directly to meet in zero or two positions. A separate parity test uses 1,024-bit fields and ten rounds of shifting and exclusive OR.

Elimination preserves the row space. A triangular list of nonzero rows with distinct pivots gives an independent spanning list. A nonzero remainder proves that a witness lies outside that space. The proofs also check the dimension, row and column weights, reduced score fractions and all 1,298 positions in the two witness orbits across the fourteen codes.

The search lemmas cover forced choices, disjoint rows, branch splitting, the stabiliser cut and the implication from closed roots to the distance lower bound. The two executable verifiers establish the numerical exclusions. The formal development does not replay their search trees.

The [build and fresh replay](results/formal.txt) both returned zero. The [audit](results/axioms.csv) lists all 268 named theorems. Fourteen use no axioms. The rest use subsets of propositional extensionality, classical choice and quotient soundness.

The [source check](src/emit.py) rebuilds all concrete statements from the exported matrices and compares the resulting text with the module. The proof development, cyclic lift routines and verification programs extend earlier work in this series.

## Local checks

From the study directory, use Bash, an x86-64 C++17 compiler with the GNU bitset extensions and population count, Python 3.10 or later, and Lean 4.37.1. The formal phase expects the fresh kernel checker at `$HOME/.local/bin/leanchecker`.

```bash
sha256sum -c SHA256SUMS
bash verify.sh
```

The [script](verify.sh) runs the phases in sequence. For one phase, give its name as an argument, for example `bash verify.sh replay`. It uses a temporary directory under the study root. The formal phase also creates build products under the proof directory.

| Phase | Checks |
|:--|:--|
| replay | Regenerate the matrices, compare capacities, verify and rediscover both witnesses, repeat the negative tests and match the proof input |
| python | Repeat the full independent search with isolation, optimisation and warnings treated as errors |
| census | Verify the weight-five and small weight-six bounds by checking opposite logical pairs at every orbit representative |
| formal | Build with warnings as errors, replay the module in a fresh kernel and check the axiom list |
| audit | Compare saved ranks, parameters, distances, mutation counts and coverage |

The matrices and coordinates suffice for offline reproduction. To check the original templates too, place the eight public files listed in the [construction study](WHY_PEEL.md) in one directory and pass that directory to `src/construct.py`. The 472-qubit source orders coordinates by copy, so the conversion sends 8i + j to 59j + i.

## Challenge files

The [schema check](results/schema.txt) uses the [public challenge schema](https://github.com/unitaryfoundation/qldpc-challenge/blob/main/schema/code.schema.json). To repeat it with the optional jsonschema package, give the downloaded schema file to `src/schema.py`. The program checks its digest before validating each record.

Run `python3 -I -B src/export.py codes.zip` to reproduce the [export list](results/export.txt). Each file in the archive is byte-for-byte identical to the corresponding study file. Attribution is anonymous. The archive has not been submitted.
