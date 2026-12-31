# Reproducing the capacity and distance checks

The fifteen files in [data/codes](data/codes/) contain the full matrices and two logical operators each. The [audit](results/audit.txt) summarises the runs. A local verifier can reproduce the calculations without a network connection.

## Inputs

The [board snapshot](data/board.csv) contains 6,356 entries labelled exact and 2,554 labelled as upper bounds. The [extractor](src/board.py) reads the [public index](https://qecchallenge.com/data/index-boardrows.json). On 27 December 2026 its SHA-256 digest was `b5f18d87aa78c1acb1379ef873a8311f448fe5c86a8299a1a13a23c78e75b140`.

The [earlier list](data/prior.csv) consists of eight initial codes, the separate 126-qubit result, 35 subsequent codes and 48 later improvements. Every entry receives its listed distance. The test makes no assumptions about layout, decoding cost or circuit depth.

For fixed weight and distance limits, remove ineligible entries. The length and dimension of a direct sum are the respective sums of the block lengths and dimensions. Its minimum distance is the smallest block distance. Its heaviest check sets the weight.

Let F(b) be the maximum logical count with at most b physical qubits. Leave a qubit unused or remove the last eligible block, of length m and dimension j. From F(0) = 0 the recurrence is

```text
F(b) = max(F(b−1), max over eligible m ≤ b of F(b−m) + j).
```

The [comparison](src/compare.py) repeats the calculation by adding one block type at a time. It checks equality at every intermediate budget. The column `prior_sums` includes the earlier list. The column `other_sums` adds all the other new codes. Each block can appear any number of times.

The score column for previous codes allows any distance under the same length and weight limits. A direct sum cannot score higher than its best block. Replacing every block distance by the minimum can only decrease the mean score weighted by length.

## Regenerating a lift

The [source patterns](data/templates.json) record the first row of each block, the source period and the public file digest. A pair [j,s] places a one at jp + ((i+s) mod p) in copy i. The 472-qubit source numbers qubits by copy first. Its column index 8i + j becomes 59j + i before taking the pattern.

The [coordinates](data/points.json) specify the period, shift tuple and random seed for each selected point. The [construction replay](src/construct.py) derives the linear forms from the cancelling pairs, replays the draws and checks the cycle filters, expanded matrices and connectivity. Here `passed` counts draws surviving the cycle tests after any unit reduction.

The search used the pair-partition construction of Okada and Kasai. The [mechanism study](WHY_PEEL.md) links the five public matrices, including the sparse patterns from other contributors. The shift solver, the board extractor and the elimination lemmas extend earlier work in this series. The two distance programs share no source code.

## Why the distance exclusions are exhaustive

An X operator is a binary vector. Its syndrome lists the Z checks it meets oddly. A logical X operator has zero syndrome and lies outside the X row space. Exchange the two sides for logical Z. Each witness meets those conditions. For the lower bound each search asks whether any such vector exists with weight at most one less than the witness weight.

1. If a check is odd, a completion must include one of its available qubits. Partition completions by the first such qubit. Forbid earlier choices in the later branches.

2. A set of odd checks with disjoint supports requires at least that many extra qubits. Any disjoint set suffices for this lower bound. If all columns have odd degree, the sum of the checks also rules out every odd total weight.

3. At zero syndrome a support outside the stabiliser space is a logical operator. A nonempty support inside that space cannot be a proper subset of a shortest logical operator. Removing it preserves the syndrome and logical class while decreasing weight.

4. Translation within every block preserves both check lists. A minimum support can be shifted so that a chosen qubit in its first occupied block lies at the selected end of that block. Both programs verify the permutation. The [unrestricted run](results/roots.csv) also tries every possible first qubit without translation.

The [C++ search](src/linear.hpp) eliminates physical rows at their lowest occupied bit. It branches on the first odd check, records excluded qubits by depth and reduces each zero-syndrome support against the stabiliser basis. The [discovery pass](results/discovery.csv) reproduces the actual supports. The [exclusion pass](results/cpp.csv) validates supplied witnesses and visits 179,404,673 nodes.

The [Python search](src/oracle.py) eliminates syndrome columns at the highest bit. Every dependent column produces a kernel vector with a new largest coordinate. These vectors span the kernel. A candidate lies outside the row space precisely when it has odd overlap with some kernel vector.

This search puts low-degree blocks first and anchors the last position. It branches on the highest odd check. With at most two positions left, a table gives every possible tail of the required syndrome, retaining collisions. The [transcript](results/python.csv) counts 199,546,948 prefixes and 19,453,031 lookups across both sides.

The [negative tests](results/negative.csv) include a change of dimension, deletion of a matrix entry, repeated indices and invalid witnesses. One test adds stabilisers to both minimum operators of the 352-qubit code. The resulting witnesses still represent logical operators. Only the distance search detects that they are too heavy.

## Formal scope

The [formal development](lean/CyclicChecks.lean) imports only Init. Natural numbers encode binary rows. Bit j denotes qubit j. The parity test packs rows into 512-bit fields. Multiplication replicates a row across the fields. After intersection, nine rounds of shifting and exclusive OR place the parity of each field in its lowest bit. Every checked row has fewer than 512 available positions.

Elimination preserves the row space. A triangular list with distinct pivots is independent, and a nonzero remainder proves nonmembership. The concrete proofs verify ranks, dimension, check weights, column degrees, commutation and scores. Translation preserves both row spaces. The witness checks cover all 1,074 translated positions, counting both sectors.

The general search lemmas prove the forced choice, disjoint-check bound, stabiliser cut, branch split and implication from closed roots to a distance bound. The two executable searches establish the numerical lower bounds. The formal proof does not replay the complete search trees.

The [axiom audit](results/axioms.csv) lists all 254 theorems. Fifteen use no axioms. The others use subsets of propositional extensionality, classical choice and quotient soundness. No additional axioms or proof placeholders occur.

## Local verification

Use Bash, an x86-64 C++17 compiler with the GNU bitset extensions and population count, Python 3.10 or later, and Lean 4.37.1. The fresh checker must be available at `$HOME/.local/bin/leanchecker`. The verification script runs phases in sequence. Run these commands from the top of the extracted study.

```bash
sha256sum -c SHA256SUMS
bash verify.sh
```

A single phase can be selected with `bash verify.sh replay` or a name below. The formal phase creates build files in the proof directory.

| Phase | Checks |
|:--|:--|
| replay | Coordinates, comparison, both C++ passes, neighbouring points, negative tests in three interpreter modes and the formal encoding |
| roots | Independent choice of every physical qubit as a root in the C++ search |
| python | Full Python exclusions under isolation, optimisation and warnings treated as errors |
| census | Short operators and opposite operators at every unit orbit, checked independently as they are generated |
| formal | Build with warnings treated as errors, fresh kernel replay and theorem audit |
| audit | Agreement of the saved transcripts and code parameters |

The [exporter](src/export.py) creates a separate archive with unused board filenames. Run `python3 -I -B src/export.py codes.zip` to reproduce it. The name `396-36-11-b.json` distinguishes the weight-five matrix from the existing weight-twelve entry.

The [schema check](results/schema.txt) used the [public schema](https://github.com/unitaryfoundation/qldpc-challenge/blob/main/schema/code.schema.json) and the optional jsonschema package.

To repeat that check, give `src/schema.py` the downloaded schema file. Its digest is pinned in the script. To check the five source digests and every original matrix, pass a directory of the five unmodified source files to `src/construct.py`. Each source filename is the corresponding key in the template file followed by `.json`.
