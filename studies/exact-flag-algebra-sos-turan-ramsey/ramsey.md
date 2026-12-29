# Ramsey constructions and finite symmetry searches

All ten lower bounds **tie the corresponding comparator (N0)**. See [the source table](prior_art/ramsey.md) for the exact intervals, dates, attributions and source hashes. Every witness in `witnesses/ramsey_*.json` has a symmetric matrix with `-` on the diagonal. Digit `i` denotes the color avoiding a clique of order `sizes[i]`, starting at index zero. A valid matrix of order \(n\) gives \(R(\mathbf k)\ge n+1\).

For \((3,3,4)\), all 14 colored cyclic distance words on 29 vertices were recovered by backtracking through 14,211 nodes. These counts keep colors and the generator of the cyclic group fixed. The archive stores the first word, \(01021102222021\) for distances 1 through 14, extended by inversion. The upper bound 30 was already proved by Codish et al. The other nine matrices are imported published or public constructions.

## Searches for a one-unit improvement

The [C engine](search/ramsey.c) uses a 64-bit adjacency set for each color and vertex. For a candidate set \(S\), it enumerates cliques by their least vertex, recursing on the intersection of its neighborhood and the remaining suffix. For every edge \(uv\) changed to color \(c\), the increase in color-\(c\) flaws is the number of \((k_c-2)\)-cliques in \(N_c(u)\cap N_c(v)\). Each edge in an orbit is changed sequentially, so the net change counts overlaps correctly. For the supported range \(n\le63, 3\le k_c\le12\), four times \(\binom{63}{12}\) fits in signed 64 bits.

The unrestricted heuristic starts from a duplicated vertex of a seed coloring, samples moves biased toward a violating clique, temporarily forbids reversing a move and accepts some increases with a geometric integer threshold that periodically resets. All old edges can change. The best matrix is recounted from scratch in C. A positive score is a failed search. The [trial log](search/ramsey_trials.txt) records the color-wise counts, mode, block size, iteration limit and seed. Only zero-score matrices are eligible for independent verification. Exploratory runs used shorter prefixes, unnormalized versions of the same symmetry searches and seed 315 for 1,000-step extensions. They produced no improvement.

The following are the smallest numbers of forbidden cliques seen in the logged one-vertex growth trials. Each is positive. They are empirical minima with no optimality claim.

| Target | Attempted order | Flaws | Target | Attempted order | Flaws |
|---|---:|---:|---|---:|---:|
| (3,10) | 40 | 3 | (4,6) | 36 | 15 |
| (3,11) | 47 | 9 | (4,7) | 49 | 35 |
| (3,12) | 53 | 11 | (4,8) | 59 | 10 |
| (5,5) | 43 | 2 | (5,6) | 59 | 90 |
| (3,3,3,3) | 51 | 1 | | | |

## Exact searches inside restricted families

The [one-layer log](search/ramsey_groups.txt) covers 36 problem/group pairs across the nine open targets, at exactly the order needed for the first improvement. The [two-layer log](search/ramsey_blocks.txt) covers 17 more cases. **Every listed search returned zero solutions.** These are C search results with reproducible integer computations. No global upper bound is inferred. The independent JSON verifier checks the actual Ramsey matrices. It does not rely on these negative searches.

* A layer is a copy of a finite group \(G\), acted on by simultaneous left translations. Colors are preserved individually. With one layer the search exhausts all Cayley colorings for each listed group. With two layers there may also be one fixed vertex when the order is odd. The group generator builds explicit semidirect products, checks identity, bijective multiplication rows and associativity, and separates the isomorphism types at each order using the multiset, over all elements \(x\), of the order of \(x\) and all element orders in its centralizer. The count of types comes from [GroupNames](https://people.maths.bris.ac.uk/~matyd/GroupNames/). No downloaded code or graph catalogue is needed for the group searches.
* Assign one color to an entire orbit of unordered edges. A new forbidden clique must use a newly assigned edge. Applying a group element moves that edge to the orbit representative and preserves the partial coloring. Testing the representative's common neighborhood therefore suffices. Backtrack whenever that test fails.
* For even orders 36 and 40, the two-layer searches use all five groups each of orders 18 and 20. Independent right translations in either layer commute with the action. Minimize each internal word lexicographically under these translations and place the smaller word first. Among remaining right translations preserving the second word, discard a partial cross word only if its first established difference from a translate is lexicographically larger. This retains a solution whenever one exists.
* For odd orders \(2h+1\), the fixed vertex sees each layer in one color. Both layers cannot have that same color. In the two-color case, all \(2h\) neighbors would form a coloring for \((r-1,s)\) or \((r,s-1)\). The upper bounds for these smaller problems are at most \(2h\) in each row by [DS1.18, Tables Ia and Ib](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS1/pdf) and \(R(2,s)=s\). Swap layers to place the first color on layer one. In the cyclic case minimize the pair of internal words under simultaneous multiplication by a unit modulo \(h\). The cross word can then be rotated by translating one layer. A prefix larger than a same-length suffix of the assigned part rules out rotation-minimality. The noncyclic group of order 21 uses direct enumeration after fixing the two colors.
* For \((3,11),(3,12),(4,7),(4,8)\), the split alone forces an impossibility for any group. The first layer has size \(23,26,24,29\), respectively, at least \(R(2,11)=11, R(2,12)=12, R(3,7)=23, R(3,8)=28\). The cyclic tests for these rows are included for reproducibility. For \((5,5)\) both groups of order 21 were run, and for \((5,6)\) order 29 is prime. For four triangle colors on 51 vertices a fixed vertex would have 25 same-color neighbors containing a three-color triangle since \(R(3,3,3)=17\).

The finite computations concern exactly these actions at the tested orders. Larger orders need separate symmetry analysis. The counts after symmetry pruning should be read as existence tests.

## Reproduction

Use one CPU process at a time from the workspace root. The extra tests compare small exact clique counts with Python combinations, enumerate cyclic words directly, and compare pruned and unpruned searches at small orders. The optional `-mpopcnt` accelerates the binary on compatible x86 processors.

```sh
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
build=$(mktemp -d)
gcc -std=c11 -O3 -Wall -Wextra -Wpedantic -Werror search/ramsey.c -o "$build/ramsey"
python -I -B search/ramsey_tests.py "$build/ramsey"
"$build/ramsey" all 29 29 0 123 3 3 4 > "$build/334.json"
cmp "$build/334.json" witnesses/ramsey_3_3_4_29.json
python -I -B search/ramsey_groups.py "$build/ramsey" 1 > "$build/groups"
cmp "$build/groups" search/ramsey_groups.txt
python -I -B search/ramsey_groups.py "$build/ramsey" 2 > "$build/blocks"
cmp "$build/blocks" search/ramsey_blocks.txt
python -I -B search/ramsey_trials.py "$build/ramsey" > "$build/trials"
cmp "$build/trials" search/ramsey_trials.txt
```

To check live seed provenance optionally run `python -I -B search/ramsey_sources.py` with network access. This compares converted rows to the archived JSON without writing files. Add `--out DIRECTORY` to write the nine imports elsewhere.

The CLI takes `MODE N BLOCK STEPS SEED K1 K2 [K3 [K4]]`. In `count` mode pass \(N\) matrix rows on stdin, in `extend` mode \(N-1\), both with block size one. Other heuristic modes include `free`, `block` for simultaneous cyclic shifts, `product` for two cyclic factors, `dihedral` for a regular dihedral action, and `orbit` for an arbitrary group. In `block` mode setting the block size to \(N\) gives a circulant. Exact modes `all` and `first` use simultaneous cyclic shifts, the latter stopping after one success. The modes `group`, `bi`, `split`, `normalized` and `orbit` read an integer multiplication table on stdin with identity zero. They use the actions described above. The exit code is 0 for a valid matrix printed to stdout, 1 for zero search solutions or a failed candidate, and 2 for detected input or consistency errors.
