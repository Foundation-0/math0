# Graph flow and matching certificates

A feasible flow proves a lower bound. A cut of the same value proves optimality.
This repository checks both witnesses using integer and rational arithmetic. It
also checks matching, path and cut-tree certificates, including obstructions
that prove a requested solution cannot exist.

The [89 examples](data/certificates.jsonl) are self-contained. Each line holds
a graph and a proof, or a reproducible counterexample to a numerical check.
The Python verifier uses only the standard library. An independent C11 kernel
checks integer flows, cuts and residual reachability.

## Run

Use Python 3.10 or newer. The native build targets Linux and needs Make and a
C11 compiler. The full check also needs address and undefined-behavior
sanitizers, `sha256sum` and the usual shell utilities.

```sh
python3 -I -B src/verify.py           # check the bundled records
python3 -I -B src/verify.py file.jsonl
make verify                           # also regenerate and compare bytes
make test                             # unit, mutation, corruption and native tests
make check                            # checksums, sanitizers and all three Python modes
make bench                            # measure available native kernels
```

For example, two arcs in series carry exactly two thirds of a unit. Cutting
the first arc proves that the flow is maximum.

```sh
python3 -I -B src/verify.py - <<'JSON'
{"kind":"max_flow","n":3,"edges":[[0,1],[1,2]],"capacities":["2/3",1],"flow":["2/3","2/3"],"s":0,"t":2,"S":[0],"T":[1,2],"value":"2/3"}
JSON
```

A rejected record stops the stream with exit status 1 and a line number.
[Record format and proof rules](FORMAT.md) describes every field, arithmetic
domain and size limit. The generators build examples independently of the
proof checks. They cover selected graph families and do not implement a
general matching solver.

## Exact results

| Witness | Records | Selected result |
|---|---:|---|
| Max-flow / min-cut | 16 | Diamond 46/35, dense 25-vertex graph 2249/30, layered 38-vertex graph 73/3 |
| Augmentation schedules | 5 | 2,048 unit steps on a diamond, 73 steps on the longest rational proxy |
| Circulation / Hoffman | 4 + 4 | Four feasible circulations and four cuts with inbound floor exceeding outbound ceiling by 1/3 |
| Hall | 4 + 4 | Four perfect matchings and four obstructions, including 8 left vertices with only 3 neighbors |
| König–Egerváry | 8 | Matching and cover sizes agree in every case, with a maximum of 12 |
| Tutte–Berge | 5 | Petersen 5, generalized Petersen G(11,2) 11, three odd blossoms and one even component after deleting a hub give 8 |
| Fractional matching | 6 | Triangle 3/2 versus 1 integral, square 2 in both problems |
| Menger | 10 + 9 | The same graph admits 8 edge-disjoint paths but just 1 internally vertex-disjoint path |
| Gomory–Hu | 10 | 54 fundamental cuts and 262 unordered pairs, including a minimum cut of 10,000,000,000,000,001 |
| Rounding failures | 4 | A unit gap and a unit imbalance disappear in each of binary32 and binary64 |

The longest bad diamond schedule alternates the direction of a residual
unit arc between branches of capacity 1,024. With branch capacity 2ᵏ this
takes 2ᵏ⁺¹ augmentations. The irrational example uses three **finite rational**
approximations. All three prescribed schedules stall below 3 with an exact
optimum of 20. No run with rational input establishes nontermination.

The fractional witnesses pair edge weights with dual vertex prices. Half a
unit on every edge of an odd cycle beats any integral matching. The even
cycles are bipartite controls with zero gap. For binary64, adding one to
10,000,000,000,000,000 and then subtracting the original number yields zero.
The exact verifier detects the missing unit. Floating-point arithmetic is
confined to the rounding experiment and timing.

## What the tests check

* 41 unit tests include exhaustive searches over 729 directed networks,
  1,296 signed interval assignments, 512 bipartite graphs and all 64
  four-vertex simple graphs. Cycle search checks both hypohamiltonian examples
  before and after each single-vertex deletion.
* All 119 source mutants changed a verdict. Of those, 54 admitted a forgery
  and 65 rejected a valid proof. A crash fails the suite. The separate
  corruption suite rejected 1,222 distinct edited records across all 13 kinds.
  Tests include a forged cover missing one edge and a false split of an even
  component that preserves apparent Tutte equality.
* On a host supporting all three instruction sets, 127 differential cases
  produced 508 comparisons including automatic dispatch. All 100 full results
  and 27 expected errors agreed in every mode, with zero differing bits.
  There are 17 further binding checks. The integration tests scale all 16
  rational optima to integer units and reject the four rounding examples.

`make check` runs every Python file with `-I -B`, `-I -O -B` and
`-I -B -W error`, comparing deterministic standard output. It also exercises
a scalar-only build. Commands run serially with `OMP_NUM_THREADS=1`.
`SHA256SUMS` covers every tracked file except itself. After deliberate changes,
use `make data` to rewrite the examples if needed, stage new files and run
`make manifest`. Use `make clean` to remove local build products.

## Native performance

The [C interface](csrc/network.h) takes dense row-major matrices. It checks
capacity bounds and conservation, computes the directed cut, stores forward
residuals and runs bitset breadth-first search including reverse arcs. Runtime
dispatch selects AVX-512F, AVX2 or scalar. The [Python binding](src/native.py)
also allows an explicit choice. The limit is 2,048 vertices. A cut or any
incoming or outgoing flow sum above 2⁶³−1 produces an overflow error.

[One single-threaded run](data/benchmark.txt) measured millions of matrix
positions per second. Fill is the sampling probability for interior arcs.
Ratios use the scalar time for the same graph.

| Vertices | Fill | Scalar | AVX2 | AVX-512F | AVX2 speedup | AVX-512F speedup |
|---:|---:|---:|---:|---:|---:|---:|
| 64 | 10% | 210.22 | 470.24 | 589.74 | 2.24× | 2.81× |
| 257 | 50% | 150.17 | 899.41 | 1178.62 | 5.99× | 7.85× |
| 512 | 90% | 244.50 | 988.75 | 1355.69 | 4.04× | 5.54× |
| 1,025 | 25% | 197.19 | 625.16 | 672.66 | 3.17× | 3.41× |

Each entry uses the median of seven batches with rotating kernel order.
Timing includes the binding, dispatch, workspace allocation, matrix scan and
reachability search. Input packing and copying output arrays to Python are
excluded. Results depend on processor, compiler, memory and graph structure.
The build uses `-std=c11 -O3 -Wall -Wextra -Werror` without requiring SIMD
at startup.

Licensed under [Apache-2.0](LICENSE).
