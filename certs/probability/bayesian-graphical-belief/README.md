# Exact inference and belief propagation certificates

On a four-cycle with edge weights `[[5, 2], [2, 2]]`, every belief
propagation message can be at a fixed point while the marginal is wrong.
The probability of state zero is `4/5` by loopy BP and `1037/1297` by
enumeration. The gap is exactly `3/6485`.

This repository checks where marginalization, message passing and clique
factorization agree. Python uses integers and reduced fractions. Independent
C11 programs enumerate the small graphs, contract pairwise tables and
reproduce a binary32 underflow.

## Run the checks

Use Linux, Python 3.10 or later, a C11 compiler with address and undefined
behavior sanitizers, Make and `sha256sum`. Python needs only its standard
library. The build sets `OMP_NUM_THREADS=1` and `WEIGHTS=0`.

```sh
make verify         # recompute the 38 certificates in Python
make check          # all Python modes, native checks, sanitizers and hashes
make bench          # time the available instruction sets
make clean
```

`make test` runs every Python file with `-I -B`, `-I -O -B` and
`-I -B -W error`. To run individual suites, use `make native-test`,
`make sanitize`, `make mutations` or `make corruptions`.

## Exact inference

Each row below has two certificates, one without evidence and one with the
listed observations. `Z_E` sums the unnormalized joint over compatible
states. The Bayesian networks have `Z = 1`. Factor entries follow the scope
order, with the last variable changing fastest. States start at zero.

| Graph | Evidence | Z | Z_E | Orders per case |
|---|---|---:|---:|---:|
| Chain | B=0, F=1 | 1 | 18881203/102400000 | 3 |
| Mixed-cardinality tree | D=1, C=2 | 341/10 | 49/18 | 4 |
| Collider | E=1 | 1 | 9551/16170 | 4 |
| Deterministic parity | D=0 | 1 | 1/2 | 4 |
| Diamond | D=1 | 1 | 8563/18000 | 3 |
| Alarm | call1=1, call2=1 | 1 | 2084100239/1000000000000 | 4 |
| Asia | scan=1, dyspnea=1 | 1 | 176675261/2500000000 | 4 |
| 2×2 Ising | x00=1 | 1954/9 | 772/9 | 3 |
| 3×3 Ising | x00=1, x22=0 | 198330080/81 | 1186880/3 | 4 |
| Four-cycle | C=0 | 1297 | 1037 | 3 |

[Exact inference](src/inference.py) compares a joint-state scan with
bucket elimination in forward, reverse, rotated and min-fill order, removing
duplicates. Each order gets a partition-only call and a call for every
singleton, including clamped variables. All **476 calls in 72 order runs**
give zero residual. This tests the listed permutations. The general
order-invariance argument follows from distributing finite products over
sums and commuting the hidden-variable sums.

Min-fill triangulation and a maximum-overlap spanning tree give the clique
tree. Every variable must occupy a connected subtree. Two passes of
unnormalized Shafer–Shenoy messages give beliefs `β` and separator tables
`μ`. Both endpoint beliefs must sum to the same `μ` on their intersection.
The checker compares **all 666 entries** in 72 clique and 52 separator tables
to enumeration. It also checks that each table sums to `Z_E` and that

$$Z_E = \frac{\prod_i Z_{C_i}}{\prod_{(i,j)} Z_{S_{ij}}}.$$

Here the totals come from calibrated tables. The quotient alone cannot
detect a broken decomposition. [A separate C enumerator](csrc/enumerate.c)
uses checked unsigned 64-bit arithmetic after clearing denominators.
[Its comparison driver](tests/crosscheck.py) checks 1,548 compatible states,
228 singleton entries, every clique and separator entry, and all five tree
MAP assignments. Seven boundary tests cover invalid input and overflow.

To query a joint posterior, supply a full elimination order. The retained
axes are skipped and the answer uses the requested axis order.

```sh
python3 -I -B - <<'PY'
import sys
sys.path.insert(0, "src")
from examples import alarm
from inference import ve

graph = alarm()
z, joint = ve(graph, ("intrusion", "quake"), {"call1": 1, "call2": 1},
              tuple(reversed(graph.cards)))
print(z, joint.scope, joint.values)
PY
```

## Tree propagation and clique factorization

[Tree BP](src/tree.py) sends a final message once all dependencies from the
previous round are ready. Completion of every directed edge takes the
diameter of the bipartite variable–factor tree. Individual numerical beliefs
can stabilize earlier. Max-product stores a whole maximizing factor row so
that tied choices remain compatible. Exhaustive scoring checks both marginal
tables and the decoded assignment over 432 states in total.

| Tree | States | Rounds = diameter | MAP weight |
|---|---:|---:|---:|
| Chain | 64 | 11 | 50421/163840 |
| Mixed cardinalities | 288 | 8 | 7/4 |
| Collider | 32 | 5 | 54/385 |
| Parity | 16 | 5 | 1/4 |
| Alarm | 32 | 5 | 936742700619/1000000000000 |

[Hammersley–Clifford checks](src/markov.py) use the undirected graph that
joins variables sharing a factor. On eight strictly positive graphs the
checker enumerates all disjoint sets with nonempty A and B separated by C,
counting each unordered pair once. Other variables are marginalized out.
All **948,172** cell identities across **5,501** separations satisfy
`p(a,b,c) p(c) = p(a,c) p(b,c)` exactly.

For the reverse direction, `markov.from_joint` takes a positive joint table
and graph alone. Multiplicative Möbius inversion around the all-zero state
recovers interactions. Every nonclique interaction must equal one. The
product of the remaining terms must reconstruct every normalized cell.

## Five failure witnesses

| Witness | Check |
|---|---|
| Loopy BP | On the opening four-cycle the normalized message `(2/3, 1/3)` survives all eight directed updates. The Bethe partition is 1296 and the exact partition is 1297. |
| Broken running intersection | In the path `AB — BC — CD — DA`, A occurs at disconnected ends. Local separators agree, but duplicating A gives `Z = 2333` and `P(A=0) = 1555/2333`. Strict calibration rejects the path. |
| Missing positivity | On the cycle, uniform bits u,v give `(A,B,C,D) = (u,u,v,u xor v)`. Both nonedge Markov checks pass in all 32 cells. Every edge projection of 0001 occurs in the support. Any nonnegative clique product would give 0001 positive weight, yet its mass is zero. |
| Forged MAP | Chain assignment 010101 scores `3/64000`. Exhaustive comparison rejects it against 000000. |
| Binary32 underflow | With initial mass `(2/3, 1/3)` and kernel `[[7,2],[2,4]]/512`, 60 steps give `Z = 2^-360`. Raw mass vanishes at step 25. C verifies that 0/0 produces NaN. Rescaled forward–backward smoothing has maximum absolute error `2^-24` across 61 time points. |

Only the last experiment uses floating point for inference. It assumes
IEEE binary32 with gradual underflow and round-to-nearest. The test compares
all 122 rescaled probability bit patterns to a separately rounded trace.

## Native kernels

[The C API](csrc/bp.h) contracts a source-by-destination table with a local
vector and incoming messages. Sum-product and max-product operate on
nonnegative `int64_t` numerators. Keep the product of the input denominators
separately. There is no rounding or saturation. Viterbi max-sum takes signed
integer log scores in a common unit. Both maxima select the least source
index on ties. Range checks precede output writes. The sum of weighted row
maxima is conservative and can reject some representable sums.

The build uses `-std=c11 -O3 -Wall -Wextra -Werror`. On x86 with compiler
support for target attributes, runtime dispatch selects AVX-512F, AVX2 or
scalar code. Wide products use 32-bit partial products. Scalar loops cover
tails and other architectures.

[The rational oracle](tests/native.py) checks 525 cases, including 399
exhaustive enumerations, with 1–128 states and up to 128 nodes. Across 4,653
updates, all **69,517 integers per path** matched exactly on scalar, AVX2,
AVX-512F and automatic dispatch. The suite also checks seven invalid inputs.

One single-thread run measured millions of table cells per second.
The benchmark reuses a 64×256 table with two incoming messages and narrow
multiplicands. It times range checks and contractions, excluding table setup.
Each entry is the median of five batches of 1,536 updates. Machine load,
dimensions and operand widths affect speedups.

| Operation | Scalar | AVX2 | AVX-512F |
|---|---:|---:|---:|
| Sum-product | 2040.03 | 4891.32 (2.40×) | 6249.27 (3.06×) |
| Max-product | 2365.88 | 3012.07 (1.27×) | 5378.46 (2.27×) |
| Max-sum | 2053.01 | 3553.99 (1.73×) | 6472.69 (3.15×) |

## Replay and scope

[The corpus](data/certificates.jsonl) holds 20 inference records, five
tree records, eight positive Markov records and five obstructions. Each
line is canonical JSON with sorted keys and reduced rational strings.
`python3 -I -B src/verify.py FILE` recomputes the fixed examples and compares
bounded byte strings in order. Even equivalent reformatting fails. Use the
Python functions for new graphs. Exhaustive enumeration and separation
checks are exponential. The native message API handles pairwise tables.

The suite includes 40 unit tests. All 124 targeted single-site source
mutations triggered a failed invariant or changed a valid result. All 612
distinct damaged files were rejected, including 380 individual field edits.
These counts describe the checked fixtures and edits.

After intentional changes, `make regenerate` rewrites the corpus. Review
and stage changes before `make manifest`. `SHA256SUMS` covers every tracked
file except itself.

Licensed under [Apache-2.0](LICENSE).
