# Exact circuit and scan results

This Lean 4.36.0 package proves six results about operations in
[LoopedWSP](https://github.com/mbzuai-oryx/LoopedWSP/tree/faa5fa4f7fc5c0d82a7a47895ad7521d9cbc40dd/weights)
and [GroupMamba](https://github.com/amshaker/GroupMamba/blob/c1800ed2/classification/models/csms6s.py).
The proofs use only Lean's `Init` library. They concern the operations below.
They do not verify a model loader or a training run.

Run from this directory with the pinned toolchain.

```sh
lake build
lake env leanchecker --fresh LoopedCircuitExact
lake env lean AxiomAudit.lean
```

## Maze distances and gates

* `bipartite_mod3_min_modulus` separates a parent, the current cell and
  a child at distances `n, n+1, n+2`. On a bipartite grid each neighbor
  with a finite distance is one level closer or farther away. Modulo two,
  both directions have the same label. Every modulus of at least three
  separates the levels. A priority rule can then choose among parents.

* `tau_gate_quarter_margin` evaluates the difference of two rectified
  linear functions at `2(x + p/d) - 1/2` and one unit below it. For
  positive `d`, both binary inputs keep their outputs exactly when
  `4 |p| ≤ d`. The proof gives the failing input on either side.

* `maze_monotone_absorbing_2D` grows a set of visited cells by one
  horizontal or vertical step through open cells. The goal stays marked.
  Adding visited cells can only enlarge the next set. Starting at the goal,
  the search stabilizes within `H * W - 1` steps. A three-cell corridor
  attains the bound.

`Maze.radius` characterizes the first fixed time by reachability.
For a start first reached at distance `D`, freeze the search at that visit
and follow any shortest path back. The pair of visited set and pointer
first stops changing at step `2D`. An unrestricted search may still have
other branches to visit. The proof allows any choice of parent at a tie.

## Where the binary32 scores coincide

`parabolic_binary24_ulp_collapse` uses the 24 significant bits of binary32.
The left head of `maze.npz` at query `(s-1,s-1)` aims at `(s-1,s-2)`.
After division by the square root of eight, its exact score is 100 times
the squared norm of the target minus 100 times the squared distance to it.
Each immediate neighbor should therefore score 100 points less.

The position tables have 128 entries per axis. The theorem extends the
formula to larger coordinates and tests all four offsets, including the
one beyond the bottom edge. It describes a local arithmetic experiment.
A grid runner can mask out-of-bounds cells and use a different order of
operations.

| s | 2s² | Spacing at 2s² | Neighbor scores minus target, right, left, up, down |
|---|---:|---:|---|
| 1388 | 3853088 | 1/4 | -32, -32, 0, 0 |
| 1648 | 5431808 | 1/2 | 0, 0, 0, 0 |
| 2049 | 8396802 | 1 | 0, -128, 64, -192 |

Starting at `s = 3`, the first tie occurs at 1388 and the first tie
with all four neighbors occurs at 1648. These are first occurrences.
The gaps can change sign again. Spacing at `2s²` reaches one at 2048.
At 2049 both 8396802 and 8396803 are representable. The reversal comes
from rounding the large terms of the score.

`Stencil.lean` rounds to nearest with ties to even after each operation.
With `R` denoting this rounding and `A = 4634095 / 8192`, the order is

```text
q = R(A * (s-1))
x = R(q * i)
y = R(R(q - A) * j)
z = R((A/2) * R(R(i*i) + R(j*j)))
score = R(R(R(x + y) - z) * (11863283 / 33554432))
```

The last factor is the rounded reciprocal of the square root of eight.
The proof uses integers with 14 fractional bits through the dot product
and 39 after scaling. It checks the earlier sizes in blocks by kernel
reduction. Fusing operations or dividing directly can change the gaps.

## Prefix averages and transpose

`prefix_avg_blelloch_equiv` models one integer value per token.
Zero query and key projections give every visible token weight one.
The first pass of a Blelloch scan stores sums and counts in a balanced
tree. The second passes the accumulated prefix to each child. At index
`i`, the output is the sum of the first `i+1` values over denominator
`i+1`. This keeps the average exact for signed inputs and arbitrary lengths.

The two passes require at most `2(floor(log2 T) + 1) + 1` levels of
pair additions for positive length `T`. This counts parallel arithmetic
depth. The Lean lists specify the order of the leaves.

`cross_scan_transpose_adjoint` proves that flattening the transpose
sends cell `(r,c)` to slot `c*H+r`. Reading the result as `W` rows
of length `H` gives both inverse identities and the integer dot product
identity for the adjoint. Reading it as `H` rows of length `W` works
on squares. For unequal dimensions at least two, cell `(0,1)` reads
slot `W` where it should read `H`. On a 2 by 3 grid these slots are 3 and 2.
