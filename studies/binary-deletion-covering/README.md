# Exact binary single-deletion covering periods

A cyclic binary word of period `p` covers by single deletion when every target string of
length `n-1` is obtained by deleting one position from some cyclic length-`n` window of the
word. `M(n)` is the smallest period that does this.

`B_D = limsup n*M(n)/2^n` is the leading constant. This package proves the exact values
`M(2..7) = 2, 2, 6, 10, 16, 24`, brackets `35 <= M(8) <= 44`, and certifies the finite
witnesses in pure-`Init` Lean 4.37.1.

## Exact values

| n | M(n) | witness | ratio n*M(n)/2^n | minimality |
|:--|:--|:--|:--|:--|
| 2 | 2 | `01` | `1` | exhaustive Python + C |
| 3 | 2 | `01` | `3/4` | exhaustive Python + C |
| 4 | 6 | `001011` | `3/2` | exhaustive Python + C |
| 5 | 10 | `0001101101` | `25/16` | exhaustive Python + C |
| 6 | 16 | `0001010111011001` | `3/2` | exhaustive Python + C |
| 7 | 24 | `000100010110010101111011` | `21/16` | C forward-checking; Python re-checks coverage |

For `n = 2..6` minimality is re-proved exhaustively in Python by enumerating every cyclic
word up to the claimed period. For `n = 7` minimality comes from the C forward-checking
searcher `c_search/exact_mn_fc.c` (Python brute force at `n = 7` is infeasible); Python
re-verifies that the period-24 witness covers all 64 targets.

## The M(8) bracket

- Lower bound `M(8) >= 35`: the C searcher proves no covering word exists for any period
  `p <= 34`.
- Upper bound `M(8) <= 44`: the explicit witness
  `01101000011110111000100001010101011110100110` (period 44) covers all 128 targets,
  re-verified exhaustively in Python. Ratio `8*44/256 = 11/8`.

The exact value of `M(8)` is not claimed. A stochastic local search found covers at period
44 and above but never below 44, which is consistent with `M(8) = 44` but is heuristic only.

## Formalization

`lean/DeletionCovering.lean` is a standalone Lean 4.37.1 development using only `Init`,
with no Mathlib imports, no `sorry`, no custom axioms, no `native_decide` and no `partial`
definitions.

It defines `CoversByDeletion` (cyclic word, length-`n` windows, single-deletion coverage)
and proves the counting lower bound `p*n >= 2^(n-1)` by a pigeonhole argument on lists. It
kernel-checks (`by decide`) the covering witnesses for `n = 2..8` plus exact minimality for
`n = 2, 3, 4`.

## Exact Python verification

`verify_deletion_covering.py` uses only the standard library, exact integer arithmetic, no
floating point and no `assert` statements.

It re-checks every witness, re-proves minimality for `n = 2..6`, and verifies the `M(8)`
bracket. It certifies the construction and obstruction lemmas: product cover, runs-mod-3
balanced cover, VT perfect cover, local-statistic modulus bound, balance characterization,
and the VT shift-syndrome log-tax.

Negative controls reject tampered words, including a flipped-bit `n = 8` witness. The script
prints `RESULT PASS` and its output is byte-identical across standard, optimised and
warnings-as-errors interpreter modes.

## Replay

Run from this directory with the pinned Lean 4.37.1 toolchain and matching checker.

```bash
sha256sum -c SHA256SUMS
python3 -I -B verify_deletion_covering.py
cd lean && lake build && cd ..
```

The Python transcript is deterministic; the build creates a local `.lake` directory that is
excluded from the distributed files.

## Verification status

The Python verifier passes 3x parity (`-I -B`, `-I -O -B`, `-I -B -W error`) with identical
SHA-256 and empty stderr. The Lean development compiles with `lake build` exit 0, every
public theorem depends only on a subset of `[propext, Classical.choice, Quot.sound]`, and
`leanchecker --fresh` exits 0.

## Honest status

Prior art gives `1 <= B_D <= 8` (Pham, Ta and Vu) and `B_D <= 4` (product/VT threading).
This package does not improve the asymptotic upper bound; the gap `1 <= B_D <= 4` remains
open. The contributions are the exact new values `M(6) = 16` and `M(7) = 24`, the `M(8)`
bracket, and machine-checked certificates for all finite claims. Publication priority is
unverified and the work has not been peer reviewed.
