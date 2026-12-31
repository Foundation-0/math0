# Sparse event bitfield coding bounds

This folder holds proofs, Lean 4 theorems, and exact Python checks for four discrete coding and scheduling problems on sparse binary event streams. It covers two-level bitfield masks, first-in first-out (FIFO) queue output fibers, unequal-cost prefix codes, and layered parallel wave scheduling. It is for readers who want reproducible bounds with no external software dependencies.

All proofs sit in [PROOFS_AND_BOUNDS.md](PROOFS_AND_BOUNDS.md). The integer and combinatorial cores of key theorems are proved in Lean 4 using only the built-in `Init` library, and finite grids are checked with exact integer, rational, and outward-rounded interval arithmetic in Python's standard library.

## Summary of results

| Problem | Main verified result | Lean kernel | Python checks |
|---|---|---|---|
| 1. Folded two-level bitfields | Two-level coding beats raw `m`-bit blocks iff `mq + f0 > 1 + 1/C` (for `m = 8`, `8q + f0 > 1 + 1/C`). Under a stationary `(p, beta, gamma)` Markov chain, block size `m*` is decided by dyadic thresholds when two-level coding beats raw, with leading-order `m*` near `sqrt((1/C + beta * sigma) / (p * (1 - beta)))`. | `two_level_crossover`, `two_level_crossover_m` | 39,782 checks across 7 groups |
| 2. FIFO overflow-carry queue | Each drained queue output fiber factors as a product of Catalan-type counts over runs of ones. Worst-case side information per burst (`A >= 1`) is `R_B = log2 min_{x>1} (x + ... + x^B)/(x - 1)` bits (`R_2 = log2(3 + 2*sqrt(2))`, about `2.5431` bits/burst). Overflow-only bursts (`A >= 2`) have no finite worst-case rate. | `fifo_conservation`, `fifo_conservation_drained`, `occ_all_ones_iff` | 33,649 checks across 4 groups |
| 3. Unequal-cost prefix codes | For binary costs `(1, k)` with `k >= 2`, capacity strictly exceeds `2 / (1 + k)`. For general integer costs, the gap above `(log2 m) / c_bar` equals `D2(u || p*) / c_bar`, with matching variance bounds above and below. Two dynamic programs solve the per-codeword horizon budget and the total-cost sum budget. | `root_identity`, `Pk_neg_of_pow_le`, `dp_upper`, `dp_attained` | 11,809 checks across 4 groups |
| 4. Window-coalesced waves | Against per-window optima, the sharp ratio is `1` when `C <= W` and `2 - 1 / min(W, m)` when `C > W`. Against the global chain-DAG optimum, the ratio is bounded by `min(W, max(min(T, C), 1 + min(T, max(C - W, 0)) * (1 - 1/W)))`, attained whenever `W <= m`. Sharp skew and Gini bounds are included. | `waves_le`, `competitive_upper`, `witness_tight`, `gini_layer` | 103,200 checks across 5 groups |

An additional Python group (`controls`, 5 checks) verifies that deliberately broken variants are rejected and that the checker raises on failure.

## Files

| File | Contents |
|---|---|
| `Eim1CodingBounds.lean` | Standalone Lean 4 file (imports nothing beyond `Init`) proving 13 theorems in namespace `Eim1`, with `#print axioms` checks at the end. |
| `verify_eim1_pure_math.py` | Standard-library Python verifier running 188,445 exact checks across 21 groups (uses `int`, `Fraction`, and outward-rounded rational intervals for `ln` and `exp`). |
| `PROOFS_AND_BOUNDS.md` | Full proofs, tables, modelling definitions, corrections, and audit notes for all four problems. |
| `SHA256SUMS` | SHA-256 digests for the other four files in this folder. |
| `README.md` | This overview and reproduction guide. |

## Verification and reproducibility

Run from `sparse_event_coding_bounds/`:

```bash
$HOME/.elan/bin/lean Eim1CodingBounds.lean
python3 -I -B verify_eim1_pure_math.py
python3 -I -O -B verify_eim1_pure_math.py
python3 -I -B -W error verify_eim1_pure_math.py
sha256sum -c SHA256SUMS
```

Recorded results (Lean `4.37.1`, Python 3 standard library only):

- `lean Eim1CodingBounds.lean` exits `0` with 13 theorems, no `sorry`, no custom axioms, and no `native_decide`. Eleven use `[propext, Classical.choice, Quot.sound]`, `Eim1.dp_attained` uses `[propext]`, and `Eim1.witness_tight` uses none.

- All three Python modes exit `0` and print `ALL PASS: 188445 checks in 21 groups`. Output is byte-identical across modes (SHA-256 `6be1f6de11295cc6207f2a9715bc039fd30e1631ff0345c614a2847725a307f4`).

- `verify_eim1_pure_math.py` has zero bare `assert` statements, so `-O` skips no checks. Decisions use exact `int`, `Fraction`, or rational interval arithmetic; floats appear only in sampling probabilities and formatted summaries.

## Scope and limits

These proofs apply classical tools (Markov chains, ballot and cycle-lemma counting, Kraft's inequality, cumulant Taylor bounds, and rounding bounds) to the four discrete models defined in `PROOFS_AND_BOUNDS.md`. No new general mathematical theorem or priority claim is made.

The Lean file formalizes the 13 integer and combinatorial kernels listed above, not the analytic arguments (shape of the two-level objective, asymptotic side-information rate, relative-entropy gap and variance bounds) or the cycle-lemma counting. Those proofs live in `PROOFS_AND_BOUNDS.md` and are checked on finite grids by Python.

The raw matrix behind three reference figures in `PROOFS_AND_BOUNDS.md` Section 5 (the weight-class cost `2289/346`, the permutation count, and the `20.13%` dividend) is absent from this folder, so those figures are not verified here.

Open questions listed there are unimodality of the weight-class code, the exact Gini curve between attained points, and the exact global wave ratio for `W > 8` outside the covered cases. No CI workflow is added, so checks do not run automatically on GitHub.
