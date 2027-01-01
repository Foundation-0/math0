# Second-order arithmetic in the inverse limit of the Laver tables

This package proves, and checks in Lean 4, that the inverse limit of the finite Laver
tables defines the natural numbers, all sets of naturals, membership, order and addition.
The formulas use only the binary operation, with no parameters.

No large cardinal and no assumption on the period of `1` is used.

## What is proved where

| Statement | Lean | Paper proof |
|---|---|---|
| Left distributivity, `a * 1 = a + 1` and reduction maps, all `m` | yes | yes |
| Composition is definable, and its nonidentity idempotents are `-2^k` | yes | yes |
| Order, successor and membership formulas in the limit | yes | yes |
| Every set of naturals has a unique code | yes | yes |
| Partition lemma for all `i, j`, and the formula for addition | yes | yes |
| The limit has no nontrivial automorphism | yes | yes |
| Formula for multiplication of numbers | no | yes |
| Translation back into second-order arithmetic | no | yes |
| Remarks on countable subalgebras | no | yes |

`MATHEMATICS.md` contains the formulas and proofs.

## Reproduce

Run `sh reproduce.sh`. It needs Python 3 and the Lean toolchain named in
`lean/lean-toolchain`. The Lean code imports only the core library.
`reproduce.sh` also needs `leanchecker` on `PATH`.

## Files

- `lean/`: the package `LaverInverseLimit`, plus `Audit.lean`, which prints axioms.
- `py/verify_laver.py`: exact checks on the tables of width 1 to 8, and on partitions up to width 12.
- `results/`: recorded output.
- `SHA256SUMS`: hashes of all files.

## Companion paper reconstruction

[The Drápal-threshold companion](../laver-second-order-arithmetic/README.md) (#360) supplies a written multiplication argument, finite checks and a text-only uncompiled blueprint with custom axioms. The present package is the compiled implementation for the statements in its table above; no extra formal coverage is implied by the companion.
