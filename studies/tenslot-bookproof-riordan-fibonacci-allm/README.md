# Ten-Slot Book Proof: Riordan-Fibonacci Decomposition

This study contains a self-contained Lean 4 formalization of four families of exact identities, together with an independent Python checker. The Lean file imports only `Init`. It contains 117 public theorems in the namespace `TenslotBookproofRiordan`, with no `sorry`, no `admit`, no `axiom`, no `native_decide`, and no `set_option`.

## What the 117 theorems establish

Section 1 builds binomial coefficients, Fibonacci numbers, Riordan numbers, and the decomposition sequences `d1`, `d2`, `d3`, `d4`. It proves Cassini's identity, the Fibonacci addition law, the Riordan recurrence, and concrete binomial sums up to `m = 8`, including `D(8, 3) = 610` and `D(8, 4) = 1094`.

Section 2 defines the derivative coefficients of a product of linear factors and proves the Leibniz pigeonhole vanishing laws. It also proves the algebraic pair-difference identities used to cancel balanced pairs.

Section 3 defines the characters of `(Z/2)^m` as Boolean lists and proves character multiplicativity, orthogonality over the full group, the sum over all group elements, and idempotence of the projector onto the trivial character.

Section 4 proves cleared-denominator Vandermonde and Lagrange residue cancellations for `n = 2`, `n = 3`, and `n = 4`, including the degree-lowering and linear identities.

## Files

`lean/TenslotBookproofRiordanCore.lean` holds the 117 theorems. `lean/check_axioms.lean` prints the axiom dependency of each theorem. `verify_tenslot_bookproof_riordan.py` recomputes the identities with integers and exact fractions, and includes 15 negative mutation traps. `lean-toolchain` pins Lean 4.37.1. `SHA256SUMS.txt` lists the checksums of the five source files.

## Reproducing the Lean check

Compile the core with warnings treated as errors, then check axioms against the fresh object file:

```
lean -DwarningAsError=true -M 2048 -j 1 -o /tmp/lean_check_pr67_pkg/TenslotBookproofRiordanCore.olean lean/TenslotBookproofRiordanCore.lean
LEAN_PATH=/tmp/lean_check_pr67_pkg lean -M 2048 -j 1 lean/check_axioms.lean
```

The axiom report has 117 lines. Every line lists either no axioms or only the standard Lean axioms `propext`, `Quot.sound`, and `Classical.choice`.

## Reproducing the Python check

Run the verifier in each of the three interpreter modes and compare the stdout checksums:

```
python3 -I -B verify_tenslot_bookproof_riordan.py
python3 -I -O -B verify_tenslot_bookproof_riordan.py
python3 -I -B -W error verify_tenslot_bookproof_riordan.py
```

All three modes print the same 37,555 passing checks, including the 15 negative traps, and finish in under one second. Verify file integrity with `sha256sum -c SHA256SUMS.txt`.
