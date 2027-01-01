# Three-Wall Scaling Barrier: arithmetic model

This pure-`Init` Lean 4.37.1 study proves integer and rational-pair identities for proposed scaling formulas, finite-grid support and stencil identities, and integer shell comparisons motivated by modified SQG models. No continuum PDE, differential operator on a function space, essential spectrum, or Hardy inequality is formalized. The connection between these model identities and PDE behavior is unproved.

## Contents

- `ThreeWallScalingBarrier.lean`: 784 lines, 65 public theorems, `import Init` only. No `sorry`, `admit`, custom axioms or `native_decide`.
  - Encodes `RatPair` formulas `dilExp(d, alpha) = 1 - d/(4*alpha)` and `E(d, alpha) = (d+2)/(2*alpha)-2` and proves their arithmetic relations.
  - `lambdaEss` is a defined affine expression `1+(4/5)*w`; its sign threshold is a property of that expression, not an essential-spectrum theorem.
  - `cross_zero_of_disjoint` concerns a finite sum with disjoint supports; the finite difference stencil commutator is separately defined and tested.
  - `smooth_gap_nonneg` proves a product of squares and a nonnegative integer is nonnegative; `singular_strictly_below_smooth` compares two explicitly defined integer expressions. Neither proves a Hardy inequality.
  - The modified-SQG exponent identities concern the specified rational formulas only.
- `Audit.lean`: reproducible axiom printout for all 65 public theorems.
- `verify_three_wall_pde.py`: standalone exact arithmetic checker, standard library only. It re-evaluates its own copies of formulas and finite examples and does not read the Lean source or verify Lean proofs.
- `SHA256SUMS.txt`: checksums of the four study files other than the manifest.

## Verification

Successfully replayed with Lean 4.37.1 (commit 6be762c4573d467cf3159beda61a8e74cc269a36) on Linux. The warning-as-error build and fresh checker both exit 0 with no output; the axiom audit reports 34 axiom-free theorems and 31 depending only on subsets of `Classical.choice`, `Quot.sound`, and `propext`.

```sh
lean -DwarningAsError=true --root=. -o ThreeWallScalingBarrier.olean ThreeWallScalingBarrier.lean
LEAN_PATH=. leanchecker --fresh ThreeWallScalingBarrier
LEAN_PATH=. lean -DwarningAsError=true Audit.lean
```

The Python checker reports 547 checks and zero failures in each mode with byte-identical stdout and empty stderr.

```sh
python3 -I -B verify_three_wall_pde.py
python3 -I -O -B verify_three_wall_pde.py
python3 -I -B -W error verify_three_wall_pde.py
sha256sum -c SHA256SUMS.txt
```

Output SHA-256: `873ee4c25813c9a48f614008e9570eb89fec6399ef044d30eb149a08527acd49`.
