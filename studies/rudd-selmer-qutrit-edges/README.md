# Selmer Dimension Forcing and Qutrit Transversal Leakage Barriers

This study provides a standalone Lean 4.37.1 proof module and an exact Python verifier for two algebraic obstruction problems. It proves dimension forcing rules for the 29-adic symmetric fifth power Selmer group of the elliptic curve `176c2`, and proves exact leakage barriers for continuous product gates on four-party qutrit absolutely maximally entangled (AME) codes.

## Summary of results

### Part 1: Selmer and Tate-Shafarevich forcing for `Sym^5(176c2)` at `l = 29`

Tavis Rudd's preprint on Fano surfaces of cubic threefolds proves a conditional upper bound `n_5 + n_3 <= 58` on the residual Bloch-Kato Selmer dimensions at 29 over a degree-210 extension `F/K/Q` (`[K:Q] = 30`, `[F:K] = 7`). Retaining the 7-primary restriction cost and subtracting constant real-circle Fourier modes from the archimedean height gives sharper tests under the same hypotheses:

- **Extra 7-primary exponent:** Writing `u = dim_{F_7} Sel_7(E^{(29)}/K)`, the extra 7-adic exponent `e = m + r_K - 2j + b - k` satisfies `e >= |u - m|`, is even, and vanishes only when `u = m`. Any `u != 10` forces `e >= 2`, exceeding the residual log budget (`< 1.584 < ln 7`) and dropping the bound to `n_5 + n_3 <= 57`. For `m <= 8`, the bound drops to `55`.

- **Discrete 3-isogeny forcing:** Equality at 58 forces the 3-isogeny index exponent `t` into `{54, 60}` and forces the new 3-primary Tate-Shafarevich group of `A = E^{(29)}` over `F` to be elementary of dimension `144 - 2t` in `{36, 24}`, while that of its 3-isogenous quotient `A'` vanishes. The Cassels 3-isogeny ratio stays fixed at `(144 - t) - (60 - t) = 84`.

- **Unconditional torsion closure:** Both 7-torsion and 3-torsion vanish over `F`. At 29, `#A(F_{29^f}) = 29^f + 1 = 2 (mod 7)` for `f in {1, 7}`. The 3-isogeny characters cut out `Q(sqrt(87))` and `Q(sqrt(-29))`, neither of which lies in the Galois closure of `F` (whose unique quadratic subfield is `Q(sqrt(29))`).

- **Local duality and inverse tail:** In the 10-dimensional symmetric local Tate space over `F_29`, all 29 skew-graph Lagrangians admit `(n_5, n_3, dim P, c, h, v) = (58, 0, 56, 0, 0, 0)`, so local duality alone cannot lower 58. When `(a_1, a_2, a_28)` vanish, the reverse transform multiplies `(a_29, a_30)` by `(-4, 6)` mod 29, separating the cubic part via `a_29 - a_30` and the quintic part via `2*a_29 + 3*a_30`.

### Part 2: Qutrit AME(4,3) leakage barriers and spin-chain edge control

Comparing local edge unitary synthesis in gapped 1D open spin chains (Stefan Teufel, `arXiv:2612.48330v1`, Corollary 8.5) with continuous product-gate leakage bounds for stabilizer AME codes (Tavis Rudd, `ame-lu`, Section 8) shows that counting spatial boundaries alone does not decide whether logical product gates are continuous or discrete:

- **Projective logical Lie algebra:** Across six finite code benchmarks (including two 4-qubit codes with equal block count and logical dimension 4), the projective logical Lie dimension separates continuous control (`2` for repetition pairs) from rigid discreteness (`0` for the `[[4,2,2]]` code and the 3-output `AME(4,3)` encoder).

- **Exact diagonal minimax `8/27`:** For the qutrit encoder `V|x> = 3^{-1/2} sum_y |y, x+y, x-y>`, every continuous diagonal product path from the identity to a nontrivial logical gate hits peak leakage at least `8/27` via the `SU(3)` real-trace bound `-1 <= t <= 3`. The phase vector `f = (1, 1, -2)` reaches logical `diag(1, omega, 1)` with exact peak `8/27`.

- **Unrestricted product-path bound `> 127/500`:** Combining the pairwise-independence endpoint bound (`s^2 <= 1/3`), the `S_3` parity frame identity (`2 * sum (u . P_sigma v)^2 = 3 * ||u||^2 * ||v||^2` for all zero-sum triples), Heron's quartic inequality, and reference-test duality gives `1/4 < 127/500 < 9148459/36000000 < 8/27` for every `AME(4,3)` Choi encoder.

## Contents

- `RuddEdgesCore.lean`: 341 lines, 27 public theorems, zero imports (prelude only), complete kernel-checked proofs.

- `check_axioms.lean`: Prints the axiom dependencies of all 27 public theorems in `RuddEdgesCore`.

- `verify_rudd_edges.py`: Standalone Python standard library verifier using exact integers and fractions only, with zero bare `assert` statements and outward-rounded rational interval arithmetic.

- `SHA256SUMS.txt`: Checksums for the verified files in this directory.

## Verification

Compile and check with Lean 4.37.1 and `leanchecker --fresh`:

```bash
lean --root=. -DwarningAsError=true -o RuddEdgesCore.olean RuddEdgesCore.lean
LEAN_PATH=. leanchecker --fresh RuddEdgesCore
LEAN_PATH=. lean check_axioms.lean
```

All 27 theorems compile with zero warnings and pass `leanchecker --fresh`. Axiom results: 4 theorems depend on no axioms, 1 depends only on `propext`, and 22 depend only on `propext`, `Classical.choice`, and `Quot.sound`.

Run the Python verifier across all three isolated modes:

```bash
python3 -I -B verify_rudd_edges.py
python3 -I -O -B verify_rudd_edges.py
python3 -I -B -W error verify_rudd_edges.py
```

All three modes produce byte-identical JSON output with empty stderr and stdout SHA-256 `4dcd2c63ac42e477d387bc8f0fef48ac4fdb2138bd297f650ece96826a38f214`.

Check file integrity:

```bash
sha256sum -c SHA256SUMS.txt
```
