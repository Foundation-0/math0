# Conditional Selmer arithmetic and finite qutrit identities

This study provides a standalone Lean 4.37.1 proof module and an exact Python verifier for two algebraic obstruction problems. It checks conditional integer implications related to the 29-adic symmetric fifth power Selmer group of 176c2 and finite algebraic identities motivated by qutrit AME codes. The underlying number-theoretic and continuous quantum-information reductions are not formalized.

## Summary of results

### Part 1: Selmer and Tate-Shafarevich forcing for `Sym^5(176c2)` at `l = 29`

Tavis Rudd's preprint on Fano surfaces of cubic threefolds proves a conditional upper bound `n_5 + n_3 <= 58` on the residual Bloch-Kato Selmer dimensions at 29 over a degree-210 extension `F/K/Q` (`[K:Q] = 30`, `[F:K] = 7`). Retaining the 7-primary restriction cost and subtracting constant real-circle Fourier modes from the archimedean height gives sharper tests under the same hypotheses:

- **Extra 7-primary exponent:** Writing `u = dim_{F_7} Sel_7(E^{(29)}/K)`, the extra 7-adic exponent `e = m + r_K - 2j + b - k` satisfies `e >= |u - m|`, is even, and vanishes only when `u = m`. Any `u != 10` forces `e >= 2`, exceeding the residual log budget (`< 1.584 < ln 7`) and dropping the bound to `n_5 + n_3 <= 57`. For `m <= 8`, the bound drops to `55`.

- **Discrete 3-isogeny forcing:** Equality at 58 forces the 3-isogeny index exponent `t` into `{54, 60}` and forces the new 3-primary Tate-Shafarevich group of `A = E^{(29)}` over `F` to be elementary of dimension `144 - 2t` in `{36, 24}`, while that of its 3-isogenous quotient `A'` vanishes. The Cassels 3-isogeny ratio stays fixed at `(144 - t) - (60 - t) = 84`.

- **Prose-only torsion argument (not checked by Lean or Python):** Both 7-torsion and 3-torsion vanish over `F`. At 29, `#A(F_{29^f}) = 29^f + 1 = 2 (mod 7)` for `f in {1, 7}`. The 3-isogeny characters cut out `Q(sqrt(87))` and `Q(sqrt(-29))`, neither of which lies in the Galois closure of `F` (whose unique quadratic subfield is `Q(sqrt(29))`).

- **Local duality and inverse tail:** In the 10-dimensional symmetric local Tate space over `F_29`, the Python verifier checks 29 skew-graph Lagrangians and specified intersection dimensions. The tuple (58,0,56,0,0,0) is imported, not calculated or verified; no conclusion about the Selmer ceiling from that tuple follows here. When `(a_1, a_2, a_28)` vanish, the reverse transform multiplies `(a_29, a_30)` by `(-4, 6)` mod 29, separating the cubic part via `a_29 - a_30` and the quintic part via `2*a_29 + 3*a_30`.

### Part 2: Finite qutrit algebra

- The Python rank calculation checks six supplied finite code examples. No spin-chain theorem is present.
- The proposed diagonal minimax 8/27 is conditional on a real-trace bound and a path reduction, neither proved here. Lean checks an assumed discriminant inequality, a linear inequality from assumed bounds, finite phase sums and a literal peak-value calculation. Python computes the finite phase histogram and its arithmetic value 8/27; it does not establish minimax over continuous paths.
- The proposed unrestricted bound 9148459/36000000 rests on the unproved endpoint constraints and reference-test duality reduction. The verified pieces are integer cyclic-frame and Heron identities, a conditional scalar inequality and rational comparisons. The numerical chain does not prove a leakage theorem.

## Scope

Selmer and Tate-Shafarevich arithmetic is conditional on the preprint's analytic/BSD and dimension hypotheses and imported constants. The sources and torsion arguments have not been independently audited. The small-prime power lemma checks only three literal powers and a comparison, not a minimum over all primes. Finite skew-graph rank/intersection checks do not compute the imported six-component tuple. The qutrit identities do not establish SU(3) trace bounds, the continuous path/endpoint conditions, the duality reduction or quantum minimax. No spin-chain argument is checked.

## Contents

- `RuddEdgesCore.lean`: 27 public theorems, zero imports (prelude only), complete kernel-checked proofs.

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

All three modes produce byte-identical JSON output with empty stderr and stdout SHA-256 `d5b73d4bba9168cede9fb920559e88cf1907b4a9762fb317a1b3608ebabb1ab8`.

Check file integrity:

```bash
sha256sum -c SHA256SUMS.txt
```
