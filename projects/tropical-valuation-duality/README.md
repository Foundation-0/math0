# Tropical valuation cone and Karp–Bellman–Ford duality

Two pure-`Init` Lean 4 developments (toolchain `leanprover/lean4:v4.36.0`, no Mathlib)
plus an exact modular verifier for the Faulhaber wall staircase.

## Lean developments

`TropicalValuationCone.lean` — 104 theorems over the min-plus semiring: the
tropical valuation cone, residue lifts, and exact-order witnesses for small
primes. Every theorem is axiom-free: `#print axioms` reports `[]` for all of
them, and `leanchecker --fresh` re-checks the kernel from scratch with RC=0.

`KarpBellmanFordDual.lean` — 21 theorems, likewise all `[]` axioms under
`leanchecker --fresh` RC=0. Integer-only encoding of minimum cycle mean:
`lam = lamNum/lamDen` with potentials pre-scaled by `lamDen`, the edge
inequality `u_i - u_j <= w_ij - lam` stored additively. Proves weak duality
(`weak_duality_cycle`), strong duality from a zero-slack closed walk
(`strong_duality_from_zero_slack_cycle`), and that a right min-plus
eigenvector is a Bellman–Ford certificate
(`tropical_eigenvector_implies_potential`). A concrete 4-node ring with
chords certifies minimum mean `3/2` via the closed walk `0 -> 2 -> 0`, and the
min-plus separation witness shows cycle-mean duality is exact for monotone
transport whereas signed phasors cancel (`1 + i + (-1) + (-i) = 0`).

## Exact modular verifier

`verify_faulhaber_walls.py` recomputes, at exact precision `p^cap`, the
filtered signed binomial sums behind the Faulhaber walls and writes
`faulhaber_walls_cert.json` (deterministic; byte-identical across repeated
isolated runs). Key certified figures:

- Wall staircase: the deficit against the naive bound is
  `delta_p(K) = floor((K+1)/p)`, attaining its first non-zero value at
  `K = p - 1` for each `p in {5, 7, 11, 13}`.
- `p^2` breakdown: at `p = 5, K = 23`, degree `d = 25` uniquely wins with
  order 19, giving valuation 292 against the floor prediction 293 (naive
  bound 297). At `K = 24` the same degree gives 316 against floor 317.
- Genus-1 CM confirmation: with trace filters for `s in {3, 4, 6}`, the
  maximum loss against the trace bound is zero for `2 <= K < p - 1` and one
  at `K = p - 1`, for each step.

## Build and verify

```sh
lake build                                                    # RC=0
lake env leanchecker --fresh TropicalValuationCone           # RC=0
lake env leanchecker --fresh KarpBellmanFordDual             # RC=0
python3 -I -B verify_faulhaber_walls.py                       # RC=0, rewrites the cert
```
