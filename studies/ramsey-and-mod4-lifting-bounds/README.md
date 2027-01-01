# Ramsey witness audit and mod-4 lifting obstructions for binary matrix multiplication tensors

This package holds exact computations and Init-only Lean 4.37.1 proofs in two tracks.

## Track A: Ramsey witnesses and Cayley exclusions

- `trackA/hverify.cpp` checks every k-subset of a hypergraph colouring by orbit enumeration.
  - `R(4,4,4;3) >= 102`: a 3-colouring of the 3-subsets of 101 points, group order 147, 4082925 4-subsets checked, 0 monochromatic.
  - `R(6,6;5) >= 87`: a 2-colouring of the 5-subsets of 86 points, group order 6806, 470155077 6-subsets checked, 0 monochromatic.

The two witness files were introduced in the [commit that added this study](https://github.com/Foundation-0/math0/commit/8b60d55797f797edbf02351f75a25c568641b512). Their JSON metadata reports 32-thread PAWS-ProbSAT for the 101-point colouring and 32-thread Warmstart ProbSAT for the 86-point colouring; the producer/search code is not shipped here. The JSON-to-text conversion (`trackA/to_txt.py`) and exhaustive checker are shipped, so the colourings can be verified independently without the search. No dated literature comparator is established here; the bounds are existence results, not claims of a new record. See [witness provenance and terms](trackA/witnesses/NOTICE).

- `trackA/hsym.cpp` probes extra symmetries of both witnesses (`hsym.log`).

- `trackA/groups.py` builds all groups of the listed orders (`groups.json`, `groups.txt`).

- `trackA/cayley.cpp` decides by exhaustive search whether a Cayley graph is (s,t)-Ramsey. `trackA/cayley_verify.py` rechecks this with no shared code. Each pruned branch carries an explicit clique, and the leaf counts must match.

- `trackA/r36_n17.py` gives a triangle-free graph on 17 vertices with no independent 6-set and degree sequence 5^16 4^1. It also shows that no circulant on Z17 works (`r36_n17_result.json`).

## Track B: mod-4 lifting of binary decompositions

Let `D` be a mod-2 rank-R decomposition of an integer tensor `T`. The parity defect is `b(D) = (D - T)/2 mod 2`, and `J_D` is the lifting Jacobian over F2. Theorem: any integer lift modulo 4 that uses the R lifted terms plus `Delta'` extra terms, each with an even factor, has `Delta' >= max_i mu_i(D)`. Here `mu_i(D) = min_X rank flatten_i(b(D) + J_D X)`.

Dual criterion: let `lambda` be in the left kernel of `J_D` with `<lambda, b> = 1`. If `p^T flatten_i(lambda) = 0`, then no element of `b + im J_D` has mode-i flattening `p (x) Q`. Ruling out every nonzero `p` this way proves `mu_i >= 2`.

- `trackB/mu.cpp` runs the exhaustive rank-1 exclusion. `trackB/verify_mu.py` is an independent Python checker. The computed seed bounds are not instantiated in Lean; Lean proves the general obstruction and the toy 2x2x2 instance.

- `trackB/logs/mu_exhaustive.log` has the lower bounds, `logs/ub.log` the upper-bound witnesses, and `logs/echeck_all.log` the independent mod-4 integer recheck of every witness.

- `trackB/seeds/` holds the decompositions. Their licences are in `LICENSE.flips`, `LICENSE.paths` and `NOTICE`.

## Lean

`lean/` is an Init-only Lake project (no Mathlib). It has 4 modules: `ParityDeficit`, `R36Witness`, `LiftingCore` and `LiftingToy`. To replay:

```
cd lean
lake build --wfail
lake env leanchecker --fresh -v RamseyMod4
```

`lean/leanchecker_fresh.log` records the replay and the `#print axioms` output. The only axioms are propext, Classical.choice and Quot.sound.

## Integrity

Run `sha256sum -c SHA256SUMS` from this directory.
