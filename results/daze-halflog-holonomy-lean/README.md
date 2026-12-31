# DAZE hint operators: half-log holonomy, Cayley seam transport and signed Pascal

Two independent exact checks of the same algebraic core: a Lean 4 proof file
and a Python certificate file.

## Lean 4 (`DazeHintOperators.lean`)

51 theorems with `import Init` only (no Mathlib), in two namespaces:

- `SignedPascal`: binomial recursion, the signed binomial row, row reversal,
  the triangular difference operator, its involution, the position
  commutator, vanishing and top moments, jet recovery, grid reversal and
  centered parity.
- `Daze`: the deck action on the double cover, the impossibility of a
  multiplicity decoder from the sign alone, the real symmetric eigenline,
  the scalar Cayley chart and reflection, the general Cayley crossing lemma,
  marked kernel transfer, a constant-return seam, positivity, the pair
  polynomial, the radial bound identity, Gaussian reflection and the
  antiperiodic spatial circuit.

There is no `sorry`, `admit` or `axiom`. The axiom audit reports only the
standard `propext`, `Classical.choice` and `Quot.sound`.

## Python (`verify_daze_hint.py`)

2,217 exact checks in `Z`, `Q` and Gaussian rationals: Cayley unitarity and
reflection, delay-graph determinants, five wall tests, Pascal and Krawtchouk
identities, Hankel rank and multiplicity recovery, and boundary estimates.
The source audit itself rejects bare `assert` and float or complex literals.
Standard library only.

## Toolchain and run

Lean 4.36.0 (`lean-toolchain`); the lakefile declares one library and no
dependencies.

```bash
lake build
# axiom audit: generate `#print axioms` for every theorem and check that the
# reported set is a subset of {propext, Classical.choice, Quot.sound}
lake env leanchecker --fresh DazeHintOperators

python3 -I -B verify_daze_hint.py
python3 -I -O -B verify_daze_hint.py
python3 -I -B -W error verify_daze_hint.py
```

The Lean build and the fresh kernel replay both exit 0. The three Python
modes exit 0 with identical stdout and `PASS 2217 exact checks`.

## Scope

The local half-log law is exact. The identification of this algebra with a
physical DAZE transport remains an obstruction: a sign shared with a
reference pole is not an eigenstate, and the analytic continuation is not
constructed by the finite identities. See `FINDINGS.md`.
