# DAZE artifact 3: arithmetic marking, kernel sampling and exact finite checks

`verify_daze_artifact3.py` checks the arithmetic content of the DAZE
artifact-3 analysis in exact integer and rational arithmetic. It uses only
the Python standard library (`fractions.Fraction`), never a float, and has no
bare `assert`: every comparison goes through `check`, which raises a labelled
`Mismatch`, and positive checks are paired with `control`s that must reject a
deliberately corrupted witness.

## What is checked

- **Pascal and Fibonacci.** The shallow diagonal of the unsigned Pascal array
  equals `F_{m+1}`. Marking one domino in the `B/(1+t^2 B)` transform and
  filtering coprime starts by divisor inversion recovers Euler's totient.
- **Dirichlet algebra.** With log-atom coefficients indexed by primes, the
  exponential of `-L'` is `zeta`, the exponential of the adjacent
  coefficients is `zeta(s)/zeta(s+1)`, and multiplying by the shift `1/n`
  returns `zeta`. Euler factors, Mangoldt coefficients and the divisor
  identity `sum_{d|n} phi(d) = n` are re-derived by trial division.
- **Cayley cells.** For rational `z` with `|z|^2 < p`, the real-part identity,
  the Cayley identity and strict positivity of denominator, numerator, gap
  and difference are decided exactly in `Q(sqrt(p))` by comparing squares.
- **Growth.** The half-power sum is kept exactly as a rational vector on
  `sqrt(k)`; outward-rounded rational enclosures order it strictly between
  the `sigma = 1` and `sigma = 0` sums at `N = 10, 25, 50, 100, 200`.
- **Finite operator.** Ordered loss, contraction, Plücker identity and strict
  residual for a two-prime rotation with an external unitary through six
  steps, plus a control that the factors do not commute.

## Verdict

The arithmetic marking and kernel sampling are exact. The direct nonzero
physical mode is not proved: the missing comparison is an inlet-preserving
physical lift regular through possible zeros. `ANALYSIS.md` records the
source audit and the argument; the verifier is the exact finite part.

## Run

```bash
python3 -I -B verify_daze_artifact3.py
python3 -I -O -B verify_daze_artifact3.py
python3 -I -B -W error verify_daze_artifact3.py
```

All three modes exit 0 with identical stdout, ending in
`PASS exact finite checks and rejection controls`
(stdout SHA-256 `1d688f8cc00f1fc64771e8595181c6d22dfab2c892b89d1a222f55c2d899e299`).
The verifier file SHA-256 is
`4009b8879a754f7b6bde77817a462fc951a65695566b08a84a39fbd3f00da736`.
