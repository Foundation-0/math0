# Integral spectral Gestalten axioms

This study gives a finite algebraic model for lattice transport, tensor rank, trace positivity and the polynomial conductor on one square. Two independent verifiers check the stated finite identities and counterexamples with exact arithmetic.

## Files

- `INTEGRAL_SPECTRAL_GESTALTEN_SYNTHESIS.md` presents the axioms, proofs and scope limits.

- `RECURSIVE_WHY_PEEL_GESTALTEN_SYNTHESIS.md` challenges each main claim and records its proved boundary.

- `INTEGRAL_SPECTRAL_GESTALTEN_AUDIT.md` records the independent reconstruction.

- `GESTALTEN_SYNTHESIS_RECEIPT.md` records the verification results.

- `verify_integral_spectral_gestalten.py` and `verify_integral_spectral_gestalten_independent.py` are the standalone checkers.

## Reproduce

Run these commands from this directory:

```bash
python3 -I -B verify_integral_spectral_gestalten.py
python3 -I -B verify_integral_spectral_gestalten_independent.py
sha256sum -c SHA256SUMS.txt
```

Both checkers use only the standard library. They need no network, source tree or external data. External manuscript comparisons are optional context and are not needed for any mathematical check.

The results are finite and conditional on the stated hypotheses. `NO_FORCED_LINK` applies to global conjectures, categorical comparisons and unproved extensions. This study is not peer reviewed.
