# Finite Weil positivity, rational Li sums and Jensen obstructions

This study proves finite criteria for Weil circle conditions, rational Li sum positivity and Jensen hyperbolicity on specified windows. It gives explicit counterexamples showing that raw polynomial zeros give false positivity, that finite Euler products separate from the completed zeta function by sign at the centre, and that no fixed Li prefix suffices even at degree four.

Theorem 1 gives a rational coordinate adapted to the Frobenius involution and proves equivalence between the circle condition, nonnegative Li sums and positive semidefinite Toeplitz and Hankel forms. Theorem 2 gives a finite multiplier criterion with a sharp closed radius of 1/16 in the full five-dimensional coefficient box.

Theorem 3 separates finite Euler constructions from the completed zeta function by reflection and sign tests.

**NO_FORCED_LINK.** These are finite theorems about specified spectra and windows. They give no proof or disproof of the Riemann hypothesis over $\mathbb Q$.

## Files

| File | Purpose |
| --- | --- |
| [WEIL_LI_POLYA_SPECTRAL_OBSTRUCTIONS.md](WEIL_LI_POLYA_SPECTRAL_OBSTRUCTIONS.md) | Proofs of the three theorems |
| [RECURSIVE_WHY_PEEL_WEIL_LI_POLYA.md](RECURSIVE_WHY_PEEL_WEIL_LI_POLYA.md) | T1-T4 sieve: prototype, representation, false bedrock, stopping rule |
| [WEIL_LI_POLYA_ADVERSARIAL_AUDIT.md](WEIL_LI_POLYA_ADVERSARIAL_AUDIT.md) | Independent audit of all certificates |
| [WEIL_LI_POLYA_RECEIPT.md](WEIL_LI_POLYA_RECEIPT.md) | Verification receipt with stdout hashes |
| [verify_weil_li_polya.py](verify_weil_li_polya.py) | Primary verifier: Newton traces, Hermite forms, curve counts |
| [verify_weil_li_polya_independent.py](verify_weil_li_polya_independent.py) | Independent verifier: quotient traces, Sturm counts, Bezout forms |

## Replay

Run from this directory with Python 3 and its standard library.

```sh
python3 -I -B verify_weil_li_polya.py
python3 -I -B verify_weil_li_polya_independent.py
sha256sum -c SHA256SUMS.txt
```

Both verifiers passed under `-I -B`, `-I -O -B` and `-I -B -W error`. Within each row stdout was byte-identical across modes. Each run had 0 B stderr and PYCACHE=0.
