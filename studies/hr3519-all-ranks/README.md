# HR3519 all-ranks gap-three bound

This bundle holds a proposed computer-assisted proof of the all-ranks gap-three case of Huang-Rao Question 5.1. For every $k\ge2$ and $n\ge2k+3$, an intersecting family of $k$-subsets of an $n$-set has at most $k+1$ points of degree strictly greater than $\binom{n-2}{k-2}$, and gap three is the least universal gap. A full star attains equality.

## Files

- `HR3519_ALL_RANKS_REPORT.md` states the theorem and gives the full proof: descent to $n=2k+3$, a complementary-trace shadow bound, a Kneser-spectrum degree estimate, an exact finite certificate for $5\le k\le598$, and an analytic tail for $b=k+1\ge600$.
- `CLAIMS_SPEC.md` is the mathematical contract that both verifiers pin.
- `claims.json` holds the finite certificate data: 594 rank rows, witnesses and sweeps.
- `verify_hr3519.py` and `independent_recheck.py` are two independent exact-arithmetic verifiers with no shared imports.
- `mutate_hr3519.py` runs 59 fault-injection mutations against each verifier.
- `run_r4.py` reproduces 9 paired read-only runs and checks them against `R4.json`.
- `PRIOR_ART_HR3519.md` records the priority review and the provisional novelty label.
- `SHA256SUMS` covers every file above except itself.

## Verification

Run from this directory with Python 3.10 or later. No network access is needed.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify_hr3519.py
python3 -I -B independent_recheck.py
python3 -I -B mutate_hr3519.py
python3 -I -B run_r4.py
```

Both verifiers print the same PASS line and exit 0. The mutation suite kills 59 of 59 mutants for each verifier, with no survivors and no crashes.

## Status

The proof is proposed for independent review. The novelty label is N1_provisional: a limited priority search found no earlier all-ranks solution, but no exhaustive clearance, human refereeing or formal verification is claimed. An independent blinded re-derivation checked every reduction line by line and re-ran the finite inequalities with separately written exact-arithmetic code (91,228 checks, 0 failures); its non-blocking editorial notes are applied in this release.
