# Taletskii degrees {4,5,6}: edges between fives and sixes closed

This study seals one case of Taletskii's inequality. It covers every finite simple graph whose vertex degrees all lie in {4, 5, 6}. Every check runs in exact integer and rational arithmetic. No floating point number enters the verification.

## What is proved

Every finite simple graph with all vertex degrees in {4, 5, 6}, no K6 component, and S = n5 + 2 n6 > 0 satisfies D4^4 < 2^S i^4, with edges between degrees 5 and 6 unrestricted. The proof bounds log(D4/i)/S below 17319194/10^8, and that constant sits below (ln 2)/4.

The bound rests on 9,397,504 nonnegative exact Bernstein coefficients, and 38 of 38 planted fault injections are rejected. Every connected {4,5,6} graph except K6 therefore satisfies Phi <= 1.

## What is still open

The full connected k = 4 Taletskii conjecture is not proved by this study. A {4,5,6} graph with average degree at most 4 is 4-regular, which is the trivial case.

An earlier informal claim that the full conjecture reduces to {4,5,6} cores through negative vertex weights is not proved. Vertices of degree at most 3 and of degree at least 7 remain open. There is no Lean formalization and no external peer review yet.

## Contents

- `verify_taletskii_456_full.py`: the verifier.
- `cert_456_full.json`: the sealed certificate.
- `PROOF_V5V6_CLOSURE.md`: the written proof.
- `FINDINGS.md`: results and counts.
- `prior_45_seal/PROOF.md`: the earlier {4,5} proof.
- `search_provenance/`: search scripts, not trusted.
- `r4_normal.out`, `r4_optimized.out`, `r4_warnings.out`: three runs.
- `SHA256SUMS`: file hashes.

## Reproduce

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify_taletskii_456_full.py
python3 -I -O -B verify_taletskii_456_full.py
python3 -I -B -W error verify_taletskii_456_full.py
```

All three runs print byte-identical JSON, about 35 seconds each on 16 threads. The stdout SHA-256 is `7dbf4a24067e211397d0a23f1928efaed231cecba09f7bade25f143a6e7c5c21`, matching the three saved outputs.
