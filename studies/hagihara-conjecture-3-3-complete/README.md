# Hagihara Conjecture 3.3: complete necessity proof in all cases

This directory proves the necessity direction of Hagihara's Conjecture 3.3 for the third-order
recurrence f(n+3) = f(n+2) + P(n)f(n+1) + Q(n)f(n) with real rational functions P, Q.

The paper [arXiv:2611.10920v2](https://arxiv.org/abs/2611.10920v2) proves sufficiency (its
Theorem 3.1 (II)) and states that its technique fails for necessity in cases (II-2) and (II-3).
This study proves necessity in every case of the conjecture, (II-1), (II-2) and (II-3), including
the p₀ = 1 boundary where case (I) meets (II-1), at every failure order of the threshold condition.

## Main result

> **Theorem A.** If condition (II) of Theorem 3.1 fails, then all ultimately positive solutions of
> the recurrence lie in a linear subspace of dimension at most 1. In particular there is no
> robustly ultimately positive solution.

Together with the paper's Theorem 3.1 (II), this settles Conjecture 3.3: a robustly ultimately
positive solution exists if and only if condition (II) holds.

## How the proof goes

Each failure of the threshold condition is reduced to one elementary mechanism, a Dominant-Pair
Lemma (DPL). The DPL is an elementary dichotomy argument for perturbed linear recurrences: when one
mode dominates another and the dominant mode rotates, ultimately positive solutions are confined
to a line.

- Failure at order x¹ or higher (Q → −∞): Lemma Q∞ gives a sixth-term sign contradiction, so no
  ultimately positive solution exists at all.

- Failure at order x⁰ (q₀ below the threshold): Lemma P exhibits a dominant complex pair, and the
  DPL applies directly.

- Orders x⁻¹ and x⁻² in cases (II-2) and (II-3): a cube-root rescaling reduces the recurrence to
  the DPL.

- Order x⁻³ in case (II-3): an Euler (indicial) rescaling reduces it to the DPL; the paper's
  constant c is identified with the lower discriminant boundary of the indicial cubic.

- Case (II-1), orders x⁻¹ and x⁻²: refined coordinates plus a K-transform reduce the Euler and
  square-root regimes to the DPL, including the a = 1 boundary.

## Machine verification

- `verify_conj33_complete.py` runs 14 exact checks (V00–V13) over the certificate with integer and
  fraction arithmetic only, and ends with `ACCEPT (14 checks)`.

- `independent_recheck.py` was written from `CLAIMS_SPEC.md` alone and shares no code with the
  verifier. It re-derives 11 identity claims and 16 exact rational witnesses.

- `mutation_test.py` kills 1790 of 1790 mutants (certificate, verifier source and re-checker
  source), with 0 survivors and 0 crashes.

- `run_r4.sh` records 9/9 runs across three interpreter modes (`-I -B`, `-I -O -B`,
  `-I -B -W error`) with empty stderr and byte-identical stdout; see `R4.json`.

The analytic estimates are complete hand proofs written out in the report; they are not
machine-formalised. The machine checks cover the algebraic identities and the supplied witnesses.
## Files

| File | Role |
|---|---|
| `HAGIHARA_CONJ33_COMPLETE_REPORT.md` | full proof, lemmas and check identifiers |
| `CLAIMS_SPEC.md` | the algebraic claims the programs check |
| `verify_conj33_complete.py` | verifier, 14 exact checks over the certificate |
| `independent_recheck.py` | independent re-checker written from the claims spec alone |
| `mutation_test.py` | adversarial mutation harness over certificate and both programs |
| `cert/conj33_certificate.json` | exact polynomials, witnesses and orbit data |
| `build_cert.py` | certificate builder, kept for provenance |
| `run_r4.sh`, `R4.json`, `SHA256SUMS` | three-mode run record and file manifest |

## Reproduce

```sh
bash run_r4.sh          # 9/9 runs, stdout parity, 1790/1790 mutants killed
sha256sum -c SHA256SUMS # all OK
```

## Novelty

The result is new relative to arXiv:2611.10920v2. The proof and both verifiers underwent an
independent review that shared no code with them. The novelty tag remains `N1_provisional` pending
a full literature check.
