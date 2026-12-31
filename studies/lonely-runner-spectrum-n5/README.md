# Lonely Runner spectrum below one quarter

For five or more runners this study classifies the connected subtori of codimension three whose maximum loneliness lies below 1/4, and derives what that means for the derived-set conjecture of Giri and Kravitz.

Every finite step is machine-checked. An exact Python verifier re-derives all certificates from the stored witness ledger, and a 322-test mutation suite confirms the verifier rejects corrupted data. The conjecture is proved for distances D >= 1/4; the range below 1/4 stays open.

## Results

Write L(U) for the maximum loneliness of a subtorus U and D(U) = 1/2 - L(U). Both theorems below are new relative to the cited literature and are computer-assisted.

- **Theorem A.** A proper connected subtorus of codimension three with L < 1/4 is, up to signed permutation, either a four-speed circle with free factors or a plane F(p,q) = {(X, Y, X+Y, X+2Y, 4(pX+qY))} with free factors.

- **Theorem B.** For n >= 5 the order n-4 derived set of the n-speed spectrum, the first derived set of the dimension n-4 spectrum and the dimension n-3 spectrum all agree with the four-speed spectrum on (0, 1/4]. The common values are 1/4 and m/(4m+2) for integers m >= 2 with m != 3. The five-runner conjecture therefore holds for D >= 1/4.

- **Census.** 3,276 reduced relation pairs yield 492,793 primitive characters: 344,575 quarter-grid witnesses, 15,678 improper cases, 53,494 small-support reductions, 136 graph cases and 78,910 other rational points. A separate census covers 25,038 plane representatives and 1,745 four-speed circles plus 24 extra witnesses, giving 78 distinct values.

On the plane family of Theorem A the value is L = M/(4M+1) with M = max(|p+q|, |q-p|, |3p-q|, |p|, |2q-p|, |3p-2q|). Every integer M >= 2 occurs, and the four speeds (1, 2, 3, 4M) realise the same value.

Full proofs and citations are in `MANUSCRIPT.md`; `REPORT.md` gives the results summary and the novelty accounting.

## Verification

Run from this directory. Every command is read-only.

```sh
sha256sum -c SHA256SUMS.txt
python3 -I -B verify_lonely_runner_spectrum.py --check
python3 -I -B mutate_lonely_runner_spectrum.py --check
python3 -I -B run_r4.py --check
```

The verifier re-reads `witnesses.txt`, regenerates every ledger key, re-proves each covering bound and binds the byte hash; it imports no producer code. It reports 3,276 parents, 492,793 leaves, 1,745 line witnesses, 24 extras, 25,038 plane points and 68 named checks with 1,185,527 successful invocations.

The mutation suite kills 322 of 322 mutants with zero survivors and zero misattributed failures. `run_r4.py` re-runs both programs under three interpreter modes (isolated, optimised, warnings as errors), requires byte-identical output and verifies the relative-path manifest; only `--write` refreshes the seals in `R4_RECEIPT.json` and `SHA256SUMS.txt`.

## Files

| File | Role |
|---|---|
| `MANUSCRIPT.md` | Full proofs, algorithm and citations |
| `REPORT.md` | Results summary and novelty accounting |
| `verify_lonely_runner_spectrum.py` | Standalone exact verifier |
| `mutate_lonely_runner_spectrum.py` | 322-mutant negative-control suite |
| `search_lonely_runner_spectrum.py` | Producer of `witnesses.txt` |
| `run_r4.py` | Three-mode reproducibility seal |
| `witnesses.txt` | Certificate ledger (L, E and P lines) |
| `R4_RECEIPT.json`, `SHA256SUMS.txt` | Sealed hashes and counts |
| `sources/PRIOR_ART_SURVEY.md` | Prior-art survey to December 2026 |
| `sources/PROVENANCE.md` | Citations and SHA-256 of analysed third-party sources |

## Prior art and limits

The background theorem and the cases n = 2, 3 are due to Giri and Kravitz (arXiv:2304.01462). The four-speed classification below 1/4 and the n = 4 derived-set result are due to Yi, Gill, Kim and Bu (arXiv:2610.40694). Both texts, and the Lean diff of the formal-conjectures repository, are cited with SHA-256 hashes in `sources/PROVENANCE.md` and are not redistributed here.

Novelty is assessed only against that cited literature. No peer review and no Lean verification is claimed. The verifier checks arithmetic and finite certificates; the analytic arguments remain ordinary mathematical proofs in `MANUSCRIPT.md`.
