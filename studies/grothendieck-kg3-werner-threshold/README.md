# grothendieck-kg3-werner-threshold

This study certifies a new lower bound on the two-qubit Werner visibility v_c, the largest visibility at which the two-qubit Werner state still admits a local hidden-variable model for projective measurements. By the Acín-Gisin-Toner equivalence, v_c = 1/K_G(3), so the same certificate upper-bounds the real Grothendieck constant of order 3.

The headline result: **v_c >= 13839711/20000000 = 0.69198555**, hence **K_G(3) <= 20000000/13839711 < 1.4451168815**. A second verifier that shares no code with the first certifies a stronger bound on the same certificate: **v_c > 0.69198566317002088**, hence **K_G(3) < 1.4451166451**. 

Both improve the best previously published bounds found in a date-limited search as of 30 December 2026 (v_c > 0.69198527604950, K_G(3) < 1.445117453523, from December 2026 preprints that are not peer reviewed). The open window is narrowed to v_c in [0.6919856631, 0.691999).

## What is here

| File | Contents |
|---|---|
| `verify_kg3_werner.py` | primary exact-integer verifier; integers and `Fraction` only, 4 worker processes, about 320-500 s |
| `independent_kg3_recheck.py` | second exact-integer verifier, zero shared code; rebuilds everything from the certificate inside a temporary directory |
| `kg3_certificate.json.gz` | the 46-curve certificate both verifiers check (gzip SHA-256 `b46cc5d6...ccd356`, decompressed JSON SHA-256 `5bb49537...adb2`) |
| `audit_kg3_mutations.py` | 148 negative controls (mutants) against the primary verifier; all killed |
| `REPORT.md` | full mathematical write-up: nine lemmas, the numerical envelope derivations, and the run receipts |
| `PRIOR_ART_KG3.md` | dated, qualified survey of prior bounds with pinned citations |
| `verify_stdout.txt`, `independent_recheck_stdout.txt`, `audit_stdout.txt` | byte-identical run receipts from the recorded runs |
| `SHA256SUMS` | SHA-256 manifest covering every file in this directory except itself |

## How to reproduce

```bash
cd studies/grothendieck-kg3-werner-threshold
python3 -I -B verify_kg3_werner.py                 # primary verifier
python3 -I -B -W error independent_kg3_recheck.py   # independent verifier, full rebuild
python3 -I -B -W error audit_kg3_mutations.py      # mutation controls
sha256sum -c SHA256SUMS                             # file integrity
```

All three scripts use only the Python standard library and CPU only. The independent verifier leaves the working tree clean: its intermediates live in a temporary directory that is removed on exit. Use `--cert PATH` to point at a different certificate and `--work-dir DIR` to keep intermediates (required for its `finish` mode).

## How the proof works, in one paragraph

Sign functions on the sphere are averaged over random rotations, which turns the correlation into a Legendre series in the dot product. A positive polynomial filter built from the largest root of P_1702 removes every odd harmonic above degree 3401 exactly. 

The remaining harmonics 3 to 3401 are computed from a double boundary integral over 46 pairs of smooth closed curves, binned into exact integer moments and converted to Legendre coefficients through a Chebyshev recurrence. Every rounding step is charged with a directed exact-rational error bound, and the final inequality v_c >= q c_1 / (1 + kappa S) is evaluated in exact fractions. 

The second verifier repeats the whole computation with different fixed-point choices and a transposed recurrence, and certifies a stronger bound on the same input.

## Caveats

The priority claim is "best found in a date-limited search as of 30 December 2026", not a proof that no better bound exists. The December 2026 comparison sources are preprints. No proof assistant was used; the checks are exact-integer Python programs whose receipts are shipped here.
