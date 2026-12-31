# Quantum error-detection bounds

Exact-rational certificates for upper bounds on the dimension $K$ of binary quantum codes of distance two at odd lengths $n=9$ to $25$, plus five controls. Every bound holds for all codes, including impure, inhomogeneous and nonadditive ones. A checker, an independent recheck, a mutation suite, boundary tests and an explicit-matrix stress test replay the full argument offline with the Python standard library only.

## Results

Proven general upper bounds $K_{\max}(n,2)_2\le U$: 108, 449, 1835, 7453, 30159, 121737 at $n=9$ to $19$, and 490511, 1973833, 7934974 at $n=21,23,25$. Controls: code05 $\le6$, code10 $\le24$, and nonexistence of AME(4,2), AME(8,3) and AME(12,4).

Priority tally after an external blinded audit: **3 N2, 0 N1, 11 N0**. The N2 rows are $n=21,23,25$, where the certificates beat the strongest located prior bound (Xiang) by 260, 885 and 3,057 dimensions; these tags are provisional. At $n=9$ to $19$ earlier public claims are equal or stronger (Physics Commons issue 4203; Z.

Nie v2.0), so those rows are N0 and the certificates stand as independent proofs of equal or weaker bounds. See [REPORT.md](REPORT.md) for the full argument and [PRIOR_ART.md](PRIOR_ART.md) for the literature ledger.

WEIGHTS=0

## Reproduce

```bash
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS
python3 -I -B verify_quantum_codes.py                  # 14/14 PASS, 212 PSD blocks
python3 -I -B independent_quantum_codes_recheck.py     # 14/14, zero shared code
python3 -I -B mutate_quantum_codes.py                  # 3645/3645 killed, 0 survivors
python3 -I -B check_boundaries.py                      # 62 tests, 0 uncontrolled rejections
python3 -I -B audit_comparisons.py                     # construction and prior-bound checks
python3 -I -B crosscheck_balance.py                    # second arithmetic check
python3 -I -B reproduce.py                             # regenerates certificates and all logs
python3 -I -B stress_operator_proof.py                 # 2640 matrix checks, about 10 minutes
python3 -I -B stress_operator_proof.py --quick         # fast sanity pass
```

The three parity modes `-I -B`, `-I -O -B` and `-I -B -W error` give byte-identical stdout and empty stderr on all six logged scripts; see `parity.txt`.

## Files

- `certificates/*.json`: 14 exact-rational certificates, schema `QEC-v1`.

- `verify_quantum_codes.py`: the checker. Standard library only, no float literals, no true division, no asserts.

- `generate_quantum_codes.py`: rebuilds all certificates from integer seeds; `reproduce.py` verifies byte-identical regeneration.

- `mutate_quantum_codes.py`: adversarial mutation suite; only an explicit checker rejection counts as a kill.

- `audit_comparisons.py`, `crosscheck_balance.py`: construction witnesses and a second arithmetic check that shares no verifier code.

- `independent_quantum_codes_recheck.py`: zero-shared-code exact recheck with its own derivations.

- `check_boundaries.py`: 62 adversarial and boundary inputs.

- `stress_operator_proof.py`: every operator step on explicit $2^n\times2^n$ matrices at $n=3$ and $n=5$.

- `verification.txt`, `independent_recheck.txt`, `mutation_audit.txt`, `boundary_audit.txt`, `comparisons.txt`, `balance.txt`, `parity.txt`: fresh replay logs.

- `SHA256SUMS`: sealed digests for every file above.

Requires Python 3.10 or later. The recorded interpreter was CPython 3.14.8, CPU only.
