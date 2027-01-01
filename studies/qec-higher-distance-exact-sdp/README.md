# Exact nonexistence certificates for higher-distance binary and qutrit quantum codes

This study proves that 23 general quantum error-correcting codes cannot exist: 16 binary codes ((n,K,d))_2 with distance d = 3, 4 or 5, and 7 qutrit codes ((n,K,d))_3 with d = 2, 3 or 4. General means the proofs cover non-stabilizer and impure codes, not only stabilizer codes. Every check uses exact rational arithmetic; the verifier contains no floating point.

Each certificate is either a linear-programming Farkas contradiction (20 certificates) or an exact semidefinite dual over Terwilliger algebra blocks (3 certificates). Ten explicit stabilizer codes serve as positive controls: the verifier rebuilds their weight enumerators from generators and confirms that no certificate refutes a code known to exist.

All 23 results match or reproduce published bounds. No priority is claimed: every certificate carries the conservative tag N0 (23 N0, 0 N1, 0 N2). Two certificates are rational re-proofs of bounds that Angles Munne and Huber already certified exactly (arXiv:2603.19901, sections 4.1-4.2 and Table 4.1).

## Contents

| Path | Role |
|---|---|
| `certificates/` | 23 certificate files plus `positive_controls.json` (10 explicit codes) |
| `verify_qec_higher_distance.py` | standalone verifier, Python standard library only; binds the full release inventory |
| `mutate_qec_higher_distance.py` | mutation battery: 302 mutants, all must be killed |
| `independent_audit_qec_hd.py` | independent cross-check that shares no code with the verifier and rebuilds every constraint from first principles |
| `solver/` | numerical search tooling that produced the certificates (floating point allowed there; outside the exact claims) |
| `REPORT.md` | full technical report with the master table |
| `PRIOR_ART.md` | prior-art ledger behind the novelty tags |
| `REPRODUCE.md` | step-by-step reproduction and parity runs |
| `R4_PARITY.json` | recorded stdout hashes for the three parity modes |
| `SHA256SUMS` | manifest covering all 61 files |

## Check

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_qec_higher_distance.py         # 23/23 certificates, 10/10 controls
python3 -I -B mutate_qec_higher_distance.py         # 302/302 mutants killed
python3 -I -B independent_audit_qec_hd.py           # independent rebuild, PASS
python3 -I -B independent_audit_qec_hd.py --attacks # 35/35 probes rejected
sha256sum -c SHA256SUMS
```

Python 3.14.8. The three check scripts use the standard library only. See [REPRODUCE.md](REPRODUCE.md) for the three-mode parity runs and expected outputs, [REPORT.md](REPORT.md) for the mathematics, and [PRIOR_ART.md](PRIOR_ART.md) for the sources behind each bound.
