# Exact rational lower bounds for real Grothendieck constants K_G(4) through K_G(8)

Five finite integer games give strict lower bounds on the real Grothendieck constants in orders 4 through 8. Every check uses exact rational arithmetic in stock Python. No GPU, no proof assistant, no external solver. The full proof is in [REPORT.md](REPORT.md).

| Order | Certified lower bound | Prior benchmark, truncated | Gain exceeds | Witness/B | Certificate |
|---:|---:|---:|---:|---:|---|
| 4 | **1.506178283344** | 1.5055270762 | 0.0006512070 | 0.996415188 | [4](cert_dual_4.json.gz) |
| 4 | same | 1.5058448046 | 0.0003334786 | 0.996415188 | [4](cert_dual_4.json.gz) |
| 5 | **1.552402662600** | 1.5472527472 | 0.0051499153 | 0.996559574 | [5](cert_dual_5.json.gz) |
| 6 | **1.586313126012** | 1.5812812227 | 0.0050319033 | 0.996751740 | [6](cert_dual_6.json.gz) |
| 7 | **1.611161921979** | 1.6062745098 | 0.0048874121 | 0.996932777 | [7](cert_dual_7.json.gz) |
| 8 | **1.630132150095** | 1.6253906462 | 0.0047415038 | 0.997095250 | [8](cert_dual_8.json.gz) |

For order 4 the first benchmark row is $9624375\pi^2/63093368$ from Marseille Team Maths. The second is $9563625\pi^2/62681888$ from a public claim opened 20 December 2026 in OpenRSI-Foundation/physics-commons issue 4107, marked pending expert review. Our bound strictly exceeds both. Priority remains provisional pending independent human peer review.

For orders 5 through 8 the benchmarks are $704/455$, $2625\pi^2/16384$, $2048/1275$, and $205065\pi^2/1245184$.

## Replay

Run in this directory with stock Python 3.10 or later:

```bash
python3 -I -B verify_grothendieck.py
python3 -I -O -B verify_grothendieck.py
python3 -I -B -W error verify_grothendieck.py
```

[run_parity.sh](run_parity.sh) runs all three, compares the byte streams and prints their hashes. All three modes produce byte-identical output with SHA-256:

```text
e8768581dd906055d5676ba28d09d0e0bb46eea29ea881165b5b450309acce0d
```

All **76/76** deterministic mutations were rejected with zero survivors. The optional [division audit](audit_arithmetic.py) instruments the verifier in memory; `python3 -I -B -W error audit_arithmetic.py` exercised all 81 true-division sites with exact Fraction results.

[build.py](build.py) regenerates the certificates with `python3 -B build.py`.

## Independent audit

A separate blinded verifier, sharing no code with the submitted verifier, confirmed all five bounds, the asymmetric sign handling for $a \ne b$, exhaustive small-game checks, and 227/227 independent mutations with zero counterexamples.

That audit found three issues, all fixed here: the tail check now uses the stronger lower enclosure `mu_lo**2`, the order-4 comparison includes both public benchmarks, and the verifier cross-checks certificate parameters against the table in REPORT.md section 3.

## Files

| File | Role |
|---|---|
| `cert_dual_{4,5,6,7,8}.json.gz` | Compressed integer certificates, byte-identical to the audited originals |
| `verify_grothendieck.py` | Standalone exact-rational verifier |
| `audit_arithmetic.py` | Runtime audit that every true division returns an exact Fraction |
| `build.py` | Deterministic certificate builder |
| `run_parity.sh` | Three-mode replay with byte-identity check |
| `REPORT.md` | Full mathematical proof, sections 1 through 7 |
| `SHA256SUMS` | SHA-256 of every file in this directory |
