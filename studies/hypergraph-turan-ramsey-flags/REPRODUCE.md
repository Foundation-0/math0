# Reproduce the verification

All commands run from this directory (`studies/hypergraph-turan-ramsey-flags`) with Python 3.11 or newer. No third-party package is needed for any verification step.

```bash
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
```

## Individual checks

Main verifier. Expect 16 certificates with status PASS, `"all_pass": true` and `"python_floats_used": false` on stdout, exit 0, empty stderr.

```bash
python3 -I -B verify_hypergraph_flags.py
```

Independent recheck under warnings-as-errors. Expect `"all_pass": true`, exit 0, empty stderr.

```bash
python3 -I -B -W error independent_recheck.py
```

Mutation suite. Expect `"kill_rate": "259/259"`, `"survivors": 0`, exit 0.

```bash
python3 -I -B mutate_hypergraph_flags.py
```

Adversarial probe suite. Expect `"total": 90`, `"caught": 90`, `"escape": 0`, `"crash": 0`, exit 0.

```bash
python3 -I -B adversarial_probe_hypergraph_flags.py
```

Independent audit (shares no code with the verifier). Expect 16 certificates, all status PASS, 6,584 models in total, exit 0.

```bash
python3 -I -B independent_audit_hypergraph_flags.py
```

## Full rebuild

`run_r4.sh` runs the verifier, the mutation suite and the recheck under three interpreter modes, requires byte-identical stdout across modes, rewrites the four report JSON files, and reseals `SHA256SUMS` over every committed file.

```bash
bash run_r4.sh
```

Expect `R4_pass True` and `SHA256SUMS OK`.

## Integrity check

```bash
sha256sum -c SHA256SUMS
```

Expect every file to report OK and exit 0.

## Notes

- `generate_hypergraph_flags.py` is the numerical generator. It needs numpy, scipy and cvxpy, uses floating point SDP solving, and is not part of the proof path. No verification command above runs it.

- The reports (`verification_report.json`, `independent_recheck_report.json`, `mutation_report.json`, `R4.json`) are deterministic outputs of the commands above. Rebuilding them must produce byte-identical files, which `SHA256SUMS` then confirms.
