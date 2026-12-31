# Hypergraph Turán and K4 Ramsey flag algebra certificates

This study ships sixteen exact-rational flag algebra certificates for hypergraph Turán densities, inducibility and K4 Ramsey multiplicity, together with the tools that check them. Every bound is proved in exact rational arithmetic, and the verification path uses no floating point at all.

## Contents

- `certificates/` holds the 16 certificate files: six graph controls (G01 to G06), eight 3-graph density bounds (H01 to H08) and two inducibility bounds (I01, I02).

- `verify_hypergraph_flags.py` is the main verifier. It re-derives every claim from the certificate files alone: model enumeration, flag products, PSD checks by exact rational LDL factorization, slacks and the final bound.

- `independent_recheck.py` recounts models and recomputes slacks by a second method.

- `independent_audit_hypergraph_flags.py` is an audit that shares no code with the verifier and reads only the certificate JSON.

- `mutate_hypergraph_flags.py` runs 259 mutation tests. Every mutant must be killed.

- `adversarial_probe_hypergraph_flags.py` runs 90 black-box attacks on the verifier CLI. Every attack must be rejected.

- `generate_hypergraph_flags.py` is the numerical generator that produced the certificates. It sits outside the proof path and is not needed to verify anything.

- `run_r4.sh` rebuilds every report under three interpreter modes and reseals `SHA256SUMS`.

- `REPORT.md` gives results and evidence, `REPRODUCE.md` gives commands, and `PRIOR_ART.md` gives the literature comparison.

## Headline results

- 16 of 16 certificates pass, covering 6,584 admissible isomorphism classes and 122 of 122 PSD Gram matrices.

- Exact rational LDL factorization yields 3,191 positive pivots, 42 zero pivots and 0 negative pivots.

- 6 bounds are sharp: Mantel 1/2, Turán 2/3, Goodman 1/4, C5 density in triangle-free graphs 24/625, F5 density 2/9, and induced K4-minus density in K4-free graphs 16/27.

- All 259 mutants are killed and all 90 adversarial probes are rejected.

- All 16 results carry novelty tag N0: each bound already exists in the literature or is weaker than a published one. `PRIOR_ART.md` gives the comparison.

## Quick start

From this directory, with Python 3.11 or newer:

```bash
python3 -I -B verify_hypergraph_flags.py
bash run_r4.sh
sha256sum -c SHA256SUMS
```

`REPRODUCE.md` lists every check with the expected output.
