# Observer-in-medium deconvolution and flock consensus

An exact operator audit plus a preregistered CPU study of two questions: which signal corrections survive low-bit neural inference, and which consensus laws survive graph structure. One of four preregistered gates passed. Every other gate failed, and the report keeps those negative results.

## What is here

- `REPORT.md`: the full study, with fixed gate decisions and benchmark tables.
- `THEOREM_A.md`, `THEOREM_B.md`, `THEOREM_C.md`: proof appendices. Theorem A covers Wiener-Schur risk for a causal observer. Theorem B covers the exact inertial-flock acceleration crossover on graphs. Theorem C audits the cited arXiv paper and gives a two-coupling witness.
- `ObserverFlockOperators.lean`: 24 theorems of cleared integer algebra over `Int`, pure `Init`, compiled and kernel-verified with Lean v4.37.1.
- `verify_observer_flock_exact.py`: a standard-library exact checker. It replays polynomial identities, rational witnesses, evidence digests and 34 mutation refusals. No third-party packages needed.
- `PREREGISTRATION.json` and `evidence/`: the sealed plan and the frozen measurements. `STAGING.md` is the reproduction guide.

## Headline results

- The phase-constrained observer recovered +5.40 dB over raw INT8, but an equally sized blind complex adapter beat it on all 60 paired trials. Gates 1 and 2 failed.
- Critical damping cut settling on the N=4096 periodic grid from 238 to 80 rounds and median latency from 6.47 ms to 2.83 ms. Gate 3 passed. Diffusion won on every tested random regular graph, so Gate 4 failed.
- The cited arXiv:2411.14449v2 updates model parameters, not activations. It supplies no diffusion channel (Theorem C).

## Reproduce

See `STAGING.md` for the full guide. Quick start from this directory:

```bash
sha256sum -c SHA256SUMS
PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" python3 -I -B verify_observer_flock_exact.py
lake build
lake env leanchecker --fresh ObserverFlockOperators
```
