# Inference with certified exits and a compact recurrent core

Ahraz Arifuddin

This study shows how a typed request can leave a generative pipeline early with a checked answer, and what the remaining arithmetic costs when it stays.

Every count is exact: integers and rationals only, replayed by one deterministic verifier. The formal file proves the widening, channel, circuit and handoff identities in Lean 4.37.1 with only `Init` imported.

## What is inside

- `REPORT.md` holds the full write-up: causal channel inversion, checked graph exits, addition-circuit records, zero-shock capacity growth, event history, and the cost model across all 32 switch settings.
- `verify_exact.py` is the standalone verifier. Run `python3 -I -B verify_exact.py` in this directory. It checks every tensor coordinate, replays all 32 switch settings, and rejects 362,963 single-change mutations.
- `circuits.json` holds seven matrix-product circuits plus one derived fold, with exact rational coefficients.
- `lean/` holds `InferenceGrandBraid.lean` (19 theorems), `lean-toolchain` and `lakefile.toml`. Run `lake build` inside `lean/`.
- `replay.txt`, `optimized.txt` and `warnings.txt` are the byte-identical stdout of the verifier under `-I -B`, `-I -O -B` and `-I -B -W error`.
- `R4.txt` is the verification receipt and `SHA256SUMS` lists the file digests.

## Headline results

| Result | Value |
|---|---|
| Exact graph answers | 576/576 queries, exhaustive on three vertices |
| Reconstruction power ratio | improves by 153/19 on the replayed packet |
| Shared ternary circuits | 107 additions (3x3x5) and 155 additions (4x4x4) |
| Folded rational 4x4x4 circuit | 310 additions and 183 scales, folded from a supplied 317 |
| Modeled service-time ratio | 743393/19386, about 38.35, under the stated scenario assumptions |

The last number is a sizing scenario, not a measurement. It assumes matched quality at half width, four-way batching, half of the requests exiting early, and synthetic per-bundle costs. The report gives a control row for each assumption, and the circuit record itself contributes about 1.3 percent of the modeled gain.

## Boundaries

No throughput experiment was run. Equal quality and physical energy remain unmeasured. The circuit counts are exact but carry no optimality claim. The Lean file proves generic identities; the concrete tensors, the parser and the timing model are checked only by the executable verifier.
