# Bilayer qLDPC Circuit Co-Design

Exact circuit-level distance witnesses and zero-axiom Lean 4.37.1 formalization for 13 bilayer quantum LDPC codes.

## Highlights

- **`[[180, 4, 14]]` weight-5 depth-5 circuit**: circuit distance equals code distance 14 with only 5 CNOT layers

- **13 codes** with exact X/Z sector distance witnesses, memory witnesses, and planar routing certificates

- **67 theorems** in `BilayerCircuitCoDesign.lean`, importing only `Init`, zero forbidden constructs

- **Fast verifier** (`fast_verify.py`) runs in under 1 second, byte-identical across 3 Python modes

## Quick Start

```bash
# Verify all saved witnesses (< 1 second)
python3 -I -B fast_verify.py

# Build the Lean formalization (requires Lean 4.37.1)
lake build
lake env leanchecker --fresh BilayerCircuitCoDesign
```

## Contents

| Path | Description |
|------|-------------|
| `BilayerCircuitCoDesign.lean` | Lean 4.37.1 formalization (67 theorems, import Init only) |
| `REPORT.md` | Full technical report |
| `fast_verify.py` | Independent fast verifier |
| `R4.txt` | Three-mode byte-identical verification receipt |
| `SHA256SUMS` | Cryptographic digests of all files |
| `results/` | Exact witness data (codes, schedules, distances, memory, planar, DEM) |
| `leaves/` | Pre-computed symmetry-reduced search leaves (26 files) |

## Code Family

| Code | n | k | d | Row weight | Depth |
|------|----|----|----|-----------|-------|
| 126-12-10 | 126 | 12 | 10 | 6 | 7 |
| 132-2-14 | 132 | 2 | 14 | 5 | 6 |
| 140-20-9 | 140 | 20 | 9 | 6 | 7 |
| 144-12-12 | 144 | 12 | 12 | 6 | 7 |
| 144-12-12-r | 144 | 12 | 12 | 6 | 7 |
| 144-18-10 | 144 | 18 | 10 | 6 | 7 |
| 150-30-11 | 150 | 30 | 11 | 8 | 9 |
| 154-6-11 | 154 | 6 | 11 | 5 | 6 |
| 160-32-10 | 160 | 32 | 10 | 7 | 8 |
| 168-4-14 | 168 | 4 | 14 | 5 | 6 |
| **180-4-14** | **180** | **4** | **14** | **5** | **5** |
| 180-12-12 | 180 | 12 | 12 | 6 | 7 |
| 180-12-12-b | 180 | 12 | 12 | 6 | 7 |

See [REPORT.md](REPORT.md) for full details.
