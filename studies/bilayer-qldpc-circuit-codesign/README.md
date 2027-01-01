# Bilayer qLDPC Circuit Co-Design

Archived candidate circuit-level distance and memory witnesses for 13 bilayer quantum LDPC codes, with Lean 4.37.1 formalization of generic algebraic and geometric lemmas using no additional axioms beyond standard Lean foundations.

## Highlights

- **`[[180, 4, 14]]` weight-5 depth-5 circuit**: the archived search reports circuit distance 14; equality is not independently established by this study's shipped checker.

- **13 codes** with candidate X/Z sector fault-list witnesses, memory witness records, and planar rotation certificates. Fault-list weights are candidate upper bounds conditional on the unverified fault-propagation semantics; matching lower bounds are archived search claims.

- **67 theorems** in `BilayerCircuitCoDesign.lean`, importing only `Init`, zero forbidden constructs

- **Fast verifier** (`fast_verify.py`) runs in under 1 second, byte-identical across 3 Python modes

## Quick Start

```bash
# Replay structural checks on saved records (< 1 second in the archived run)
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
| `fast_verify.py` | Independent structural checker; does not replay search or fault propagation |
| `R4.txt` | Three-mode byte-identical verification receipt |
| `SHA256SUMS` | Cryptographic digests of all files |
| `results/` | Archived witness data (codes, schedules, distances, memory, planar, DEM) |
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

The reported code distance labels are archived input claims; a weight-`d` logical support alone does not prove minimality. The Lean theorems do not instantiate distance equalities for any of the 13 codes. See [REPORT.md](REPORT.md) for the full evidence boundary.
