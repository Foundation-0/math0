# Twelve high-distance CSS codes with flagged syndrome extraction

This study packages twelve quantum CSS code candidates for the [qLDPC challenge](https://github.com/unitaryfoundation/qldpc-challenge), at distances five through eight.

Each candidate ships its parity checks, both flagged syndrome extraction circuits, an exact distance certificate, a construction note and its routing data. The script `verify_independent.py` re-checks every claim from these raw files and imports no challenge code.

## The twelve codes

| Code | n | k | d (X/Z) | Memory d (X/Z) | Max check weight | Data layers | Wiring planes | CNOT slots per round | kd²/n |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `111-6-8` | 111 | 6 | 8 / 8 | 8 / 8 | 5 | 2 | 2 | 7 | 3.459459 |
| `44-2-8` | 44 | 2 | 8 / 8 | 8 / 8 | 6 | 1 | 2 | 10 | 2.909091 |
| `79-16-7` | 79 | 16 | 7 / 7 | 7 / 7 | 7 | 2 | 3 | 13 | 9.924051 |
| `94-6-7` | 94 | 6 | 7 / 7 | 7 / 7 | 5 | 2 | 2 | 7 | 3.127660 |
| `53-7-7` | 53 | 7 | 7 / 7 | 7 / 7 | 7 | 2 | 3 | 13 | 6.471698 |
| `34-2-7-b` | 34 | 2 | 7 / 7 | 7 / 7 | 6 | 1 | 2 | 10 | 2.882353 |
| `89-18-6` | 89 | 18 | 6 / 6 | 6 / 6 | 6 | 2 | 2 | 10 | 7.280899 |
| `79-15-6` | 79 | 15 | 6 / 6 | 6 / 6 | 6 | 2 | 2 | 9 | 6.835443 |
| `55-9-6` | 55 | 9 | 6 / 6 | 6 / 6 | 6 | 2 | 2 | 9 | 5.890909 |
| `62-9-5` | 62 | 9 | 5 / 5 | 5 / 5 | 5 | 2 | 2 | 7 | 3.629032 |
| `55-7-5` | 55 | 7 | 5 / 5 | 5 / 5 | 5 | 2 | 2 | 7 | 3.181818 |
| `47-5-5` | 47 | 5 | 5 / 5 | 5 / 5 | 5 | 2 | 2 | 7 | 2.659574 |

Lengths count data qubits. A slot is one simultaneous CNOT matching within one syndrome round, and the number of rounds equals the distance. Wiring planes count planar subgraphs of the check-to-data interaction graph, with flag edges as private leaves on the first plane. Every memory distance equals its code distance.

## What each code improves

The comparisons hold against the challenge board snapshot pinned at commit `d035ab7efb4905b2c673abe3c39395bdd2158411`, inventoried on 2026-12-29. These are repository-relative comparisons against that snapshot, not claims against the wider literature.

[comparison.csv](comparison.csv) lists, per candidate, the prior best inside its own length, weight, distance and locality cell, the best prior entry with the locality limit dropped, the shortest prior entry reaching the same k and d, and every existing record strictly dominated on the code axes.

`[[111,6,8]]` encodes six logical qubits at distance eight on 111 data sites with check weight five, two wiring planes and seven CNOT slots per round, where the prior `112-6-8` entry needs one more data site and 448 physical qubits against 321 here.

`[[94,6,7]]` holds seven slots per round at distance seven where `97-6-7` uses 34. `[[79,16,7]]` scores kd²/n = 784/79, about 9.924, the highest in this set, at the cost of three wiring planes and thirteen slots.

## Parity checks and syndrome circuits

- `codes/<slug>.json` holds the sparse zero-based parity checks in `checks.X` and `checks.Z`. The verifier re-derives CSS orthogonality, both check ranks and k from them.

- `circuits/<slug>/memory_x.stim` and `memory_z.stim` are the flagged syndrome extraction circuits, written for Stim 1.16.0 with `rounds` equal to the code distance. Each check carries private flag ancillas, prepared and measured in the complementary basis.

- `certs/<slug>.json` certifies both code distances exactly, with SAT refutations checked by drat-trim (`verification.level` is `proof_log`).

- `routing/<slug>.json` records the planar wiring graphs and the CNOT slot schedule. The verifier re-checks planarity, the schedule and the check diameters.

- `notes/<slug>.md` gives the construction, the search that produced it and the per-edge wiring word for each code.

- `comparison.csv` compares each candidate against the pinned snapshot. `benchmarks.csv` inventories the declared circuit metrics of selected published entries.

## Verification

Requirements: Python 3.13, `stim` 1.16.0 and `networkx`. No GPU is used.

```bash
export CUDA_VISIBLE_DEVICES=""
python3 -I -B verify_independent.py
python3 -I -O -B verify_independent.py
python3 -I -B -W error verify_independent.py
sha256sum -c SHA256SUMS
```

All three runs must end with `PASS 12 codes and 24 memory experiments` and print identical result lines.

For each code the verifier enumerates every logical operator below the claimed distance, and for both memory circuits it propagates every physical Pauli fault backwards to its detector signature and compares the result with the undecomposed Stim detector error model.

It also re-checks the planarity of every wiring plane and rejects corrupted inputs such as flipped check bits, inflated distance claims, missing flag couplings, bad slot permutations and nonplanar edges.

## Scope and limits

- Code distances and circuit memory distances are exact for the supplied files. All 12 codes and all 24 memory circuits were verified independently, and each memory distance equals its code distance.

- The comparisons hold against the pinned snapshot named above, timestamped 2026-12-29. The live board may have moved since.

- Circuit distance claims cover the supplied finite experiments under the challenge noise model only. No decoder performance, measured logical error rate, leakage or correlated faults outside that model are claimed, and nothing here claims arbitrary storage time.

- Global priority and literature novelty are not verified.

The [report](REPORT.md) gives the full methods, the exact enumeration counts and the circuit lower-bound argument.
