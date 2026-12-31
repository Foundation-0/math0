# Six verified CSS codes for the qLDPC challenge

This study packages six quantum CSS code candidates that advance the [qLDPC challenge board](https://github.com/unitaryfoundation/qldpc-challenge). Each candidate ships its parity checks, both syndrome extraction circuits, a distance certificate and its routing data. The script `verify_independent.py` re-checks every claim from these raw files and imports no challenge code.

## The six codes

| Code | n | k | d (X/Z) | Max check weight | Data layers | Wiring planes | CNOT slots per cycle | Cycles | kd²/n |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `76-13-5` | 76 | 13 | 5 / 5 | 5 | 2 | 2 | 12 | 5 | 4.276316 |
| `21-9-3-b` | 21 | 9 | 3 / 3 | 6 | 1 | 2 | 6 | 3 | 3.857143 |
| `18-6-3` | 18 | 6 | 3 / 3 | 5 | 1 | 2 | 6 | 3 | 3.000000 |
| `21-7-3` | 21 | 7 | 3 / 3 | 5 | 1 | 2 | 6 | 3 | 3.000000 |
| `9-5-2-b` | 9 | 5 | 2 / 2 | 5 | 1 | 1 | 5 | 2 | 2.222222 |
| `13-9-2` | 13 | 9 | 2 / 2 | 7 | 1 | 1 | 7 | 2 | 2.769231 |

Lengths count data qubits. A slot is one simultaneous CNOT matching, and a cycle covers all slots, resets and readouts.

## What each code improves

The prior-art column is the board snapshot pinned at commit `cd3e7d9291242ddd941e505cedd884623107cfc8`. These are repository-relative comparisons against that snapshot, not claims against the wider literature.

| New code | Prior best on the pinned board | Gain |
| --- | --- | --- |
| `76-13-5` | `74-11-5` encodes 11 qubits at n ≤ 76, check weight ≤ 5, d ≥ 5. Both existing `76-13` weight-5 entries stop at d = 4 | k = 13 at d = 5; kd²/n rises from 2.736842 to 4.276316 |
| `21-9-3-b` | `25-9-3` encodes 9 at d = 3, weight ≤ 6, with n = 25 and 10 CNOT slots per cycle | n = 21 with 6 slots per cycle |
| `18-6-3` | `20-6-3` encodes 6 at d = 3, weight ≤ 5, with n = 20 | n = 18 at the same k, d and weight |
| `21-7-3` | `20-6-3` held the CSS record of k = 6 at n ≤ 21, weight ≤ 5, d ≥ 3 | k = 7 |
| `9-5-2-b` | `9-5-2` carries the same n, k and d with max check weight 6 | max check weight 5 |
| `13-9-2` | `12-7-2` encodes 7 at n ≤ 13, weight ≤ 7, d ≥ 2; the best packing of smaller entries reaches 8 | k = 9 in a single code |

## Parity checks and syndrome circuits

- `codes/<slug>.json` holds the sparse zero-based parity checks in `checks.X` and `checks.Z`. The verifier re-derives CSS orthogonality, both check ranks and k from them.

- `circuits/<slug>/memory_x.stim` and `memory_z.stim` are the syndrome extraction circuits, written for Stim 1.16.0 with `rounds` equal to the code distance. The `76-13-5` circuits use 63 flags and 12 CNOT slots per cycle over 5 cycles.

- `certs/<slug>.json` certifies both code distances exactly, with SAT proof logs checked by drat-trim (`verification.level` is `proof_log`).

- `routing/<slug>.json` records the planar wiring graphs and the CNOT slot schedule. The verifier re-checks planarity, the schedule and the check diameters.

- Circuit fault distances are exact for the supplied finite experiments under the challenge noise model. The verifier propagates every physical Pauli fault backwards to its detector signature and compares the result with the Stim detector error model.

## Verification

Requirements: Python 3.13, `stim` 1.16.0 and `networkx`. No GPU is used.

```bash
export CUDA_VISIBLE_DEVICES=""
python3 -I -B verify_independent.py
python3 -I -O -B verify_independent.py
python3 -I -B -W error verify_independent.py
sha256sum -c SHA256SUMS
```

All three runs must end with `PASS 6 codes and 12 memory experiments` and print identical result lines. The verifier enumerates every logical operator below the claimed distance, replays all single and paired physical faults for the distance-three and distance-five circuits, and rejects corrupted inputs such as flipped incidences, swapped slots, inflated distance claims and nonplanar edges.

## Scope and limits

- The comparisons hold against the pinned snapshot named above. The live board may have moved since.

- Global priority and literature novelty are not verified.

- Code distances are exact and certified. Circuit distance claims cover the supplied finite experiments and the challenge noise model only. No decoder performance, measured logical error rate, leakage or correlated faults outside that model are claimed, and nothing here claims arbitrary storage time.
