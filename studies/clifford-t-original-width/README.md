# Original-width Clifford+T circuits with exact verification

This package ships Clifford+T circuits for 13 benchmarks from [meamy/feynman](https://github.com/meamy/feynman/tree/cbf70f6ba1dd743c929f838cf1482f83407ee170/benchmarks), each on its original wire count with no added qubits, resets, measurements or postselection. Eight circuits beat the lowest comparable public count we located, led by `adder_8` at 79 T against 153.

Two independent verifiers check each circuit against the pinned reference unitary exactly, including global phase and arbitrary work-register inputs. Algebraic certificates give matching bounds for six circuits within a fixed formal phase signature (and, for some rows, restricted parity supports). The modular adder qcla_mod_7 remains open at 185–187 even under the restricted-support model. These are not general T-count lower bounds for the implemented unitaries. Everything runs on CPU with the Python standard library alone.

[REPORT.md](REPORT.md) gives the full results table, the synthesis derivations and the lower-bound proofs. [PRIOR_ART.md](PRIOR_ART.md) compares every public count we found, with sources, commits and incompatible variants. [ARTIFACTS.md](ARTIFACTS.md) lists every gate file with its T, T†, CX and H counts and SHA-256 digests.

## Results

T count includes T†. The public column is the lowest comparable original-width count located; expanded-width and measurement-based results are tracked separately in [PRIOR_ART.md](PRIOR_ART.md).

| Circuit | Wires | Public T | This T | Change |
|---|---:|---:|---:|---:|
| adder_8 | 24 | 153 | **79** | −74 |
| qcla_adder_10 | 36 | 131 | **79** | −52 |
| qcla_com_7 | 24 | 86 | **67** | −19 |
| qcla_mod_7 | 26 | 202 | **187** | −15 |
| ham15-med | 17 | 184 | **180** | −4 |
| ham15-low | 17 | 88 | **85** | −3 |
| csla_mux_3 | 15 | 40 | **39** | −1 |
| mod_mult_55 | 9 | 18 | **17** | −1 |
| rc_adder_6 | 14 | 47 | 47 | 0 |
| gf2^8_mult | 24 | 99 | 115 | +16 |
| gf2^16_mult | 48 | 261 | 267 | +6 |
| hwb6 | 7 | 63 | 67 | +4 |
| ham15-high | 20 | 936 | 1,587 | +651 |

These are locally verified record candidates. A search of public records cannot certify worldwide priority, and no external leaderboard submission has been made. The last four rows are ties or unsuccessful branches, shipped for reproducibility.

## Reproduce the checks

From this directory, with Python 3.10 or later:

```sh
export CUDA_VISIBLE_DEVICES=""
python3 -I -B verify_tcount.py
python3 -I -O -B verify_tcount.py
python3 -I -B -W error verify_tcount.py
sha256sum --check SHA256SUMS
```

`./run_r4.sh` runs the three interpreter modes and saves the receipts under `receipts/`. All three must end in `ALL EXACT CHECKS PASS`, and the receipt bodies must be byte-identical after the two mode-specific header lines (invocation and interpreter flags/version).

The main verifier rebuilds every gate listing in temporary storage, compares bytes against the saved files, and runs 12 adversarial mutations that must all be rejected. No network connection is needed.

## Layout

| Path | Contents |
|---|---|
| `circuits/`, `other/circuits/`, `field/circuits/`, `hwb/`, `algebra/circuits/` | The verified circuits in QC and QASM formats, 23 pairs in total |
| `verify_tcount.py` | Main harness: regenerates every circuit, checks counts, digests and exact unitaries |
| `pathcheck.py`, `independent.py` | The two exact unitary verifiers, with separate parsing and arithmetic |
| `bounds.py` | Algebraic lower-bound certificates recovered from the emitted circuits |
| `algebra/` | Five pure cubic forms with exact symmetric tensor ranks, plus minimal CCZ and T relations with witnesses in `certificates.json` |
| `field/`, `hwb/`, `other/` | Multiplier, hidden-weighted-bit and arithmetic constructions with their own checkers |
| `reference/`, `other/reference/`, `literature/` | Pinned benchmark snapshots, paper hashes and the prior-art collection script |
| `receipts/` | The three R4 mode receipts from the verification run |
