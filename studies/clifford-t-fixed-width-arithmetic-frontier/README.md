# Fixed-width Clifford+T arithmetic frontier

Ahraz Arifuddin

This study ships exact Clifford+T circuits for 19 standard arithmetic
benchmarks at fixed width: the original n wires, zero extra ancillas, zero
measurements, arbitrary n-bit inputs and exact global phase.

An independent standard-library Python verifier replays all 73 published
circuits plus 12 prior baseline circuits against pinned references, confirms
the 639 distinct completed schedules are Pareto-covered, and rejects 102 of
102 adversarial mutations in each of three runs.

## Headline results

Each triple is T-count / T-depth / CNOT count under the U0 model: no extra
wires, no measurements, every input bit arbitrary, absolute phase exact. A
wire clock starts at zero; each gate synchronizes its operands to their
largest current clock and adds one for T and T-dagger.

| Circuit | Wires | Prior T | This study T/D/C | Delta T | Status |
|:--|--:|--:|--:|--:|:--|
| qcla_adder_10 | 36 | 131 G | 79/20/208 | -52 | N1 |
| qcla_com_7 | 24 | 91 G | 67/16/120 | -24 | N1 |
| qcla_mod_7 | 26 | 204 G | 187/55/470 | -17 | N1 |
| adder_8 | 24 | 153 G | 79/27/146 | -74 | N1 |
| csum_mux_9 | 30 | 71 G | 71/14/224 | 0 | N0 |
| ham15-low | 17 | 89 G | 85/37/238 | -4 | N1 |
| ham15-med | 17 | 193 G | 180/82/362 | -13 | N1 |
| rc_adder_6 | 14 | 47 G | 47/15/73 | 0 | N0 |
| mod_mult_55 | 9 | 20 G | 17/6/41 | -3 | N1 |
| mod_red_21 | 11 | 64 G | 70/29/116 | +6 | FRONTIER_OPEN |
| vbe_adder_3 | 10 | 23 G | 23/10/39 | 0 | N0 |
| mod5_4 | 5 | 7 P | 7/3/13 | 0 | N0 |
| gf2^4_mult | 12 | 39 F | 39/4/138 | 0 | N0 |
| gf2^5_mult | 15 | 49 F | 59/4/244 | +10 | FRONTIER_OPEN |
| gf2^6_mult | 18 | 77 F | 69/4/382 | -8 | N1 |
| gf2^7_mult | 21 | 101 F | 97/5/580 | -4 | N1 |
| gf2^8_mult | 24 | 123 F | 99/5/712 | -24 | N1 |
| gf2^9_mult | 27 | 139 F | 135/5/1055 | -4 | N1 |
| gf2^10_mult | 30 | 157 F | 139/5/1157 | -18 | N1 |

G is [Wang and Cong, GTO Table I](https://arxiv.org/pdf/2612.06602), P is
[Kissinger and van de Wetering, Table 1](https://arxiv.org/pdf/1903.10477),
and F is [Fisher et al., Table I](https://arxiv.org/pdf/2603.29894), the
minimum of its V and K field columns.

G and F are preprint comparisons, and F scores diagonal signatures with
Clifford completion free, so field rows compare T counts only. N1 marks a
strict verified T improvement over the cited table under the same
no-extra-wire accounting, N0 a reproduction or tie, and FRONTIER_OPEN a
missed target.

No row combines separate authors' best coordinates, and no unrestricted
optimality claim follows. mod_mult_55 is verified by packed truth table
plus a full 512-dimensional dense matrix.

## Matched deltas against replayed prior circuits

Twelve prior circuits were independently replayed from
[Foundation-0/math0#454](https://github.com/Foundation-0/math0/pull/454) and
[Foundation-0/math0#479](https://github.com/Foundation-0/math0/pull/479),
bound to their original bytes by audit/input.sha256.

At equal T, qcla_adder_10 improves depth by 59 and CNOT by 24 against the
earlier baseline (79/79/232 to 79/20/208), and qcla_com_7 improves depth by
33 and CNOT by 5 (67/49/125 to 67/16/120). gf2^8_mult improves all three
coordinates (115/114/805 to 99/5/712).

The trade-off runs the other way on CNOT count. The fastest retained choices
spend more CNOTs than the prior baseline on ham15-low (238 against 218),
ham15-med (362 against 330), mod_mult_55 (41 against 37), adder_8 (146
against 136) and the selected qcla_mod_7 (470 against 334).

CNOT-friendlier alternatives are included for adder_8 (79/55/116) and
qcla_mod_7 (187/84/330 and 187/108/298, both dominating the prior
187/120/334), and the prior choices remain the better pick when CNOTs
matter more than depth.

T-par reports lower QCLA T-depths of 11 and 12 at higher T and CNOT counts.
That depth comes from a different cost model and is not matched here.

## Honest misses

mod_red_21 reaches 70 T against the GTO entry of 64, and gf2^5_mult reaches
59 against the Fisher V-column 49. For m = 5 the K branch, the public board
seed and the full replay all give 59, and the V-branch transfer to this
exact reference remains unverified. Both rows stay FRONTIER_OPEN.

## Verification

verify_quantum_tcount.py imports no synthesizer, optimizer or third-party
library. It parses the pinned QC references in refs/ and expands every QASM
circuit.

Output functions and exact phase are checked with reduced ordered binary
decision diagrams for the large carry circuits, packed truth tables up to
17 wires, square-free ANF polynomials for the field circuits, and full dense
matrices over the cyclotomic ring for n up to 10 (mod5_4 at 32 squared
entries, mod_mult_55 at 512, vbe_adder_3 at 1024).

Path-phase elimination tracks the entire phase polynomial over Z/8
including the constant, so global phase is exact rather than modulo a
global sign. Five exports also pass direct interpolation at every formal
input of Hamming weight at most 3.

The 102 negative controls cover changed targets, signs, masks, CX legs and
carry sources; rejection alone is not a general inequivalence algorithm,
and Pareto completeness holds for the 639 schedules of this run only.

## Reproduction

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_quantum_tcount.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_quantum_tcount.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_quantum_tcount.py
sha256sum -c SHA256SUMS
```

All three modes exit 0 with empty stderr and byte-identical stdout, SHA-256
069d484e837661ac399ad90e43c0964d9af158a1a09430e8b2d7c33276b391db, recorded
in R4.txt. Each run ends in `PASS 19 benchmarks 73 candidates 12 replays
102/102 rejected`.

The synthesis toolchain (optimizer.cpp, synthesize.py, build.py,
fetch_refs.py, fetch_seeds.py) regenerates the circuits from the pinned
seeds and references; the seeded routing order can depend on the C++
standard library.

## Files

- circuits/: 73 nondominated QASM schedules across the 19 benchmarks

- prior baseline directories: the 12 replayed circuits, pinned by
  audit/input.sha256 (directory names preserved from that manifest)

- refs/: verbatim QC references with exact URLs and SHA-256 in refs/pins.json

- audit/: the archive of all 639 schedules, paper hash pins, board snapshots
  and seed CSVs

- seeds/: public CC BY 4.0 input masks with authors, URLs and hashes in
  seeds/pins.txt; attribution and the license apply to the reused material

- pareto.tsv, metrics.json, mutations.json: ledgers the verifier regenerates
  and byte-compares

- lean_handoff_bundle.json with LEAN_HANDOFF_SPEC.md: exact endpoint data
  and proof order for the formalization follow-up

- R4.txt: the three-mode repetition receipt; SHA256SUMS: hashes of every
  file in this directory

## Formalization follow-up

A pure-Init Lean 4.37.1 formalization of the five bundled endpoints (both
prior QCLAs, both rescheduled QCLAs and the four-bit field circuit) is in
progress as a companion follow-up. No Lean jobs were run for this study,
and kernel time and memory remain unmeasured.

The ten-variable rank-23 theorem recorded in
[Foundation-0/math0#494](https://github.com/Foundation-0/math0/pull/494)
is separate and was not reproved.
