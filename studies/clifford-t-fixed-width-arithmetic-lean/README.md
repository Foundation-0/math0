# Exact Clifford+T arithmetic circuits in Lean

This study proves five fixed-width Clifford+T arithmetic circuits equal to their reference circuits in Lean 4.37.1. It is for readers who want kernel-checked evidence for the gate lists and resource counts in the companion arithmetic study.

The library imports only `Init`. It uses no added axioms, `sorry`, `native_decide`, or `Lean.ofReduceBool`.

## Proved circuits

Each headline theorem proves a well-formed reference, a physical candidate, the stated cost, zero measurements, and equality of every amplitude for arbitrary inputs `x, y < 2^n`. Amplitude equality uses exact cyclotomic arithmetic and includes global phase. No extra ancillas are used.

| Circuit | Wires | T count | T depth | CNOT | Extra wires | Lean theorem |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Prior baseline adder | 36 | 90 | 25 | 238 | 0 | `u14_adder_exact` |
| Prior baseline comparator | 24 | 67 | 27 | 203 | 0 | `u14_com_exact` |
| `qcla_adder_10` | 36 | 79 | 20 | 208 | 0 | `adder10_79_20_208_exact` |
| `qcla_com_7` | 24 | 67 | 16 | 120 | 0 | `com7_67_16_120_exact` |
| `gf2^4_mult` | 12 | 39 | 4 | 138 | 0 | `gf4_39_4_138_exact` |

The declaration names remain unchanged so that the proof artifacts keep their original identities.

## Proof structure

`CliffordT/Semantics.lean` defines gates, exact amplitudes, well-formedness, physical gates, cost, and measurements. `CliffordT/Cyclotomic.lean` defines the ring `Z[ω]` with `ω^4 = -1` and division by powers of `√2`.

`CliffordT/Matrix.lean` proves that appending gate lists multiplies their matrices. `CliffordT/PathSum.lean` expands a gate list into a path sum. `CliffordT/Checker.lean` proves the path-sum checker sound, and the generated modules in `CliffordT/Data/`, `CliffordT/Run/`, and `CliffordT/Equiv/` contain the literal data, kernel checks, and headline theorems.

The two comparator proofs cancel a Hadamard using `H^2 = 1`. The carry identities are proved directly over `Bool`.

## Reproduce

Run these commands from this directory with Lean 4.37.1, `lake`, `leanchecker`, and Python 3 installed.

```bash
lake build CliffordT
lake env leanchecker --fresh CliffordT
lake env lean dev/Axioms.lean
lake env lean dev/Statements.lean
lake env lean dev/Neg.lean
lake env lean dev/NegComparator.lean
python3 -I -B dev/check_literals.py
python3 -I -O -B dev/check_literals.py
python3 -I -B -W error dev/check_literals.py
python3 -I -B gen_lean_data.py --check
sha256sum -c SHA256SUMS
```

The axiom audit prints only `propext`, `Classical.choice`, and `Quot.sound` for the five headline theorems and the soundness theorems. The two negative-control files contain 24 altered inputs in total, and every altered input is rejected.

The literal checker compares all eight candidate and reference gate lists with the bundle without using the generator. The regeneration check compares 27 generated files byte for byte.

`lean_receipt.txt` records the clean staging run. `SHA256SUMS` covers every other file in this directory.

## Scope

These theorems cover the five literal gate lists in this directory. They do not prove optimality, other widths, or general circuit families. The reference lists come from the bundled data, and their upstream circuit files were not fetched for comparison.

T depth uses the specified clock rule for the given gate order. It is not a minimum over reorderings. Zero extra wires means that no operand index reaches the stated width. The gate syntax has no measurement constructor. Hardware noise, routing, and connectivity are outside the model.
