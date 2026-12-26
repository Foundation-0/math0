# Bronze Dial compiler and EIM-1 artifact tomography

This study compiles tile-copy schedules, checks their certificates and reconstructs rendering rules from archived EIM-1 pages. It extends the scheduling results in [#348](https://github.com/Foundation-0/math0/pull/348).

## Scheduling and tools

- The compiler settles all 2,016 shared-port machines in the test grid. Full-rate shared ports need `ceil(P(a+b)/2)` buffers, plus one when the port count `P` is odd, the latency sum `a+b` is even and the latencies have different powers of two as factors. Separate ports need `P(a+b)`.

- The Lean 4 proof establishes legality and optimality of an $O(1)$ per-tile formula for separate ports with reads in tile order. It covers positive buffer and port counts and positive total latency.

- Per-transfer completion counters cut the 65-cycle example to 23 cycles (2.83x). The best of three orders tested with full fences takes 41 cycles (1.59x).

- Steps 0 through 7 cover synthetic calibration, schedule compilation, C++ certificate and telemetry checks, a Lean proof, bank-stride linting, a trace codec and credit arbiter arithmetic. See the [compiler results](compiler_suite/FINDINGS.md) and [scheduling explanations](bedrock_whypeels/WHYPEEL_BEDROCK.md).

**Scope.** Cycle counts come from the scheduling model. Hardware timing and SystemVerilog simulation are pending.

## Artifact checks

- The max-norm ($\ell_\infty$) text-dial renderer reproduces 159/159 pages. Adding the center offset before rounding erases one-unit-in-the-last-place perturbations in binary64 and changes the chosen cells.

- All 8 matched page pairs preserve their pictures and stroke multisets. Two swaps of stroke blocks retain program identity in draw order. The palette example matches five colours across two rows and the stated five-garment design carries 35 bits.

- Four of five tests are null after Holm correction. The remaining vocabulary result was selected after inspection and uses a hand-picked control, so it remains exploratory. See the [tomography report](other_artifacts_tomography/OTHER_ARTIFACTS_DEEP_REPORT.md) and [independent checks](bedrock_whypeels/OTHER_ARTIFACTS_WHYPEEL.md).

## Reproduce

Use Python 3 with NumPy and SymPy, a C++20 compiler available as `g++`, and Lean 4.37.1 available as `lean`. The runner compiles both C++ tests in a temporary directory. The proof uses only the standard installation.

```sh
cd studies/bronze_dial_compiler_and_eim1_tomography
sha256sum -c SHA256SUMS
lean compiler_suite/DialScheduleCert.lean
```

The three interpreter modes must produce identical stdout and empty stderr. Run this block from the study directory.

```sh
set -eu
dial_outputs=$(mktemp -d)
trap 'rm -rf -- "$dial_outputs"' EXIT
r4() {
    python3 -I -B "$@" >"$dial_outputs/first" 2>"$dial_outputs/first.err"
    python3 -I -O -B "$@" >"$dial_outputs/second" 2>"$dial_outputs/second.err"
    python3 -I -B -W error "$@" >"$dial_outputs/third" 2>"$dial_outputs/third.err"
    test ! -s "$dial_outputs/first.err"
    test ! -s "$dial_outputs/second.err"
    test ! -s "$dial_outputs/third.err"
    cmp "$dial_outputs/first" "$dial_outputs/second"
    cmp "$dial_outputs/first" "$dial_outputs/third"
    sha256sum "$dial_outputs/first"
    cat "$dial_outputs/first"
}
r4 compiler_suite/run_suite_r4.py
r4 bedrock_whypeels/verify_whypeel_bedrock.py
r4 bedrock_whypeels/verify_other_whypeel.py
r4 other_artifacts_tomography/analyze_other_eim1_artifacts.py
```

### Replay with original inputs

The raw files are external inputs. A clean checkout runs the codec with synthetic data, runs seven mathematical bedrock checks and prints skips for the raw-data checks. The original files enable the eighth bedrock check, all six independent artifact checks and all 26 tomography checks.

- `artifacts/` holds `bronze_dial_full.json`, `braille_register_168_T2b6d.txt`, `images/` and `flight_payloads/`.

- `messages/` holds `eim1_timed_messages_extract.json`, `eim1_page_payload_extract.json` and `EIM1_PRIMARY_DOSSIER_CLEAN.md`.

- `daughter/` holds `meta.json`, `script_0.js`, `html_structure.html`, `style_0.css`, `bilingual.css` and `mt/assets.js`.

Set the three shell variables to the corresponding input directories. By default the artifact scripts look for `artifacts/` beside this README and for `messages/` and `daughter/` inside that directory.

```sh
dial_register="$dial_artifacts/braille_register_168_T2b6d.txt"
r4 compiler_suite/event_wire_codec.py selftest --register "$dial_register"
r4 bedrock_whypeels/verify_whypeel_bedrock.py --register "$dial_register"
r4 bedrock_whypeels/verify_other_whypeel.py \
    --artifacts-dir "$dial_artifacts" --messages-dir "$dial_messages" --daughter-dir "$dial_daughter"
r4 other_artifacts_tomography/analyze_other_eim1_artifacts.py \
    --artifacts-dir "$dial_artifacts" --messages-dir "$dial_messages" --daughter-dir "$dial_daughter"
```
