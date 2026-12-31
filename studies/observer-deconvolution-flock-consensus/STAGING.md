# Observer-flock study: local review and replay

Start with [REPORT.md](REPORT.md). The three proof appendices are [A](THEOREM_A.md), [B](THEOREM_B.md) and [C](THEOREM_C.md). Running `python3 -I -B summarize.py` in a working copy renders the offline condition-by-condition explorer `explore.html` from [explore.template.html](explore.template.html). Keep the directory tree intact. No external write, publication or GPU access is part of this package. The Lean source is compiled and kernel-verified as described below.

## Check the frozen submission

Use the package root as the working directory. The primary replay needs only Python 3.11+ and standard Unix utilities. It was exercised with CPython 3.12.16 and 3.14.8.

```bash
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
sha256sum -c SHA256SUMS
sha256sum -c PREREGISTRATION.json.sha256
sha256sum -c evidence/observations.sha256
python3 -I -B verify_observer_flock_exact.py
bash check_parity.sh
```

The checker imports neither benchmark. It checks polynomial coefficients over rational numbers, the rational [witness](exact_witness.json), graph examples, gate inputs, row coverage, exact decimal comparisons, energy traces, medians, FLOPs and 34 mutation refusals. It reconstructs the stored binary64 coefficient bytes by integer rounding of decimal strings to verify the control labels. It uses the pinned raw observation digests. Do not replace the original evidence with a new run.

[R4.txt](R4.txt) is the common primary stdout. The [parity log](evidence/parity.txt) includes SHA-256 values for normal, optimized and warnings-as-errors stdout for all three programs. The parity script compares bytes with cmp. With default settings it also compares to the saved references. RECORD=1 was used only for generating the original receipts. Any missing or mismatched required evidence invalidates the audit. A successful verification certifies faithful reporting of KILL outcomes too.

## Lean kernel verification

[ObserverFlockOperators.lean](ObserverFlockOperators.lean) targets Lean v4.37.1 (see [lean-toolchain](lean-toolchain)) and imports only `Init`. The included [lakefile.toml](lakefile.toml) builds it as a standalone library. Status: **compiled and kernel-verified** (`lake build` exit 0 with zero warnings; `lake env leanchecker --fresh ObserverFlockOperators` exit 0). The module contains 24 public theorems, 8 definitions and 1 private lemma, with zero `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` and `partial` occurrences.

```bash
lake build
lake env leanchecker --fresh ObserverFlockOperators
```

Build artifacts (`.lake/`, `lake-manifest.json`) are excluded from the package; regenerate them locally with the commands above.

## Numerical audits

For the numerical portion use a CPU Python environment with the packages in [requirements.txt](requirements.txt). The exact checker does not require them. On the originating machine a CPU-only Python environment with the pinned packages was used solely for CPU NumPy and SciPy work. No CUDA or accelerator framework is imported. [Environment record](evidence/graph_environment.json) gives package and thread settings. Set PYTHON to the chosen interpreter before the following commands.

```bash
export PYTHON="${PYTHON:-python3}"
bash check_parity.sh --numerical
```

* [audit_stream.py](audit_stream.py) regenerates the data and the shared front end with the same PRNG and array operations where byte matching requires it. It checks every full, calibration and test state digest. Independently, it computes real-coordinate least squares, applies explicit real pairs, uses separate cosine and KL implementations, and checks six singular spectra after basis changes. See [stream receipt](evidence/stream_audit.txt).
* [audit_graph.py](audit_graph.py) uses incidence Laplacians, a new eigensolver start, a velocity-state update, midpoint energy and a separate asynchronous replay. It checks all [trace](evidence/trace.csv) rows, [stress](evidence/stress.csv) rows and the five-sample medians without timing another trial. See [graph receipt](evidence/graph_audit.txt).

Byte-level floating hashes may vary across BLAS implementations, CPU instruction sets or package versions. The numerical checks compare computed metrics with explicit tolerances. They are distinct from the integer and Fraction replay of recorded quantities. The [sealed plan](PREREGISTRATION.json) fixes the selections and gate thresholds. The [seal record](evidence/seal.txt) logs the original seal, which predates both benchmark logs, and the release re-seal that followed the public identifier scrub. Local hashes establish file identity, without an independent trusted timestamp.

## Rerun the two benchmarks

The bundled [spectra.npy](spectra.npy) fixture makes the trials independent of checkpoint access. Use a fresh directory, with the same single-thread and CPU settings as above. The benchmark programs use exclusive creation. Run the two commands sequentially to avoid contaminating timings.

```bash
set -euo pipefail
work=$(mktemp -d)
"$PYTHON" -I -B benchmark_graph.py "$work"
"$PYTHON" -I -B benchmark_stream.py "$work"
for stem in stream prefit coefficients; do
    cmp "evidence/$stem.csv" "$work/$stem.csv"
done
cut -d, -f1-22,29 evidence/graph.csv > "$work/recorded.csv"
cut -d, -f1-22,29 "$work/graph.csv" > "$work/replayed.csv"
cmp "$work/recorded.csv" "$work/replayed.csv"
```

The two cut commands omit the median and five timing columns. Latency is machine- and load-dependent. Treat new timing results as new measurements. They do not overwrite the registered result. To regenerate only the descriptive means and the offline explorer, run `python3 -I -B summarize.py` in a working copy; it writes `evidence/layer_means.csv` and renders `explore.html` from the template.

To rebuild the optional input fixture, supply the local `model.safetensors` checkpoint file at the exact [checkpoint revision](https://huggingface.co/HuggingFaceTB/SmolLM2-360M/tree/f8027fd0eaeea54caa13c31d31b9fdc459c38b49) (for example the copy under your local Hugging Face cache). The [extraction receipt](evidence/extract.txt) pins both hashes. This command uses the temporary directory above.

```bash
checkpoint="/path/to/model.safetensors"
"$PYTHON" -I -B extract_spectra.py "$checkpoint" "$work/spectra.npy"
cmp spectra.npy "$work/spectra.npy"
```

## Files and limits

* The [Lean file](ObserverFlockOperators.lean) is **compiled and kernel-verified** with Lean v4.37.1, `import Init` only. The algebra uses signed integer identities with denominators cleared. Receipts: `lake build` exit 0, zero warnings; `leanchecker --fresh` exit 0.
* [stream.csv](evidence/stream.csv) has one row per layer, receiver and trial. [prefit.csv](evidence/prefit.csv) records raw metrics and state digests before calibration. [coefficients.csv](evidence/coefficients.csv) stores unit derotations, constrained, shuffled and blind pair coefficients at depth 32. [layer_means.csv](evidence/layer_means.csv) includes across-seed sample standard deviations.
* [graph.csv](evidence/graph.csv) records the settling round, possibly longer monitoring horizon, energy bound, operation counts and nanosecond repeats. The eight `edges_*.txt` files contain sorted undirected edges. The uniform dense graph is implicit in its size. [mean.csv](evidence/mean.csv) is the direct mean control.
* Raw weights and the externally managed session log are excluded. The manifest covers the package contents except itself.
