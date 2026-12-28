# Rebuilding the Lean exercises

Run these commands from `deliverable/`. The scripts resolve the study folders named in `miner/pins.json` (overridable with `LEAN_SFT_SNAPSHOT_ROOT`) and compare their files with pinned SHA-256 hashes. The tests also read the version 1 JSONL files for comparison. All writes go to the version 2 release, this directory or an external work directory.

The build uses Lean 4.37.1, Lake, leanchecker, an optional host resource guard (`LEAN_GUARD_BIN`) and Python 3.11 or later. It reads the saved census, rebuilds only the seven included packages and checks their axiom lists against the original results.

The last conversion uses the local Python environment with PyArrow, PyYAML and datasets on the CPU. The commands run offline and replace the version 2 files.

```bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 USE_TORCH=0
export LEAN_SFT_WORK="$(mktemp -d)"
python3 -I -B miner/verify.py
for phase in probe combine restore sample emit check; do
  python3 -I -B miner/build_init_lean_sft.py "$phase"
done
bash miner/test.sh
python3 -I -B miner/package.py > receipts/parquet.log
python3 -I -B miner/seal.py --prose-gate "$PROSE_GATE_BIN"
sha256sum -c SHA256SUMS
(cd "$HOME/hf-releases/init-lean-437-sft-v2" && sha256sum -c SHA256SUMS)
```

After both manifests pass, remove the temporary directory created by `mktemp`. To check the existing release without compiling, run the two checksum commands and `python3 -I -B tests/test_corpus.py`. Elapsed times in the receipts change on a rebuild. They have no effect on the exercise rows.

## Reading the evidence

When `LEAN_GUARD_BIN` is set, each Lean command runs under that guard with `--exec --pool lean --wait-seconds 600`; otherwise it runs directly.

Each study builds in its own directory. A temporary Lake workspace schedules the two matrix packages together for restoration. Each keeps its own imports and configuration. The miner checks the toolchain, source hashes, Lake configuration and imports. The library root must reach every proof module.

`receipts/build.json` records the build, fresh kernel replay and axiom checks. The miner replaces ROOT in `miner/Audit.lean` with each package root. The audit examines all constants in the library, including generated ones. It reports every dependency and rejects any local axiom or dependency outside `propext` and `Quot.sound`. A failure excludes the entire library.

`miner/Probe.lean` sends the parser's byte offsets and resolved references to Python. Offsets start at zero and exclude the right endpoint. Python returns candidate edits for that theorem. Each trial runs from the unmodified state just before the command. Only the original state advances. Eight table files have a single kernel decision each. The probe parses those after compilation.

`receipts/syntax.json` records each written theorem. A proof needs at least two steps or two resolved theorem references. Steps include tactics, cases, calculation steps and structure fields. The miner checks each name against the kernel audit. The declaration scan covers the pinned syntax, including inline simp attributes.

`receipts/repairs.json` records the first failing edit retained for each repair, its diagnostic and both file hashes. Earlier edits can succeed. The trial times in `receipts/probe_times.json` include those attempts. Where a rewrite makes a large kernel computation feasible, the miner can omit the final decision instead of the rewrite.

The miner filters repeated statements from later splits before creating exercises. For each group of command line trials, it prefers files with fewer kernel computations and then shorter contexts.

`receipts/restored.json` records a clean build of each package after reconstructing its files. Modules with no exercises retain their original bytes. The independent command line trials cover every study and each mutation class in each split where it occurs. Each negative run must return 1 and reproduce the diagnostic. Each positive run must return 0 without warnings.

`receipts/summary.json` counts the rows, tasks, statements and exclusions. The test suite checks study boundaries, file reconstruction, diagnostics and the version 1 exercises. It also changes fields deliberately to test rejection under all three Python modes.
