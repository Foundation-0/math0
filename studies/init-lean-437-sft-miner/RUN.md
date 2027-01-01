# Rebuilding the Lean exercises

Run from this directory. The two sealed source libraries are vendored under `corpus/` with their SHA-256 manifests. The miner checks the manifest digests and the hashes of the selected library sources and build settings before reading the proofs. No network access is needed.

Use the system Python for the miner and tests. The last conversion step needs PyArrow and huggingface_hub. It writes to the staging directory `HF_SFT_OUT` (default `~/hf-releases/init-lean-437-sft-v1`) and replaces its dataset files. It never publishes.

## Dataset

The mined rows are published as [ahrazzle/init-lean-437-sft-v1](https://huggingface.co/datasets/ahrazzle/init-lean-437-sft-v1) at revision `5f2ccdb97ab79d126e642d3e75a18f6ac0b9f848`.

```bash
set -eu
export HF_HUB_OFFLINE=1
mkdir -p work
export TMPDIR="$(cd work && pwd)"
for phase in verify audit inspect repair sample emit check; do
  python3 -I -B miner/build_init_lean_sft.py "$phase"
done
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags tests/test_corpus.py
  python3 $flags miner/build_init_lean_sft.py check
done
python3 -I -B miner/package.py
python3 -I -B miner/seal.py
```

Set `HOST_RESOURCE_GUARD` to wrap Lean runs in a resource guard script. Set `VERIFY_APROS_GATE` to the apros gate script path before running `miner/seal.py`.

For a replay of the staged rows without running Lean again, run the tests and the check phase. Verify both checksum lists first. A full rebuild refreshes the timing receipts. The miner emits the rows in module, source and task order. Elapsed times have no effect on them.

## Evidence

* `receipts/build.json` records module hashes, line counts, imports, return codes and package replays. Each compile used Lean directly in dependency order with warnings as errors. The top level module imports the entire library. Fresh replay checks that closure. Queue time is included in the wall measurements.

* `miner/Audit.lean` imports the two library roots in a separate tool. It rejects declared axioms and calls Lean's axiom collector on every constant from either package. `receipts/axioms.json` includes generated constants. The tooling imports Lean. The proof files only use Init and their own study.

* `receipts/syntax.json` records each written theorem, declaration and proof offsets, tactic and structure field spans and resolved references. All offsets count UTF-8 bytes and the right endpoints are exclusive. Lean parses equation proofs directly. Their completions start at the first vertical bar. The table modules have one kernel decision apiece and only need parsing after compilation.

* `miner/Probe.lean` runs Lean's command parser and elaborator with asynchronous elaboration disabled. Each trial starts from the unmodified state preceding the command. Only the original state advances to the next command. A trial must produce an error with a file location. The miner discards successful changes and retries the next candidate. It compiles each restored module in full.

* `receipts/repairs.json` binds the changed interval and replacement to the compiler errors and both file hashes. `receipts/probe_times.json` measures the command in nanoseconds, excluding imports and queue time. `receipts/cli_samples.json` checks whole files again through the command line for each split and mutation class observed together.

* `receipts/summary.json` gives the census and gates. The tests also damage completions, contexts, axiom sets, IDs and split assignments. They check that the validation code rejects each change with optimisation enabled.

The parser targets the pinned syntax. Both packages write their theorems at column zero and use no lemma alias. A new package needs its own licence check, import audit and agreement between the source census, the parser and the kernel declarations. These receipts cannot validate arbitrary Lean projects.

## Source selection

The Foundation-0/math0 reference was `f19431067fd71efa4540faccb4a250ad9f1cebfe`. Its Apache-2.0 licence is included here. The LubellRigidity module hashes match the manifest in revision `f8dc5e401f850b96ea20ad095d327e1253dafb0a`, from study PR #439.

Eim1Cert is the owner's contribution for that repository, from study PR #442 at `81d87427ad5e90657ff5e62c84e867b4bb136433`. Both libraries have sealed SHA-256 manifests vendored under `corpus/`.

The Foundation-0/definition main snapshot `f728fe894dcc91e6f1e0231e0e358f175f5931fd` pins 4.36.0. The other six pinned math0 candidates use Std or tactics and imports outside the conservative selection for this run.

They did not enter the census. The census covers the selected library roots and excludes audit scripts.

The five tasks follow the method described in [Riemann-8K](https://arxiv.org/abs/2612.32252). No implementation or dataset from that project was used.
