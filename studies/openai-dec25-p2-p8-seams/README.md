# Replaying the triangle and sign checks

Read [Findings](FINDINGS.md) for the two verdicts and the [report](PAPER2_PAPER8_SEAMS_REPORT.md) for the proofs. The P2 theorem uses the supplied frame, spectral and interpolation results. The P8 calculation characterizes the remaining congruence without assuming it for the arithmetic generators.

## Quick verification

Run in this directory under Bash with Python 3.10 or later and GNU Coreutils. All arithmetic checks are local and CPU-only.

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS
./check.sh
```

[check.sh](check.sh) compares stdout with the sealed [receipt](receipt.json) for each of the following invocations and requires empty stderr and exit zero.

```sh
python3 -I -B verify_p2_p8_seams.py
python3 -I -O -B verify_p2_p8_seams.py
python3 -I -B -W error verify_p2_p8_seams.py
```

The verifier needs the bundled [source record](source_lines.txt) for its digest check. The wrapper also reconstructs the record from both full TeX files if `../../raw_t0/dec25_tex` exists. To force this comparison from another location, pass the directory containing the two original files as the only argument to `./check.sh`. A standalone command to check source extraction is

```sh
set -o pipefail
python3 -I -B extract.py ../../raw_t0/dec25_tex | cmp - source_lines.txt
```

[extract.py](extract.py) checks both original SHA-256 digests, counts lines, indexes search hits throughout the files and copies inclusive ranges as raw bytes without line-number prefixes. Each header gives the number of the first following line. The saved [Python replay](python_replay.txt) includes the full-source check.

## Kernel replay

The [Lean source](Paper2Paper8Seams.lean) uses Lean 4.37.1 and only `Init`. The wrapper expects the installed Elan toolchain `leanprover/lean4:v4.37.1`, `lean` on PATH and `$HOME/.local/bin/leanchecker`. It uses a temporary object directory, treats warnings as errors, checks all printed dependencies and invokes `leanchecker --fresh -v Paper2Paper8Seams`.

```sh
set -o pipefail
./replay_lean.sh 2>&1 | cmp - lean_replay.txt
sha256sum -c SHA256SUMS
```

[lean_replay.txt](lean_replay.txt) records the toolchain commit, 24 checked declarations and successful replay. The scope of the machine proofs and finite models is specified in report §6. The [manifest](SHA256SUMS) covers every other file in this directory.
