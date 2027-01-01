# Replaying the exact checks

Start with [Findings](FINDINGS.md) and the [full report](NEW_MATH_BEDROCK_REPORT.md). Run all commands from this directory. The package is offline. The scripts use sequential CPU computations, and Lean uses two worker threads.

## Integrity and exact oracle

Use Bash, Python 3.10 or newer with the standard library, and GNU coreutils.

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=2
set -euo pipefail
sha256sum -c SHA256SUMS
./check.sh | cmp - python_replay.txt
```

The wrapper compares each stdout byte against [receipt.json](receipt.json), checks for empty stderr and prints the three digests. To inspect the output directly run any of the following.

```sh
python3 -I -B verify_bedrock.py
python3 -I -O -B verify_bedrock.py
python3 -I -B -W error verify_bedrock.py
```

The oracle recomputes the independent cap screen, every compatible middle fiber, terminal cube checks, minimum test sets, automorphisms, chart tests, sign words and operator checks. It uses the exported final cube candidates for spans three and four. Rebuilding the earlier cube search requires the census command below. The receipt counts explicit checks, including expected rejections. It contains no elapsed times or host names.

## Lean kernel

Install the Elan toolchain `leanprover/lean4:v4.37.1`, with `lean` on PATH and the Elan `leanchecker` proxy in `$HOME/.local/bin`. The file imports only `Init`.

```sh
set -euo pipefail
./replay_lean.sh 2>&1 | cmp - lean_replay.txt
```

The wrapper builds an object in a temporary directory, treats warnings as errors, audits the printed dependencies of every named theorem and executes `"$HOME/.local/bin/leanchecker" --fresh -v NewMathBedrock`. The successful [transcript](lean_replay.txt) includes the compiler commit. Only standard Lean dependencies are allowed. Section 5 of the report distinguishes these theorems from written arguments and imported mathematical results.

## Full finite geometry replay

Use a C++20 GCC toolchain with libstdc++ on an x86 CPU supporting POPCNT. The full sequential search needs several minutes and several hundred MB. It uses temporary binaries. The local copies of `census/box.cpp`, `census/layers.cpp` and `census/control34.txt` come from [Math0 #374](https://github.com/Foundation-0/math0/pull/374), pinned at `9b5fa6fe327cac76ad271c146eab0a3f9ab074a3`, directory `studies/problem51-anti-prior-obstructions/`. The control file is byte-identical (Git blob `51a66da8e535b45ea4d074d7a47d8025d58e003b`); the programs are instrumented copies exporting consistent cap masks and final cube layers. They are retained for standalone replay, not a second discovery. The 34-point source and copied-cap bound are also reported in [#375](https://github.com/Foundation-0/math0/pull/375); the trace and affine-sign inputs come from [#373](https://github.com/Foundation-0/math0/pull/373). This PR should follow those source studies.

```sh
./census/replay.sh
sha256sum -c SHA256SUMS
```

The script compares regenerated outputs to every saved census result. In `pairs.txt` each row gives the two 12-bit masks and the number of middle masks. In `last3.txt` and `last4.txt` each row is a list of 25-bit layer masks from bottom to top. All sites use row-major bit order with the first coordinate changing fastest. The 34 input points are in `census/control34.txt`. The two witnesses appear in `census/fixed.txt`.

To rebuild the manifest after an intentional change, run the following only after checking and regenerating affected receipts.

```sh
find . -type f ! -name SHA256SUMS -print0 | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
sha256sum -c SHA256SUMS
```
