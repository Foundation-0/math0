# Paper 7 and adaptive edge erasure

This audit checks whether Paper 7 can use an edge set chosen after observing marginal costs. Readers can trace the argument in the original TeX and reproduce the finite calculations offline.

**RESOLVED_IN_TEXT.** The same rank estimate holds for every selection. Lines 2454–2456 state uniformity. Lines 2972–2997 and 3287–3294 explain why the constant does not grow with the number of edges.

The five-element example tests whether three hidden directions are independent. Changing the label from a square to a linear function makes them dependent. The paper's squared score is a separate operation. The report gives sharp conditions for both tests.

## Evidence

- [Findings](FINDINGS.md) summarizes the result.
- [Report](PAPER7_ADAPTIVE_ERASURE_REPORT.md) proves the bound and tests a weaker hypothesis.
- [TeX excerpts](source_lines.txt) preserve original line numbers. The [reference table](references.tsv) locates each cited label.
- [Exact results](receipt.json), [verification log](checks.txt) and [Lean replay](lean_replay.txt) record the checks.

The finite examples and Lean proofs cover the algebra used in this audit. The arithmetic construction of the diagram and the full conjecture remain outside their scope.

## Reproduce locally

Run these commands from this directory with Python 3.10 or later and Bash. The arithmetic checks use only the standard library.

```sh
./check.sh
sha256sum -c SHA256SUMS
```

The script compares the output of `verify_paper7_seam.py` with the receipt under three interpreter settings. It runs `independent_check.py` under each setting and tests rejection of a damaged receipt. Supplying the original TeX file also checks every extracted line and regenerates the reference table in a temporary directory.

```sh
./check.sh "$PAPER_TEX"
```

For the optional Lean replay, set `LEAN_PROJECT` to an existing Lake project with the Lean 4.34.1 toolchain and built Mathlib packages. The script uses the installed Lean checker, writes temporary build files and makes no downloads.

```sh
./replay_lean.sh "$LEAN_PROJECT"
```
