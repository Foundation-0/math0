# Zarankiewicz numbers below the design threshold

This package gives proofs and checkable matrices for researchers testing Sadhu's Conjecture 9.1. A column is a set of rows. No set of s rows may occur in more than λ columns. The largest possible number of ones is z(m,n;s,λ+1).

[Findings](FINDINGS.md) lists the results and the one open grid point. [Report](REPORT.md) gives the proofs, including a matching asymptotic construction that uses a published decomposition theorem. The matrix bounds in Lean 4.37.1 use only Init and the local modules.

## Reproduce the checks

Run these commands in a copy of this directory. The build creates a local cache. The two Python programs use only the standard library. They count incidences in opposite directions and reject altered inputs.

```bash
set -eu
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
export LEAN_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1
sha256sum -c SHA256SUMS
for program in verify/subsets.py verify/intersections.py
do
  python3 -I -B "$program"
  python3 -I -O -B "$program"
  python3 -I -B -W error "$program"
done
g++ -std=c++20 -O3 -DREPLAY search/pack.cpp -o replay
./replay < data/bases.txt
cd lean
lake build --wfail
lake env "$HOME/.local/bin/leanchecker" --fresh Defect
```

The checker command replays all imported declarations in a fresh environment. Successful replay can be silent.

## Read the evidence

| File under lean | Content |
|---|---|
| Defect/Core.lean | Column model, counting, rounding, general ten-row upper bound |
| Defect/Blocks.lean and Defect/Design.lean | Explicit masks, matrix checks and exact subset multiplicities |
| Defect/Split.lean and Defect/Early.lean | Bounds after splitting the rows around a large column |
| Defect/Ten.lean | Two-parameter equality and endpoint classification |
| Defect/Second.lean | Exclusion at the preceding residue and exact 311-one family |
| Defect/Growth.lean | Largest eligible c, strict defect inequality and quadratic lower bound |
| Defect/Witt.lean | Four bounds from the Witt design |
| Defect.lean | Initial case, ten-point failures, numerical growth corollaries |

The nth bit of a mask indicates row n, starting with bit zero. Repetitions denote separate columns. The single-line files in data contain decimal masks. Each line in bases.txt or lower.txt begins with λ and q, where c = 3q + 2. The rest of the line gives the columns.

The 23 bases generate 202 equalities by appending copies of quad.txt and pent.txt. The remaining 14 rows have individual witnesses in lower.txt. The status in grid.tsv refers to the prediction. A failure can have a known exact value. The two numeric bounds refer to z.

The search uses an optional SCIP 10 shared library. The default build of pack.cpp models integer multiplicities of orbits of columns under row permutations. Link it with the installed library. Its arguments are the first group index, exclusive end and time per model in seconds. Supply known cases on standard input or use an empty stream.

Search runs can differ with time limits. The program checks every solution with integer arithmetic. Neither a timeout nor an infeasible restricted model supplies an upper bound. The REPLAY build needs no solver. The Python checks also cover the lower bounds found by searching smaller target scores.
