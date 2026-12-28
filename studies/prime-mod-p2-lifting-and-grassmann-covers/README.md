# Prime-mod-p-squared lifting and Grassmannian covers

This study proves lower bounds on the extra terms needed to lift a binary
matrix-multiplication scheme to a modulus p-squared, for any prime p. It
formalizes the proofs in Lean 4 and supports them with exact computer search
over the Grassmannian of 2-dimensional subspaces.

## What the code does

The Lean package `PrimeModP2Lifting` proves that if a rank-R binary scheme
D agrees with the matrix multiplication tensor T modulo a prime p, then any
lift of D to a rank decomposition modulo p-squared needs at least mu extra
rank-one terms, where mu is the flattening rank of the defect tensor over the
coset of the tangent space. The proof works for every prime p, with p = 2 and
p = 3 as special cases.

The C++ tool `grcover` searches for 2-dimensional subspaces that certify
mu = 2 for a given scheme and mode. It uses an exact cover of the Grassmannian
Gr(2, 16) built from GF(256) graph items and line items, plus a round-based
random cover with exact leftover enumeration.

The Python script `verify_witnesses.py` independently replays every witness
file. It parses the seed tensors from scratch, rebuilds the defect and the
tangent space with its own Gaussian elimination, and checks that each witness
has flattening rank at most 2 and satisfies the affine perturbation equation.
It shares no code with the C++ tool.

## Results

All 15 cells of the 4x4x4 scheme table resolve to mu = 2. Four cells that were
previously open (f444 mode 3, path47 mode 2, atgl mode 3, c3 mode 1) each have
an explicit weight-2 witness in `results/`. The rank-1 dual spectrum probe
finds zero rank-1 dual tensors for every scheme and mode, which means the
mu = 2 witnesses must come from weight-2 perturbations rather than weight-1.

The f445 and optf445 seeds (4x4x5, rank 60) remain open. The round-based cover
was started for f445 mode 1 but did not finish within the time budget.

## Layout

- `lean/`: Lean 4.37.1 package, Init-only, no Mathlib, no sorry
- `src/grcover.cpp`: C++20 search tool
- `src/verify_witnesses.py`: independent Python witness replayer
- `src/run_w2scan.sh`: weight-2 scan driver script
- `data/seeds/`: input tensor files with license notices
- `results/`: witness files, spectrum log, replay output
- `reproduce.sh`: rebuilds and reruns everything

## Verification

Run `./reproduce.sh` to rebuild the Lean package, compile the C++ tool, replay
all witnesses, and rerun the spectrum probe and weight-2 scan. The Lean build
uses `lake build --wfail` and reports axiom dependencies for every headline
theorem. All theorems depend only on `propext`, `Classical.choice`, and
`Quot.sound`.
