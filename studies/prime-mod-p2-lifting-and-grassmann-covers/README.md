# Prime-mod-p-squared lifting and Grassmannian covers

This study proves lower bounds on the extra terms needed to lift a binary
matrix-multiplication scheme to a modulus p-squared, for any prime p. It
formalizes the proofs in Lean 4 and supports them with exact computer search
over the Grassmannian of 2-dimensional subspaces.

## What the code does

For a base decomposition D, let β be its defect and J its first-order
lifting space modulo p. Define μ_i as the minimum mode-i flattening rank
of any tensor in the affine coset β + im J. Over F2 the sign of β does not
matter. An exclusion of every rank at most 1 in the coset gives μ_i ≥ 2;
a rank-2 tensor in the coset gives μ_i ≤ 2. Neither condition alone proves
equality. This is a flattening-rank bound, not an explicit integer lift.

The Lean package `PrimeModP2Lifting` proves the general conditional
obstructions for every prime p, including p = 2 and p = 3. The
`grassmann_dual_cover_*` theorems assume the dual-cover, annihilation and
defect-pairing conditions. In particular, `no_mod_p2_lift_of_dual_cover`
assumes a mode-1 dual cover of every span of at most two vectors and rules
out lifts with at most two extra integer rank-one terms. These hypotheses
are not instantiated in Lean for any of the seeds shipped here.

The C++ tool `grcover` searches for dual covers and candidate affine
witnesses, including an exact Grassmannian enumeration method using
GF(256) graph items and line items and a round-based search with leftover
enumeration. A successful complete dual cover would certify a lower bound;
no completed cover output is included here. The rank-1 dual spectrum probe
in `results/spectrum1.log` reports zero rank-1 duals in the 15 tested cells.
That observation is not an exclusion of rank-1 tensors from the affine
coset and does not alone establish μ_i ≥ 2.

The Python script `verify_witnesses.py` independently replays each shipped
witness over F2. It rebuilds the defect and tangent space and checks the
flattening rank and affine perturbation equation. It shares no code with
the C++ tool. It does not construct or recheck an R+2-term integer
mod-4 decomposition.

## Results

Seven witnesses in `results/` give μ_i ≤ 2 for four seed/mode cells:

| Seed | Mode | Rank-2 F2 witnesses |
|---|---:|---|
| f444 | 3 | `f444_mode3_witness.txt` |
| path47 | 2 | `path47_mode2_witness_132_8320.txt`, `path47_mode2_witness_768_183.txt` |
| atgl | 3 | `atgl_mode3_witness_8224_32779.txt` |
| c3 | 1 | `c3_mode1_witness_3590_57504.txt`, `c3_mode1_witness_3598_57512.txt`, `c3_mode1_witness_3654_57568.txt` |

The witness replay confirms rank exactly 2 for the displayed tensors, not
that the coset minimum equals 2. The other eleven cells have no upper-bound
witness in this package. No all-15-cell equality or integer-lift claim is
made. Related [#424](https://github.com/Foundation-0/math0/pull/424) studies
mod-4 integer checks separately; its evidence is not part of this package.

The f445 and optf445 seeds (4x4x5, rank 60) remain open here. The round-based cover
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
