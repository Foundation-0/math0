# Three-term progression bound C < 2.50325689500, R4 worm obstruction and prime-power annihilators

This study gives a computer-assisted proof that the limsup constant C for
sets avoiding nonconstant three-term progressions satisfies
C < 2.50325689500, by changing one mark in a two-sheet torus recursion.

It also proves an exact area obstruction for a refined three-segment unit
arc in the homothety class of de Winter's R4 polygon, with a unique minimal
set of four sides, and exact sharp annihilator formulae for cyclic
difference operators at prime-power period and at every period.

## Files

- `MANUSCRIPT.md` gives the full proofs and the scope of each claim.

- `chart_ordinates.txt` holds the witness ordinates used by the
  integration replay.

- `verify_collab_extremal.py` independently checks the standalone exact
  claims with exact rational arithmetic.

- `verify_collab_cw.py` replays the Collatz–Wielandt inequalities from the
  witness data only, with all operators re-derived from the prose.

- `prover_chart.py` checks the chart range inequalities and the
  higher-degree replacement margins.

- `prover_worm.py` derives the worm point cloud, the minimal scale and the
  four-side certificate.

- `prover_norm.py` checks the forward and reverse prime-power examples.

- `SHA256SUMS.txt` hashes every other file in this directory.

## Run the checks

```sh
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_collab_extremal.py
python3 -I -B verify_collab_cw.py
python3 -I -B prover_chart.py
python3 -I -B prover_worm.py
python3 -I -B prover_norm.py
sha256sum -c SHA256SUMS.txt
```

Each script uses only the Python standard library, passes with exit status
0 and empty stderr, and writes no bytecode cache.
