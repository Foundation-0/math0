# Conway-99 mod-7 distance, rook grids and Fuglede at order 144

Two exact obstruction calculations around the Conway 99-graph problem and
the Fuglede spectral-tiling conjecture for the cyclic group of order 144.

The graph part assumes a strongly regular graph with parameters
(99, 14, 1, 4) and proves: the minimum distance of the shifted adjacency
code over the field with seven elements lies between 14 and 15; any
nine-vertex subgraph has at most 18 edges with equality exactly for the
rook graph; a rooted patch forces the fourth side of a grid; at most 15
grids pass through any point with the exact count 14 excluded; and at
most 120 grids exist in total.

The cyclic part proves that for every nonempty subset of the integers
modulo 144, spectrality is equivalent to tiling, via an exhaustive check
of all 16,384 zero masks with exact linear-programming certificates.
All non-CM candidates are eliminated, leaving zero survivors.

## Files

- `MANUSCRIPT.md` gives the full proofs and the scope of each result.

- `verify_conway99_fuglede.py` checks every finite case with Python
  standard-library integer arithmetic. It runs in about a minute and
  needs no input files, network calls, external solvers or numerical
  tolerances. A single run passes 2,233,720 explicit checks.

- `SHA256SUMS.txt` lists the SHA-256 hashes of the three files above.

## Verification

```
python3 -I -B verify_conway99_fuglede.py
```

Exit status 0, empty standard error. The standard output is byte-identical
across runs and hashes to
`a8a5766d5caacf62bfc7ce2fd289635c3f74b1b9024cd60a0cdbef95d80184e1`.
