# Findings for Problem 5.1

No spanning line-all-even set through size 32 was found. The unrestricted minimum stays open.

## Exact results

* **No subset of the 125 integer sites in [0,4]³ is spanning and line-all-even, at any size.** This also covers invertible affine images of the grid.
* The original box admits exactly **two spanning sets at any size** with independently chosen nonempty caps. Both are the 34-point control up to reflection. All 16,769,025 ordered pairs of nonempty masks were tested directly.
* For cap arrays of 5 by 4 or 6 by 3 sites and heights 0, 1, h with any integer h ≥ 3, there is no spanning example, even with arbitrary finite real middle layers.
* At equal spacing the same cap arrays give minimum 34 under the middle-layer conditions in the [report](ANTI_PRIOR_SUB34_REPORT.md). If the ordered-difference parities differ, the exclusion through 34 allows arbitrary finite real middle layers.
* In real space, central symmetry outside a plane through the center obstructs line-all-evenness whenever there are points outside that plane. This has no grid or size restriction.

## Further searches

* All 850,295 orbit-union tests failed. The libraries include tetrahedral, octahedral and icosahedral actions with exact golden-ratio arithmetic.
* The fixed-seed repair search scored 101,309,692 moves across cubes, FCC, BCC, hexagonal and gapped grids, including 561 starts obtained by deleting two points from the control.
* [near12.txt](near12.txt) fails three directions and is retained as a negative control.

These are restricted exclusions, structural proofs and heuristic experiments. No new unrestricted numerical lower bound or Lean proof is claimed. [Replay instructions](README.md)
