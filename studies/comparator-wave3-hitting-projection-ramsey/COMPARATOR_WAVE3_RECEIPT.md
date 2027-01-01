# Verification receipt

Three complete mathematical proofs with Lean 4 blueprints tagged `uncompiled_source`. No kernel check was run.
The index covers 679 named declarations across 497 eligible modules from `openai/math`.

- `FormulaHitting.lean:57-62` follows from the order bound \(h\le ns^2\) and the exceptional leaf calculation.
- `ProjectionVolume.lean:45-55` has exact ratio \(22355476/22020096>1\).
- `EuclideanRamseySpherical.lean:19-22` follows from a dimension-independent coloring with \((2s+1)^s\) colors for nonempty nonspherical tuples.

Both independent implementations passed `-I -B`, `-I -O -B` and `-I -B -W error`. Each produced identical bytes across modes, 0 B stderr and `PYCACHE=0`.
Primary stdout was 614 B with SHA-256 `f675ba5fff0f396b7998ec67cdeb9eef96f4aad6923595dd361f53147ea81b4e`.
Independent stdout was 430 B with SHA-256 `50dff38151edcb052988f319f493e3c301bf9c78985ff24461e719a0231530b5`.

The final scripts rejected 12 primary and 9 independent in-memory mutations. The T1-T4 review found no open proof gap.
Run `sha256sum -c SHA256SUMS.txt` from this directory to check the seven deliverables. Source files remain unchanged.
