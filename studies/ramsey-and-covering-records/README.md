# A 35-vertex colouring gives R(C₄, C₄, C₄, K₄) ≥ 36

This package gives a four-colouring of the edges of the complete graph on 35 vertices.
It raises the lower bound from 34 to 36 in [Small Ramsey Numbers, revision 18, §6.3.3(a), p. 64](https://www.cs.rit.edu/~spr/ElJC/sur.pdf#page=64).
The published upper bound is 48. The exact value remains open.

The first three colours each avoid a cycle of length four. The fourth avoids a complete graph on four vertices. A cycle counts even when its diagonals have the same colour.

## Reproduce the proof

Run `./verify.sh` from this directory. The script needs Bash, a C++17 compiler with 128-bit integer support, Python 3.10 or later, SHA-256 utilities and Lean 4.37.1. It expects the replay executable at `$HOME/.local/bin/leanchecker`. All builds run in a temporary directory. The checks use only local files once the toolchain is installed.

The script checks the manifest, reruns the successful search, compares the matrix byte for byte and verifies it independently. It also tests two changes to one edge. The final step builds the proof with warnings treated as errors, checks its axiom reports and replays the module in a fresh environment.

## Inspect the result

- [colouring.txt](colouring.txt) is the symmetric matrix, indexed from 0 to 34. The diagonal is `-`. Digits 0, 1, 2 and 3 denote red, green, blue and black.
- [Quadrilateral.lean](Quadrilateral.lean) proves `Quadrilateral.ramsey_lower_bound`. Every order forcing a forbidden copy is at least 36.

- [FINDINGS.md](FINDINGS.md) gives the source comparison and a limit on extending this particular colouring.
- [REPORT.md](REPORT.md) describes the construction, the checks and the link between the matrix and the proof.
