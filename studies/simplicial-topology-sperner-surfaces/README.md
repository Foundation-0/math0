# Simplicial topology: homology, Sperner's lemma, surfaces and planar graphs

This package proves basic facts about shapes built from points, edges, triangles and tetrahedra in Lean 4. It uses only the Lean core library, with no other packages.

A separate Python program recomputes the small cases from the definitions. It uses integers only.

## What is proved

A complex here is a finite list of such pieces, closed under taking faces. The Betti numbers count its connected parts, its independent loops and its cavities.

| Statement | Scope | Lean name |
|---|---|---|
| The boundary of a boundary is zero | all complexes, every commutative ring | `bd1_bd2`, `bd2_bd3` |
| Euler's formula `f0 - f1 + f2 - f3 = b0 - b1 + b2 - b3` | all complexes, every field | `Complex.euler_poincare` |
| Cutting an edge, splitting a triangle and flipping an edge keep the Euler number | all complexes without tetrahedra | `Complex.subdivideEdge_chi`, `Complex.stellar_chi`, `Complex.flip_chi` |
| Sperner's lemma: the number of triangles with all three colours is odd | all triangulated regions with three sides | `sperner_2d` |
| A subdivided triangle cannot be mapped onto its boundary with each side kept | the same regions | `no_retraction` |
| A discrete fixed-point theorem | grids of every size | `discrete_brouwer`, `approximate_brouwer` |
| Betti numbers of a connected closed surface from the Euler number and orientability | all such surfaces, every field | `ClosedSurface.betti_orientable`, `ClosedSurface.betti_nonorientable` |
| The torsion of the first homology group is `Z/2` or zero | all such surfaces | `ClosedSurface.torsion_exact`, `ClosedSurface.torsion_free` |
| Torus and Klein bottle agree modulo 2 and differ over the integers | explicit triangulations | `torus_klein_same_mod_two`, `torus_klein_separated` |
| `E ≤ 3V - 6`, and `E ≤ 2V - 4` without triangles | all planar graphs with at least 3 vertices | `Graph.Planar.edges_le` |
| `K5` and `K3,3` are not planar, but lose this when one edge goes | the two graphs | `K5_not_planar`, `K33_not_planar`, `kuratowski_critical` |
| Every planar graph has a vertex of degree at most 5 and a colouring with 6 colours | all planar graphs | `Graph.Planar.six_colorable` |

All names live in the namespace `SimplicialTopology`. `FINDINGS.md` has the exact statements, the definition of *planar* that is used, and the limits.

## Certificates

A certificate is a small table of integers that makes a claim about one complex, surface or graph. There are six kinds. The checker accepts a certificate or names one of 44 faults. The theorem `check_sound` turns every accepted certificate into a true statement.

The checker exists twice, in Lean and in Python. They were compared on 138 stored certificates and 1200 random corruptions. Every verdict and every fault code agrees, and the Lean kernel checks this in the theorem `parity`.

## Reproduce

You need the Lean version named in `lean/lean-toolchain` and Python 3.10 or later.

```sh
cd lean
lake build --wfail
lake env leanchecker --fresh -v SimplicialTopology
lake env lean PrintAxioms.lean | diff - ../data/lean_axioms_receipt.txt
lake env lean PrintVerdicts.lean | diff - ../data/lean_verdicts.txt
cd ..
python3 -I -B src/verify.py | diff - data/verifier_receipt.txt
sha256sum -c SHA256SUMS
```

On a desktop machine the build takes about half a minute, `leanchecker` under two minutes, and the Python program under one second.

## Files

| Path | Content |
|---|---|
| `lean/SimplicialTopology/LinearAlgebra.lean` | finite sums, dimension of quotients, rank and nullity |
| `lean/SimplicialTopology/ChainComplex.lean` | complexes, boundary maps, Euler's formula |
| `lean/SimplicialTopology/Moves.lean` | subdivisions and flips on actual complexes |
| `lean/SimplicialTopology/Counting.lean` | counting edges and triangles in two ways |
| `lean/SimplicialTopology/SpernerBrouwer.lean`, `Grid.lean` | Sperner's lemma, retractions, fixed points |
| `lean/SimplicialTopology/SurfaceTheory.lean` | theorems about all closed surfaces |
| `lean/SimplicialTopology/SurfaceChecks.lean`, `Surfaces.lean` | sphere, torus, projective plane, Klein bottle |
| `lean/SimplicialTopology/Planarity.lean` | graphs, planar bounds, colourings |
| `lean/SimplicialTopology/RankCertificate.lean`, `Checker.lean`, `Soundness.lean`, `Certificates.lean` | the checker, and the proof that it is sound |
| `lean/SimplicialTopology/StoredData.lean`, `StoredParity*.lean`, `MutantData*.lean` | the 1338 compared rows, written by `src/generate.py` |
| `src/verify.py`, `data/verifier_receipt.txt` | the Python verifier and its output |
| `src/generate.py` | builds the certificates, the corruptions and the Lean data files |
| `data/certificates.json`, `data/mutation_parity.json`, `data/lean_verdicts.txt` | certificates, corruptions, verdicts printed by Lean |
| `lean/PrintAxioms.lean`, `data/lean_axioms_receipt.txt` | axioms used by each of the 624 public theorems |
