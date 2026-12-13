# Exact certificates for Forman discrete Morse theory

Two gradient paths on a circle contribute opposite signs. On the real
projective plane two paths contribute the **same** sign, giving a boundary
coefficient of $-2$. On the dunce hat three paths add up to $1$. Reversing
a single path creates a cycle in all three examples, even when the
coefficient is a unit.

The [certificates](certificates/) record the paths, their signs and the
cycle produced by each attempted reversal. They also give integral chain
maps and a homotopy, so the reduction to critical simplices can be checked
on every basis element. All proofs use integers and exact fractions.

## Triangulations

Each row links to a complete field certificate. The columns give the face
counts, Betti numbers over two fields and numbers of critical simplices,
starting in dimension zero.

| Space | Faces | Rational Betti | Betti modulo two | Critical |
| --- | --- | --- | --- | --- |
| [Circle](certificates/circle.json) | 3, 3 | 1, 1 | 1, 1 | 1, 1 |
| [Sphere](certificates/sphere.json) | 4, 6, 4 | 1, 0, 1 | 1, 0, 1 | 1, 0, 1 |
| [Torus](certificates/torus.json) | 9, 27, 18 | 1, 2, 1 | 1, 2, 1 | 1, 2, 1 |
| [Real projective plane](certificates/projective.json) | 6, 15, 10 | 1, 0, 0 | 1, 1, 1 | 1, 1, 1 |
| [Klein bottle](certificates/klein.json) | 9, 27, 18 | 1, 1, 0 | 1, 2, 1 | 1, 2, 1 |
| [Dunce hat](certificates/dunce.json) | 13, 39, 27 | 1, 0, 0 | 1, 0, 0 | 1, 1, 1 |
| [Two-triangle disc](certificates/ball.json) | 4, 5, 2 | 1, 0, 0 | 1, 0, 0 | 3, 3, 1 |

On the disc, [three successive cancellations](certificates/cancellations.json)
take the critical counts from $(3,3,1)$ through $(3,2,0)$ and $(2,1,0)$
to $(1,0,0)$. The first two paths pass through a matched pair. The last
uses a direct incidence.

The projective plane has $H_1$ equal to the cyclic group of order two.
Reducing the integral maps modulo two shows why **every** simplicial
gradient on this space needs at least one critical edge and one critical
triangle, despite the vanishing rational Betti numbers in those dimensions.

## What the checks establish

The [proofs](PROOFS.md) cover the boundary and Euler identities, the
acyclic matching criterion, integral reduction, both Morse inequalities
and unique-path cancellation. The [geometric constructions](GEOMETRY.md)
explain the identifications used to build the spaces.

The [exhaustive census](certificates/census.json) covers all 126 labelled
complexes on one to four vertices. Of 46,781 locally disjoint matchings,
41,025 are gradients and 5,756 contain a cycle. Every gradient passes the
chain homotopy and signed boundary checks. All 207,024 unique reversals
preserve acyclicity. The 32,706 endpoint pairs with competing paths give
65,412 cyclic reversals.

Two further counterexamples isolate different errors. A [square loop](certificates/cyclic.json)
has a disjoint matching with no critical cells and non-zero homology.
On a [filled triangle](certificates/binary32.json), binary32 elimination
loses a pivot and predicts Betti numbers $(2,1,0)$. This violates the
weak Morse bounds while preserving the Euler characteristic. Exact
rounding of rational numbers reproduces the error.

## Reproduce the checks

Follow the [build instructions](BUILD.md) for the full check or the portable
exact verifier. The full run requires AVX2 and AVX-512F. It regenerates
the 14 certificate files and their [checksums](SHA256SUMS), runs the
mutation tests and checks the native code under both sanitisers.

The native kernels check boundary composition, matching disjointness and
individual path steps. They cover up to 13 vertices and dimension three.
Each backend checks 8,249,557 rows against independent expectations,
including the ten certified fields and 4,096 further complexes. The
benchmark reports seven-trial median CPU times for each kernel.

No fitted parameters or downloaded data are needed. `WEIGHTS=0`.

Released under the [Apache Licence 2.0](LICENSE).
