# Findings

## Complexes and homology

A complex lists its vertices, edges, triangles and tetrahedra as increasing tuples of numbers. No tuple is repeated, and every face of a listed piece is listed too.

- `bd1_bd2` and `bd2_bd3`: two boundary maps in a row give zero, with signs, over every commutative ring. The integers and the field with two elements are special cases.

- `cast_bd1`, `cast_bd2`, `cast_bd3`: reducing the coefficients modulo 2 commutes with the boundary maps.

- `rank_nullity`: the dimensions of kernel and image add up to the dimension of the source, over every field.

- `Complex.euler_poincare`: the alternating sum of the face numbers equals the alternating sum of the Betti numbers, over every field. `CellComplex.euler_poincare` states the same in every dimension.

A Betti number is the dimension of cycles modulo boundaries. `HasDim.unique` shows that this dimension does not depend on the chosen basis.

### Moves

The three moves build a new complex and prove that it is one. The face numbers of the result are theorems about the new object.

| Move | Change of vertices, edges, triangles |
|---|---|
| cut an edge that lies in `k` triangles | `+1, +1+k, +k` |
| join a new vertex to the corners of a triangle | `+1, +3, +2` |
| flip the diagonal of two triangles | `0, 0, 0` |

A flip needs a new diagonal that is not yet an edge. All three keep the Euler number.

## Sperner's lemma

A *region* is a complex of triangles whose boundary edges form three paths between three corners. A boundary edge lies in one triangle, every other edge in two. Triangulated disks are regions, and the lemma holds for all regions.

A *door* is an edge with the colours 0 and 1.

- `sperner_1d`: a walk of any length from colour 0 to colour 1 changes colour an odd number of times.

- `Complex.door_double_count`: the doors of all triangles together equal the doors among the edges, each counted once per triangle that contains it.

- `Complex.rainbow_parity`: for every colouring, the number of triangles with three colours has the parity of the number of boundary doors.

- `sperner_2d`: if each side uses only the two colours of its corners, this number is odd. The corners then have their own colours, so this is not an extra condition.

- `no_retraction`: no simplicial map from a region to the hollow triangle sends each side to its edge.

### Fixed points on the grid

`gridRegion N` is the triangle cut into `N^2` small triangles, for every `N`. Let `f` send its points to points of a grid `D` times finer.

- `discrete_brouwer`: either `f` has a fixed point, or there is a small triangle such that `f` lowers coordinate `k` at its corner number `k`, for `k = 0, 1, 2`.

- `approximate_brouwer`: if `f` changes by at most `L` between neighbours, some point has every coordinate raised by less than `L + D`.

- `brouwer_simplicial`: a map of the grid to itself that keeps neighbours together moves some point by at most one step up in each coordinate.

## Closed surfaces

A closed surface is a complex of triangles in which every edge lies in exactly two triangles. It is orientable when signs on the triangles cancel along every edge.

- `ClosedSurface.three_f2`: three times the number of triangles is twice the number of edges.

- `ClosedSurface.fundamental_class_F2`: the sum of all triangles is a cycle modulo 2, on every closed surface.

- `ClosedSurface.orientable_iff`: a connected closed surface is orientable exactly when it has a nonzero integer 2-cycle.

The next table gives the homology of every connected closed surface with Euler number `χ`. It is proved for all of them at once.

| | Orientable | Not orientable |
|---|---|---|
| Betti numbers, characteristic 2 | `1, 2 - χ, 1` | `1, 2 - χ, 1` |
| Betti numbers, other fields | `1, 2 - χ, 1` | `1, 1 - χ, 0` |
| Torsion of the first integer group | none | exactly `Z/2` |

The torsion class is explicit. Add up all triangles and take the boundary. Every coefficient is `0`, `2` or `-2`, and half of this chain is a cycle. It does not bound, but its double does. This is `ClosedSurface.half_torsion`, and `ClosedSurface.torsion_exact` shows that no other torsion exists.

### Four surfaces

| Surface | Vertices, edges, triangles | `χ` | Betti numbers modulo 2 | Rational Betti numbers | Torsion |
|---|---|---|---|---|---|
| sphere, tetrahedron | 4, 6, 4 | 2 | 1, 0, 1 | 1, 0, 1 | none |
| sphere, octahedron | 6, 12, 8 | 2 | 1, 0, 1 | 1, 0, 1 | none |
| torus | 7, 21, 14 | 0 | 1, 2, 1 | 1, 2, 1 | none |
| projective plane | 6, 15, 10 | 1 | 1, 1, 1 | 1, 0, 0 | `Z/2` |
| Klein bottle | 8, 24, 16 | 0 | 1, 2, 1 | 1, 1, 0 | `Z/2` |

- `torus_klein_same_mod_two`: Euler number and Betti numbers in characteristic 2 do not tell the torus from the Klein bottle.

- `torus_klein_separated`: orientability, rational Betti numbers and torsion each tell them apart.

- `rational_betti_separate`: the rational Betti numbers of the four surfaces are pairwise different.

- `minimal_vertices`: 7 is the least number of vertices for Euler number 0, and 6 for Euler number 1.

Lean also checks that the triangles around each vertex form one ring. The names of the surfaces come from the classification theorem, which is not proved here.

## Planar graphs

*Planar* is defined by MacLane's criterion. A graph is planar when some family of cycles generates all cycles modulo 2 and uses every edge at most twice. In a drawing, the boundaries of the faces are such a family. The equivalence with drawings in the plane is a classical theorem and is not proved here.

- `Graph.cyclomatic`: a connected graph has `E - V + 1` independent cycles.

- `Graph.Planar.subgraph`: every subgraph of a planar graph is planar.

- `Graph.Planar.euler_formula`: a connected planar graph has a face number `F` with `V - E + F = 2`. Either `F = 1` or `3F ≤ 2E`.

- `Graph.Planar.edges_le` and `Graph.Planar.edges_le_triangleFree`: the bounds `3V - 6` and `2V - 4` hold for at least three vertices. The graph need not be connected.

- `ClosedSurface.planar_of_chi_two`: the edge graph of a connected closed surface with Euler number 2 is planar.

- `Graph.Planar.six_colorable` and `Graph.Planar.four_colorable`: six colours suffice for planar graphs, and four for planar graphs without triangles.

`K5` has 10 edges against the bound 9. `K3,3` has 9 edges and no triangle, against the bound 8. `kuratowski_critical` shows that each becomes planar after one edge is removed.

The complete graph `K7` is the edge graph of the 7-vertex torus. It has 21 edges against the bound 15, so it is not planar.

## Two statements that need care

**A nonzero integer 2-cycle does not always give an orientation.** Take a sphere and a separate projective plane as one surface. The sphere carries a nonzero cycle, but the surface has no orientation. This is `cycle_without_orientation`. The equivalence needs a connected surface.

**Euler's formula alone does not give six colours.** The colouring removes one vertex at a time, so the bound must hold for all subgraphs too. The numbers `V`, `E` and `F` of one graph do not show this. MacLane's criterion passes to subgraphs, and this is why it is the definition here.

## Certificates and parity

| Kind | Content | Accepted |
|---|---|---|
| `chain_d2_zero` | integer chains with their boundaries | 19 |
| `euler_poincare_f2` | Betti numbers modulo 2 with rank witnesses | 23 |
| `sperner_2d_parity` | a region, a colouring and its count | 16 |
| `surface_orientable_witness` | signs that orient a surface | 13 |
| `surface_nonorientable_torsion` | a walk that reverses orientation, and the torsion cycle | 12 |
| `planar_obstruction_k5_k33` | a subgraph with too many edges | 11 |

- The other 44 stored certificates are refused, one for each fault.

- 1200 random corruptions from a fixed seed, 200 per kind: 1171 are refused, and 29 are still true and accepted.

- 40 of the 44 faults occur among the corruptions. The stored refusals cover all 44.

- Lean and Python return the same number on all 1338 rows.

The Python program also computes the integer homology of the surfaces by Smith normal form. It tries all Sperner colourings of the grids up to size 4, and tests the fixed-point theorem on 1200 random maps.

## Limits

- Complexes have dimension at most three. Only `CellComplex.euler_poincare` covers higher dimensions.

- The Euler number is proved invariant under the three moves. Invariance under homeomorphism is not proved.

- `approximate_brouwer` is a statement about grids. The limit to continuous maps is not carried out.

- Subdivisions of `K5` and `K3,3` are not treated, and the converse half of Kuratowski's theorem is not proved.

- `minimal_vertices` gives the lower bound 7 for the Klein bottle too. That 7 vertices are not enough there is a known result and is not proved here.

- `check_sound` says that accepted certificates are true. There is no theorem that every true claim is accepted. The parity result covers the 1338 listed rows.

- The mathematics is classical and due to Euler, Poincaré, Sperner, Brouwer, Möbius, Császár, Kuratowski and MacLane. These attributions are from memory, and no literature search was made. No new theorem is claimed.

## Trust

The proofs use at most the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. Finite checks run in the Lean kernel by `decide +kernel`, and no compiled code is trusted. The kernel replay with `leanchecker --fresh` also passes.
