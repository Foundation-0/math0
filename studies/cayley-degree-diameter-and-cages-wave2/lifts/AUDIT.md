# Voltage searches for undirected diameter

The [Cayley table](http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_Cayley_Graphs) and [general graph table](http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_General_Graphs) were retrieved at 2026-12-29 21:06:08 UTC. The extracted numbers are in `sources/tables.json`. Comparisons here concern those tables only.

## Regular constructions

Write a vertex as `(i,x)` in a base of size b with a cyclic fiber of order m. Use the product

    (i,x)(j,y) = ((i+j) mod b, (x+r^i y) mod m).

Since r^b = 1 modulo m, this gives a semidirect product. The right generator (j,y) goes from i to i+j with voltage r^i y. Its inverse is (-j,-r^(-j)y). Left translations act regularly.

The triangle search takes b = 3, with parallel links carrying a set A on the first side, rA on the next and r²A on the last. For odd degree a matching of voltage m/2 is added within each fiber. A sweep of all words of length at most three can use just fibers 0 and 1 because inversion interchanges fibers 1 and 2. In the even case fiber 0 is covered by the union of A-A, r²(A-A) and ±(A+rA+r²A). Fiber 1 is covered by -r²A-rA and the sets A+u(A-A) for u in {1,r,r²}. For odd degree also translate the radius-two ball by m/2. The search varies one member of A at a time. The more general offset search varies an involution or an inverse pair and uses short tabu tenures.

In `triangle.csv` and `refine.csv` the final columns are A. In `offsets.csv`, `extended.csv` and `near.csv` each final column is the integer i m + x encoding one generator, with inverses included. The deficit counts vertices missing from the radius-three ball. The retained strict candidates are listed below. Repeated successes at a cell do not count as separate records.

| Degree | Cayley table | Best order here | b | m | r | Distance layers | Log |
|---:|---:|---:|---:|---:|---:|---|---|
| 10 | 406 | 420 | 6 | 70 | 9 | 1, 10, 89, 320 | `offsets.csv` |
| 11 | 486 | 506 | 22 | 23 | 5 | 1, 11, 108, 386 | `offsets.csv` |
| 12 | 605 | 657 | 9 | 73 | 8 | 1, 12, 132, 512 | `near.csv` |
| 13 | 680 | 756 | 6 | 126 | 65 | 1, 13, 152, 590 | `extended.csv` |
| 14 | 873 | 969 | 3 | 323 | 239 | 1, 14, 182, 772 | `triangle.csv` |

All these cells have diameter three. The 969-vertex example at degree 14 also exceeds the general Wiki entry of 916, but is superseded in the main catalog by a larger published graph.

## Covers of simple bases

The 21 bases are the complete graphs of degrees 3 through 14, Petersen, McGee, Tutte–Coxeter, Hoffman–Singleton and five regularized projective polarity graphs. For the latter use normalized nonzero triples over prime fields of sizes 3, 5, 7, 11 and 13. Join perpendicular distinct points and match consecutive absolute points in enumeration order. Base generation checks degree and connectivity.

**OBSTRUCTION by base walks.** A shortest path in a lift projects to a nonbacktracking walk. Fix its start above a base vertex. Each projected walk fixes at most one endpoint, so a necessary condition on fiber size is

    m ≤ min_{u,v} sum_{i=0}^D B_i(u,v).

Here B₀ = I, B₁ = A, B₂ = A² - dI and Bᵢ = A Bᵢ₋₁ - (d-1) Bᵢ₋₂ thereafter. The subtraction removes exactly the walks beginning in immediate reversal. This argument applies even to arbitrary permutations on the edges. Of the 189 base and diameter combinations, 46 fail this test for every order above the comparator. Another 82 exceed the search limit of 8,192 vertices, with no exclusion claimed for those.

**OBSTRUCTION by exhaustive enumeration.** Relabel the fibers along a spanning tree to set all tree voltages to identity. There remain e-v+1 free chord labels. The search uses cyclic and dihedral decks, with m always the full deck order. For each deck it enumerates the assignments in lexicographic order modulo a subgroup of deck automorphisms. In the cyclic case these are multiplications by units. In the dihedral case, for p = m/2 the maps are

    (x,s) ↦ (a x + b s mod p, s),   a a unit modulo p,   b arbitrary.

Each recursion keeps exactly those automorphisms fixing the preceding labels and retains only minimal next labels. Every orbit size is the index of the final stabilizer. Their sum is checked against m^(e-v+1). One BFS per base vertex suffices by the left action of the deck. The first failed root rejects the assignment. A zero in the final column means only that the first root succeeded.

The 652 exhaustive rows of `dense.csv` evaluated 64,806,721 representatives of 10,573,005,240 normalized assignments. All failed. Another 102 rows sampled 445,118 assignments using local mutations. Those failures give no further exclusion. The `small.csv` enumerations add 1,849,314 assignments on other small decks with no symmetry pruning. Selected complete exclusions are as follows.

| Base | Degree, diameter | General table | Necessary m | Exhausted decks |
|---|---|---:|---|---|
| K4 | 3, 4 | 38 | 10, 11 | All groups of these orders |
| K5 | 4, 3 | 41 | 9, 10 | All groups of these orders |
| Petersen | 3, 5 | 70 | 8, 9 | All groups of these orders |
| Petersen | 3, 6 | 132 | 14 through 17 | Cyclic and dihedral |

The small order classification can be seen directly. Order 11 is prime. Order 10 has a normal subgroup of order 5 by the Sylow count and splits over an involution, giving the cyclic or dihedral case. At order 9 the center is nontrivial and the quotient by the center is cyclic, so the group is abelian. At order 8 the abelian possibilities are C8, C4 × C2 and C2³. A nonabelian group of order 8 must contain a cyclic subgroup of order 4, since exponent 2 would force commutativity. An outside element inverts a generator of this normal subgroup and squares to either its identity or its unique involution. This gives D8 or Q8, with D8 here of order 8.

**OBSTRUCTION for larger families.** In `signatures.py` each chord receives a distinct basis vector of an integer lattice. For abelian decks, endpoints are images of signed sums. For a generalized dihedral deck A ⋊ C2 with inversion action, enumerate the reflection bits of all chords. A path with current parity s adds the next oriented voltage with sign (-1)^s and updates its parity. A reversed chord of parity t has vector (-1)^(t+1) times its forward vector. Each fixed parity above each base endpoint must have enough formal vectors to cover A. A zero reflection mask cannot reach the other parity. Lattice coefficients through radius D are between -D and D, so balanced base 2D+1 encodes them injectively. The computation maximizes over masks after minimizing over endpoints and parities. The resulting upper bounds on deck order are in `signatures.csv`.

In particular, no abelian or generalized dihedral regular cover of K4 improves any of the nine cubic general entries at diameters 2 through 10. At diameter 4 the abelian bound alone allows orders 10 and 11, both excluded exhaustively above. All other diameters already fail the lattice count. These conclusions concern the stated covering families only.

## Replay

Run `sh lifts/replay.sh` at the project root to reproduce the searches and compare their outputs byte for byte. The shorter `python3 -I -B -W error lifts/check.py` recomputes every retained semidirect deficit by set multiplication and checks table thresholds, the base grid and search totals. Exhaustive nonexistence requires the full enumeration or the separate mathematical exclusions above.
