# Conway's 99-graph problem

This study formalizes necessary identities for a hypothetical strongly regular graph with parameters (99,14,1,2). Such a graph has 99 vertices, degree 14, one common neighbour per adjacent pair and two per nonadjacent pair. Its existence remains open as of December 2026.

## Lean results

`Conway99Obstructions.lean` has 0 imports, 0 sorry statements and 0 axiom declarations. All 42 theorems have a guarded axiom dependency check with empty dependency list (`[]`).

- In the algebra spanned by the identity I, adjacency A and all-ones J, the file verifies A^2+A-12I=2J, cleared spectral projectors 77E_3=44I+11A-2J and 63E_{-4}=27I-9A+J, their products and traces. The nontrivial eigenvalue multiplicities are 54 and 44.

- It checks the scaled Laplacian pseudoinverse 19602L^+=1485I+99A-29J, resistance values 14/99 and 5/33, Foster and Kirchhoff identities, and spectral moment arithmetic.

- For an abstract graph with one common neighbour per adjacent pair and two per nonadjacent pair, it proves that the neighbours of a vertex v form a matching. Each nonneighbour other than v has two labels in this matching, and the label pairs are in bijection with its nonedges.

- It proves existence and uniqueness of a neighbour per label in the shared-label graph H1, the location of triangle apices for H1 and for the disjoint-label graph H2, and that an injective adjacency-preserving map fixing v and both labels fixes their vertex.

- The arithmetic certificates check the proposed 84-vertex second subconstituent spectrum 12^1, 3^40, 0^7, (-2)^6, (-4)^30 against trace identities. They check the edge and triangle splits, the fixed-point count formula and the arithmetic exclusions for fixed subgraphs.

- The prime screens check the divisibility conditions for primes from 13 to 99 and the survivor tables for 3, 5, 7 and 11, plus 78 involution pairs.

The spectral algebra is represented by integer triples with multiplication determined by the strongly regular graph identities. The derivation of the second subconstituent spectrum from the graph, the cardinality step in the label bijection and the character formulas used by the automorphism screens are mathematical arguments in the comments. The corresponding Lean computations check their arithmetic consequences.

## Exact Python checks

`probe_conway99_obstructions.py` uses integers and exact fractions from the standard library. Every failed check exits with an error. It independently checks the spectral projectors, Krein parameters, absolute bound, pseudoinverse, resistance, spanning-tree formula, cycle counts and subconstituent arithmetic.

The script constructs the nine-vertex rook graph and the 243-vertex ternary Golay coset graph. It checks their strongly regular parameters and the local matching, label and triangle laws at every vertex. It checks the second subconstituent spectrum of the 243-vertex graph using its annihilating polynomial and traces.

The automorphism screen checks rational character multiplicities using Ramanujan sums and fixed-subgraph conditions. The pairs (f0,f1) count fixed vertices and vertices mapped to a neighbour.

| Prime | Surviving pairs |
| ---: | --- |
| 2 | 78 pairs |
| 3 | 9 pairs |
| 5 | (9,10), (9,45), (9,80) |
| 7 | (1,0), (1,49) |
| 11 | (0,11) |
| 13 to 97 | none |

Orders 4, 6 and 9 leave 1087, 840 and 5 configurations respectively. These screens give necessary conditions. Further arguments in the literature exclude primes 5, 7 and 11. The study establishes no new exclusion and supplies no construction of a 99-vertex graph.

## Reproduction

From the repository root:

```bash
cd studies/conway99-obstructions-zero-axiom
elan run v4.36.0 lean Conway99Obstructions.lean
lean Conway99Obstructions.lean
python3 -I -B probe_conway99_obstructions.py
python3 -I -O -B probe_conway99_obstructions.py
python3 -I -B -W error probe_conway99_obstructions.py
```

Lean 4.36.0 and 4.37.1 both exit 0 with empty output. All three Python modes exit 0 with empty stderr and identical stdout, with 2733248 checks per run. CI pins Lean 4.36.0 by release SHA-256 and checks Python 3.11, 3.12 and 3.13.

Stdout SHA-256: `8625a19a92749a2315cbac88352277bf30c1c8650d7606e1cfdb3cc168556fa1`.
