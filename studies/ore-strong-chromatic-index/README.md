# OreStrong

OreStrong is a small Lean 4 package about one open problem in graph colouring. It proves, with no outside library, that for every θ ≥ 4 the bound in Conjecture 1.1 of Adnan and Wang (arXiv:2612.15484) is reached by a connected graph that is not a complete bipartite graph. It also proves that strong colourings pull back along covering maps. It does not prove or disprove the conjecture itself.

## The problem in plain words

A graph here is a set of points (vertices) joined by lines (edges). Two edges *conflict* if they touch, or if a third edge joins one of them to the other. A *strong edge colouring* gives every edge a colour so that conflicting edges get different colours. The *strong chromatic index* of a graph, written χ'_s, is the fewest colours that suffice.

The *Ore-degree* θ of a graph is the largest value of deg(u) + deg(v) over its edges uv, where deg counts the edges at a vertex. A graph is *bipartite* if its vertices split into two sides with every edge going across.

Adnan and Wang conjecture that every bipartite graph with Ore-degree θ has χ'_s ≤ ⌊θ²/4⌋. Their paper proves this for θ ≤ 6 and for some special classes. It shows the bound is tight for the complete bipartite graph K_{a,b} with a + b = θ and a, b as equal as possible. The first open case is θ = 7, where the bound is 12.

## What this package proves

All statements below are checked by the Lean kernel and depend only on the axioms `propext` and `Quot.sound`.

| Lean name | Statement |
|---|---|
| `complete_exact` | For all p, q, k: K_{p,q} can be strongly coloured with k colours exactly when pq ≤ k. |
| `K34_extremal` | K_{3,4} is simple and bipartite, has Ore-degree 7 and χ'_s = 12. |
| `lift7_extremal`, `lift7b_extremal` | The blow-ups L(1,2,3,1) and L(2,2,2,1) defined below are simple and bipartite, have 14 vertices, 24 edges, Ore-degree 7 and χ'_s = 12. |
| `lift7_free` | L(1,2,3,1) has two edges that do not conflict, so it is not complete bipartite. |
| `lift4_extremal` to `lift10_extremal` | For each θ from 4 to 10, one blow-up has Ore-degree θ and χ'_s = ⌊θ²/4⌋. |
| `L_exact` | For all a, b, c, d and k: L(a,b,c,d) can be strongly coloured with k colours exactly when (a + c)(b + d) ≤ k. |
| `L_ore_degree`, `L_ore` | Every edge uv of L(a,b,c,d) has deg(u) + deg(v) = a + b + c + d. So the Ore-degree is a + b + c + d when a, b, c, d ≥ 1. |
| `L_connected`, `L_bipartite`, `L_not_complete_bipartite` | For a, b, c, d ≥ 1, L(a,b,c,d) is connected and bipartite, and it is not complete bipartite for any choice of sides. |
| `noncomplete_extremal_all_theta` | For every θ ≥ 4, L(1, 1, ⌊θ/2⌋ − 1, ⌈θ/2⌉ − 1) has all these properties, Ore-degree θ and χ'_s = ⌊θ²/4⌋. |
| `strong_coloring_pullback` | A strong k-colouring of a graph H pulls back along any covering map G → H to a strong k-colouring of G. |
| `IsCover.oreBound_of_connected` | If H is connected and χ'_s(H) ≤ ⌊θ(H)²/4⌋, then every cover G of H satisfies χ'_s(G) ≤ ⌊θ(G)²/4⌋. |
| `summary`, `summary_universal` | The fixed examples in one statement, and the general theorems in another. |

In Lean a graph is a list of edges and its vertices are the endpoints of those edges, so there are no isolated vertices. The two graphs in a covering are simple in the results about degrees and the Ore-degree bound.

The checkers and counting lemmas are also proved for every finite graph. A Boolean colouring checker is shown to be sound. If no three edges are pairwise free of conflict, a strong colouring with k colours has at most 2k edges.

## The blow-up family

Take the 8-cycle v₀ v₁ … v₇. Replace vᵢ by a set of wᵢ vertices with no edges inside it, and join every vertex of the set for vᵢ to every vertex of the set for vᵢ₊₁ (indices mod 8). With weights (a, b, c, d, a, b, c, d), all positive, call the result L(a,b,c,d).

**Theorem.** L(a,b,c,d) has Ore-degree a + b + c + d and χ'_s = (a + c)(b + d).

*Proof.* A vertex in the set for vᵢ has degree wᵢ₋₁ + wᵢ₊₁. So an edge between the sets for vᵢ and vᵢ₊₁ has degree sum wᵢ₋₁ + wᵢ + wᵢ₊₁ + wᵢ₊₂, which is a + b + c + d because the weights repeat with period 4.

Call the edges between the sets for vᵢ and vᵢ₊₁ class i. Two edges in the same class conflict. Two edges in classes at cyclic distance 1 or 2 also conflict, because some edge joins them. Classes at distance 3 or 4 never conflict. Three classes on an 8-cycle cannot be pairwise at distance at least 3, so each colour is used on at most two edges.

There are 2(ab + bc + cd + da) = 2(a + c)(b + d) edges, so at least (a + c)(b + d) colours are needed. Classes i and i + 4 have the same size. Giving matching edges of these two classes the same colour uses exactly (a + c)(b + d) colours. ∎

Vertices in the sets for v₀ and v₃ lie on opposite sides but are not adjacent, so L(a,b,c,d) is never complete bipartite. Choosing a + c = ⌊θ/2⌋ and b + d = ⌈θ/2⌉ reaches the conjectured bound for every θ ≥ 4. The package proves the theorem and both of these facts for general a, b, c, d and θ.

## Covering maps

A covering map f from G to H sends edges to edges, and it sends the neighbours of each vertex v one-to-one onto the neighbours of f(v). It keeps every degree, so θ(G) ≤ θ(H).

**Theorem.** If g is a strong colouring of a simple graph H, then giving each edge uv of G the colour of f(u)f(v) is a strong colouring of G.

*Proof.* Take two different edges of G that conflict. If their images were the same edge of H, then two different neighbours of one vertex would have the same image, or H would have a loop. So the images are different. They still conflict, because f keeps shared vertices and joining edges. ∎

L(a,b,c,d) is a double cover of K_{a+c,b+d}, where the sets for vᵢ and vᵢ₊₄ go to the same place. The Lean proofs of the degree formula and the upper bound use this map (`L_cover`).

The bound χ'_s ≤ ⌊θ²/4⌋ passes from H to G when f reaches every edge of H, because then θ(G) = θ(H). This always holds when H is connected and G has an edge. Some condition of this kind is needed. The 5-cycle covers one part of the disjoint union of C₅ and K_{1,4}. The union has θ = 5 and satisfies the bound, but C₅ has θ = 4 and needs 5 colours (`oreBound_needs_surj`).

## Computer search (Python, outside Lean)

These results come from exhaustive search with nauty and a SAT solver. They are evidence, not Lean proofs.

### No counterexample at θ = 7

Every connected bipartite graph with Ore-degree 7 on at most 15 vertices has χ'_s ≤ 12. Up to isomorphism there are 1,572,464 connected bipartite graphs with Ore-degree at most 7 in this range.

The 170,158 of them with Ore-degree 7, minimum degree at least 2 and more than 12 edges were each given a 12-colouring. Graphs with a vertex of degree 1 can be skipped: a leaf edge conflicts with at most 9 other edges, so it is never needed in a smallest counterexample.

### Which graphs reach 12 at θ = 7

Among connected graphs on at most 14 vertices, exactly three have χ'_s = 12: K_{3,4}, L(1,2,3,1) and L(2,2,2,1). For θ = 5 (at most 16 vertices) and θ = 6 (at most 14 vertices) the only extremal graphs are K and one blow-up, L(1,1,2,1) and L(1,2,2,1). At θ = 4 the 8-cycle is L(1,1,1,1), and the 10-cycle also reaches the bound, so this pattern needs θ ≥ 5.

### A stronger bound held in every test

For a bipartite graph with sides A and B, let W_A be the largest value, over x in A, of the sum of the degrees of the neighbours of x. Adnan and Wang prove that the fractional strong chromatic index is at most min(W_A, W_B).

The whole-number version, χ'_s ≤ min(W_A, W_B), held for all connected bipartite graphs with θ ≤ 7 on at most 14 vertices (366,081 graphs), θ ≤ 8 on at most 12 (70,229) and θ ≤ 11 on at most 11 (30,613). It would imply both Conjecture 1.1 and the Brualdi and Quinn Massey conjecture. It is a conjecture here, not a result.

### Blow-ups

No counterexample appeared in two runs over weighted blow-ups of small bipartite graphs (27,798 and 43,266 blow-ups with θ from 7 to 10; the runs overlap) or among 58,191 weighted even cycles of length 10 to 18.

## What is still open

The theorems above show that the bound of Conjecture 1.1 cannot be lowered for any θ ≥ 4, even for connected graphs that are not complete bipartite. They give the upper bound only for the graphs L(a,b,c,d), the graphs K_{p,q} and covers of graphs where it is already known. They do not give it for all bipartite graphs.

Conjecture 1.1 remains open at θ = 7. A full proof would include the Huang, Yu and Zhou theorem for bipartite graphs with degrees at most 3 on one side and 4 on the other, and would also cover graphs with degree-4 vertices on both sides, which their method does not reach.

## Checking the package

```
lake build --wfail
lake env lean AxiomAudit.lean
lake env leanchecker --fresh OreStrong
```

The toolchain is `leanprover/lean4:v4.37.1` with no dependencies (`"packages": []`). `AxiomAudit.lean` checks every constant whose name mentions `OreStrong` and fails if any uses an axiom other than `propext` and `Quot.sound`. It then prints the axioms of each main theorem.

The sources contain no `sorry`, `admit`, `axiom`, `native_decide` or `Classical` reference. `SHA256SUMS` lists every file; check it with `sha256sum -c SHA256SUMS`.

| File | Contents |
|---|---|
| `OreStrong/Basic.lean` | Graphs as edge lists, conflicts, strong colourings, degree, Ore-degree, the colouring checker |
| `OreStrong/Pigeon.lean` | Counting lower bounds from conflict structure |
| `OreStrong/Graphs.lean` | K_{p,q}, the blow-ups L(a,b,c,d) and their colour tables |
| `OreStrong/Complete.lean` | χ'_s(K_{p,q}) = pq for all p, q |
| `OreStrong/Extremal.lean` | The extremal graphs for θ = 4 to 10 |
| `OreStrong/Adjacency.lean` | Adjacency, neighbour lists, connectedness, colourings as functions of the endpoints |
| `OreStrong/Cover.lean` | Covering maps, the pullback theorem, the Ore-degree bound for covers |
| `OreStrong/Blowup.lean` | L(a,b,c,d) for general a, b, c, d and its covering map onto K_{a+c,b+d} |
| `OreStrong/Universal.lean` | The exact values for general a, b, c, d and the family for every θ ≥ 4 |
| `OreStrong/Summary.lean` | The combined statements |
