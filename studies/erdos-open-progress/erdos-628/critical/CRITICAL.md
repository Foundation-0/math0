# A local obstruction for Tihany splits

**Theorem.** Let $t\ge2$. Suppose $G$ is locally bipartite, $\chi(G)=t+3$, and there is no $(4,t)$-split. Then

1. every induced subgraph on at most eight vertices is 3-colourable,
2. every induced subgraph with independence number at most three has at most eleven vertices and is 4-colourable,
3. every induced subgraph with independence number at most four is 6-colourable,
4. if a 9-vertex induced subgraph requires four colours, then $\alpha(G)\ge6$ and $|G|\ge9+6(t-1)$.

In particular, when $t=4$, a counterexample to the conjecture must have $\alpha(G)\ge5$ and at least 23 vertices. This specialization uses [Uyar, Section 3](https://aliuyar.dev/papers/math/graph-conjectures-lean-partial-results.pdf?v=c51048cb), which gives local bipartiteness of any $(4,4)$ counterexample. The [reductions note](../REDUCTIONS.md) also supplies a proof of the reduction and explains the range for other $t$.

## Why a small obstruction must admit many extensions

Take a vertex-minimal non-3-colourable induced subgraph $F$ of $G$. It has chromatic number four and minimum degree at least three by deleting a vertex and colouring it last. By nonsplitting, $G-F$ is $(t-1)$-colourable, with equality by subadditivity. For **every** colour class $S$ of such a colouring, $\chi(G[F\cup S])=5$. Indeed the remaining classes use at most $t-2$ colours, and $S$ is independent.

Each vertex in $S$ specifies a row $W\subseteq V(F)$ consisting of its neighbours in $F$. For each proper 4-colouring of $F$ some row must meet all four colours. Otherwise that colouring extends to $S$ by giving each vertex a missing colour. Conversely this condition prevents every 4-colouring. Rows need never be repeated. Any subset of the rows, adjoined as independent vertices with exactly their prescribed neighbours, preserves local bipartiteness and avoids every already excluded induced graph.

## Finite lemma 1

There is no such $F$ of order at most eight. The following enumeration, fully reproduced by both programs, proves the lemma.

* Enumerate locally bipartite vertex-minimal non-3-colourable graphs up to isomorphism. Orders four through six give none. Orders seven and eight give seven each.
* For each 7-vertex graph with at least 13 edges there is a proper 4-colouring for which **no** row meeting all four colours can preserve local bipartiteness, even as a single extension. This rules out all of them immediately.
* For each other 7-vertex graph, begin with no rows, choose a still uncovered colouring, and branch over all its possible covering rows. Reject any extension violating local bipartiteness or containing a previously ruled out induced 7-vertex graph. Every branch fails before all colourings are covered.
* At order eight do the same with every non-3-colourable 7-set now forbidden. Again no branch covers all colourings.

Completeness follows by following rows in an actual independent class $S$. Whatever colouring is chosen, at least one of those rows covers it. Each step strictly decreases the finite number of uncovered colourings. All rejection tests concern induced subgraphs of the purported extension.

### The additional test at order nine

There are 124 locally bipartite vertex-minimal non-3-colourable graphs of order nine. For each one the same independent extension search, forbidding the seven-vertex obstructions, finds no solution with **at most five** rows. In this step the empty list of remaining requirements is tested for success before the row limit is applied. We use the limit only on the 9-vertex inputs. Hence every colour class of $G-F$ must have at least six vertices whenever $|F|=9$. Every smaller induced subgraph is 3-colourable by the preceding argument. This proves assertion 4. This test gives no exclusion of nine-vertex obstructions with arbitrarily many added rows.

## Finite lemma 2

A locally bipartite graph with every 7-set 3-colourable and independence number at most three has at most eleven vertices.

It suffices to exclude order twelve, since these conditions are hereditary. For every vertex $v$, $M=V\setminus N[v]$ has independence number at most two. Seven vertices from $M$ would need at least four colours. Also $B=N(v)$ is bipartite, so has size at most six. Thus every degree is five or six. Root at a vertex of maximum degree $d$. Independently enumerate the possible graphs on $M$ (locally bipartite, no independent triple) and $B$ (bipartite, no independent quadruple), up to isomorphism.

| $d$ | Size of $M$ | Types on $M$ | Types on $B$ | Pairs | Surviving gluings |
|---|---|---|---|---|---|
| 5 | 6 | 14 | 8 | 112 | 0 |
| 6 | 5 | 9 | 12 | 108 | 0 |

Try every assignment of cross edges. A partial assignment can be rejected if a degree cannot finish in $[5,d]$, or the already exposed induced graph violates local bipartiteness, the independence bound or 3-colourability of a 7-set. Passing to representatives loses no gluing because all cross edges are tried after independently relabelling each side.

## Deductions

For an induced subgraph of independence number at most three apply Lemma 2. If there is an independent triple, remove it and colour the remaining at most eight vertices by Lemma 1. Without such a triple the graph has at most six vertices by the 7-set condition. This proves the second assertion.

For a nonempty induced subgraph of independence number at most four take any vertex. Its non-neighbours other than itself have independence number at most three and so use at most four colours. Reuse one of these four at the vertex, then give its open neighbourhood two fresh colours. This proves the third assertion.

For chromatic number seven, remove a maximum independent set three times successively. The successive graphs before removal have chromatic numbers at least seven, six and five. The removed sets therefore have sizes at least five, four and four. If any nine vertices require four colours, assertion 4 gives at least 27 vertices. Otherwise the remainder needs at least four colours and hence at least ten vertices. Thus the original order is at least $5+4+4+10=23$.

## Replay

Run `bash replay.sh` in this directory. There are no input graphs or common project libraries. The two C++20 sources regenerate both finite lemmas independently. The script compares all five reported counts and conclusions across the two programs and three builds, with every compilation and binary execution under `timeout -k 5`.

* `oracle_a.cpp` extends a graph one vertex at a time. The new degree must be at least the previous maximum, which is complete since deleting a maximum-degree vertex always gives such a predecessor. For the final ninth vertex only, it filters directly for minimum degree three and failure of 3-colourability. It canonicalizes by minimizing adjacency rows within degree order, tests 3-colourability by removing one independent set containing a specified vertex and checking bipartiteness, and generates 4-colourings as unordered partitions. A 7-set with a vertex of degree below three is safe by the results through order six. The gluing search adds vertices of $B$ to the rooted graph on $M$.
* `oracle_b.cpp` enumerates upper triangles of adjacency matrices in nondecreasing degree order and tests isomorphisms by recursively matching vertices. Among consecutive equal-degree rows it requires lexicographic order after omitting the two diagonal positions. A lexicographically least full adjacency matrix with the prescribed degree order has this property, since swapping an inverted pair gives a smaller matrix, with the earliest change either in an earlier row by symmetry or in the first of the pair. It uses vertex colour backtracking, tests all labelled 4-colourings, and registers every labelled version of each rejected 7-vertex graph in a pattern table. The gluing search adds vertices of $M$ to the rooted graph on $B$.

The finite computations establish the two lemmas used here. They do not classify larger minimal 4-chromatic subgraphs or bound the order of a general counterexample from above.
