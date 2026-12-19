# A 41-vertex graph with a triangle attaining equality

`exoo46.txt` is the adjacency list of [Exoo's triangle-free 46-vertex graph](https://cs.indstate.edu/ge/RAMSEY/g.3.11.46) (row $i$ lists the neighbours of vertex $i$, in the downloaded order). Take the induced subgraph on vertices $0,\dots,40$ and insert the edge $\{17,34\}$. The resulting graph $G_{41}$ has 176 edges, exactly one triangle $\{10,17,34\}$ and 173 lone edges; its full edge list is in [tight-41.json](tight-41.json).

$\beta(G_{41})=10$, so $\tau(G_{41})=31=41-H(41)$. Here $H(41)=10$: $R(3,10)\le41$ by [Angeltveit](https://doi.org/10.37236/12936) gives $H(41)\ge10$, and $R(3,11)\ge47$ ([Small Ramsey Numbers, revision 18, Table Ia](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf)) gives $H(41)\le10$. This is an **equality** example, not a violation. Some earlier forum computations ([post 9162](https://www.erdosproblems.com/forum/thread/151)) report tight triangle-containing examples at orders 6, 7, 9, 10 and 11.

## Why the optimum does not move

A good set $S$ has a proper trace $P\subsetneq\{10,17,34\}$ on the triangle; the remaining members must be independent, outside the triangle, and avoid the neighbours of $P$ (every edge at a vertex of $P$ other than the triangle edges is lone). [equality.py](equality.py) counts the maximum and the number of maximisers for each trace, splitting on the least remaining vertex and discarding a branch only when its optimum is smaller:

| $P$ | maximum size | number of maximisers |
|---|---:|---:|
| $\emptyset$ | 10 | 2057 |
| $\{10\}$ | 10 | 366 |
| $\{17\}$ | 10 | 918 |
| $\{34\}$ | 10 | 1111 |
| $\{10,17\}$ | 10 | 159 |
| $\{10,34\}$ | 10 | 116 |
| $\{17,34\}$ | 10 | 373 |

There are 4,452 independent 10-sets and 5,100 good 10-sets. Admitting pairs of the triangle adds optimum sets but no larger ones, because each two-element trace leaves room for only eight further vertices.

## Planting cliques on the triangle-free seed

[plant.py](plant.py) completes a clique on a chosen 2- or 3-set $S$ of the triangle-free 41-vertex seed. Edges between outsiders stay maximal (a triangle with two outsiders would already be a seed triangle). For an outsider $x$ with nonempty root neighbourhood $B_x$, the unique maximal clique through $x$ and a root is $\{x\}\cup B_x$, and the roots form a maximal clique exactly when no outsider sees all of them. For each choice $P\subseteq S$ of roots kept, reject $P=S$ if $S$ is maximal, exclude outsiders with $\emptyset\ne B_x\subseteq P$, and compute the exact independence number on the remaining outsiders; maximising over $P$ gives $\beta$.

| Plant (counted by labelled root set) | $\beta=10$ | $\beta=11$ | $\beta=12$ |
|---|---:|---:|---:|
| one new edge closing a triangle (all 610 choices) | 2 | 608 | 0 |
| a completed triple (all 10,660 choices) | 3 | 2,859 | 7,798 |

These count operations, not isomorphism types. By the [clique-partition lemma](../proofs/REDUCTIONS.md#clique-partitions) no planting of disjoint cliques in a triangle-free graph can cross the bound at any order, which explains why such perturbations reach equality but never go below it.

## Independent solver

[tight_oracle.py](tight_oracle.py) does not use the planting formula. It enumerates all maximal cliques by Bron–Kerbosch, lists maximal independent sets of the graph of required **pairs**, and for each larger required clique still contained branches on which vertex to omit; every good set lies in some starting set, and each branch is exhaustive. It reproduces $\tau(G_{41})=31$ and recomputes from scratch all 41 vertex-deleted subgraphs, each with $\tau=30$.

All three scripts are run by [../replay.sh](../replay.sh) and must reproduce the saved files byte for byte. Edge edits of $G_{41}$ are in [../edits/](../edits/README.md).
