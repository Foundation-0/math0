# Arbitrary extensions of punctured Ramsey seeds

Here only an induced core $B$ of a graph $G$ is prescribed; the remaining vertices and **all** edges involving them are arbitrary.

**Budget inequality.** Suppose $\beta(G)\le b$ and let $I$ be an independent $b$-set of $B$. Then $\Delta(G)\le b$ (open neighbourhoods are good), and every vertex $v\notin B$ has a globally maximal edge to some member of $I$: otherwise $I\cup\{v\}$ contains no required clique, because its only edges are non-maximal edges at $v$. Each $u\in I$ has at most $b-\deg_B(u)$ neighbours outside $B$, so
$$
|V(G)\setminus V(B)|\le\sum_{u\in I}\bigl(b-\deg_B(u)\bigr).
$$

The cores are the triangle-free graphs `3-k-m-1.adj` from the [Ramsey Graph Repository](https://www.ramseygraphs.org/) (`https://www.ramseygraphs.org/graph/3-k-m-1/adjacency.txt`), with every choice of $d=0,1,2$ deleted vertices. [slack.cpp](slack.cpp) enumerates independent $b$-sets and minimises the budget for each puncture; each row of `*.slack.tsv` is `m, b, deleted1, deleted2, budget, high64, low64` with `-1` for no deletion and the 128-bit mask of the witness set $I$. [check_slack.py](check_slack.py) independently checks all 9,056 rows: the deletions, independence of the witness in the punctured core, and its budget. The conclusions need only the budgets of the displayed witnesses, not their optimality, and do not use any Ramsey property of the seeds.

Each entry is an order from which on **every** graph containing the indicated punctured core as an induced subgraph has $\beta\ge b+1$:

| Seed | $b$ | $d=0$ | $d=1$ | $d=2$ |
|---|---:|---:|---:|---:|
| 3-10-39-1 | 9 | 41 | 42 | 44 |
| 3-11-46-1 | 10 | 47 | 47 | 48 |
| 3-12-52-1 | 11 | 53 | 53 | 54 |
| 3-13-59-1 | 12 | 60 | 60 | 61 |
| 3-13-60-1 | 12 | 61 | 62 | 64 |
| 3-14-66-1 | 13 | 67 | 68 | 69 |

These are lower bounds on $\beta$; they do not assert $H(n)=b+1$ at those orders.

## The twice-punctured 39-vertex seed

Take $b=9$. For an outsider $v$ let $L_v$ be the set of core vertices joined to $v$ by a globally maximal edge. $L_v$ is independent in the core (two adjacent members would make a triangle through $v$, so neither edge would be a maximal pair), has at most nine vertices, meets **every** independent 9-set of the core, and can use $u$ only if $9-\deg_B(u)>0$; across all outsiders $u$ has that many slots. So the profiles $L_v$ pack subject to these capacities. Profiles may repeat, and for this necessary test each can be shrunk to an inclusion-minimal admissible profile. A feasible packing need not come from a graph.

[profiles.py](profiles.py) computes the largest packing after every deletion of up to two seed vertices. [check_profiles.py](check_profiles.py) rebuilds the minimal profiles independently, one hitting constraint at a time, checks a displayed packing of size $t$ and rules out every multiset of $t+1$ minimal profiles. Before puncturing there are 4,511 independent 9-sets. The largest packings are:

| Deleted vertices | punctures by largest packing size |
|---:|---|
| 0 | size 0: 1 |
| 1 | size 1: 39 |
| 2 | size 2: 739; size 3: 2 |

Hence **every** graph on at least 41 vertices containing one of the 37-vertex twice-punctured cores as an induced subgraph has $\beta\ge10$, improving the budget threshold 44 from the table. At order 40 every such extension still satisfies #151, without deciding whether $H(40)$ is 9 or 10:

* Except for two punctures, three outsiders cannot be accommodated when $\beta\le9$.
* For the deletions $\{22,35\}$ and $\{35,36\}$ the families of minimal profiles have one and four members ([checked-profiles.json](checked-profiles.json)), and neither contains three pairwise disjoint members. Two adjacent outsiders cannot share a globally maximal edge-neighbour, so a triangle of outsiders would need three pairwise disjoint profiles; the three outsiders therefore induce a triangle-free graph.
* The core and the outsiders then both induce triangle-free graphs. Keeping the edges inside each part and all lone edges leaves a triangle-free graph that meets every required clique, so $\beta\ge H(40)$. If instead $\beta\ge10$, the bound holds because $H(40)\le10$.

None of this assumes that a counterexample contains a punctured seed.

The Python scripts run in [../replay.sh](../replay.sh). `slack.cpp` is rerun by [../regenerate.sh](../regenerate.sh) `seeds`, which compares its six outputs with the saved tables (log in [../logs/regenerate.txt](../logs/regenerate.txt)).
