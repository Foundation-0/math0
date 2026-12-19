# All circulant graphs on at most 68 vertices

**Result.** For $1\le n\le68$, every simple undirected circulant on $\mathbb Z/n$, that is every subset of the distances $1,\dots,\lfloor n/2\rfloor$ (including the involution $n/2$ for even $n$), satisfies $\beta(G)\ge H(n)$. The empty graph of order $0$ is trivial. This is exhaustive for circulants only; it is not a statement about all graphs of these orders or about other Cayley groups.

## Method

Since $H(n)$ is not known exactly on the whole range, the search proves the stronger inequality $\beta(G)\ge h$ where $h=\#\{k:L_k\le n\}$ with lower bounds
$$
L=(1,3,6,9,14,18,23,28,36,40,47,53,60,67,74)
$$
on $R(3,k)$ from [Small Ramsey Numbers, revision 18, Table Ia](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf). Lower Ramsey bounds give $H(n)\le h$; at $k=13$ the search uses 60 where the survey gives a larger lower bound, which only makes the target harder. Three disjoint cases cover all distance sets.

* **Degree at least $h$.** Any open neighbourhood is good.
* **Triangle-free.** Required cliques are edges, so $\beta=\alpha\ge H(n)$ by definition, even when $H(n)<h$.
* **Otherwise** a set of size at least $h$ is exhibited, and none of its cliques of order at least two is globally maximal.

There are **51,539,607,549** distance sets over the 68 orders. The degree test disposes of 51,526,768,989 without building a graph. The other 12,838,560 fall into 849,253 orbits under multiplication by units modulo $n$ (multiplier orbits, not claimed to be isomorphism classes): 96,778 orbit representatives are certified triangle-free and the other **752,475** have explicit good sets. No case is unresolved.

[circulant.cpp](circulant.cpp) enumerates the maximal cliques through $0$ via their links and uses translation to test whether a new vertex completes one of them; it tries greedy constructions first and exact branching when needed. Correctness rests on the certificates, not on the search. [check_circulant.cpp](check_circulant.cpp) shares no code with it. For each witness row it enumerates the cliques **inside** the proposed set and intersects their open neighbourhoods in the **whole** graph, rejecting the certificate if the intersection is empty for any clique of size at least two; triangle-free rows get a direct triangle test. It expands the multiplier orbits, rejects repetition, and compares the size of their union with the count of sparse distance sets $\sum\binom{\lfloor(n-1)/2\rfloor}{j}$ over $2j+e<h$, with $e=0$ for odd $n$ and $e\in\{0,1\}$ for even $n$.

## Files

* [circulant-summary.tsv](circulant-summary.tsv) (from the search) and [checked-summary.tsv](checked-summary.tsv) (from the checker) are identical, with columns `n, h, all_distance_sets, sparse_sets, representatives, T, W, unresolved`.
* The certificate stream `circulant-witnesses.tsv` (28.6 MB uncompressed, 11 MB gzipped) is omitted. Each row is `n, distance_mask, T/W, high64, low64`, bit $d-1$ of the mask denoting distance $d$ and bit $v$ of the 128-bit witness denoting vertex $v$. `bash ../regenerate.sh circulant` rebuilds it, checks it against [../OMITTED.sha256](../OMITTED.sha256), reruns the checker and compares both summaries; see [../logs/regenerate.txt](../logs/regenerate.txt).
