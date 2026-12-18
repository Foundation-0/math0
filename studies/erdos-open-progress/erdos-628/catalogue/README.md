# Odd vertex-transitive graphs through order 47


The input is the [Holt–Royle catalogue](https://doi.org/10.5281/zenodo.4010122) of vertex-transitive graphs (Gordon Royle and Derek Holt, 2020, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)), with completeness taken from [Holt and Royle's census](https://arxiv.org/abs/1811.09015). **Completeness of the catalogue is an external input and is not re-proved here.** The archives are not redistributed: [fetch.sh](fetch.sh) downloads the eight needed ones, and [catalog.py](catalog.py) checks pinned SHA-256 values and concatenates the decompressed graph6 files in increasing valency order. The two readers implement graph6 decoding independently. Their arithmetic and graph-code paths are separate. Both rely on the same frozen source data and extraction order.

| Order | Entries | C rows | W rows |
|---:|---:|---:|---:|
| 21 | 240 | 93 | 147 |
| 25 | 464 | 93 | 371 |
| 27 | 1,434 | 347 | 1,087 |
| 33 | 6,768 | 868 | 5,900 |
| 35 | 11,150 | 988 | 10,162 |
| 39 | 48,462 | 3,343 | 45,119 |
| 45 | 399,420 | 14,267 | 385,153 |
| 47 | 364,724 | 8,771 | 355,953 |
| **Total** | **832,662** | **28,770** | **803,892** |

The $i$th line of each order's `.cert` file applies to the $i$th graph6 record. A C row gives the entire graph a proper colouring with colours 0 through 5. A W row supplies two decimal bit masks of disjoint vertex sets avoiding vertex 0. Each fails exact 3-colourability, so those sets also prove the split in the graph with vertex 0 deleted. Transitivity moves this conclusion to any specified deleted vertex. The two certificate kinds can overlap mathematically. A W row by itself says nothing about whether the full graph is 6-colourable.

Orders below 23 are excluded for the original problem by the structural result, without transitivity. Every odd composite order from 23 through 47 occurs in the table. A transitive permutation group of prime degree $p$ has order divisible by $p$ and hence contains an element of order $p$ by Cauchy's theorem. It acts as a $p$-cycle, making the graph circulant. For the remaining primes below 47 the [circulant certificates](../circulant/README.md) apply. That input is used for the original problem only, with no deletion claim at unsearched orders.

### A verified noncirculant meeting the hypotheses

Order 39, record 6,919 (one-based) has $\omega=3$, $\alpha=6$ and $\chi=7$. Six stable sets cover at most 36 vertices. A seven-colouring, indexed from vertex 0, is

```
012212123365432415342003616054156403405
```

The graph6 record is reproduced so the example can be identified without the archive.

```
fseCKUQbC@okgBdQWQWdO@DO``IKCoQXKIY\QJAI_hHCxAHX?\SDJ_Qao]b@XgEDIgiBpRWMIX_tKg`qBtA`HFOS]QgYdOb_ibK?nOPgKD\W?mAqW\f@GSLjARK?_
```

The edge $01$ has exactly one common neighbour, 14. The pairs $(0,14)$ and $(1,14)$ have five and four common neighbours respectively. Consequently no automorphism interchanges 0 and 1. In every abelian Cayley graph reflection about the sum of two given vertices interchanges them. This example therefore has no abelian Cayley representation, in particular no circulant representation.

The W masks are $317009852160$ and $232745961726$. They describe the sets

```
8 9 10 12 13 14 17 22 24 25 26 27 30 31 32 35 38
1 2 3 4 5 6 7 11 15 16 18 19 20 21 23 28 29 33 34 36 37
```

Both need at least four colours. This eligible graph is eliminated by a positive witness.


## Replay

~~~sh
./fetch.sh      # once; about 100 MB from Zenodo
./check.sh      # or ../replay.sh --catalogue
~~~

`45.cert` (6.6 MB) and `47.cert` (6.3 MB) exceed the repository size limit and are omitted. [check.sh](check.sh) rebuilds them with the untrusted producer [search.cpp](search.cpp), which is deterministic (fixed seed and node budgets, about five seconds for both), and refuses to continue unless they match [OMITTED.sha256](OMITTED.sha256). It then compiles [Oracle A](oracle_a.cpp) and [Oracle B](oracle_b.rs) in three builds (regular, optimised with `NDEBUG`, and checked with sanitizers or overflow checks), requires byte-identical counts from both readers in every build, and runs the [controls](controls.py).

* Oracle A recursively colours one vertex at a time, exploiting symmetry of unused colours. Oracle B tries stable sets containing a fixed pivot and asks whether their complements are bipartite; it suffices to try maximal stable sets containing the pivot, since a colour class in a 3-colouring can be enlarged. On the order-39 example A uses recursive homogeneous-set search, and B computes maximum cliques in the graph and its complement by pivoted Bron–Kerbosch. Both test the exhibited colouring and the asymmetric edge.
* The controls include malformed graph6, out-of-range and intersecting sets, a forbidden vertex, colour conflicts, proper subsets that are 3-colourable, malformed decimal fields and bad example data. Both readers reject 46/46 distinct corrupted rows and accept three positive baselines.
* [search.cpp](search.cpp) is an untrusted certificate generator and [example.cpp](example.cpp) locates the illustrative graph. A search budget can affect which row is attempted; both readers make exact decisions without node cutoffs.

The catalogue excludes a specific symmetry class through a finite order. No timeout, heuristic failure or extrapolation from that class is used as a nonexistence proof.
