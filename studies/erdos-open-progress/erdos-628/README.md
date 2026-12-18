# Erdős #628

Open. No proof of the Erdős–Lovász Tihany conjecture and no counterexample was obtained. The results below prove the split for several graph families and parameter ranges, and they push any counterexample at the first open balanced pair $(4,4)$ into a narrower region. The structural arguments are written mathematics that has not been externally refereed; the finite checks are exact and independently replayed, and a small Lean development checks the deductions that connect them.

For a finite simple graph $G$ put $k=\chi(G)$ and assume $\omega(G)<k$. For $s,t\ge2$ with $s+t=k+1$, a *split* is a pair of disjoint vertex sets inducing chromatic numbers at least $s$ and $t$; unused vertices may be assigned to either side.

## Main results

| Scope | Result | Proof |
|---|---|---|
| Schrijver and Kneser graphs | Every admissible pair splits, with no finite cutoff. $SG(2r+s+t-3,r)$ packs induced copies of $SG(2r+s-2,r)$ and $SG(2r+t-2,r)$, whose chromatic numbers are $s$ and $t$ by Schrijver's theorem; both copies stay induced in the Kneser graph. | [Packing](SYMMETRIC.md#all-pairs-for-schrijver-and-kneser-graphs) |
| Even-order Cayley graphs | An automorphism with only even cycles gives an $(s,s)$-split whenever $\chi\ge2s-1$; translation by an involution is one, so every even-order Cayley graph with $\chi=7$ satisfies $(4,4)$. Ordinary Mycielskians at the required chromatic number satisfy $(4,4)$ and $(4,5)$. | [Symmetric graphs](SYMMETRIC.md#what-a-general-obstruction-would-require), [Mycielski lift](SYMMETRIC.md#a-lift-through-the-ordinary-mycielski-construction) |
| Any $(4,4)$ counterexample | It has $\alpha(G)\ge5$ and at least 23 vertices. Every induced subgraph on at most eight vertices would be 3-colourable, and a 4-chromatic nine-vertex subgraph would force $\alpha\ge6$ and order at least 27. The same argument gives $(4,t)$ for $\alpha\le4$ at $t=4,5,6$. | [Reductions](REDUCTIONS.md), [finite lemmas](critical/CRITICAL.md) |
| $\alpha(G)\le3$ | 35 parameter pairs split, listed below, including $(4,7)$, $(5,5)$, $(6,6)$ and $(7,7)$. For every $s\ge4$ and $t\ge\max(s,2s-7)$ a split exists whenever $\omega\le s+2$, and a nonsplit graph with larger cliques must satisfy an explicit inequality. | [Ranges](alpha/RANGES.md), [extension lemma](alpha/SIX.md), [six-clique case of $(4,7)$](alpha/FOUR_SEVEN.md) |
| Odd-order abelian Cayley graphs with a triangle | Every such graph with $\chi=7>\omega$ satisfies $(4,4)$. For order at least 49 no finite search is used, and the argument works whenever $\chi\ge7$. Small orders are handled by an elementary supplement, so no catalogue assumption enters. | [Band proof](odd/ABELIAN.md), [small orders](odd/SMALL.md) |
| Odd circulants through order 43 | Each of the 4,194,272 labelled distance sets at odd orders 11–43 is 6-colourable or splits; orders up to 9 are handled by hand. | [Circulant certificates](circulant/README.md) |
| Odd vertex-transitive graphs through order 47 | No counterexample to $(4,4)$. Each of the 832,662 catalogue graphs at the eight odd orders 21, 25, 27, 33, 35, 39, 45 and 47 is 6-colourable or has two disjoint 4-chromatic sides avoiding a prescribed vertex; the other prime orders below 47 reduce to circulants. This rests on the completeness of the Holt–Royle catalogue, which is an external input. | [Catalogue check](catalogue/README.md) |

Pairs proved for $\alpha\le3$ (endpoints inclusive):

| $s$ | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $t$ | 4–7 | 5–8 | 6–9 | 7–11 | 9–12 | 11–14 | 13–15 | 15–17 | 17–18 | 19 | 21 |

### How the bounds work

* **Clique exchange and odd wheels.** Under nonsplitting every $s$-clique has at least $t-1$ common neighbours, one in each colour class of the remaining graph; replacing clique members one at a time by outside common neighbours then shows $\omega<t$. For $(4,4)$ this forces every neighbourhood to be bipartite, since a shortest odd cycle in a neighbourhood plus its centre would save a colour. This is the Stiebitz clique method, in the form of [Longbrake and Tariq, Lemmas 2.2–2.3](https://arxiv.org/pdf/2406.15164).
* **Simultaneous covering.** If $F$ is a vertex-minimal 4-chromatic subgraph, every colour class outside it must contain, for **each** proper 4-colouring of $F$, a vertex seeing all four colours. Two independent enumerations exclude all seven locally bipartite critical types at orders seven and eight, every extension of the 124 order-nine types by up to five independent vertices, and show that a locally bipartite induced subgraph with $\alpha\le3$ and every seven vertices 3-colourable has at most eleven vertices. Peeling maximum independent sets from a hypothetical 7-chromatic counterexample then gives the order bound.
* **The $\alpha\le3$ ranges** combine the clique bound $n\le s+3(t-1)$, Gallai's decomposition of small critical graphs and Brooks' theorem; an averaging over $s$-subsets of a maximum clique gives inequality (1) of [RANGES.md](alpha/RANGES.md), which the Lean file checks across the table.
* **Odd abelian graphs.** A set with a disjoint automorphic image must be 3-colourable. A triangle at $0,u,v$ forces compatible colourings on neighbouring translates; a proper subgroup is handled through the quotient, and a generating triangle through the shortest relation in the triangular lattice, which yields two 3-colourable halves and contradicts $\chi=7$. The triangle-free case remains open.
* **Certificates.** For circulants, a four-clique certifies a split on every supermask by reflection, a `C` row a 6-colouring on every submask, and a `W` row a set disjoint from its negative that is not 3-colourable. For the catalogue, a `C` row 6-colours the graph and a `W` row gives two disjoint non-3-colourable sets avoiding vertex 0, which transitivity moves to any deleted vertex.

The catalogue contains eligible graphs that are not counterexamples. Order 39, record 6,919 has $\omega=3$, $\alpha=6$, $\chi=7$, admits no abelian Cayley representation, and is eliminated by an explicit split; the circulant on $\mathbb Z/29$ with distances $\{3,6,7,11,13,14\}$ is another.

### What remains

The $(4,4)$ conditions give no upper bound on the order of a counterexample, and the nine-vertex search is capped at five independent extension vertices; an uncapped exploratory run met surviving local patterns, so no unrestricted conclusion about nine-vertex cores follows. Under $\alpha\le3$ further pairs, including $(8,8)$, are unresolved here. Odd abelian Cayley graphs without triangles, odd circulants of order 45 and above outside the structural theorems, and vertex-transitive graphs of order 49 and above are untreated. An unrestricted theorem for every $s\le3$ would include the open double-critical branch $(2,5)$. No timeout, heuristic failure or extrapolation from a symmetry class is used as a nonexistence proof.

## Exact experiments and verification

Run from this directory with Python 3; the optional parts need `g++` (C++20), `rustc` and Lean 4.37.1 through elan.

~~~sh
./replay.sh                  # circulant readers in three Python modes, source audit
./replay.sh --critical       # structural enumerations, three C++ builds
./catalogue/fetch.sh         # once, before --catalogue
./replay.sh --all            # adds the catalogue check and the Lean replay
~~~

Python checks run under `python3 -I -B`, `-I -O -B` and `-I -B -W error` and must agree byte for byte; compiled checks run in three builds (regular, optimised with `NDEBUG`, and with library assertions, sanitizers or overflow checks) and must agree with each other and across builds. Binaries are built in a temporary directory and removed. [audit.py](audit.py) rejects assertions, floating-point literals or conversions, true division, proof holes and bytecode. The full transcript is [logs/replay.txt](logs/replay.txt).

| Check | Scope |
|---|---|
| [circulant/oracle_a.py](circulant/oracle_a.py), [oracle_b.py](circulant/oracle_b.py) | Two readers with no shared code derive coverage of all 4,194,272 distance sets at 17 odd orders, the order-29 example and 60 Schrijver packing instances. Both reject 38/38 corrupted certificates ([controls](circulant/controls.py)). |
| [critical/oracle_a.cpp](critical/oracle_a.cpp), [oracle_b.cpp](critical/oracle_b.cpp) | Canonical augmentation against degree-ordered matrices with a dictionary of labelled obstructions; no shared code or precomputed list of critical types. Pruning rules in [CRITICAL.md](critical/CRITICAL.md). |
| [catalogue/oracle_a.cpp](catalogue/oracle_a.cpp), [oracle_b.rs](catalogue/oracle_b.rs) | Independent graph6 decoding and 3-colourability tests over 832,662 graphs (28,770 colouring rows, 803,892 witness rows). Both reject 46/46 corrupted rows and accept three baselines. `45.cert` and `47.cert` exceed 5 MB and are rebuilt deterministically by [check.sh](catalogue/check.sh), then checked against [OMITTED.sha256](catalogue/OMITTED.sha256). |
| [lean/Transfer.lean](lean/Transfer.lean) | Core Lean only. Rainbow necessity, the independence-number and order deductions from explicitly stated finite hypotheses, and the numerical check of inequality (1) over all 35 table pairs. `#print axioms` reports at most `propext`, `Classical.choice`, `Quot.sound`; no proof holes; `leanchecker --fresh` passes. |

Lean checks deductions and range arithmetic only. Its order-23 deduction assumes the nine-vertex condition, which the separate finite check supplies at the small orders in question. The enumerations, catalogue completeness, the abelian argument and the general proof of the parameter ranges are not formalised.

## Problem record and prior work

The [problem page](https://www.erdosproblems.com/628), the [forum thread](https://www.erdosproblems.com/forum/thread/628) and the [formal-conjectures declaration](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/628.lean) give the same target; the latter labels the main problem open. [Song's survey](https://sciences.ucf.edu/math/zxsong/wp-content/uploads/sites/13/2022/02/Survey_V1.pdf) lists the unrestricted pairs $(2,2),(2,3),(2,4),(3,3),(3,4),(3,5)$, so there is no blanket result for $s\le3$. Balogh, Kostochka, Prince and Stiebitz prove the conjecture for quasi-line graphs and for independence number two; Brown and Jung give $(3,3)$; [Song](https://arxiv.org/abs/2607.20376) treats even-hole-free graphs. [Uyar, Section 3](https://aliuyar.dev/papers/math/graph-conjectures-lean-partial-results.pdf?v=c51048cb) gives the locally bipartite reduction for $(4,4)$, an antihole exclusion and an order bound of 21, which the specialisation to $(4,4)$ uses. [Eriksson](https://airr.science/papers/ARR-2026-2A2RYH4SE79NV8FX/) reports $(4,5)$ for $\alpha\le3$ with residual cases for $(4,6)$ and $(5,5)$, and there is a separate report on [$(4,4)$ with $\alpha\le3$](https://airr.science/papers/ARR-2026-46S8X3NY7391MBKW/). These are comparisons with named results; their Lean builds were not audited. The vertex-transitive data are the [Holt–Royle catalogue](https://doi.org/10.5281/zenodo.4010122) (CC BY 4.0), fetched rather than redistributed.

As of 18 December 2026 no complete resolution was found on the problem page, the forum or in the public repositories searched; this is a dated, bounded negative finding. No claim of priority is made.
