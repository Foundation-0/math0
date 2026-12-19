# Erdős #151

Open · 18 December 2026

> For a graph $G$ let $\tau(G)$ denote the minimal number of vertices that include at least one from each maximal clique of $G$ on at least two vertices (sometimes called the clique transversal number). Let $H(n)$ be maximal such that every triangle-free graph on $n$ vertices contains an independent set on $H(n)$ vertices. If $G$ is a graph on $n$ vertices then is $\tau(G)\leq n-H(n)$?

([erdosproblems.com/151](https://www.erdosproblems.com/151); [formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/151.lean).)

No proof for arbitrary graphs and no counterexample was found. The results below are all-orders theorems for restricted classes, structural constraints on a counterexample, and exhaustive checks on symmetric families.

Write $\beta(G)=n-\tau(G)$, the largest **good** set: one containing no inclusion-maximal clique of $G$ of order at least two (lone edges count, isolated vertices do not, and a triangle inside a larger clique imposes nothing). The question is whether $\beta(G)\ge H(n)$, where $H(n)=\max\{k:R(3,k)\le n\}$. For triangle-free $G$ goodness is independence and the bound holds by definition; for general $G$ the largest induced triangle-free subgraph is a different quantity.

## Main results

| Scope | Result | Where |
|---|---|---|
| Near-triangle-free graphs | Any graph that becomes triangle-free after deleting at most **eight** edges satisfies #151, at every order. So every counterexample needs at least nine edge deletions to become triangle-free. Also: if every triangle has two vertices in a fixed set of at most ten vertices. | [edits/](edits/README.md) |
| $K_4$-free graphs | #151 holds when every vertex has at most **eight** incident edges lying in triangles (other degrees unrestricted), and under a wider condition allowing some unbounded triangle degrees. | [TRIANGLE_DEGREE.md](proofs/TRIANGLE_DEGREE.md) |
| A least counterexample | Has $n=R(3,k)$, $\beta=k-1$, $\alpha,\Delta\le k-1$, is connected, satisfies a one-edge inequality, and if $K_4$-free has $R(3,k)-R(3,k-2)\le2k-11$. | [REDUCTIONS.md](proofs/REDUCTIONS.md) |
| Arbitrary graphs | A selection of triangles through induced diamonds gives $\beta\ge n(p-\ell p^2/2-Mp^3/3)$; it implies #151 for **all sufficiently large strongly regular graphs** (no explicit onset). | [DIAMONDS.md](proofs/DIAMONDS.md) |
| Circulants | Every circulant on $n\le68$ vertices: 51,539,607,549 distance sets, 752,475 explicit witness orbits. | [circulant/](circulant/README.md) |
| Cayley graphs | Every Cayley graph of the dihedral group of order $2m$ and of $C_m\times C_2$ for $2\le m\le45$ (orders to 90), and of $\mathbb F_2^r$ for $r\le7$ (orders to 128). | [cayley/](cayley/README.md) |
| A 41-vertex equality graph | An induced subgraph of Exoo's 46-vertex graph plus one edge has one triangle, 173 lone edges and $\tau=31=41-H(41)$. All 336,610 graphs obtained by toggling one or two vertex pairs satisfy the bound, even with $\alpha\ge10$. | [witness41/](witness41/README.md), [edits/](edits/README.md) |
| Planted cliques | Completing any disjoint family of vertex sets to cliques in a triangle-free graph never violates #151, at any order. | [REDUCTIONS.md](proofs/REDUCTIONS.md#clique-partitions) |
| Punctured Ramsey seeds | Lower bounds on $\beta$ for arbitrary extensions of six Ramsey graphs with up to two vertices deleted; every order-40 extension of a twice-punctured 39-vertex seed satisfies #151. | [seeds/](seeds/README.md) |
| The Dudek–Rödl graph $G(941,5)$ | Every induced subgraph on $476\le m\le941$ vertices, and every graph containing one as a spanning subgraph, satisfies #151. | [folkman/](folkman/README.md) |
| Other families | All blow-ups of the 41-vertex graph; all sufficiently large substitutions with parts of size at least three; Kneser and Johnson graphs; Mycielski graphs; Paley graphs; some named strongly regular graphs. | [FAMILIES.md](proofs/FAMILIES.md) |

## How the arguments work

Four sources of good sets do most of the work: independent sets, open neighbourhoods ($\beta\ge\Delta$), heredity (a good set of an induced subgraph is good in $G$), and **triangle-free certificates**. If a triangle-free spanning subgraph contains an edge of every required clique, its independent sets are good, so $\beta\ge H(n)$ outright. A two-colouring of the triangle edges without monochromatic triangles gives such a certificate.

* The **eight-insertion theorem** builds certificates directly. When the inserted edges are triangle-free they form one colour. When they span at most ten vertices, a pentagon homomorphism handles 4-colourable cores and an exhaustive census of all 12,005,168 graphs on ten vertices (and all smaller ones) handles the rest. In the remaining case a triangle of insertions plus a forest is recoloured along a bipartition.
* The **$K_4$-free theorem** is a minimal-counterexample argument for the colouring: a two-centre recolouring bounds every edge to three triangles, Hall's theorem then assigns triangles to edges and a directed even cycle gives the colouring, and the forced cubic links are Wagner graphs whose four-cycles seed the matching.
* The **least-counterexample constraints** delete a vertex, or both ends of a triangle edge, together with most of their neighbourhoods, keeping a good set chosen in the link by minimality; the remainder must fall below $R(3,k-1)$ or $R(3,k-2)$.
* The **diamond estimate** selects, in each link, at most $a+\sqrt{aw}$ edges meeting all maximal cliques ($a$ vertices, $w$ induced three-vertex paths), lifts them to triangles through a random vertex order, and then samples vertices. In a strongly regular graph the number of induced diamonds is at most $\mu nd^2/4$, which gives $\beta\ge\tfrac{2}{3\sqrt2}n^{5/9}$ against $H(n)=O(\sqrt{n\log n})$.
* The **symmetric families** fall to neighbourhoods when the degree is at least an upper bound for $H(n)$, to certificates when triangles are confined, and otherwise to explicit good sets checked by an independent program. For $\mathbb F_2^7$, hyperplane averaging and a character-sum bound reduce to 49,859 normalised patterns, and the 15 exceptions share one structural proof.
* For **$G(941,5)$**, an exact bound $\lambda_{\min}>-24.18$ forces a large induced degree on every vertex subset of size at least 476, and explicit triangle-free comparison graphs show that this degree is at least $H(m)$.

## What remains

Nothing here reduces a counterexample to one of the excluded classes. A least counterexample has order exactly $R(3,k)$ and small $\alpha$ and $\Delta$, but the inequalities in [REDUCTIONS.md](proofs/REDUCTIONS.md) would rule it out only if the Ramsey differences $R(3,k)-R(3,k-1)$ and $R(3,k)-R(3,k-2)$ were known to be larger than current bounds guarantee. Triangle-free certificates cannot exist in every graph: a $K_4$-free edge-Folkman graph has none, so a general proof must also use something like neighbourhoods. The diamond estimate is weak when lone edges are numerous or when diamonds overlap heavily. The colouring argument stops at links containing triangles; an explicit eight-vertex link where extension of a prescribed boundary colouring fails is given in [TRIANGLE_DEGREE.md](proofs/TRIANGLE_DEGREE.md#where-the-link-argument-stops). The finite searches say nothing about non-Cayley graphs of the same orders.

## Verification

Run from this directory with Python 3.10 or later (`./replay.sh`, add `--lean` for Lean 4.36.0). The script runs every Python checker under `python3 -I -B`, `-I -O -B` and `-I -B -W error`, compares the three outputs byte for byte and each output with the saved table, audits the sources (no bare `assert`, no float or complex literals or conversions, `/` only as a path join, only `math.comb`), and fails on any bytecode cache. It ends with `MODE_PARITY=3/3` and `PYCACHE=0`. Logs: [base](logs/base.txt), [optimized](logs/optimized.txt), [warnings as errors](logs/warnings.txt), [combined with `--lean`](logs/replay.txt).

The C++ searches and the two omitted certificate streams (`circulant/circulant-witnesses.tsv`, 28.6 MB, and `cayley/certificates.txt`, 98 MB) are rebuilt by `bash regenerate.sh` (C++20 with OpenMP, about four minutes on 16 threads), which checks them against [OMITTED.sha256](OMITTED.sha256), reruns the independent checkers and compares every saved table; see [logs/regenerate.txt](logs/regenerate.txt).

| Check | Scope | Controls |
|---|---|---|
| [tight_oracle.py](witness41/tight_oracle.py) | $\tau(G_{41})=31$ by a general solver independent of the planting formula | recomputes all 41 vertex-deleted subgraphs ($\tau=30$ each) |
| [plant.py](witness41/plant.py), [equality.py](witness41/equality.py) | all 610 edge and 10,660 triple plantings; optimum counts by trace on the triangle | |
| [check_slack.py](seeds/check_slack.py) | all 9,056 seed punctures, witnesses and budgets | |
| [profiles.py](seeds/profiles.py), [check_profiles.py](seeds/check_profiles.py) | maximum profile packings for all 781 punctures of the 39-vertex seed; two implementations | |
| [check_binary.py](cayley/check_binary.py) | all 49,859 normalised patterns for $\mathbb F_2^7$ | |
| [quotient.py](folkman/quotient.py), [walkcheck.py](folkman/walkcheck.py), [controls.py](folkman/controls.py) | $G(941,5)$ spectral bound and comparison graphs; two independent programs | 52 corruptions rejected by both |
| [check_circulant.cpp](circulant/check_circulant.cpp) | all 752,475 witness rows and 96,778 triangle-free rows; orbit coverage | via `regenerate.sh` |
| [verify.cpp](cayley/verify.cpp) | 4,242,565 dihedral witness rows plus orbit and pattern coverage | via `regenerate.sh` |
| [edit.cpp](edits/edit.cpp), [support.cpp](edits/support.cpp) | 336,610 edits of $G_{41}$; all graphs on at most ten vertices; single implementations | via `regenerate.sh` |
| [Lean](lean/README.md) | the two deterministic selection lemmas of the diamond estimate | `propext`, `Classical.choice`, `Quot.sound` only |

The hand proofs in [proofs/](proofs/) and the non-computational parts of each note have not been formally verified or refereed. Passing these checks does not establish #151.

## Problem record and prior work

The question is due to Erdős and Gallai ([Er88, p. 82](https://www.renyi.hu/~p_erdos/1988-27.pdf#page=2)), who could not make progress even for $K_4$-free graphs, and appears as Problem 1 of [Erdős, Gallai and Tuza (1992)](https://www.sciencedirect.com/science/article/pii/0012365X92906815). On the [forum thread](https://www.erdosproblems.com/forum/thread/151), post 9162 reports SAT verification through 22 vertices, with an incomplete search at 23 and tight triangle-containing examples at several small orders, and post 9214 with [proof claim 369](https://www.erdosproblems.com/forum/thread/151/proof-claims#proof-claim-369) reports a proof through 39 vertices by a minimal-counterexample and triangle-edge incidence argument. 21ybv's unrefereed preprints claim the inequality [through 46](https://doi.org/10.5281/zenodo.24752512) and [for all $n<R(3,13)$](https://doi.org/10.5281/zenodo.24753679); they were not verified here and none of the finite claims is used as an input. The two-endpoint deletion in [REDUCTIONS.md](proofs/REDUCTIONS.md) follows their Lemma 10.6. [Other reductions and a high-rank obstruction](https://gist.github.com/econman-aristotle/5ac553b14df92b204a530980b90396a3) and a released attempt in [1337isnot1337/solved-conjectures#228](https://github.com/1337isnot1337/solved-conjectures/issues/228) also leave the question open.

The 41-vertex graph comes from [Exoo's 46-vertex Ramsey graph](https://cs.indstate.edu/ge/RAMSEY/g.3.11.46); the seeds and comparison graphs come from the [Ramsey Graph Repository](https://www.ramseygraphs.org/). Ramsey bounds are from [Radziszowski's survey, revision 18](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf) and [Angeltveit](https://doi.org/10.37236/12936) ($R(3,10)\le41$, so $H(41)=10$). The Folkman graph is from [Dudek and Rödl](https://rucinski.home.amu.edu.pl/tra/zima11/DR.pdf). The asymptotic arguments use [Hefty, Horn, King and Pfender](https://arxiv.org/abs/2510.19718), [Shearer](https://doi.org/10.1016/0012-365X(83)90273-X) and [Joret, Micek, Reed and Smid](https://arxiv.org/pdf/2006.11353). No claim of priority is made.
