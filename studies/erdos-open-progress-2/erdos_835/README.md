# Erdős #835

Open · 18 December 2026

No colouring and no impossibility proof was obtained. The results below restrict how a colouring at the first open parameter $k=16$ could look (its symmetry group, its linear and algebraic descriptions, its local counts) and give two compatible partial colourings. None of them decides the existential question.

## Exact question

The statement on [erdosproblems.com/835](https://www.erdosproblems.com/835):

> Does there exist a $k>2$ such that the $k$-sized subsets of $\{1,\ldots,2k\}$ can be coloured with $k+1$ colours such that for every $A\subset \{1,\ldots,2k\}$ with $\lvert A\rvert=k+1$ all $k+1$ colours appear among the $k$-sized subsets of $A$?

Equivalently, is $\chi(J(2k,k))=k+1$ for some $k>2$? The [formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/835.lean) also records the existential question as open. A colouring is the same as a partition of the $k$-sets into $k+1$ disjoint Steiner systems $S(k-1,k,2k)$, and in every surviving case complementary $k$-sets have the same colour. Known results leave only $k=p-1$ with $p\ge17$ prime ([reductions](notes/REDUCTIONS.md)). At $k=16$ there are $\binom{32}{16}=601{,}080{,}390$ blocks to colour with 17 colours.

## Main results

| Scope | Result | Proof |
|---|---|---|
| Symmetry at $k=16$ | The group of point permutations that permute the colour classes of a colouring acts faithfully on the 17 colours and has order in $\{1,3,5,7,15,17,21\}$ (order 21 only non-cyclically). If it is transitive on colours it is cyclic of order 17, acting as one 17-cycle with 15 fixed points. | [SYMMETRY.md](notes/SYMMETRY.md) |
| Binary linear measurements, $k\ge8$ | Even one colour class cannot be recognised, by any decoder, from fewer than $2k-2$ independent binary linear measurements of the incidence vector; at rank $2k-2$ only complements can be identified. At $k=16$ this is 30 bits. | [BINARY_MEASUREMENTS.md](notes/BINARY_MEASUREMENTS.md) |
| Additive encodings, $k=16$ | Any abelian-group weighting from which the colour (or one class) is a function of the weight sum needs $\ge\binom{32}{3}=4960>17^3$ group elements; the order needed grows superpolynomially in $k$. | [BINARY_MEASUREMENTS.md](notes/BINARY_MEASUREMENTS.md) |
| Determinant formulas, every field | No colouring has the form $c(S)=[\det[H;f]_S:\det[H;g]_S]$ with $k-1$ shared rows $H$, over any field. Without shared rows, two arbitrary $k\times2k$ matrices would both have to be totally isotropic for one nonsingular diagonal form, and in characteristic 2 their row spaces must meet. | [DETERMINANTS.md](notes/DETERMINANTS.md) |
| Polynomial formulas | In characteristic 0 or $p=k+1$, every nonconstant recoding of the colours by field elements has degree exactly $k$ in the point indicators; with a denominator of degree $d<k/2$ the numerator needs degree $\ge k-d$. | [POLYNOMIALS.md](notes/POLYNOMIALS.md) |
| Local counts at a fixed block | All two-block Venn counts relative to one fixed third block are determined by its colour, even with one point marked. For example at $k=16$, for any two points $x,y$ and colours $i\ne j$, exactly 570,285 sets $T$ have $c(T+x)=i$, $c(T+y)=j$. These counts are integers at **every** odd prime $p=k+1$, so the test excludes no parameter. | [ANCHORS.md](notes/ANCHORS.md), [ARITHMETIC.md](notes/ARITHMETIC.md) |
| Local Latin squares | At $k=16$ at most $2/17$ of the neighbourhood Latin squares $L_B$ can have all rows of one sign, and on average at least a third of the row-pair/symbol tests fail to lie on a $2\times2$ subsquare. | [LATIN.md](notes/LATIN.md) |
| Partial colourings at $k=16$ | A cyclic 17-colouring of 43,384 blocks (2,552 per colour) with no repeated colour in any 17-set, verified by two independent checkers. Separately, a partition of all 969 triples on a 19-point derived set into 17 Steiner triple systems, joined to the outer layer, gives a compatible domain of 5,474 blocks. | [CONSTRUCTIONS.md](notes/CONSTRUCTIONS.md) |
| Cyclic restriction | In a translation-equivariant colouring, at most one of the eight directions of 3-term progressions can carry an additive table $h(z_i+z_j)$ (exhaustive search, no budget). | [CONSTRUCTIONS.md](notes/CONSTRUCTIONS.md#3-additive-tables-are-rare-in-cyclic-colourings) |

### How the arguments work

* **Symmetry.** The number of blocks of a given colour through any set of fewer than $k$ points does not depend on the colour. A colour-fixing element of prime order $q$ would therefore need $q\mid k$ and $k/q\equiv-1\pmod q$, impossible at $k=16$. Equivariant bijections between the 17 points outside an invariant 15-set and the palette pin down the colour cycle type of each point cycle type; a short sieve, an odd-matching argument for $q=11,13$, the involution obstruction of Yi Yu and Sylow counting finish the order bound.
* **Measurements.** The centred indicator of a Steiner system is an eigenvector of the Walsh transform, which gives the exact number of same-colour pairs at every difference. No proper nonzero even difference is a period, which forces the rank bound; equal weight sums of small disjoint sets would force too many equal-colour pairs, which forces the group-order bound.
* **Determinants.** Normalising at one block turns the exchange colours into a matrix $M$ with $M^{-1}=-M^{T}/s^2$. Comparing two adjacent blocks then makes $k-1$ distinct field elements have equal squares, impossible for $k\ge4$ in any characteristic.
* **Counts.** The weighted counts over pairs of blocks are relative invariants of $\mathrm{GL}_2\times\mathrm{GL}_2$ acting on the two membership bits, so they are determined by diagonal values, which the shell identities compute. The three-block term is a coefficient of a power of the Cayley hyperdeterminant. A $p$-integral fractional design then proves integrality for every prime.
* **Constructions.** The only transitive symmetry left is the cyclic one, so the searches fix a 17-cycle and 15 fixed points and solve exact-cover problems on derived designs and on the layers with few moving points.

### What remains

A full answer needs either a partition of the $k$-sets into $p$ disjoint $S(p-2,p-1,2p-2)$ for some prime $p\ge17$, or a proof that none exists for every such prime. None of the counting, spectral or arithmetic tests here or in the cited work excludes even a single $S(15,16,32)$, and the symmetry, measurement and formula restrictions do not apply to arbitrary colourings. The 43,384-block domain leaves 601,037,006 blocks uncoloured, including 29 of the 40 translation orbits of moving triples and every block with 4 to 13 moving points; the bounded extension searches stopped without deciding whether these can be added. The lift of the 969-triple system to quadruples was not decided within 4,000,000 nodes.

## Verification

Run from this directory with Python 3.11 or later; `--lean` also needs Lean 4.36.0 and the Mathlib pinned in [../lean-env](../lean-env).

~~~sh
./replay.sh
./replay.sh --lean
~~~

The script runs every checker under `python3 -I -B`, `-I -O -B` and `-I -B -W error`, compares the three outputs byte for byte, fails on any `.pyc` or `__pycache__`, and audits every Python source for bare `assert`, float or complex literals and conversions, and true division. It prints `MODE_PARITY=3/3` and `PYCACHE=0`. Logs: [base](logs/base.txt), [optimised](logs/optimized.txt), [warnings as errors](logs/warnings.txt), [full replay with Lean](logs/replay.txt). All arithmetic is exact integer arithmetic.

| Check | Scope | Controls |
|---|---|---|
| [symmetry_sieve.py](checks/symmetry_sieve.py) | All prime cycle types at $k=16$ and the orbit-count bounds | 0 (enumeration; reproduced independently in Lean) |
| [check_local.py](checks/check_local.py) | The outer cover (4,114 blocks), the 153-edge and 969-triple derived partitions with every star, and the 5,474-block join with every adjacent pair | 30 mutated matchings rejected |
| [check_syndromes.py](checks/check_syndromes.py) | Identity (2) of the measurement note for every even difference of systems at $k=2,4,6$; the additive thresholds for 9 values of $k$ | 14 mutated $S(3,4,8)$ rejected |
| [check_profiles.py](checks/check_profiles.py) | Pointwise and marked counts against all pairs in an $S(3,4,8)$; integrality and symmetry divisibility of all Venn profiles and colour patterns for $p=3,5,7,11,13,17,19,23,29,31$ (4,401 profiles at $k=16$) | 6: the test fails at composite $p=9,15,21,25,27$ and with a perturbed hyperdeterminant coefficient |
| [cyclic_restriction.py](checks/cyclic_restriction.py) | The 3,857 matchings, 8 transition functions and all $7\times64$ two-direction cases of the additive restriction; recomputes `seed.txt` | 0 |
| [verify_stars.py](checks/verify_stars.py) | All 43,384 blocks through their 300,952 touched 15-sets | 30 collisions rejected |
| [verify_tops.py](checks/verify_tops.py) | The same domain through its 300,952 touched 17-sets, by separate code | 30 collisions rejected |
| [Lean](lean/README.md) | Eleven theorems: the finite arithmetic above, the full cycle-type table, and the field lemma closing the determinant argument. Build and axiom report: [Lean section of logs/replay.txt](logs/replay.txt); no `sorry`, standard axioms only | — |

The negative controls test the checkers, not the missing parts of a colouring. The search programs and their reproduction commands are in [search/](search/README.md); `orbit_search.cpp` and `extend_triples.py` were rerun and reproduced the saved data byte for byte. Every proof in the notes is written mathematics checked by hand and by the finite tests above; apart from the Lean arithmetic it is neither formalised nor refereed.

## Problem record and prior work

The problem is due to Erdős and Rosenfeld ([Er74d], p. 283). The problem page notes the case $k=2$ is trivial and records $3\le k\le8$ as excluded by [Brouwer's table](https://aeb.win.tue.nl/graphs/Johnson.html) of Johnson-graph chromatic numbers. When read on 18 December 2026 the [forum thread](https://www.erdosproblems.com/forum/thread/835) had nine comments and no proof claims.

* Jie Ma and Quanyu Tang proved the composite exclusion ([note](https://github.com/QuanyuTang/erdos-problem-835/blob/7f131832bab5abfc903014ddb61efff21d56ae01/On_Problem_835.pdf), [post 2641](https://www.erdosproblems.com/forum/thread/835#post-2641)); Thomas Bloom (post 2644) and Yaël Dillies (post 3782, on the formal-conjectures entry and odd $k$) commented on its scope. An extrapolation to almost all $k\le500$ (post 2627) was withdrawn because of inexact arithmetic.
* Complement closure is due to edkirkby, via Walsh transforms (post 4769), with a check by Kenta Kitamura (post 6746). The exclusion of $k=10,12$ through $S(4,5,15)$ and $S(4,5,17)$ is in post 6580 (athvedt), using the [nonexistence results for these orders](https://pottonen.kapsi.fi/nonexistence.pdf#page=6).
* veljjanoski (post 9122) ruled out a single $S(15,16,32)$ invariant under $\mathrm{AGL}(5,2)$ or $\mathrm{PGL}(2,31)$ and left $\mathrm{PSL}(2,31)$, $\mathrm{A\Gamma L}(1,32)$ and $\mathrm{AGL}(1,32)$ undecided; post 9219 excludes symmetry of a partition under prime orders 19, 23, 29, 31. These are results about different objects from the group bound above and were not recomputed here.
* The involution case of the symmetry bound is the $k=16$ case of [Yi Yu's obstruction](https://doi.org/10.5281/zenodo.24702045), reproved in the note.
* The cubic tensor, SDP and Latin conditions were studied in the [November 2026 notes](https://github.com/1337isnot1337/solved-conjectures/tree/7c2602b564c79f0c412bf220cbe8dc68d382169c/research/bounty-continuation-2026-11-21/erdos835) of the 1337isnot1337/solved-conjectures project ([issue 236](https://github.com/1337isnot1337/solved-conjectures/issues/236)); the anchor identities refine their symmetrised three-block calculation, and their three-point SDP optimum is cited, not reproduced.
* [The Bertram report](https://github.com/dennisonbertram/erdos-835-conjectural-resolution) conjectures $\chi(J(2k,k))\ge k+2$, excludes an involution of $S(4,5,21)$ fixing five points, and also searches cyclic derived systems.

These sources and the [0thernes tracker](https://github.com/0thernes/unsolved-mathematics) record the problem as open; this cannot exclude unpublished work. No claim of priority is made.
