# Erdős #155

Open. Let $F(N)$ be the largest size of a Sidon subset of $\{1,\ldots,N\}$; the question is whether $F(N+k)\le F(N)+1$ for every fixed $k$ and all large $N$. The cases $k\le2$ are proved in Lean, and $k=3$ reduces to whether the optimal Golomb ruler lengths jump by exactly 2 only finitely often. Every argument that looks only at the two ends of an optimal ruler provably stops at $k=2$. The non-local results below constrain any double jump through the whole ruler, but no fixed $k\ge3$ is settled, nor is there a construction of infinitely many exceptions. The written arguments have not been externally refereed.

## Main results

Write $L_t$ for the least length of a $t$-mark Sidon set ([A003022](https://oeis.org/A003022)) and $R(t)=\lfloor5t/2\rfloor+\lfloor t/10^8\rfloor+1$.

| Scope | Result | Proof |
|---|---|---|
| $k\le2$ | $F(N+1)\le F(N)+1$ for all $N$, and $F(N+2)\le F(N)+1$ for all $N\ge1$ (false at $N=0$). Stated against the formal-conjectures definitions. | [Theorem 2](ENDPOINT.md#theorem-2-k--1-and-2-lean), Lean |
| Endpoint windows | $F(N+k)\le F(N)+m$ for $k\le c_m$, $N\ge k$, with $c_m=2,7,13,23,36,52$ for $m=1,\ldots,6$. For $m\ge4$ this beats the forum's $g(k)$ bound (widths $22,34,51$); for example $F(N+23)\le F(N)+4$ where $g(23)=5$. Each $c_m$ is sharp for endpoint-only arguments. | [Theorem 3](ENDPOINT.md#theorem-3-sharp-endpoint-local-bounds) |
| $k=3$ | $F(N+3)\ge F(N)+2$ for $N\ge3$ iff $N=L_t$ with $L_{t+1}=L_t+2$, and the optimal ruler then has end pattern $\{0,1,L-2,L\}$ or its mirror. Since $\mathrm{Local}(1,h)$ holds for every $h\ge2$, no endpoint-window argument reaches $k\ge3$. | [Theorem 4](ENDPOINT.md#theorem-4-structure-of-k--3-violations), [barrier](ENDPOINT.md#barrier-why-k--3-is-out-of-reach-of-local-methods) |
| Modular constructions | Any modular Sidon set with $t\ge10^9$ marks has largest two-step cyclic gap $H_2>R(t)$, a strict improvement on the elementary $5t/2$. So if $M-N\le R(t)$, some rotation puts $t-1$ marks in $N$ positions. Arbitrary subsets of Singer, Bose–Chowla and Ruzsa sets are included. | [§1](NONLOCAL.md#1-the-cyclic-theorem), Lean |
| Any integer witness | If $A\subset[1,N+k]$ is Sidon with $t\ge F(N)+2$ marks and $t\ge10^9$, then $[N+k,N+R(t)]\subset D^+(A)+D^+(A)$. After deleting any one mark, $[N+k,N+\lfloor(3t-8)/2\rfloor]$ is still covered ($t\ge3$). Translating any subset of the survivors is blocked by exactly two explicit sum relations, which force a directed path between the end windows and interval coverage across every large internal gap. | [§2](NONLOCAL.md#2-consequences-for-arbitrary-integer-witnesses), Lean |
| Square-root widths | $\frac1X\sum_{n\le X}[F(n+\lfloor\varepsilon\sqrt n\rfloor)-F(n)]\to\varepsilon/2$ for every fixed $\varepsilon\ge0$. For any widths eventually at most $\varepsilon\sqrt n$, starts with gain at least two have upper density at most $\varepsilon/4$, hence zero for $o(\sqrt n)$ widths. A finite form holds on every interval of starts. | [§3](NONLOCAL.md#3-record-counting-at-the-square-root-scale), Lean with $F(n)\sim\sqrt n$ as hypothesis |
| One 13-mark ruler at $N=112$ | $\{1,2,13,19,22,45,49,59,84,100,108,113,115\}$ has the $k=3$ end pattern, yet after any one deletion no translation of any subset of the survivors gives 12 Sidon marks in 112 sites. A competing ruler shows $F(112)\ge13$, so it is not a double-jump witness; it marks where a universal deletion-and-translation argument fails. | [§2](NONLOCAL.md#a-finite-limit-of-the-entire-two-part-translation-method), Lean kernel certificate |
| Cyclic scan | Over 30 Singer, Bose and Ruzsa inputs with prime base at most 31, 4,838 unit multipliers and the equivalent of 3,091,754 affine images, no input with at least five marks survives all multipliers for a full gain of two at $k=3$ or $4$. | [§4](NONLOCAL.md#4-counterexample-search-and-what-the-shift-test-certifies) |

### How the bounds work

* $F(N)=\max\{t:L_t\le N-1\}$, so for each fixed $k$ the question is exactly whether the record gaps $G_t=L_{t+1}-L_t$ are eventually at least $k$. An optimal ruler with a double jump must leave, after every split of its two end windows, enough marks outside the middle; minimising the window width $h$ over pairs of end pieces with disjoint difference sets gives $c_m$. The pair $\{0,1\}$, $\{0,2\}$ is already feasible for every $h\ge2$, which is why the endpoint method cannot exclude $G_t=2$.
* Cutting a modular Sidon set at its largest $d$-step gap leaves $t-d+1$ marks on $M-H_d+1$ sites, and the $t$ gaps of each layer are distinct with sum $dM$. If $H_2\le R(t)$, the first two layers are nearly packed intervals; an exact deficit identity bounds their holes, a transport inequality carries this to six layers, and a semicircle count shows that seven points on a circle of circumference $4t$ cannot have the circular-distance sum that six packed layers would force.
* An integer witness that missed some $M\ge N+k$ as a sum of two positive differences would reduce modulo $M$ to a modular Sidon set of the same size, which the cyclic theorem forbids. Colouring a subset and translating it gives an exact two-case obstruction; taking the reachable set from the left window as the colour class produces the directed path.
* The average theorem counts, for each rank $j$, the starts $n$ with $F(n)\le j<F(n+w(n))$; these form an interval after the first one, bounded above by $w$ and below by the previous width, and $F(n)\sim\sqrt n$ squeezes the sum.

### What remains

For $k=3$ a large witness must have $D^+(A)+D^+(A)$ covering the interval above, a shorter interval after every deletion, and every fitting two-part displacement must fail. These requirements did not yield a contradiction: pair sums have enough room to cover intervals of order $t$, and ordinary Sidonicity gives no modular reduction inside that interval. In the other direction, every Singer, Bose or Ruzsa cut near $q^2$ in the exclusion range has a competing cut with the required number of marks, and outside that range a counterexample would still need an upper bound on all integer competitors at the shorter length along an infinite sequence. The mean and density estimates allow infinitely many isolated exceptions. What is missing is divergence of $G_t$, or a bounded subsequence of it.

## Exact experiments and verification

Run from this directory with Python 3, a C11/C++17 compiler and GNU coreutils; the Lean step needs elan.

~~~sh
./replay.sh          # about twelve minutes
./replay.sh --lean   # also lake build and three fresh kernel replays
~~~

Every Python program runs under `python3 -I -B`, `-I -O -B` and `-I -B -W error`, and each output is compared byte for byte with the compiled independent implementation. Compiled oracles are built in a temporary directory and removed. [audit.py](audit.py) rejects `assert` statements, true division, float literals and conversions in the Python, floating types and literals in the C and C++, proof holes or axiom declarations in the Lean, and any cached bytecode. Transcripts: [replay](logs/replay.txt), [endpoint](logs/endpoint.txt), [cyclic](logs/cyclic.txt), [translation](logs/translation.txt), [window search](logs/local_gap.txt), [second window search](logs/local_gap2.txt) and its [Python run](logs/local_gap2_py.txt), [audit](logs/audit.txt).

| Check | Scope |
|---|---|
| [endpoint/oracle_a.c](endpoint/oracle_a.c) and [oracle_b.py](endpoint/oracle_b.py) | $L_1,\ldots,L_{11}$, $F(1),\ldots,F(73)$, Theorem 1 for $k\le23$, $c_m$ and $w_m$ for $m\le4$, both $k=3$ patterns, Theorems 3 and 5 in range, and [40 claims](endpoint/claims.txt): 10 true, 30 negative controls, all rejected. |
| [endpoint/local_gap.c](endpoint/local_gap.c), [local_gap2.cpp](endpoint/local_gap2.cpp) and [local_gap2.py](endpoint/local_gap2.py) | The $m=5,6$ rows of the $c_m$ and $w_m$ table. `local_gap.c` builds all of $P$ and then all of $Q$; `local_gap2.cpp` (and, for $m=5$ only, `local_gap2.py`) builds both level by level using the equivalent dominance form $p_j\le h-q_{m-j}$ of the split inequalities, with the known minimal Sidon lengths $0,1,3,6,11,17,25,34$ as a pruning bound. Replay requires the two to agree on the last infeasible and first feasible width: $c_5=36$ ($h=35$ infeasible), $c_6=52$ ($h=51$ infeasible), $w_5=34$. $w_6=51$ is checked by `local_gap.c` alone. |
| [cyclic/oracle_a.cpp](cyclic/oracle_a.cpp) and [oracle_b.py](cyclic/oracle_b.py) | 30 cyclic inputs from [make_inputs.py](cyclic/make_inputs.py) (regenerated and compared in all three modes), every unit image and additive shift; inequality (4) of §3 on 552,750 parameter tuples; all 2,884 triples $(N,k,A)$ with $N\le20$, $N+k\le25$ and $\lvert A\rvert=F(N)+2$, with 12,990 deletions and 203,360 displacement assignments; 12,532 gap representations and 598 robust-interval memberships on the 26-mark optimal ruler at $N=480$, $k=13$; [44 claims](cyclic/claims.txt): 12 true accepted, 32 negative controls rejected. |
| [translation/block.cpp](translation/block.cpp) and [moves.py](translation/moves.py) | Zero successful (deletion, shift, subset) triples for the 13-mark ruler at $N=112$; 23, 1 and 5 successes for the optimal 8, 10 and 11-mark rulers, and 6,048 for the competing 13-mark ruler, as controls ([inputs](translation/test.txt)). [prospect.cpp](translation/prospect.cpp) only selected the input. |
| [Lean](lean/) | Eleven-file development below. [lean/check.sh](lean/check.sh) builds it and runs `leanchecker --fresh`, but its logs are not committed (`*.log` is ignored by git) and no CI job builds this lake project, so nothing in the repository currently records a successful build. |

The two implementations in each pair share no code or tables of answers; they share the specification, inputs and claim files, and the public optimal-ruler data. Optimality of the 26-mark ruler is external ([distributed.net](https://faq.distributed.net/cache/229.html), A003022) and is not established here. The cyclic scan is finite and covers neither arbitrary fields nor arbitrary integer rulers.

### Lean

Lean 4.33.1 with the Mathlib revision pinned in [lean/lake-manifest.json](lean/lake-manifest.json); run `lake exe cache get` in `lean/` once. [audit.py](audit.py) checks that no file has a proof hole, `native_decide` or an axiom declaration. [lean/check.sh](lean/check.sh) is meant to build the files and run `leanchecker --fresh` on the three root modules `Exclusion`, `OrbitExamples` and `Rigid`, which import everything else; no build or `leanchecker` log is committed and no CI job runs it, so these Lean files are not replayed by anything in this repository, and the statements below about them are unverified until someone runs the script.

| File | Content |
|---|---|
| [Erdos155Partial.lean](lean/Erdos155Partial.lean) | `erdos_155_k_le_two`, the window-deletion lemma and its transfer, failure of $k=2$ at $N=0$. `IsSidon`, `maxSidonSubsetCard` and `F` are copied from formal-conjectures; the open conjecture is not imported as an axiom. |
| [Cyclic.lean](lean/Cyclic.lean), [Phase.lean](lean/Phase.lean), [Blocks.lean](lean/Blocks.lean) | Cut widths and the elementary turning bound; integer phase sums and semicircle cuts; the seven-point aggregation. |
| [Deficit.lean](lean/Deficit.lean), [Transport.lean](lean/Transport.lean) | The deficit identity and the transport inequality. |
| [Exclusion.lean](lean/Exclusion.lean) | `large_two` ($H_2>R(t)$), `cyclic_exclusion`, `forced_interval`, `robust_interval`. |
| [Surgery.lean](lean/Surgery.lean) | `block_iff`, `partition_block`, `bad_path`, `bad_gap`. |
| [Density.lean](lean/Density.lean) | `adaptive` (unconditional), `mean` and `upper_density` with $F(n)/\sqrt n\to1$ as an explicit hypothesis. |
| [OrbitExamples.lean](lean/OrbitExamples.lean) | The two false positives of §4 by kernel reduction; no axioms. |
| [Rigid.lean](lean/Rigid.lean) | The 13-mark Boolean certificate over shifts $0\le h\le226$ by kernel reduction; uses only `propext`. The encoding argument linking the computation to the statement is in [§2](NONLOCAL.md#a-finite-limit-of-the-entire-two-part-translation-method), not in Lean. |

All other theorems use only `propext`, `Classical.choice` and `Quot.sound`. Lean checks the stated lemmas and finite certificates. Theorems 1, 3, 4 and 5 of [ENDPOINT.md](ENDPOINT.md) are paper proofs backed by the two-oracle computation, and the limiting statements in Lean take the classical asymptotic as input.

## Problem record and prior work

The [problem page](https://www.erdosproblems.com/155) lists #155 as open; the only comment in the [forum thread](https://www.erdosproblems.com/forum/thread/155) proves $F(N+k)\le F(N)+g(k)$, which Theorem 3 sharpens. The quantifiers match the [formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/155.lean). The [aiXiv index for #155](https://aixiv.online/problems/erdos-155) reports partial results 2612.00293 and 2612.00887 on isolation, runs and spacing at $k=3,4$, and [MathLab 2612.01079, §4](https://hexagonmath.org/pdf/2612.01079v1#page=21) bounds the largest one-step gap of a perfect difference set; the two-step argument here is separate and is compared in [NONLOCAL.md](NONLOCAL.md). Background on the error terms is in the [survey on finite Sidon sets](https://onlinelibrary.wiley.com/doi/10.1112/jlms.70702) and [Hou–Zhao](https://arxiv.org/abs/2607.01169). No complete solution was found. No claim of priority is made, including for individual lemmas.
