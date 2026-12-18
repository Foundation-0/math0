# Erdős #1082

**Status.** The bound and the special-family results are written proofs plus exact finite checks; there has been no human refereeing and no peer review. Lean covers only the finite tables and the scalar implications, not the point-set geometry, and there is no end-to-end formal proof of the point-set statement. The Python and C++ replays run in CI ([erdos-1082-ci.yml](../../../.github/workflows/erdos-1082-ci.yml)); the Lean 4.36.0 modules are not built in CI (see [Lean](#lean)).

Open. For a set $P$ of $n$ points in the plane with no three collinear, write $D(P)$ for the number of distinct positive distances among its pairs. The [first question](https://www.erdosproblems.com/1082) asks whether always $D(P)\ge\lfloor n/2\rfloor$. Nothing here reaches that, and at $n=20$ the bound below still gives only seven distances where the conjecture needs ten. What the work does is raise the uniform linear coefficient with a proof that depends on no unrefereed preprint, show exactly how far the previous weighting argument could ever have gone, and prove the half-bound on several special families.

## The bound

For every $n\ge4$ and every planar $P$ with no three collinear,

$$
D(P)>\frac{79}{234}\,n=\left(\frac13+\frac1{234}\right)n ,
$$

equivalently $D(P)\ge\lfloor79n/234\rfloor+1$. The coefficient is about $0.337607$. It improves the $n/3$ of [Ágoston–Bhowmick, Theorem 1](https://arxiv.org/abs/2611.25148), and gains $149/117000$ over the $1009n/3000$ of the [earlier version of this argument](baseline/hull/BOUND.md); at $n=234$ the old bound gives 79 and the new one 80.

Count isosceles triangles by apex: each base has at most two apices on its bisector, so with $k=D(P)$ the incidence counts $m_{pi}$ (neighbours of $p$ at the $i$-th global distance) can exceed three only a little when $k$ is near $n/3$, and empty diameter cells at interior points cost more. The proof in [PEEL.md](PEEL.md) turns that small excess budget against the geometry. It repeatedly deletes a point farthest from the centroid of what remains, rescales the remaining maximum radius to $1/2$, and keeps every point as an apex. The identity $2p\cdot(x-y)=|x|^2-|y|^2$ for equidistant $x,y$ ties each base to radial variation, and points deleted earlier stay far enough from the moving centroid to control a $2\times2$ projection matrix. Four supporting lines for the integer row cost then force each deleted point to consume a fixed share of the original budget, until too little is left for the surviving rows. [SECOND.md](SECOND.md) supplies the extra input for the two smallest order classes: at most one interior point has three neighbours at the second-largest distance. Six rows of [tails.tsv](tails.tsv), with 160 radii in total, close the cases $d=3k-n=1,\ldots,5$ and all $d\ge6$.

**No preprint dependence.** The two outside inputs, Altman's hull inequality $H\le2k+1$ and the rounding $3k\ge n+1$, are both proved from scratch in [UPSTREAM.md §§2–3](UPSTREAM.md#2-the-convex-hull-inequality-with-proof). The rounding is Theorem 1 of Ágoston–Bhowmick, whose proof is also checked step by step in [§4](UPSTREAM.md#4-independent-check-of-the-arxiv-argument) (no gap found), but the argument here does not use it. That also makes the earlier $1009/3000$ proof unconditional. The centroid and defect ideas are credited to a preprint of Bhowmick ([hal-05864246](https://hal.science/hal-05864246)). An independent attempt to retrieve that document did not succeed, so no statement or constant from it is quoted or compared here, and nothing in this folder depends on it.

## How far the earlier argument could go

The earlier proof combined seven numbered scalar inequalities with weights and a finite table. [CEILING.md](CEILING.md) shows that no reweighting of that system gives more than

$$
k\ge\frac{36}{107}\,n ,
$$

with 75 exact tests below the ceiling and an exact simultaneous witness at $(n,k)=(107,36)$ satisfying all eleven threshold cutoffs at once. The ceiling describes the scalar relaxation only, not actual point sets; the witness profile cannot even satisfy the row-by-row diameter vacancies. One geometric fact already breaks it. For four points of diameter at most one, the six squared distances sum to at most five, by affine dependence, and this lowers the price of excess multiplicity from $3/2$ to $5/4$ and gives $k>106n/315$ ([OPTIMIZATION.md §3](OPTIMIZATION.md#3-a-single-geometric-inequality-already-breaks-this-ceiling), 107 tests). The successive-deletion proof goes further by changing which targets are counted, not by reweighting.

## Special families where the half-bound holds

| Family | Result | Proof |
|---|---|---|
| Any subset of two concentric circles of positive radii | $D(P)\ge\lfloor n/2\rfloor$, even allowing collinear triples | [TWO_CIRCLES.md §§1–4](baseline/algebra/TWO_CIRCLES.md) |
| The same union together with the common centre | $D(P)\ge\lfloor n/2\rfloor$ under the no-three-collinear hypothesis | [TORSION.md](TORSION.md) |
| Any finite subset of a real nondegenerate hyperbola, both branches allowed | $D(P)\ge\lfloor n/2\rfloor$ for every $n$, including $n=8$ | [SMALL.md](SMALL.md) |
| Diameter lenses with integer palettes in $[1,48]$ or $a+b\sqrt d$, $d\in\{2,3,5\}$, $\lvert a\rvert,\lvert b\rvert\le6$ (up to 10 with reflection symmetry in a diameter line) | No set of at least 20 points with at most 11 distances | [lens.md](baseline/pairs/lens.md) |

For two circles, failure of the bound forces the angular difference set to be periodic and symmetric, and Kneser's and Kemperman's theorems then force equal projected self-difference sets; an integer-slope count handles orders from 89, and two finite-field oracles with different primes and root conventions certify the 174 remaining cases from 2 to 88. The centre is handled by a torsion descent that tracks the distinguished summand and the surviving element of even order. The hyperbola argument splits the curve into two monotone chains and shows four successive points on one chain would give either four roots of a circle-intersection quartic with impossible product or a centred parallelogram. The lens search covers 960 diameter choices, 8,333 graphs and 1,341,231 edges with zero survivors; an arbitrary algebraic configuration need not have such a palette. [baseline/pairs/order.md](baseline/pairs/order.md) and [baseline/pairs/arithmetic.md](baseline/pairs/arithmetic.md) contain the ordered-subset argument and a residue-field criterion for the average pinned count, kept as context and not headline results.

## Lean

Every module uses Lean 4.36.0 ([lean-toolchain](lean-toolchain)) and imports only the core library, with relative paths. There are no proof placeholders, the arithmetic tables reduce in the kernel, and every `#print axioms` audit reports either no axioms or a subset of `propext`, `Classical.choice` and `Quot.sound`. Both `leanchecker --fresh` replays return 0 ([lean.log](lean.log), [legacy.log](legacy.log)). These are local runs recorded in the committed logs; no workflow runs `lean.sh`, so the Lean modules are not rebuilt in CI.

| Module | Coverage |
|---|---|
| [Ceiling](Ceiling.lean) | The 75 ceiling tests, the 11 simultaneous assignments at $(107,36)$ and the 107 affine-refinement tests |
| [Scalar](Scalar.lean) | From the cleared inequalities (10)–(12) to (13), the shifted contradiction from (14), and the four charges (15) from the row supports |
| [Tail](Tail.lean) | All 160 entries and six terminal budgets, prefix induction, the case split and $79n<234k$, conditional on rounding and the stated geometric inputs |
| [Projection](Projection.lean) | The earlier scalar projection, endpoint and interval implications, ported to ordered rings |
| [TailCheck](baseline/hull/TailCheck.lean), [ChainRanks](baseline/pairs/ChainRanks.lean) | The 496 small-order rows and one infinite-range row of the $1009/3000$ table; interval rank rigidity for long ascents (`bash lean.sh --legacy`) |

To read `Tail.feasible`, take the floor of $100000$ times each normalised removal cost in the first five groups, and in the last group the floor of $100000$ times the least height on each block. For every prefix the rounded charges sum to no more than the true mass, and the budget (8) with the remaining-row bound gives the cap in units of $1/(N^2M\cdot100000)$. The point-set geometry, the passage from real inequalities to these integer encodings, the special families and the all-order reading of the ceiling are written mathematics. There is no end-to-end formal proof of the point-set statement.

## Verification

[rational.py](rational.py) substitutes exact fractions into the displayed formulae and [integer.py](integer.py) checks integer polynomials after clearing denominators; they have separate readers and no shared solver code, and both check [ceiling.tsv](ceiling.tsv), the 11 witness cutoffs, [affine.tsv](affine.tsv) and [tails.tsv](tails.tsv). Their output is byte-identical to [expected.log](expected.log) under `python3 -I -B`, `-I -B -O` and `-I -B -W error`. [controls.py](controls.py) lowers each of the 160 radii by one grid unit in turn and undercharges each of the six terminal rows; both oracles reject all 166 mutations in every mode. The same script compares the Lean tables with the TSV data and scans for proof holes, floating-point literals, bare `assert`, host paths and bytecode caches ([verification.log](verification.log)).

[baseline/replay.sh](baseline/replay.sh) replays the special families and the earlier table in the same three modes: rational and integer threshold checkers over 497 rows, the two finite-field orbit oracles over 174 decisions, and the lens search as Python radicals against C++ elimination at `-O1`, `-O2` and `-O3` with undefined-behaviour checking, byte-identical to [certificate.jsonl](baseline/pairs/certificate.jsonl), with 96 negative controls per mode ([log](baseline/verification.log)).

## Where it stops

The coefficient $79/234$ is below $17/50$, and no claim is made that this deletion scheme has been optimised. The weighted method needs a small excess budget; at $n=2k+2$ the relevant parameter $3k/n-1$ approaches $1/2$, far outside the certified regime, so the half-bound for arbitrary sets is untouched. Every step of the written proofs was re-derived in a separate review and the computations are checked as above, but there has been no human refereeing. The search for prior work was bounded, the problem page and preprints were checked on 18 December 2026, and no priority is claimed.

## Reproduction

`replay.sh` and `baseline/replay.sh` are run by [erdos-1082-ci.yml](../../../.github/workflows/erdos-1082-ci.yml) on every change to this folder. `lean.sh` is not.

```bash
export PYTHONDONTWRITEBYTECODE=1
bash replay.sh               # two oracles, three modes, 166 controls each
bash lean.sh                 # Ceiling, Scalar, Tail, Projection; leanchecker --fresh
bash lean.sh --legacy        # TailCheck and ChainRanks with the ported Projection
(cd baseline && bash replay.sh)
```

`replay.sh` takes under a minute, each Lean mode a few minutes, and the baseline replay several minutes, mostly in the lens search. The Lean scripts need `lean` and `leanchecker` from elan at the pinned toolchain and build in a temporary directory that is removed on exit.
