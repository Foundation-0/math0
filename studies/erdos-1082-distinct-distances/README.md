# Erdős #1082: the arithmetic core of $D(P) > 79n/234$

For $n$ points in the plane with no three collinear, write $D(P)$ for the number of distinct distances. [Erdős #1082](https://www.erdosproblems.com/1082) asks whether always $D(P)\ge\lfloor n/2\rfloor$; that remains open, and nothing here reaches it. The written proof behind this package shows, for every $n\ge4$,

$$
D(P)>\frac{79}{234}\,n=\Bigl(\frac13+\frac1{234}\Bigr)n\approx0.337607\,n ,
$$

which improves the $n/3$ of Ágoston–Bhowmick ([arXiv:2611.25148](https://arxiv.org/abs/2611.25148), Theorem 1) and depends on no unrefereed preprint, since the two outside inputs (Altman's hull inequality $H\le2k+1$ and the rounding $3k\ge n+1$) are proved from scratch. This package is the Lean 4 formalisation of the arithmetic layer of that proof. The geometry is not formalised, and the statement in [`Challenge.lean`](Challenge.lean) is written to make that boundary exact rather than to hide it.

## What the proof does, and where Lean takes over

Count isosceles triangles by apex. Each base has at most two apices on its perpendicular bisector, so with $k=D(P)$ the number of neighbours of a point at a given distance can exceed three only slightly when $k$ is near $n/3$. The proof spends that small excess budget against the geometry: it repeatedly deletes a point farthest from the centroid of what remains, rescales so the remaining maximum radius is $1/2$, and keeps every point as an apex. The identity $2p\cdot(x-y)=|x|^2-|y|^2$ for equidistant $x,y$ ties each base to radial variation, and the earlier deleted points stay far enough from the moving centroid to control a $2\times2$ projection. Four supporting lines for the integer row cost then force each deletion to consume a fixed share of the budget, until too little is left for the rows that survive.

Every step after the geometry is finite or polynomial, and that is what Lean checks:

* **`Scalar`**: from the cleared inequalities (10)–(12) to (13), its completion of the square, the strict test (14), and the four charges (15), over any ordered commutative ring.
* **`Tail`**: the six terminal tables (160 radii in all) for the order classes $d=3k-n=1,\dots,5$ and $d\ge6$, evaluated by the kernel; the prefix induction `exclude`, which turns a valid table into the impossibility of its geometric premises; and `bound`, which gives $79n<234k$ from $3k\ge n+1$ and those premises.
* **`Ceiling`**: how far the earlier weighting argument could ever have gone. No reweighting of its seven scalar inequalities passes $k\ge36n/107$; the 75 lower tests and a simultaneous witness at $(n,k)=(107,36)$ satisfying all eleven threshold cutoffs at once are kernel-checked, together with the tests showing that a single four-point affine inequality (six squared distances of four points of diameter at most one sum to at most five) already lowers the price of excess from $3/2$ to $5/4$ and reaches $106/315$.
* **`Projection`**: the scalar projection, endpoint and rejection steps of the earlier $1009n/3000$ argument.

The premise of `Tail.bound` is the predicate `Tail.inputs n k`. For each order class it asks for a block cost function satisfying two things the written geometry supplies: the prefix budget cap, and the single-step charge implication from the table test to the cost. So `bound` reads: *if* the geometry delivers these premises, the arithmetic closes. To read the tables, take the floor of $100000$ times each normalised removal cost in the first five groups, and in the last group the floor of $100000$ times the least height on each block; for every prefix the rounded charges sum to no more than the true mass.

## Theorems

All 26 are stated in [`Challenge.lean`](Challenge.lean) and proved in [`Solution.lean`](Solution.lean), which delegates to the proof modules under [`Erdos1082/Internal/`](Erdos1082/Internal/). [`comparator.json`](comparator.json) lists them for the comparator.

| Declaration | Content | Axioms |
|---|---|---|
| `Erdos1082.Tail.bound` | $n+1\le3k$ and `inputs n k` imply $79n<234k$ | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos1082.Tail.exclude` | a valid table excludes `feasible d n M` | `propext`, `Quot.sound` |
| `Erdos1082.Tail.pass1` … `pass6` | the six terminal tables pass | none |
| `Erdos1082.Scalar.weighted`, `reduce`, `monotone`, `shift`, `test`, `charge` | (10)–(12) ⇒ (13) ⇒ (14) and the charges (15) | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos1082.Ceiling.pass110`, `pass113`, `pass217`, `pass500` | lower tests below $36/107$ | none |
| `Erdos1082.Ceiling.dual` | simultaneous witness at $(107,36)$ | none |
| `Erdos1082.Ceiling.affine107`, `affine211`, `affine214`, `affine800` | affine-refinement tests toward $106/315$ | none |
| `Erdos1082.Projection.weighted`, `endpoint`, `reject` | earlier scalar projection | `propext`, `Classical.choice`, `Quot.sound` |

The ordered-ring lemmas take their axioms from `grind`; the tables reduce by `decide +kernel` with none. There is no `sorry`, `native_decide` or custom axiom, and nothing outside the Lean core library is imported. `Challenge.lean`, `Solution.lean` and `Erdos1082/Defs.lean` contain no `set_option`; the two table modules raise `maxRecDepth` and `maxHeartbeats` for kernel evaluation.

## What is not formalised

The point-set geometry behind `Tail.inputs`; the passage from the real quantities of the written proof to the integer encodings; the reading of the ceiling for all orders; and the special families. Those families are written proofs that $D(P)\ge\lfloor n/2\rfloor$ on any subset of two concentric circles (also with the common centre added) and on any finite subset of a real nondegenerate hyperbola, together with an exact lens search excluding every set of at least 20 points with at most 11 distances across 960 diameter choices with restricted palettes. They live with the written proof in [Foundation-0/math0#185](https://github.com/Foundation-0/math0/pull/185) (`studies/erdos-open-progress/erdos-1082/`, commit `b6c35d7`) and are not claims of this package.

## Independent arithmetic

[`verification/rational.py`](verification/rational.py) substitutes exact fractions into the displayed formulae and [`verification/integer.py`](verification/integer.py) checks integer polynomials after clearing denominators. They share no solver code, both check the ceiling tests, the eleven witness cutoffs, the affine tests and all 160 tail entries, and their output is byte-identical to [`verification/expected.log`](verification/expected.log). [`verification/controls.py`](verification/controls.py) lowers each of the 160 radii by one grid unit in turn and undercharges each of the six terminal rows; both oracles reject all 166 mutations. It also checks that the Lean tables match the TSV data and scans for proof holes, floating-point literals, bare `assert`, host paths and bytecode caches. Everything runs under `python3 -I -B`, `-I -B -O` and `-I -B -W error` with the standard library only.

## Reproduction

```bash
scripts/check.sh           # build, hygiene, parity, axioms, leanchecker --fresh, oracles in 3 modes
scripts/check.sh --quick   # the same without the kernel replay
sha256sum -c SHA256SUMS
```

The toolchain is pinned by [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.36.0`). The build takes seconds; the oracles and their controls take about a minute per mode.

## AI disclosure

Ahraz Arifuddin chose the problem, directed the research and its scope, and is the sole human author and maintainer. The written proofs, the tables, the oracles and the original Lean files were produced in OpenAI Codex CLI sessions (`gpt-6.3-astra`) under his direction; the arguments were not supplied to it in finished form. Claude Opus 5.5 (Claude Code) ran blinded adversarial reviews of the earlier $1009n/3000$ proof and of the present one, with their certificates, packaged the pull request, and built this package: the module port, `Challenge.lean`, `Solution.lean`, `scripts/check.sh`, this README and the metadata. Correctness of the formalised layer rests on the Lean kernel, the comparator and `leanchecker --fresh`, and the oracles are independent standard-library checks; none of the AI systems is relied on for correctness.

## Where it stops

$79/234$ is below $17/50$, and the deletion scheme has not been optimised. The weighted method needs a small excess budget, and at $n=2k+2$ the relevant parameter $3k/n-1$ approaches $1/2$, far outside the certified regime, so the half-bound for arbitrary sets is untouched; at $n=20$ the bound still gives seven distances where the conjecture needs ten. The earlier and present written proofs each passed a blinded AI-assisted review with no critical gap; neither has been refereed by a human. The centroid and defect ideas are credited to a preprint of Bhowmick ([hal-05864246](https://hal.science/hal-05864246)) that could not be retrieved independently, so nothing from it is quoted and nothing here depends on it. The literature search was bounded, checked on 18 December 2026, and no priority is claimed.

## Licence

Apache-2.0, see the repository [`LICENSE`](../../LICENSE).
