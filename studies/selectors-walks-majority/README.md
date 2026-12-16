# Which parts of a walk have to be straight?

I wanted to know whether the price of putting a long line of equally timed observations into a self-avoiding walk could really be the price of a straight line. Once the walk comes back to the same column at the right time modulo N, it has kept the observation. It can spend the intervening steps elsewhere.

That gives a strict improvement for every fixed positive spacing N. For the square-lattice connective constant μ let λ = 1/(μ^(2N)−1) and ρ = (1+√(1+4λ))/2. Mark times N through kN at stride N on a uniformly chosen completed walk. If M is the largest number of marks on a line, then for positive b,d,

    d + Nb log(μ/ρ) < 1   ⇒   Pr(M ≤ floor(b log k)) ≤ exp(−k^d) eventually.

The [walk argument](WALKS.md) gives the injection and the inverse, including the common length needed for counting. It also explains why a fixed number of misses gives a rational series, why the third-moment bound is attained on two consecutive integers, and how the switching constant falls from 1003 to 81/4000 under the stated window hypotheses.

Two other questions in the same source led to quite different calculations.

* [Restricted selectors](SELECTORS.md) have a depth-two witness of order at most g(1+h(t−h+1)) with exactly g = h+1 deep positions. Ordinary joint pair refinement first distinguishes at 1+ceil(log₂ G), with G = h or h+1 according to the layer. Four coordinates recover the extra round. The proof also gives distances for larger ground sets in the abstract cover.
* [Regular digraphs](MAJORITY.md) of degree five and order 16 have at least **121** negative six-sets for the specified score. The estimate comes from asking what the last of six centres would have to see if one of its neighbours were cheap. The same note treats reciprocal digons, three-element lists and the conditional paired estimate at threshold 39.

A shortest path takes a minimum over continuations. Counting paths adds even equal continuations separately. A supporting inequality can certify either a distance or a moment bound, but it does not recover those multiplicities. That distinction matters in all three calculations. [Further questions](FUTURE_BACK_UNLOCKS.md) give specific ways the arguments could fail to extend.

## Sources and scope

These studies build on **1337isnot1337/solved-conjectures**. The [research snapshot](https://github.com/1337isnot1337/solved-conjectures/tree/46e23f648c7490c3a3cc8195a608437a1a4421e0) at `46e23f648c7490c3a3cc8195a608437a1a4421e0` supplies the selector construction, sharp cycle threshold, shallow obstruction, marble walk, switch shapes and the known small-spacing rates. [Pull request 2490](https://github.com/1337isnot1337/solved-conjectures/pull/2490) at [`6bd2d3e4b0725217198f046975dbc5c631ce8cfb`](https://github.com/Clear1nsight/solved-conjectures/commit/6bd2d3e4b0725217198f046975dbc5c631ce8cfb) supplies the score, marked criterion for ordinary colours and paired multipliers. The unmodified [data](regular-paired.txt) carry their [original licence](PAIRED-LICENSE.txt).

These are written arguments and exact finite checks. The checks exercise the formulas on specified ranges and replay the paired coefficients. They do not exhaust all host graphs, construct the general walk automaton, verify the limiting estimates by computation or establish priority.

## Reproduce

Run from this folder with Python 3.11 or later and the standard library. No download is required.

```bash
set -eo pipefail
python3 -I -B verify.py | cmp - certificate.json
python3 -I -O -B verify.py | cmp - certificate.json
python3 -I -B -W error verify.py | cmp - certificate.json
sha256sum -c SHA256SUMS
```

In the [certificate](certificate.json), each radial row gives ground size, negative girth and rooted count, then the corresponding two numbers with shortcuts, and the predicted first pair round. Perfect-count rows give spacing, number of marks, axial count and nonaxial count. The paired values are upper ceilings in trillionths. The verifier enumerates all 20,034 short rectangle words in its stated loops, reconstructs 343 simultaneous edits and checks the original dual data by digest before using them.
