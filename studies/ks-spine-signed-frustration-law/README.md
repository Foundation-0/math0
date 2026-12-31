# Exact frustration of signed complete tripartite spines

Let $F(m)$ denote the maximum frustration index over all signings of the complete tripartite graph $K_{2,3,m}=K_{2,3}\vee mK_1$. For every integer $m\ge0$,
$$
F(m)=3+\left\lfloor\frac{25m}{16}\right\rfloor
-\mathbf 1_{m\bmod16\in\{0,2,9,13\}}
-\mathbf 1_{m\in\{0,1,6\}}.
$$
The residues $0,2,9,13\pmod{16}$ are persistent losses, and $0,1,6$ are the additional exceptions. The formula is eventually periodic with sharp step: $F(m+16)=F(m)+25$ for every $m\ge7$.

## Proof

Normalise the page signatures into 16 types. Four-switch averaging and paired-switch congruences yield the upper bound. At $m=6$, hypothetical frustration 12 would force a collection of four switching costs to sum to at most 46, contradicting the required 48. Explicit extremal signings for $0\le m\le22$, extended by blocks containing every normalised page type exactly once, establish equality universally.

## Formalisation

`KsSpineFrustration.lean` is a standalone Lean 4.36.0 development using only `Init`. It contains no Mathlib imports, no `sorry`, no custom axioms, no `native_decide` and no `partial` definitions. The public results are `mass`, `localCount`, `diagonal`, `order4`, `bounds`, `upper`, `step`, `residue`, `lower`, `allTriples`, `reduceCost` and `tripartite`.

The proof normalises page types via the switching model of `row`, `page`, `C`, `N`, `H` and `G`. The lemmas `mass`, `localCount`, `diagonal` and `order4` give four-switch totals, local congruences and an ordering of the four normalised classes. `bounds` derives the small-$m$ obstruction, including the contradiction at $m=6$, and `upper` extracts the general upper bound `value`. `step` and `residue` identify `value m` with the closed formula for every $m$. `lower` supplies explicit extremal signings for $m\le22$ and the periodic extension by complete blocks of 16 page types. `allTriples`, `reduceCost` and `tripartite` transfer the page computation to arbitrary signings via switching, with `tripartite` proving `feasible m t ↔ t ≤ formula m`.

## Exact Python verification

`verify_ks_spine_frustration.py` uses exact integer arithmetic throughout, with no floating-point operations and no `assert` statements. It exhaustively searches signing multiplicities using marginal inequalities, independently of the Lean construction table, for every $0\le m\le54$ and compares the resulting optimum with the theorem. All 55 optima agree. It prints one line per $m$; the output is byte-identical across standard, optimised and warnings-as-errors interpreter modes.

## Verification status

The Lean development compiles under Lean 4.36.0 with `-DwarningAsError=true` and exit status 0. All 12 public theorems depend only on a subset of `[propext, Classical.choice, Quot.sound]`, and both `leanchecker -v` and `leanchecker --fresh` exit 0. The Python script passes its three-run exact-arithmetic cross-check.

## Novelty

The result was independently derived and formally verified. No matching formula was found in the literature examined, so the result appears novel, although publication priority remains unconfirmed and the work has not been peer reviewed.
