# Exact eight-row bipartite Ramsey multiplicity

For $n\ge 0$ and $t\ge 2$, let $M_8(n,t)$ denote the minimum number of monochromatic copies of $K_{2,t}$ over red–blue edge-colourings of $K_{8,n}$, with the two-vertex part of $K_{2,t}$ on the eight-vertex side.

Write $3n=14q+r$ with $0\le r<14$. For every $n\ge 8$ and every $t\ge 2$,
$$
M_8(n,t)=56\binom qt+4r\binom q{t-1}
+4\binom{q-1}{t-2}\mathbf 1_{n\equiv5\pmod{14}}
+4\binom q{t-2}\mathbf 1_{n\equiv9\pmod{14}}.
$$
For $0\le n<8$ the values at $t=2$ are $0,0,0,2,4,12,18,30$, and all values for $t\ge 3$ vanish.

## Proof

Each column with $a$ red entries contributes $\binom a2+\binom{8-a}2$ to the total of the 56 pair-and-colour codegrees, which is at least 12 and equals 12 exactly when $a=4$. Hence the total is at least $12n$. For odd $n$, partitioning the rows by majority colour forces at least 12 row pairs to have unequal red and blue codegrees. Discrete convexity of the binomial weights converts that obstruction into the two modular corrections for $n\equiv5$ and $n\equiv9\pmod{14}$. Explicit seed colourings for $8\le n\le21$ and a uniform 14-column extension establish sharpness simultaneously for every $t$.

## Formalisation

`EightRowBipartiteRamsey.lean` is a standalone Lean 4.36.0 development using only `Init`. It contains no Mathlib imports, no `sorry`, no custom axioms, no `native_decide` and no `partial` definitions. The public results are `one`, `add`, `mul`, `con`, `mono`, `swap`, `two`, `smap`, `app`, `dual`, `balance`, `mass`, `size`, `basic`, `oddBound`, `tiny`, `up`, `tangent`, `support`, `tight`, `large`, `shift`, `starts`, `shorts`, `extend`, `good` and `exactEight`.

The file's `copies t` sums $\binom{\ell}{t+2}$ over the 56 pair-and-colour codegrees, so it counts monochromatic copies of $K_{2,t+2}$; `exactEight` therefore covers every $K_{2,k}$ with $k\ge2$. The proof develops finite-sum identities (`add`, `mul`, `con`, `mono`, `swap`, `two`, `dual`), the eight-row split inequality (`balance`), weighted lower bounds from total codegree and parity (`mass`, `basic`, `oddBound`), discrete convex support and equality conditions (`up`, `tangent`, `support`, `tight`), and the sharp analysis on the codegree profile (`large`). Explicit attaining colourings are supplied by `seed`, `shift`, `starts`, `shorts`, `extend`, `build` and `good`, and `exactEight` combines both directions.

## Exact Python verification

`verify_eight_row_bipartite_ramsey.py` uses exact integer arithmetic throughout, with no floating-point operations and no `assert` statements. For every $0\le n\le70$ and $2\le t\le n+2$ it compares the cost of the explicit construction, a dual lower bound and the closed formula. Two negative controls check the uncorrected formula at $n\in\{9,19\}$ and the effect of a single bit flip in a seed block. It prints `OK`. The output is byte-identical across standard, optimised and warnings-as-errors interpreter modes.

## Verification status

The Lean development compiles under Lean 4.36.0 with `-DwarningAsError=true` and exit status 0. All 27 public theorems depend only on a subset of `[propext, Classical.choice, Quot.sound]`, and both `leanchecker -v` and `leanchecker --fresh` exit 0. The Python script passes its three-run exact-arithmetic cross-check.

## Novelty

The small rectangle values agree with Alm–Miller (arXiv:2611.19635, Table 2). No prior statement of the complete eight-row formula was found in the literature searched. Publication priority remains unverified, and the work has not been peer reviewed.
