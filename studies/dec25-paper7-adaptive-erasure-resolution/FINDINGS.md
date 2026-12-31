# Paper 7 findings

**RESOLVED_IN_TEXT.** The adaptive choice adds no factor to the rank error.
Paper 7, lines 2454–2456, 2488–2505 and 2865–2868, specifies every subset in one diagram.
Lines 2972–2997 and 3287–3317 give the following bound for normalized kernel length.

$$
0\le K_y(A)-\mu_y(1-a)_+\le C\mu_y\epsilon_H,\qquad a=\sum_{e\in A}f_e .
$$

At fixed graph size the height mesh removes the entire selection-dependent remainder.
Lines 5170–5197 retain original marginals and drop a fractional edge. Lines 5458–5460 apply the bound before expectation.

If only fixed-cut expectations are bounded by $\varepsilon_m=1/(4m)$, selection can exceed this by a factor $2m$.
The rational example loses $1/2$ of rank. With $c$ blocks the exact worst loss is $1/(2c)$, so $c=2m$ is sharp.

The near lower bound is $\gamma/[N(N-\gamma/\sigma)]-o_*(1)$ at lines 4630–4640 and 4947–4953.
The square comes from the integrated score at 3575–3580. The translation variable is $W_y=(e^{-t_y}-1)/d$.
For convex visibility weights the guaranteed continuous gap is positive exactly for nonaffinity on $[1-b/F,1]$.

Over the field of five elements, labels $0,t^2,t$ give energies $3/2,4/3,3/2$ with 25 fibers of size 5 each.
The $1/6$ drop is lost for affine sample values. All 125 triples and 625 quadruples were checked.

[Report](PAPER7_ADAPTIVE_ERASURE_REPORT.md) and [source](source_lines.txt) give the proofs and line references.
[Receipt](receipt.json) and [checks](checks.txt) record the rational tests. [Lean replay](lean_replay.txt) covers nine algebraic theorems.
The verdict is limited to the selection step, conditional on the cited arithmetic inputs.
