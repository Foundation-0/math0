# Progress on six open Erdős problems

All six problems remain open. Each directory proves restrictions on where a solution or counterexample can live, either theorems for unbounded parameters or conditions a counterexample must meet, and backs the finite ingredients with independent exact checkers. This is a second batch following the conventions of the `erdos-open-progress` study (added in a separate pull request, so there is no link here); those conventions are summarised under Verification below.

| Problem | Result | Directory |
|---|---|---|
| [#243](https://www.erdosproblems.com/243): $a_n/a_{n-1}^2\to1$ and $\sum1/a_n\in\mathbb Q$ force Sylvester's recurrence | Extends W. Cook's bounded-rise Theorem A to unbounded rises: the recurrence holds eventually whenever the upward jumps of the forced integer tail satisfy $w_n\le K(\log(2+C_n))^A$ with $A<5/2$ and $w_{n+1}-w_n\le B$. A Lean-checked lemma shows runs of $+1$ rises are shorter than every prime factor of $a_N$. Any counterexample must concentrate its height on sparse large jumps, and all 2,736,187 reduced starts with $d\le3000$ terminate. | [erdos_243](erdos_243/README.md) |
| [#686](https://www.erdosproblems.com/686): every $N\ge2$ as a ratio of two products of $k$ consecutive integers | Known Pell solutions settle the non-squares, so the squares, 4 first, carry the whole difficulty. For $N=4$: no gap $m-n$ is a prime power at any length, no even length $k\le200$ works at any height, and any representation with $k\le200$ has $2n+k+1>2^{1024}$. | [erdos_686](erdos_686/README.md) |
| [#461](https://www.erdosproblems.com/461): distinct $t$-smooth parts in $[n+1,n+t]$ | Uniformly in $n$, a positive proportion of the window has smooth part $\ge t^{1-\epsilon}$. $f(n,t)\gg t$ follows if one affine expression $an-b$ is divisible by primes of positive reciprocal mass in a band $[t^x,t^{2x}]$, or if at most $t^{0.0001}$ centres cover such mass near $t^{1/2}$. The remaining obstruction is a start choosing independent centres prime by prime. Exact $F(t)$ for $t\le56$. | [erdos_461](erdos_461/README.md) |
| [#835](https://www.erdosproblems.com/835): $\chi(J(2k,k))=k+1$ for some $k>2$ | At the first open case $k=16$ the symmetry group of a colouring has order in $\{1,3,5,7,15,17,21\}$; for $k\ge8$ no colour class is recognisable from fewer than $2k-2$ binary linear measurements; no determinant-ratio formula with $k-1$ shared rows exists over any field; local Venn counts are integral at every prime $p=k+1$. A compatible 17-colouring of 43,384 blocks at $k=16$. | [erdos_835](erdos_835/README.md) |
| [#151](https://www.erdosproblems.com/151): $\tau(G)\le n-H(n)$ | Every counterexample needs at least nine edge deletions to become triangle-free. True for $K_4$-free graphs with at most eight triangle edges at each vertex, for all sufficiently large strongly regular graphs, all circulants on $\le68$ vertices, dihedral and $C_m\times C_2$ Cayley graphs to order 90 and $\mathbb F_2^r$ Cayley graphs to order 128, and all 336,610 one- and two-pair edits of a 41-vertex equality graph. | [erdos_151](erdos_151/README.md) |
| [#1056](https://www.erdosproblems.com/1056): $k$ adjacent intervals with block products $\equiv1\pmod p$ | For every $d\equiv6\pmod{12}$ a prime carries two adjacent central unit blocks of length $d$. Two blocks of bounded length already meet a resultant obstruction, strengthening the three-block barrier. $M(p)\le p^{3/5+\varepsilon}$ outside a density-zero set of primes. Nine equal factorials $n!\equiv1\pmod{5171}$. | [erdos_1056](erdos_1056/README.md) |

## Verification

Every directory has a `replay.sh` and saved transcripts. Python checks use integer or rational arithmetic and are compared byte for byte under `python3 -I -B`, `-I -O -B` and `-I -B -W error`; a source audit rejects bare assertions and floating-point arithmetic in exact cores, and the scripts fail on any bytecode cache. Finite claims have independent second implementations or oracles and negative controls, listed in each README. Searches that take minutes or more ship as source with saved output and rerun instructions.

Lean files (no `sorry`, `admit` or custom axiom; `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`, or a subset):

| File | Content |
|---|---|
| [erdos_243/lean/Obstruction.lean](erdos_243/lean/Obstruction.lean), [Backward.lean](erdos_243/lean/Backward.lean) | Lemma 3 on unit rises and its infinite corollary, zero-error absorption, the Sylvester algebra; the finite tables of the backward analysis |
| [erdos_686/lean/Strip.lean](erdos_686/lean/Strip.lean) | The centred inequalities behind the height search (core Lean only) |
| [erdos_461/lean/Sieve461.lean](erdos_461/lean/Sieve461.lean) | The finite sieve inequality of Theorem 1, uniform in the shift (core Lean only) |
| [erdos_461/lean-mathlib/Erdos461Lemmas.lean](erdos_461/lean-mathlib/Erdos461Lemmas.lean) | Smooth/rough factorisation, fibre spacing and uniqueness of large values, with the formal-conjectures definitions |
| [erdos_835/lean/Erdos835.lean](erdos_835/lean/Erdos835.lean) | The finite arithmetic of the notes, the cycle-type table and the field lemma closing the determinant argument |
| [erdos_151/lean/Erdos151.lean](erdos_151/lean/Erdos151.lean) | The two deterministic selection lemmas of the diamond estimate (core Lean only) |
| [erdos_1056/lean/](erdos_1056/lean/README.md) | Theorem E, the transfer lemmas, the central family for every $d\equiv6\pmod{12}$, irreducibility and nonzero resultant for distinct block sets, and the valuation from common roots |

All files build with Lean 4.36.0. The Mathlib-based ones use the revision pinned in [lean-env](lean-env); run `lake exe cache get` there once. Lean checks the stated lemmas, not the computations or the full conjectures. The analytic theorems are written proofs and have not been refereed. No claim of priority is made for any result here.
