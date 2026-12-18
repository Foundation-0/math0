# Progress on five Erdős problems

Four of these problems remain open, and the results here narrow where a solution can live: necessary conditions, finite ranges closed without restricting the free variable, and constructions that fail in a precisely measured way. The fifth, #352, was already solved by HumanFIA in Lean; the contribution there is an explicit constant, a bridge to the literal statement, and an independent kernel check of their proof.

| Problem | Result | Directory |
|---|---|---|
| [#273](https://www.erdosproblems.com/273): covering systems with moduli $p-1$ | Any cover needs a successor prime $p>300000$ and a modulus with a prime factor $\ge23$. One parity has a complete Lean-verified cover. A 3,279,034-modulus trial leaves $0.99936164\%$ uncovered. Six Lean lemmas prove the conditional lifting rule. No schedule in increasing whole-prime blocks brings the Bellman comparison below one, so that route cannot prove impossibility. | [erdos_273](erdos_273/README.md) |
| [#699](https://www.erdosproblems.com/699): primes $\ge i$ dividing $\gcd\binom ni,\binom nj$ | True for every admissible triple with $n\le10^{24}$, and for all $n$ when $i\in\{1,2\}$ or $i\ge120$. A failure at $i\in\{4,5,6,8\}$ needs $n\ge2^{332193}$. At $i=3$ it needs $v_2(n)\ge63$, with at most $233N^{1/5}$ possible bad rows up to $N$. | [erdos_699](erdos_699/README.md) |
| [#677](https://www.erdosproblems.com/677): $M(n,k)\ne M(m,k)$ for $m\ge n+k$ | For every $k\ge1$, $M(m,k)\nmid M(n,k)$ whenever $n\le3.5\times10^9$ ($m$ unrestricted) or $m\le10^{10}$. Equality is excluded for $8\le k\le22$ through centers $2^{T_k}$, e.g. $2n+9\le2^{2097200}$ at $k=8$. | [erdos_677](erdos_677/README.md) |
| [#44](https://www.erdosproblems.com/44): near-optimal Sidon extensions of a fixed prefix | Yes for every prefix of size $\le3$. For size $k\ge4$, $\limsup F_A(M)/\sqrt M\ge(1+1/(16(k-3)))/\sqrt2$, and $\ge151/192$ at $k=4$. Within a single classical translated block the worst-prefix coefficient is $1/\sqrt2+\Theta(1/k)$. | [erdos_44](erdos_44/README.md) |
| [#352](https://www.erdosproblems.com/352): large planar sets contain a unit-area triangle | Solved earlier by [HumanFIA](https://github.com/humanfia/math/tree/c037b16badc8e16c837b85910d387ff23b7449fc/erdos/erdos_352-lean4.35.0-rc3). An elementary paper proof gives $\lvert A\rvert\le2400\cdot2^{600}a$ for sets avoiding area $a$, so $c=2^{614}$ suffices. A Lean bridge to the literal statement is provided; kernel and Nanoda replays of the full development are reported by the author, but their transcripts are not committed. | [erdos_352](erdos_352/README.md) |

## Verification

Every directory has a replay driver and saved transcripts of its non-Lean checks. The repository root ignores `*.log`, so this directory's [.gitignore](.gitignore) re-includes them, and the drivers compare fresh output against the tracked files. Python checks use integer or rational arithmetic and are compared byte for byte under `python3 -I -B`, `-I -O -B` and `-I -B -W error`. Each problem has independent second implementations or oracles for its finite claims, plus negative controls: 40 for the #273 trial checker and 40 for the half-cover, 84 for #699, 92 for #677, 42 for #44 and 70 per verifier for #352.

Lean files (reported by the author as fully proved, with `#print axioms` listing only `propext`, `Classical.choice` and `Quot.sound`). **No Lean build, axiom or kernel-replay transcript is committed, and no CI job builds these files:** [lean.yml](../../.github/workflows/lean.yml) builds only the `lean/` package. These reports are therefore not independently reproducible from this repository without running the Lean commands in each directory:

| File | Content |
|---|---|
| [erdos_273/half/Reduction.lean](erdos_273/half/Reduction.lean), [Half.lean](erdos_273/half/Half.lean) | Parity splitting; the complete half-cover |
| [erdos_273/lean/Lift.lean](erdos_273/lean/Lift.lean) | Six conditional lifting lemmas |
| [erdos_699/lean/Reduction.lean](erdos_699/lean/Reduction.lean) | Transfer lemma, indices 1 and 2, terminal-prime lemma |
| [erdos_677/lean/Separation.lean](erdos_677/lean/Separation.lean) | The separation inequality behind the certificates |
| [erdos_44/lean/Sidon44.lean](erdos_44/lean/Sidon44.lean) | Eight collision and conflict-structure theorems (core Lean only) |
| [erdos_352/formal/Literal352.lean](erdos_352/formal/Literal352.lean) | Literal statement from the HumanFIA theorem |

The Mathlib-based files build with Lean 4.36.0 against the revision pinned in [lean-env](lean-env); run `lake exe cache get` there once. #352 builds against the HumanFIA project at its own pinned toolchain. Large generated outputs (the #273 added rows, the #699 factor hints, the #677 quadratic-form certificates) are omitted. Each is rebuilt deterministically by a script in its directory and checked against an `OMITTED.sha256` digest.

Lean checks the stated lemmas, not the computations or the full conjectures, except that #352's existence statement is fully formal. No claim of priority is made for any result here.
