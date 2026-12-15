# Universal rational and integer Bala supercongruences and the exact locus at 5

**Status: PENDING_BLIND_AUDIT**

Fix a positive step $s$. The tower holds for every signed integer $m$, every prime $p \ge 5$ and all $n,r \ge 1$ precisely at $c = 0$, or at $c = -4$ when $s$ is $1$ or $2$. This classifies a reduced rational base; the integer classification is its denominator-one counterpart.

The formalisation is pure Lean 4.36.0 (`Init` only, no external library dependency). It proves both universal classifications and the exact finite-depth 5-adic locus. The four comparator-facing results are:

| Result | Statement content | Defining module |
| :--- | :--- | :--- |
| `Bala.rationalClassification` | For reduced rational $c$ and $1 \le s$, `TowerQ s c` holds exactly for $c=0$, or $c=-4$ with $s\le2$ | `Bala/UniversalIff.lean` |
| `Bala.integerClassification` | For integer $a$ and $1 \le s$, `Tower s a` holds exactly for $a=0$, or $a=-4$ with $s\le2$ | `Bala/UniversalIff.lean` |
| `Bala.fiveAdicLocus` | Exact finite-depth locus for coherent 5-adic inputs | `Bala/FiveAdic.lean` |
| `Bala.fiveAdicLocusQ` | Exact finite-depth locus for reduced rational inputs, including the denominator conclusion | `Bala/Balls.lean` |

## Definitions and scope

For $m\in\mathbb Z$, step $s$, length $N$, and integer or rational base parameter $c$, the basic sum is

$$
v(m,s,N,c)=\sum_{k=0}^{N} c^{\,N-k}\binom{N}{k}\binom{mN+sk}{sk}\binom{2k}{k},
$$

using the signed binomial convention implemented by the rising-product definition in `Challenge.lean` and the solution modules. The global tower uses modulus $p^{3r}$ and lengths $np^r$ and $np^{r-1}$.

A reduced rational base is represented by `Base` as $a/b$ with $b>0$ and $\gcd(|a|,b)=1$; `integralBase a` is the representation $a=a/1$. `Tower` is the integer tower. `TowerQ` is the rational tower: at the two lengths it forms numerator/denominator pairs $X/D$, cross-multiplies them, and asks for an integer $u$ coprime to $p$ such that $p^{3r}D$ divides $uX$. There is no global denominator prerequisite.

The local classification is only at $p=5$. It quantifies over all $m\in\mathbb Z$, $n\ge1$, $1\le r\le R$, and positive $s,R$. For a reduced rational $a/b$, the exact finite-depth rational criterion is

$$
5\nmid b
\quad\text{and}\quad
\left(5^{R+2}\mid a
\ \text{or}\
(s\le2\ \text{and}\ 5^{R+2}\mid a+4b)\right).
$$

The denominator condition $5\nmid b$ is a conclusion of the proved classification, not an input hypothesis.

In `Bala/FiveAdic.lean`, a 5-adic input is represented directly by coherent residues $A/5^e$: a sequence of congruence-compatible numerators, a denominator exponent $e$, and a unit-normalisation condition when $e>0$. This avoids choosing a library field isomorphism. At depth $R$, the exact locus is the zero ball $5^{R+2}\mathbb Z_5$, together with the second ball $-4+5^{R+2}\mathbb Z_5$ only for $s=1,2$.

The boundary is deliberately exact: this project does not formalise a field isomorphism with a library $\mathbb Q_5$, does not give a local classification at other primes, and does not prove an all-depth CM/ASD recurrence.

## Relationship to Bala's sequences

The original OEIS entry [A363985](https://oeis.org/A363985) and related entries by Peter Bala motivate fixed supercongruence families. Those entries are background and motivation; they are not being represented as already containing the variable-step, variable-base classification proved here. The accompanying manuscript is the project write-up at [`studies/bala-supercongruence-classification/manuscript/paper.md`](https://github.com/Foundation-0/math0/blob/54ac5c961508cba9350647532fc42d7a377c7d83/studies/bala-supercongruence-classification/manuscript/paper.md).

## Challenge, solution, and audit surface

- `Challenge.lean` is the standalone statement module. It has no candidate imports. Its four public theorem statements are backed by a named specification-only postulate exactly for those four goals. That postulate is never imported by the solution and must not be added to `permitted_axioms`; consequently `Challenge.lean` is not a proof of the four results.
- `Solution.lean` is precisely the public umbrella `public import Bala`. It exports the real solution declarations and introduces zero duplicate theorem aliases.
- The four real proofs are in three solution modules: `Bala/UniversalIff.lean` (`rationalClassification` and `integerClassification`), `Bala/FiveAdic.lean` (`fiveAdicLocus`), and `Bala/Balls.lean` (`fiveAdicLocusQ`).
- `comparator.json` binds those four challenge names to the solution and permits only `propext`.
- `audit.py` measures the solution implementation itself. Its 274 source theorem report numbers are exclusively solution-side source audit numbers; they are not leanchecker output counts. The audited implementation has no project-specific axioms: 11 reports use no axioms and 263 use only `propext`.
- `verify.sh` performs the Lake build, fresh external-kernel checks of `Bala` and `Challenge`, the source/axiom audit, and the Lake comparator run.

## Reproduction

From this directory:

```bash
./verify.sh
```

`verify.sh` writes `build.log`, `checker.log`, `axioms.log`, and `comparator.log`. The build uses the checked-in `lean-toolchain` and `lake-manifest.json`; there are no external Lean dependencies.

## Authorship and assistance

Human author and responsible maintainer: **Ahraz Arifuddin**.

OpenAI Codex / GPT-6.3-Astra assisted with proof discovery and the pure-Init Lean 4.36.0 formalisation. Gemini coordinated the research and checked the mathematics. Mistral and Qwen provided independent cross-family audits. These model checks are not the pending blinded EU audit.

## Licence

Released under the Apache-2.0 licence (see the repository `LICENSE`).
