# Erdős Problem 635: the exact maximum for $N \le 5t$

Fix $t\ge1$. A set $A\subseteq\{1,\dots,N\}$ is *admissible* if no two elements $a<b$ of $A$ satisfy both $b-a\ge t$ and $(b-a)\mid b$. Let $M(t,N)$ be the largest size of an admissible set. [Erdős Problem 635](https://www.erdosproblems.com/635), part (i), asks how large $|A|$ can be; in the formal-conjectures statement (`erdos_635.parts.i`) the answer function is `sorry` and the problem is marked open.

This study determines $M(t,N)$ for every $t\ge1$ and every $N\le5t$, with Lean 4 proofs in core Lean only (no Mathlib).

## Results

Define

$$
F(t,N)=\begin{cases}N, & N\le 2t-1,\\[2pt]
\left\lceil \tfrac N2\right\rceil+t-1+\max\!\left(0,\ \left\lfloor \tfrac N8\right\rfloor-\left\lfloor \tfrac{t-1}2\right\rfloor\right), & N\ge 2t.\end{cases}
$$

For $N\ge2t$ this equals $(2t-1)+\#\{\text{odd } n\in[2t,N]\}+\#\{n\equiv0 \pmod 8:\ 4t\le n\le N\}$, because $\lfloor(4t-1)/8\rfloor=\lfloor(t-1)/2\rfloor$.

**Theorem 1 (exact window).** For all $t\ge1$ and $N<5t$, $M(t,N)=F(t,N)$.

**Theorem 2 (boundary).** For all $t\ge1$,
$$M(t,5t)=\begin{cases}F(t,5t), & 8\nmid t,\\ F(t,5t)-1, & 8\mid t.\end{cases}$$
So $F(t,5t)$ is the maximum at $N=5t$ if and only if $8\nmid t$, and Theorem 1 cannot be extended to $N\le5t$. The smallest failure at $N=5t$ is $t=8$, $N=40$: $F(8,40)=29$ but $M(8,40)=28$. (Over all pairs $(t,N)$ the formula fails earlier: $F(1,8)=5$ but $M(1,8)=4$, and $M(6,32)=22<23=F(6,32)$; these have $N>5t$, outside the window.)

**Theorem 3 (upper bound).** For all $t\ge1$ and $N<6t$, $M(t,N)\le F(t,N)$.

For fixed $t$, $F(t,N)$ grows like $5N/8$, while $M(t,N)\le(\tfrac12+o(1))N$ (part (ii) of the problem, recorded as solved in formal-conjectures). So $F$ must fail for large $N$. By Theorems 1 and 2, $N<5t$ is the largest window of the form $N<ct$ with $c$ constant on which $M=F$ for every $t$: when $c>5$, the case $t=8$, $N=40<8c$ already fails.

## Proofs

A pair $a<b$ conflicts exactly when $(a,b)=((k-1)d,\,kd)$ with $d\ge t$ and $k\ge2$.

**Construction.** Let $W_t=\{1,\dots,2t-1\}\cup\{\text{odd numbers}\}\cup\{n\equiv0\pmod 8:\ n\ge4t\}$. If $b=kd\le5t$ and $d\ge t$ then $k\le5$, and $k=5$ forces $d=t$. Going through the cases:

* $k=2$, the pair $(d,2d)$. If $2d\in W_t$, then $8\mid 2d$ and $2d\ge4t$. So $4\mid d$ and $d\ge2t$, and $d\in W_t$ would need $8\mid d$ with $d\ge4t$, giving $b\ge8t$.
* $k=3$, the pair $(2d,3d)$. $2d$ is even and at least $2t$, so $2d\in W_t$ needs $2d\ge4t$, giving $b\ge6t$.
* $k=4$, the pair $(3d,4d)$. $4d\in W_t$ forces $d$ even, so $3d$ is even and at least $3t$. Then $3d\in W_t$ needs $3d\ge4t$, giving $b=4d\ge16t/3>5t$.
* $k=5$, the pair $(4t,5t)$. Both points lie in $W_t$ exactly when $8\mid t$.

So $W_t\cap[1,N]$ is admissible for $N<5t$, and also for $N=5t$ when $8\nmid t$. When $8\mid t$, removing the single point $5t$ makes it admissible. Counting $W_t\cap[1,N]$ gives $F(t,N)$.

**Upper bound.** Elements below $t$ conflict with nothing. For $4t\le N<6t$ use the pairs

* $(j,2j)$ for $t\le j\le 2t-1$,
* $(j,2j)$ for odd $j$ with $2t<j\le\lfloor N/2\rfloor$,
* $(3d,4d)$ for odd $d$ with $t\le d\le\lfloor N/4\rfloor$.

They are disjoint, since $3d\ge3t>N/2$. Every even number in $[2t,N]$ lies in one of them, except the multiples of $8$ that are at least $4t$. Its partner is either in $[t,2t-1]$ or an odd number in $[2t,N]$, and no two even numbers share a partner. An admissible set takes at most one element from each pair, so
$$|A|\le(t-1)+t+\#\{\text{odd }n\in[2t,N]\}+\#\{8m\in[4t,N]\}=F(t,N).$$
For $2t\le N<4t$ the pairs $(j,2j)$, $t\le j\le\lfloor N/2\rfloor$, already give $F(t,N)$. At $N=5t$ with $8\mid t$, the points $4t$ and $5t$ are both unmatched multiples of $8$ and conflict with difference $t$. Adding the pair $(4t,5t)$ lowers the bound by one.

In Lean, a set is an indicator `A : Nat → Bool` and `card A N` is the prefix sum of its indicator. The matching is expressed by splitting prefix sums into residue classes modulo $2$, $4$, $8$ and $6$ (`S_parity`, `S_mod3`) and bounding paired classes with `S_pair`.

## Lean statements

All in namespace `Erdos635Window`, under [lean/](lean):

| Theorem | Statement |
|---|---|
| `exact_window` | `1 ≤ t → N < 5 * t → IsMaxCard t N (F t N)` |
| `boundary_exact` | `1 ≤ t → t % 8 ≠ 0 → IsMaxCard t (5 * t) (F t (5 * t))` |
| `boundary_drop` | `1 ≤ t → t % 8 = 0 → IsMaxCard t (5 * t) (F t (5 * t) - 1)` |
| `boundary_iff` | `1 ≤ t → (IsMaxCard t (5 * t) (F t (5 * t)) ↔ t % 8 ≠ 0)` |
| `upper_six` | `1 ≤ t → N < 6 * t → Admissible t N A → card A N ≤ F t N` |
| `t8_N40` | `F 8 40 = 29 ∧ IsMaxCard 8 40 28 ∧ ¬ IsMaxCard 8 40 29` |

`IsMaxCard t N v` states that every admissible `A` has `card A N ≤ v` and that some admissible `A` has `card A N = v`. `Admissible t N A` quantifies over `1 ≤ a` and `b ≤ N`.

| File | Content |
|---|---|
| [Basic.lean](lean/Erdos635Window/Basic.lean) | Prefix sums `S`, residue-class splittings, pairing lemma; the definitions `Conflict`, `Admissible`, `card`, `IsMaxCard`, `F` |
| [Upper.lean](lean/Erdos635Window/Upper.lean) | Upper bounds for $N<4t$, $4t\le N<6t$, and the improved bound at $N=5t$, $8\mid t$ |
| [Lower.lean](lean/Erdos635Window/Lower.lean) | The constructions $W_t$ and $W_t\setminus\{5t\}$: admissibility and exact counts |
| [Main.lean](lean/Erdos635Window/Main.lean) | The theorems in the table above |
| [CheckAxioms.lean](lean/CheckAxioms.lean) | Axiom audit of every theorem in the four modules |

**Relation to formal-conjectures.** For $t\ge1$, `Erdos635.IsAdmissible t A` with `A ⊆ Finset.Icc 1 N` is the same condition as `Admissible` here: $t\le b-a$ in $\mathbb N$ forces $a<b$. So `exact_window` says that `Erdos635.maxCard t N = F t N` for $N<5t$. The translation between `Finset` and indicator functions is not formalised here, because that would need Mathlib.

## Scope

* Proved: $M(t,N)$ for every $t\ge1$ and every $N\le5t$, and $M(t,N)\le F(t,N)$ for $N<6t$.
* Not proved: the value of $M(t,N)$ for $N>5t$. Part (i) of Problem 635 stays open beyond this range. On $(5t,6t)$ the maximum can fall below $F$ at points other than $N=5t$, for example $M(6,32)=22<23$, so the boundary behaviour does not continue as is.
* The case $t=1$ (all $N$, $M=\lceil N/2\rceil$) is Erdős's observation and is already proved in formal-conjectures. Theorem 1 adds nothing new there.
* Numerical observation, not proved: for $t\le24$ the first $N$ with $M(t,N)\ne F(t,N)$ is a multiple of $8$, namely 8, 16, 24, 24, 32, 32, 40, 40, 64, 64, 64, 64, 80, 80, 80, 80, 96, 96, 120, 120, 120, 120, 120, 120.

No claim of priority is made. We have not found this formula stated elsewhere.

## Verification

[verify.py](verify.py) shares no code with the Lean files and uses only integer arithmetic. It computes $M(t,N)$ exactly with a branch-and-bound search on the conflict graph, cross-checked against exhaustive subset enumeration for $N\le14$. It then checks:

* $M=F$ on all 4,060 pairs with $t\le40$ and $N<5t$;
* Theorem 2 at $N=5t$ for $t\le40$: 35 exact cases and 5 drops, at $t=8,16,24,32,40$;
* $M\le F$ on all 780 pairs with $t\le40$ and $5t<N<6t$;
* that the constructions are admissible and have the stated sizes, for $t\le40$ and $N\le5t$;
* negative controls. Conflicting pairs are rejected. The undropped set fails at $N=5t$ when $8\mid t$. No admissible set of size $M+1$ exists, checked exhaustively for small $N$. the window comparison rejects the perturbed formulas $F\pm1$ on every window pair, the swapped boundary law is rejected, and the explicit 12-pair matching gives $M(8,40)\le28$;
* the first-failure table above.

A [CI workflow](../../.github/workflows/erdos-635-window-ci.yml) replays `verify.py` in the three interpreter modes (checked against `logs/verify.txt`) and runs `replay.sh` (Lean build, forbidden-token scan, axiom audit, `leanchecker -v`) on every change to this folder.

Every mismatch raises `ValueError`. There are no `assert` statements and no floating-point arithmetic. The output is byte-identical under `python3 -I -B`, `-I -O -B` and `-I -B -W error`, and is saved in [logs/verify.txt](logs/verify.txt).

Lean: version 4.36.0, core library only, built with `warningAsError = true`. There is no `sorry`, `admit`, `native_decide` or custom axiom. [CheckAxioms.lean](lean/CheckAxioms.lean) checks all 41 stated theorems (180 declarations including auxiliary ones). Every axiom list is a subset of `[propext, Classical.choice, Quot.sound]` ([logs/axioms.txt](logs/axioms.txt)). Every module passes `leanchecker -v` and `leanchecker --fresh` ([logs/leanchecker.txt](logs/leanchecker.txt)).

To reproduce:

```sh
sh replay.sh            # verifier x3, lake build, axiom audit, leanchecker -v
sh replay.sh --fresh    # additionally leanchecker --fresh on every module (several minutes each)
```

This needs Python 3, Lean 4.36.0 via `elan` (pinned in `lean/lean-toolchain`), and `leanchecker` on `PATH`.
