# Erdős #461

Open · 18 December 2026

> Let $s_t(n)$ be the $t$-smooth component of $n$ - that is, the product of all primes $p$ (with multiplicity) dividing $n$ such that $p<t$. Let $f(n,t)$ count the number of distinct possible values for $s_t(m)$ for $m\in[n+1,n+t]$. Is it true that $f(n,t)\gg t$ (uniformly, for all $t$ and $n$)?

This is the statement on [erdosproblems.com/461](https://www.erdosproblems.com/461); the [formal-conjectures declaration](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/461.lean) formalises it with the same strict cutoff $p<t$. Write $F(t)=\min_nf(n,t)$. Neither a uniform linear bound nor a sequence with $f(n,t)=o(t)$ is obtained here. The results are a uniform density theorem just below the natural threshold, two conditions on the start $n$ under each of which $f(n,t)\gg t$ follows, a precise statement of what blocks the general case, and exact values of $F(t)$ for $t\le56$. The analytic arguments are written proofs in [PROOFS.md](PROOFS.md); they have not been refereed, and only the finite counting step of Theorem 1 and the structural lemmas are formalised.

## Main results

| Result | Scope | Proof |
|---|---|---|
| **Threshold criterion.** For $t\ge3$ two positions sharing a smooth part $s$ are at least $2s$ apart, so $f(n,t)\ge(1+1/c)^{-1}\#\{i:s_t(n+i)\ge ct\}$ and $f(n,t)\le ct+\#\{i:s_t(n+i)\ge ct\}$. Along any sequence of pairs, $f/t\to0$ is equivalent to $s_t(n+i)/t\to0$ in probability over the window. | Exact reduction; the spacing and uniqueness lemmas are Lean-checked against the formal-conjectures definitions. | [PROOFS.md §1](PROOFS.md#1-the-threshold-criterion) |
| **Theorem 1: positive density near the threshold.** For fixed $0<\epsilon\le1/2$ and $0<\theta<1$, uniformly in $n$, a proportion $c(\epsilon,\theta)>0$ of the positions satisfy $\prod_{p<t^\theta}p^{v_p(n+i)}\ge t^{1-\epsilon}$. The best density $D_\theta$ satisfies $\log D_\theta=-(1-\epsilon+o(1))\log(1/\theta)/\theta$ as $\theta\downarrow0$. | Unconditional. Counts positions, not distinct values, and the density degrades as $\epsilon\to0$, so it stops short of $f\gg t$. The finite sieve inequality is Lean-checked. | [PROOFS.md §3](PROOFS.md#3-theorem-1-uniform-density-near-the-threshold) |
| **Theorem 2: one affine alignment suffices.** Fix $0<x\le1/100$, $\eta>0$, $\delta=x/10^6$. If coprime $1\le a\le t^\delta$, $\lvert b\rvert\le t^{1+\delta}$ give $\sum_{t^x\le p\le t^{2x},\,p\mid an-b}1/p\ge\eta$, then $f(n,t)\gg_{x,\eta}t$. | Residues at all other primes and all higher powers arbitrary; $n$ of any size. | [PROOFS.md §4](PROOFS.md#4-theorem-2-one-affine-alignment) |
| **Theorem 3: many centres suffice.** With $B=[t^{0.4991},t^{0.4992}]$, if for some $C\subset\{0,\dots,t\}$ with $\lvert C\rvert\le t^{0.0001}$ the primes $p\in B$ dividing some $n+r$, $r\in C$, have $\sum1/p\ge\eta$, then $f(n,t)\gg_\eta t$. | Uses an elementary fourth-moment Kloosterman bound $\lvert S(a,b;l)\rvert\le2l^{3/4}$. | [PROOFS.md §5](PROOFS.md#5-theorem-3-many-possible-centres) |
| **Exact minima.** $F(t)$ for $2\le t\le56$ is `1 2 3 3 4 4 5 5 6 6 7 7 8 8 9 9 10 10 11 11 12 12 13 13 14 14 15 15 16 16 17 17 18 18 19 19 20 20 21 21 22 22 22 23 23 23 24 24 25 25 26 27 27 27 28`. Thus $F(t)=\lfloor t/2\rfloor+1$ for $3\le t\le43$, and $F(t)=t/2$ first at $t=44$. | Exhaustive branch-and-bound over residues; every minimum is attained by an explicit integer $n$ checked by trial division. | [exact/](exact/fmin.c), [exact_check.py](exact_check.py) |
| **Large-$t$ witnesses.** Explicit $n$ with $f(n,t)=46,87,168,317,623$ at $t=100,200,400,800,1600$. | Upper bounds only, found by randomised local search. The ratios decrease from $0.46$ to $0.389$. | [search/](search/witness_t1600.txt) |

### How the arguments work

Write $n+i=s\,u$ with $s=s_t(n+i)$ and every prime factor of $u$ at least $t$. For $t\ge3$ the cofactor is odd, so equal smooth parts $s$ sit at least $2s$ apart and a value $s\ge t/2$ occurs once. This turns the question into one about sizes: $f\gg t$ exactly when a positive proportion of the window has smooth part $\gg t$.

Theorem 1 takes $k$ primes from a short band just below $t^{(1-\epsilon)/k}$ and counts positions divisible by exactly $k$ of them. The binomial moments $\mathbb E\binom Hj$ for $j=k,k+1$ are computable because products of $k+1$ band primes are still $o(t)$, and the pointwise inequality $\binom ak\le\mathbf 1_{a=k}+(k+1)\binom a{k+1}$ converts them into a lower bound for $\Pr(H=k)$. Reaching $t^{1}$ itself would need products of size comparable to $t$, where divisibility in a window of length $t$ stops being equidistributed, and that is the whole difficulty.

Theorems 2 and 3 handle the regime where products $d$ just below $t$ divide $n+i$. If $d\mid an-b$ and $d\mid ai+b$ then $d\mid n+i$, so one affine relation serves every candidate modulus simultaneously. This lets the proof average over a large family of moduli $d$ and extend each $d$ by a further product $R$ of available primes, through a second-moment argument (Case A), or, when few primes are available, by showing that the cofactor $(n+i)/d$ itself has smooth part $\gg t/d$ on a fixed proportion of its progression (Case B). Theorem 3 replaces the affine relation by a bounded set of centres and controls the joint distribution of a prime $u$ and the inverse residue $A/u\bmod e$ through the Kloosterman bound; nine further prime factors from a band near $t^{0.00022}$ then push the smooth part past $t$.

### What remains

The general start $n$ chooses its residue modulo each prime independently. In Theorem 3 the bad set is small for each fixed centre $r$, but a start may place $-n\bmod p$ at order $P/\log P$ different centres within one dyadic block of $B$, and the union bound over centres is then useless. Letting the centre depend on the prime destroys the Fourier calculation behind the inverse-residue estimate; the same issue arises in Theorem 2 if $b$ varies with $d$. [PROOFS.md §6](PROOFS.md#6-the-obstruction-for-arbitrary-crt-starts) states a sufficient averaged estimate over pairs $(e,p)$ that would close the argument. It is unproved. Starts of polynomial height, e.g. $n=t^3$, satisfy the hypotheses of neither theorem, and are handled by the separate prior work cited below.

The finite data says little about the asymptotics. $F(t)/t$ is still near $1/2$ at $t=56$, and the large-$t$ witnesses are far above the known asymptotic upper bound $\limsup F(t)/t\le1-\log2\approx0.307$.

## Verification

Run from this directory with Python 3, and optionally Lean 4.36.0:

~~~sh
./replay.sh         # Python checks in three modes
./replay.sh --lean  # also both Lean files; set MATHLIB_LEAN_PATH for the Mathlib one
~~~

The script runs each Python check under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`, compares the outputs byte for byte, audits the Python sources for bare assertions, float or complex literals and conversions and true division, and fails if any bytecode cache exists. It prints `MODE_PARITY=3/3` and `PYCACHE=0`. Logs: [base](logs/base.txt), [optimized](logs/optimized.txt), [warnings as errors](logs/warnings.txt), [full replay](logs/replay.txt).

| Check | Scope | Controls |
|---|---|---|
| [exact_check.py](exact_check.py) | Full-period scans of every $n$ for $2\le t\le9$ by trial division; an independent Python reimplementation of the branch-and-bound for $5\le t\le31$; CRT reconstruction of an integer $n$ from each line of [exact/fmin_5_56.txt](exact/fmin_5_56.txt) and of [exact/brute_2_13.txt](exact/brute_2_13.txt), with $f(n,t)$ recomputed from $n+1,\dots,n+t$; the same for the five large-$t$ witnesses. | 138/138 rejected (each certificate tested at value $\pm1$) |
| [oracle_direct.py](oracle_direct.py), [oracle_crt.py](oracle_crt.py) | First and second moments of the hit counts $H(d,m)$ in paired progressions, the quantities behind Case A of Theorem 2, on 32 instances: once by direct enumeration and once by intersecting residue classes through the CRT. Identical output. | 64/64 corrupted moments rejected |
| [exact/fmin.c](exact/fmin.c), [exact/brute.c](exact/brute.c), not in the replay ([README](exact/README.md)) | The C searches that produced the certificate files: branch-and-bound for $5\le t\le56$ and full-period brute force for $2\le t\le13$. | none |
| [lean/Sieve461.lean](lean/Sieve461.lean) ([README](lean/README.md)) | `large_labels`: the finite sieve inequality of Theorem 1, uniform in the shift. Core Lean only; `replay.sh --lean` builds it and runs `leanchecker --fresh` (transcripts `lean/build.txt`, `lean/leanchecker.txt` are not committed in this PR, and no CI job builds this file). | n/a |
| [lean-mathlib/Erdos461Lemmas.lean](lean-mathlib/Erdos461Lemmas.lean) ([README](lean-mathlib/README.md)) | Smooth/rough factorisation, fibre spacing and uniqueness of large values, with the formal-conjectures definitions. Mathlib v4.36.0; `replay.sh --lean` builds it (transcript `lean-mathlib/build.txt` is not committed in this PR, and no CI job builds this file). | n/a |

Both Lean files have no proof holes or custom axioms, and `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` (a subset for some theorems). They check the stated lemmas, not Theorems 1–3 or the computations.

## Problem record and prior work

The problem is from Erdős and Graham [ErGr80, p. 92], who report $f(n,t)\gg t/\log t$; see the [problem page](https://www.erdosproblems.com/461) and the [forum thread](https://www.erdosproblems.com/forum/thread/461), which on 18 December 2026 had eight comments and no proof claims. A [forum post](https://www.erdosproblems.com/forum/thread/461#post-8948) gives $\limsup_tF(t)/t\le1-\log2$, which rules out a bound $f\ge t/2$ but not $f\gg t$. A [research archive in the solved-conjectures repository](https://github.com/1337isnot1337/solved-conjectures/tree/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/bounty-session-2026-11-21/erdos461) treats [polynomial heights](https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/bounty-session-2026-11-21/erdos461/polynomial-height.md), near agreement with rational shifts, two centres, typical starts and the largest prime progressions; its single-centre result assumes agreement up to bounded reciprocal mass across a long range of primes, whereas Theorem 2 assumes positive reciprocal mass in one band. Öztaş has a [partial formalisation](https://delphi.science/r/palomar/PALOMAR-2026-12-08-000022).

Theorems 1–3 were not found in the sources above, nor in the [HumanFIA](https://github.com/humanfia/math/tree/c037b16badc8e16c837b85910d387ff23b7449fc/erdos) and [0thernes](https://github.com/0thernes/0thernes-research-archive) archives; that search is limited to the material listed. No claim of priority is made.
