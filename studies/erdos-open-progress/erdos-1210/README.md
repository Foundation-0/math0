# Erdős #1210

Open. Neither a uniform bound $\sup_n(M(n)-S(n))<\infty$ nor a family with unbounded excess was obtained. What is proved here is a uniform bound with coefficient 2 where 1 is needed, an exceptional-set estimate and bounded centred moments on dyadic ranges, a secondary term for the mean, an exact obstruction to fixed prime prices, an exact integrality gap at $n=1328$, and an independently checked bound $M\le F\le S+1$ through $10^7$. The analytic arguments are written proofs that have not been externally reviewed; Lean checks the finite and conditional lemmas listed below, not the analysis or the numerical range.

For $n\ge2$,
$$M(n)=\max_{A\subseteq\{1,\ldots,n-1\}\ \text{pairwise coprime}}\ \sum_{a\in A}\frac1{n-a},\qquad S(n)=\sum_{p<n}\frac1p .$$
$F(n)$ is the fractional optimum of the same packing with prime capacities (each prime used by total weight at most 1, the value 1 counted separately), so $M\le F$. $U(n)$ is the first-hit cover: pay once, for each prime $p$, the largest weight $1/(n-a)$ among $a$ with least prime factor $p$, plus $1/(n-1)$ for $a=1$. $L(n)$ is the sum over strict self-rough distances $d=n-a$, those with $P^-(n-d)>d$, which form a feasible integer packing. Write $b=e^{-\gamma}$.

## Main results

| Scope | Result | Proof |
|---|---|---|
| Every $n$ | $M\le F\le U\le 2\log\log n+O(1)$ | [Endpoint sieve](analysis_upper/Tails.md#1-deterministic-estimates) |
| Dyadic ranges | $\#\{N<n\le 2N: U(n)>S(n)\}\ll N\exp(-c(\log N)^{(1-b)/(2-b)})$ for an absolute $c>0$ | [Block variance and high moments](analysis_upper/Tails.md) |
| Dyadic ranges, every fixed $r>0$ | $\sum_{N<n\le2N}\lvert W(n)-b\log\log N\rvert^r\ll_r N$ for every $L\le W\le U$, in particular $W=M,F$ | [Tails.md](analysis_upper/Tails.md) |
| Mean | $\sum_{n\le N}W(n)=bN\log\log N+c_WN+o(N)$ for $W=M,F$, with $c_F>c_M$ and an explicit limiting law for the premium over $L$ | [MeanAndGap.md](MeanAndGap.md) |
| Infinitely many $n$ | $M(n)\ge b\log\log n+(1-b)\log\log\log n-O(1)$ by averaging primorial multiples | [Fluctuation.md](analysis_lower/Fluctuation.md) |
| Fixed prime prices | Keeping every baseline price $1/p$ forces an exact minimum extra cost $E(n)=\sum_{2\le a<n}\bigl(\tfrac1{n-a}-\sum_{p\mid a}\tfrac1p\bigr)_+$, of mean $b\log\log N+O(1)$ | [Prices.md](Prices.md) |
| $n=1328$ | $F(1328)-M(1328)=\dfrac{25376786565731}{9318778155326520}$ from matching primal and dual certificates | [gap/README.md](gap/README.md) |
| $2\le n\le 10^7$ | $M(n)\le F(n)\le S(n)+1$, with equality exactly at $n\in\{2,3,4,6\}$; outside seven listed centres $F-S<479/500$ | [Two independent calculations](verify/README.md) |

### How the bounds work

* The LP dual prices each prime $p<n$ by $y_p\ge0$ so that every $2\le a<n$ is covered, $\sum_{p\mid a}y_p\ge 1/(n-a)$. Pricing in descending prime order and paying only the residual at the least prime gives a feasible cover $T\le U$ at every centre, and the primal–dual slack identity turns any matching pair into an exact value.
* The coefficient 2 comes from the window sieve: after cheap small-factor charges, sifting a window of length $x$ gives $2x/\log x$ with an integrable error, twice the target. Substituting $\pi(x)+O(x/\log^2x)$ there would assume an unresolved short-interval prime inequality, and the proof does not.
* For almost all centres the improvement comes from second moments taken within blocks $T<\log d\le 2T$. The normalised pair product is a nonnegative divisor expansion in the gap whose cumulative excess is nonpositive, and taking square roots block by block avoids any pair asymptotic. Higher moments on shorter distances give the exceptional-set estimate, which still allows infinitely many exceptions.
* Relative to $L$, the prefix of distances through $Y$ has the sharp bound $0\le W_Y-L_Y\le\sum_{p\le Y}1/(p+(n\bmod p))$, with equality in $\sum_{p\le Y}1/p$ exactly when $\prod_{p\le Y}p\mid n$. This disproves $M=L+O(1)$, but the primorials needed grow too fast to refute the inequality itself.
* At $1328$ the columns $1309,1323,1326$ form a conflict triangle with pairwise common primes $7,3,17$ and none common to all three; the root optimum puts weight $1/2$ on each, and branching on $1326$ gives two integral optima with matching prices. The gap persists, within any fixed tolerance, on a set of positive lower density.

### What remains

$$M(n)-S(n)=\bigl(F(n)-S(n)\bigr)-\bigl(F(n)-M(n)\bigr).$$
A uniform upper bound on the first bracket would suffice; it has the exceptional-set estimate but no pointwise bound. The second bracket has a limiting law, and no uniform bound on it is proved. Equivalently, with $B_A(m)=\#\{a\in A:n-a\le m\}$ and $N=n-1$, the missing statement is
$$\sup_{n,A}\sum_{m=1}^{N-1}\frac{B_A(m)-\pi(m)}{m(m+1)}<\infty .$$
Even coefficient $1+o(1)$ would need control of the additive error. A proof for every centre, or a family with unbounded positive signed sum, is still missing.

## Exact experiments and verification

Run from this directory with Python 3, gcc/g++, and optionally Lake with Lean 4.33.1:

~~~sh
./replay.sh          # finite checks, about one minute
./replay.sh --lean   # plus the Lean build and fresh kernel replay
~~~

Every Python checker uses integers or `fractions.Fraction` and is run under `python3 -I -B`, `-I -O -B` and `-I -B -W error` with byte-for-byte comparison; the replay fails on bytecode caches, `assert` statements or float literals. The C and C++ screens are built into a temporary directory, once with sanitizers.

| Check | Scope |
|---|---|
| [events.c](verify/events.c) and [blocks.cpp](verify/blocks.cpp) | Two independent integer screens of $K(U-S)$ over $2\le n\le10^7$ with directed rounding; both leave the same [281 centres](verify/shortlist.a). |
| [oracle_a.py](verify/oracle_a.py) and [oracle_b.py](verify/oracle_b.py) | Separate exact residual pricing on the 281 survivors, the [seven extremal witnesses](verify/leaders) and the $1328$ certificates. Each rejects 115 negative controls in each mode. The transcript is printed by [verify/replay.sh](verify/replay.sh) and not committed (`*.log` is ignored by git); the [canonical output](verify/logs/A.isolated) is. |
| [periods_a.py](verify/periods_a.py) and [periods_b.py](verify/periods_b.py) | A graph recursion and a CRT dynamic programme agree on all $30030\cdot16$ prefix values, giving $\mathbb E G_M\ge 4342506239/10821610800$. The summary is printed by [verify/periods.sh](verify/periods.sh), whose [digest](verify/logs/periods.sha256) is committed; the two 2.4 MB outputs are regenerated and checked against [OMITTED.sha256](OMITTED.sha256). |
| [simplex.py](gap/simplex.py) | Rational simplex reproducing the [primal and dual certificates](gap/gap.txt) at $1328$. Output of [verify/generator.sh](verify/generator.sh) is committed in [verify/logs/generator](verify/logs/generator). |

The seven centres where the screens are not strict below $479/500$ are $2,3,4,6$ (defect $1$), $10$ ($61/63$), $84$ and $204$; at each, $F=M$ is certified exactly. The calculation bounds $F-S$ throughout the range and gives exact values at these centres; it does not compute $M(n)$ exactly elsewhere. The equality cases show that any constant valid for all $n\ge2$ must be at least 1.

### Lean scope

[lean/](lean/) pins Lean and Mathlib v4.33.1 ([lean-toolchain](lean/lean-toolchain), [lake-manifest.json](lean/lake-manifest.json)); run `lake exe cache get` once there. [lean/replay.sh](lean/replay.sh) builds every module and runs `leanchecker --fresh` on the umbrella [Final1210](lean/Final1210.lean). As written, the script fails unless the build prints only `propext`, `Classical.choice` and `Quot.sound` as axioms and contains no `sorry`, warning or error, and it records the `leanchecker` exit code; it also refuses sources containing proof holes, `axiom` or `native_decide`. Its logs (`lean/build.log`, `results.log`, `checker.log`) are not committed (`*.log` is ignored by git) and no CI job builds this lake project, so nothing in the repository currently records that the 14 modules build or pass `leanchecker`; this is unverified until someone runs `lean/replay.sh`.

| Lean source | Checked content |
|---|---|
| [Erdos1210Partial](lean/Erdos1210Partial.lean), [Primorial](lean/Primorial.lean) | Strict and weak rough constructions, first-hit bound, small-factor charge, exact primorial gain and its unboundedness over $L$ |
| [Dual](lean/Dual.lean), [Premium](lean/Premium.lean) | Weak duality and slack, recursive prices, positive deficits, matching lower and upper bounds for required price increases |
| [Prefix](lean/Prefix.lean), [PrefixMax](lean/PrefixMax.lean), [Tail](lean/Tail.lean) | Integer optimum over distance prefixes, periodicity, monotonicity, sharp equality criterion, tail decomposition with arbitrary cutoffs |
| [Fractional](lean/Fractional.lean) | Rational capacities, periodicity, restriction, extension, excess and tail control for feasible vectors |
| [Factors](lean/Factors.lean), [Covariance](lean/Covariance.lean) | Normalised product expansion, signed off-diagonal bound and finite variance inequality with explicit count-discrepancy hypotheses |
| [Mean](lean/Mean.lean) | Period means, convergence given a vanishing mean tail, and transfer of an assumed reference expansion to the integer optimum |
| [Structure1210](lean/Structure1210.lean), [Analysis1210](lean/Analysis1210.lean), [Final1210](lean/Final1210.lean) | Import umbrellas with axiom printouts |

The uniform sieve estimates, high moments, limiting distributions, asymptotic constants, lower fluctuation and the infinite transfer of the gap are paper arguments; in particular the hypotheses of the Lean mean-transfer and variance lemmas are discharged analytically in the notes. The numerical certificates and the range through $10^7$ are checked by the programs above, not in Lean. The original target statement is not among the formal conclusions.

## Problem record and prior work

The [problem page](https://www.erdosproblems.com/1210) and [forum thread](https://www.erdosproblems.com/forum/thread/1210) record the question as open; the earlier 1977 question about primes above a centre is distinct. The [teorth registry](https://github.com/teorth/erdosproblems) marks it open, and [formal-conjectures PR 3809](https://github.com/google-deepmind/formal-conjectures/pull/3809) adds statements. [Li](https://arxiv.org/abs/2606.17955) proves average and almost-all estimates and a pointwise coefficient $2+\varepsilon$; the second-moment bound here at $r=2$, $W=L$ recovers [Li (4.3)](https://arxiv.org/pdf/2606.17955v2#page=10). [Bado](https://www.researchgate.net/publication/405212040_A_Dyadic-Farey_Reduction_for_an_Erdos_Problem_on_Pairwise_Coprime_Sets) discusses distance windows, the [working report](https://www.erdosproblemaday.com/report/1210) gives support compression and exact values through 1000, and a [separate computation](https://github.com/arhancanli/quantavane-erdos-results) reports exact values through 1794. The forum's [warning](https://www.erdosproblems.com/forum/thread/1210#post-5296) about short-interval substitutions is respected in the upper bound. Searches up to 18 December 2026 found no solution; absence from the inspected records does not rule one out. No claim of priority is made.
