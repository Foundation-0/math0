# A density improvement for #317 and its consequence for #311

The transferable step is **counting cutoffs with exceptionally small errors**. At the first cutoff where the last value was chosen, compare that value with a different earlier one. This accounts simultaneously for the duration of a repeated value and the spacing between distinct values.

Write $L_n=\operatorname{lcm}(1,\ldots,n)$ and let $M(n)$ be the minimum positive magnitude of a signed sum $\sum_{k\le n}\epsilon_k/k$, $\epsilon_k\in\{-1,0,1\}$. Write $\delta(n)$ for the minimum nonzero distance of a reciprocal subset sum from one, and use natural density throughout. The following estimates improve the specific formulas cited below. I have no priority or optimality claim.

| Problem | Exceptional cutoffs | Upper density |
|---|---|---|
| [#317](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/317.lean) | $L_n M(n)\le e^{\alpha n}$ | $\le 6\alpha$ for $0\le\alpha<1/8$ |
| [#311](https://erdosproblems.ai/wiki/problems/unit_fractions/E0311) | $\delta(n)\le e^{-(1-\alpha)n}$ | $\le 4\alpha$ for $0\le\alpha<1/6$ |

* [iis:2612.00600, Theorem 2](https://isitsolved.com/journal/2612.00600/a-density-one-lower-bound-for-signed-sums-of-reciprocals) give $\min(1,6\alpha/(1-8\alpha))$ for $0<\alpha<1/8$. At $\alpha=1/100$ the estimate above gives $3/50$ in place of $3/46$. At $\alpha=1/10$ it gives $3/5$ in place of the trivial bound one. That paper's separate power saving on the number of exceptions at polynomial numerator thresholds is stronger in that regime.
* At $1-\alpha=9/10$ the lower density of cutoffs with $\delta(n)>e^{-9n/10}$ is at least **$3/5$**. Compare $2900/13279$ in [the 15-factor manuscript, “Density of witnesses”](https://isitsolved.com/journal/2612.01445/a-fifteen-factor-bound-for-reciprocal-subset-sums-in-erdos). That manuscript also gives estimates at exponents below $5/6$, outside the unsigned range here.

## Proof

**Local factors.** Put $P_n=\prod_{n/2<p\le n}p$ over primes. Use a positive magnitude $x$ attainable at height $n$. In #317 the sign of the sum can be reversed. In #311 retain the sign of the original error when computing residues. We have $L_nx\ge1$ in either setting. For distinct attainable magnitudes $x>y>0$,

\[
 P_n\le C L_n^{d+1} x^d y,\qquad
 (d,C)=
 \begin{cases}
 (3,1)&\text{for signed sums},\\
 (2,2)&\text{for unsigned errors}.
 \end{cases} \tag{1}
\]

Indeed let $u,v$ be the integer numerators on denominator $L_n$. At each prime in $P_n$, their residues are $L_n/p$ times labels from $\{-1,0,1\}$ or $\{0,1\}$ respectively, because $p$ itself is the only multiple of $p$ available. In the signed case the product $uv(u-v)(u+v)$ vanishes modulo $p$ and has magnitude at most $L_n^4 x^3 y$. In the unsigned case $uv(u-v)$ vanishes and has magnitude at most $2L_n^3 x^2 y$. Both products are nonzero. This uses the signed four-factor comparison of [iis:2612.00600](https://isitsolved.com/journal/2612.00600/a-density-one-lower-bound-for-signed-sums-of-reciprocals) at a common cutoff and the unsigned three-factor comparison in [the baseline, §2.1](baseline/REPORT.md). The improvement comes from the count below.

**Turning the limits into finite inequalities.** Fix $\alpha<b<1/(2d+2)$, write $\beta=1-b$, and take $s=1+(b-\alpha)/2$. Thus $s>1$ and $s\beta<1-\alpha$. At each qualifying cutoff $n$ choose one witness $x_n$ and put $H(n)=-\log(x_n)/s$. The prime number theorem gives $\log L_n/n\to1$ and $\log P_n/n\to1/2$ by subtracting the prime weights through $n/2$ and bounding higher powers by $\sqrt n\log n$. Hence, eventually,
\[
 \log L_n\le s(n-1),\qquad
 \log C+(d+1)\log L_n-\log P_n\le (d+1/2)s(n-1).
\]
The threshold gives $-\log x_n\ge \log L_n-\alpha n$ for #317 and $-\log x_n\ge(1-\alpha)n$ for #311. Thus, after omitting a fixed initial segment,
\[
 \beta n\le H(n)\le n-1.
\]
For qualifying $v<w$ with $H(v)\ne H(w)$, both values are attainable at $w$. Applying (1) in decreasing order of magnitude yields
\[
 d\min(H(v),H(w))+\max(H(v),H(w))\le(d+1/2)(w-1). \tag{2}
\]

**Counting the last group.** Any finite set $S$ of these remaining cutoffs up to $X$ has cardinality at most $2dbX$. Induct on $X$, taking the empty set as immediate. Put $z=\max S$, $w=\min\{n\in S:H(n)=H(z)\}$, $t=w-1$, and $v=\max(S\cap[1,t])$ or zero if empty. We have
\[
 \beta z\le t,\qquad \beta(dv+z)\le(d+1/2)t. \tag{3}
\]
For $v>0$ the second bound follows from (2) since both heights have $H\ge\beta v$ and one has $H\ge\beta z$. For $v=0$ it follows from the first bound. The exact identity
\[
 \beta\big[2db(z-v)-(z-t)\big]
 =2b\big[(d+1/2)t-\beta(dv+z)\big]
  +[1-(2d+2)b](t-\beta z)
\]
has a nonnegative right-hand side. By induction there are at most $2dbv$ elements before $w$, and at most $z-t$ elements from $w$ onward. Their sum is at most $2dbz\le2dbX$. Missing cutoffs inside the last interval and repetitions of earlier values do not affect the argument. Restoring the fixed initial segment, dividing by $X$ and letting $b\downarrow\alpha$ gives the table.

For a numerical check of the limitation of this final step, put $b=1/10$, $z=60$ and $t=54$. Taking $v=50$ for $d=3$ or $v=45$ for $d=2$ makes both inequalities (3) equalities. These examples concern the inequalities alone. No attainable reciprocal sums are inferred from them.

## Transfer checks

**Composition.** The local products transfer to #317 because signed sums are exactly differences of two subset sums. The two choices for each numerator's membership at an upper-half prime become three choices for the difference. A fourth factor handles opposite signs. Grouping cutoffs by equal magnitudes then gives the two density bounds above. This route does not use the large product certificate or its ratio restrictions.

**Invariant.** The quantity used at every step is the exact rational magnitude at a common cutoff. Its numerator usually changes with the cutoff. Treating equal rational values as distinct would make the product zero. The signed density estimate still permits infinitely many isolated cutoffs with $L_nM(n)=1$ and says nothing decisive about the existence of an $O(2^{-n})$ upper bound for every $n$. These are the two goals of [#317](https://erdosproblems.ai/wiki/problems/unit_fractions/E0317).

**Thresholds.** The last coefficient of the identity changes sign beyond $b=1/(2d+2)$. This identifies the end of this argument's range. For [#320](https://erdosproblems.ai/wiki/problems/unit_fractions/E0320) let $S(k)$ count all distinct values, so $b(N)$ in the #311 report is its generalized inverse at $N$. The grid converse compares $S(\lfloor N/p\rfloor)$ to $p$ and restricts near-full grids. The input on $S$ goes in the opposite direction to the desired refinement of $S$ itself. In [#321](https://erdosproblems.ai/wiki/problems/unit_fractions/E0321) a family of $r$ denominators with all sums distinct gives $2^r\le S(N)$. Counting distinct points on a grid does not specify a set of denominators whose entire Boolean cube maps injectively. Already $1/2=1/3+1/6$ produces a collision. No improvement on these count problems follows here. See also the [Bettin–Grenié–Molteni–Sanna lower bound and tables](https://arxiv.org/abs/2509.10030).

**Required hypotheses and previous results.**

| Neighbor | Transfer check |
|---|---|
| [#310](https://erdosproblems.ai/wiki/problems/unit_fractions/E0310) | The input is an arbitrary dense set and the desired output is a positive rational at most one of bounded denominator. A bound for small nonzero errors does not furnish exact hits. A dense set can omit every power of two used in the completion. Compare [Liu–Sawhney, Proposition 1.4](https://arxiv.org/abs/2404.07113). |
| [#312](https://erdosproblems.ai/wiki/problems/unit_fractions/E0312) | A multiset of reciprocal mass $>K$ is given. Repetitions enlarge the local alphabet and the objective permits equality and prescribes the side of approximation. The #311 sieve needs blocks unavailable in arbitrary multisets. Compare [Korsky](https://arxiv.org/abs/2607.04157) and the [December multiscale estimate](https://itsdavis.com/solved-conjectures/results/erdos-312-unit-fractions/prime-spectrum/). |
| [#313](https://erdosproblems.ai/wiki/problems/unit_fractions/E0313) | For a nonempty finite prime set with product $D$, the numerator of the sum on denominator $D$ is a unit at every selected prime. A deficit $1/m$ therefore forces $m=D$ and $D/p\equiv-1\pmod p$ for all $p\mid D$. The grid method varies the numerator and uses composite denominators. It cannot force these exact prime-only conditions. Compare [Wang's construction](https://arxiv.org/abs/2605.21518). |
| [#314](https://erdosproblems.ai/wiki/problems/unit_fractions/E0314) | The denominators are a consecutive block ending at its first crossing of one. A bound about some subset of a prefix gives no way to prescribe all these memberships. The scale is polynomial in the starting point. [Lim and Steinerberger](https://arxiv.org/abs/2405.11354) use harmonic expansions and approximations to $e$. |

**Second transfer and stopping test.** Moving from #311 to #317 and back via (2) strengthens the unsigned density at high rates. A second attempted transfer from signed pigeonholing to a fixed target fails at the sign constraint. At $n=9$ the two exact checks below give $M(9)=1/630$ but $\delta(9)=1/252$. Thus even at one height, a smallest signed sum need not supply an equally good approximation to one. To exploit the counting route one would need to control a particular numerator or force the negative part of the difference to sum to one.

These comparisons concern specific public formulas and problem statements checked on 18 December 2026. The statement links include secondary summaries where the original problem pages were unavailable to the browser. They are not certificates of current comprehensive priority.

## Verification

[Frequent.lean](neighbor317/Frequent.lean) contains 21 theorems. It imports a copy of [the baseline finite arithmetic](neighbor317/Gap311.lean). The final statements `signed_density` and `unsigned_density` formalize the two rows in eventual upper-density form, requiring the inequalities for **every** finite subset of the exceptional set through $X$ once $X$ is sufficiently large. Both take the standard two prime-number-theorem limits as an explicit hypothesis `PrimeLimits`. Lean proves the derivation from those limits, including normalization, the product estimates and all counting and limiting steps. The prime number theorem itself is external. The representations are a positive difference of two subset sums and the positive absolute error for one subset sum. The two-subset representation coincides with ternary signed coefficients by canceling overlap and, conversely, separating positive and negative indices.

The independent checks read [witness.json](neighbor317/witness.json). Row $d$ stores the coefficient pairs of the forms, bit masks of vanishing factors on each local label pair in ascending lexicographic order, the two affine weights as constant and linear coefficients, and the density coefficient. The finite data list the count of distinct nonzero magnitudes and the reduced minimum at each cutoff through 11.

* [Integer oracle](neighbor317/integral.py) checks the polynomial identity by convolution, proves both multipliers nonnegative by endpoint comparisons, and enumerates on the LCM lattice.
* [Interpolation oracle](neighbor317/interpolation.py) checks the identity on three independent triples at three rational nodes, sufficient for a linear form with polynomial coefficients of degree at most two. It splits odd and even denominators on the factorial lattice.
* Both verify all local label pairs and test the product divisibilities and size estimates on distinct magnitudes through height 7. The [runner](neighbor317/verify.py) rejects crashes and timeouts. Both passed 64 distinct negative controls in each of three interpreter modes, 384 rejections total. See [verification.log](neighbor317/verification.log).

From this directory, run the following. The Lake manifest pins Mathlib; run `lake exe cache get` in `neighbor317/` first.

~~~sh
cd neighbor317
timeout -k 5 180 python3 -I -B -W error verify.py
timeout -k 5 940 bash replay.sh
~~~

All 21 new theorems use only the standard three axioms. The build, axiom audit and `leanchecker --fresh` returned 0, with no proof placeholders. Logs are [build](neighbor317/build.log), [axioms](neighbor317/axioms.log), and [fresh checker](neighbor317/checker.log).
