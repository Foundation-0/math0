# Erdős #311

**Status.** The upper bound, the converse and the density results are written proofs checked by exact finite computations; none has been peer reviewed. Lean 4 checks the finite and algebraic components; it proves the endpoint only from stated hypotheses on the record ratio, legal paths, three limiting counts and averaged inequalities, and the density estimate only from two explicit prime number theorem limits. That actual reciprocal subsets satisfy those hypotheses is paper mathematics. No formal proof of #311 is claimed. The Python runners are replayed in CI by [erdos-311-ci.yml](../../../.github/workflows/erdos-311-ci.yml); the Lean projects are not built in CI (see [Lean](#lean)).

Open. Let $V_N$ be the set of reciprocal subset sums $\sum_{n\in A}1/n$ with $A\subseteq\{1,\ldots,N\}$, let $\delta(N)$ be the least nonzero distance from $V_N$ to one, and put $R_N=-\log\delta(N)/N$ and $c_*=\liminf_{N\to\infty}R_N$. The [problem](https://www.erdosproblems.com/311) asks whether $R_N$ converges to a constant in $(0,1)$. Nothing here decides convergence or even positivity of $c_*$. What the work does is push the upper bound on $c_*$ down, explain exactly where the method producing it stops, bound the opposite direction in terms of how fast distinct sums accumulate, and show that very small errors cannot be frequent.

## The new upper bound

$$
c_*<0.81272134509199892 .
$$

This bound was established in [pull request #185](https://github.com/Foundation-0/math0/pull/185). The branch-crossing endpoint formalised in [lean/Crossing311.lean](lean/Crossing311.lean) and replayed by [verify_erdos311_branch_crossing.py](verify_erdos311_branch_crossing.py) recover the same endpoint and claim no improved upper bound.

The previous published value is $(\sqrt{25849}-73)/108=0.8127429817\ldots$ from the [fifteen-factor manuscript](https://isitsolved.com/journal/2612.01445/a-fifteen-factor-bound-for-reciprocal-subset-sums-in-erdos) (17 December 2026 revision), so the bound falls by about $2.164\cdot10^{-5}$. An intermediate product of 376 factors on 15 records, kept in [baseline/](baseline/REPORT.md), gave $0.81272439812448$; the new endpoint is $3.05303248108\cdot10^{-6}$ below that.

Every argument of this kind compares the hypothesised size of consecutive record errors $X,Y,Z$ with the primes forced to divide integer forms in them, since at a prime $p\in(N/3,N]$ the coefficient of the pole at $p$ takes only a few values and a coincidence of those labels removes $p$ from a denominator. Short products lose information at their ends, because a window sees only part of the label word a prime carries through successive records, and minimising each window separately lets one prime choose incompatible continuations. The proof in [REPORT.md](REPORT.md) instead follows one prime through one word from its first appearance until it crosses $3p$, and averages six weighted forms $X,\ X-Y,\ X-Z,\ X-Y\pm Z,\ X+Y-Z$ over an irregular record sequence with a shift-invariant weight, so no geometric growth of the record heights is assumed. Three crossing counts, with leading terms $1,\tfrac12,\tfrac13$ from the prime number theorem, are the only distributional input. A dynamic programme over the four possible crossing durations gives a closed form, identity (7), and the bound reduces to the crossing of two explicit rational functions of the record ratio $q$, which happens between $1.0760850752812496849$ and $1.0760850752812496850$. The exact method optimum is $0.812721345091998919348\ldots$.

The same endpoint also follows from fixed integer exponents, with no real weights: a [655-record product](search/FINITE.md) of degree $757976713988725475901370$ whose boundary loss is bounded by $2\cdot10^{-20}$, and a shorter 69-record product of degree 134330 that already gives $0.8127235$.

## Where this method stops

[A seven-word witness](ideas/DUAL.md) with exact rational masses satisfies every relaxed inequality at $c_d=0.8127213450919989$, about $2\cdot10^{-17}$ below the endpoint, with slack above $17\cdot10^{-18}$ in each of the six forms. It covers arbitrary multiplicities and shifts of the same six forms, the oldest-error size estimate and any fixed number of explicit cofactor layers; Lean proves an infinite continuation avoiding all six cancellations modulo every modulus above 22. So no amount of extra degree or record length takes this architecture to 0.80. The barrier is scoped to that relaxation. It is not a lower bound on $c_*$, and it says nothing about other forms, general polynomial products or arguments that use exact completion of a common numerator, which is the condition the relaxation discards ([REPORT.md §5](REPORT.md#5-why-the-method-stops)).

## The opposite direction

With $b(N)=\min\{k:|V_k|\ge N\}$, [the baseline](baseline/REPORT.md) proves

$$
-\log\delta(N)\ \ge\ (1-o(1))\,\frac{N}{b(N)}
$$

by sieving a small positive numerator and finishing the exact remainder with dyadic denominators. It also proves a matching grid converse: for any $D\to\infty$ with $\log\#\{0\le a<D:a/D\in V_N\}\sim\log D$, one has $\log D\le(1+o(1))N/b(N)$. Since $b(N)=(\log N)^{1+o(1)}\to\infty$, neither statement forces $c_*>0$, and the converse needs many represented numerators, so it says nothing about a single minimiser.

## Small errors are infrequent

Grouping cutoffs by equal rational values and comparing the last value chosen with an earlier, different one gives, for $0\le\alpha<1/6$,

$$
\overline{d}\,\{n: R_n\ge1-\alpha\}\le4\alpha,
\qquad\text{so}\qquad
\underline{d}\,\{n:\delta(n)>e^{-9n/10}\}\ge\tfrac35 ,
$$

against the $2900/13279$ in the fifteen-factor manuscript. Proof and scope are in [NEIGHBORS.md](NEIGHBORS.md).

The same count gives a partial result on [#317](https://www.erdosproblems.com/317), for the lcm-threshold variant only. With $M(n)$ the least positive $|\sum_{k\le n}\epsilon_k/k|$, $\epsilon_k\in\{-1,0,1\}$, and $L_n=\operatorname{lcm}(1,\ldots,n)$, the upper density of $\{n: L_nM(n)\le e^{\alpha n}\}$ is at most $6\alpha$ for $0\le\alpha<1/8$, improving $\min(1,6\alpha/(1-8\alpha))$ from [iis:2612.00600](https://isitsolved.com/journal/2612.00600/a-density-one-lower-bound-for-signed-sums-of-reciprocals). The same density estimate, including the endpoint $\alpha=1/8$, is already in the open math0 pull request [#165](https://github.com/Foundation-0/math0/pull/165) by the same author; what is new here is its Lean formalisation and the transfer back to #311 above. Nothing in this folder imports from or links to a file of #165, so the checks here do not depend on which of the two lands first. Neither question in #317 is settled: the estimate permits infinitely many isolated cutoffs with $L_nM(n)=1$.

## Lean

Four Lean 4.33.1 projects, with Mathlib pinned in each `lake-manifest.json`, contain 72 audited theorems, with no proof placeholders, `admit` or native decision, and every `#print axioms` audit reports a subset of `propext`, `Classical.choice` and `Quot.sound`. Build, axiom audit and `leanchecker --fresh` all return 0. These runs are local and recorded in the committed logs; no workflow builds these four projects, and the catalogue Lean build does not cover them. Each Mathlib replay takes up to about twenty minutes, so they are deliberately left out of CI.

| Project | Theorems | Coverage |
|---|---:|---|
| [baseline/lean](baseline/lean/README.md) | 23 | LCM bound, prime-power divisibility, weighted linear-form spacing, Sawin's three-factor product, equivalence of the two threshold formulations ([checker](baseline/lean/checker.log)) |
| [lean](lean/Transfer.lean) | 17 | Polynomial interval arithmetic, all legal label traces, the four certified path minima, identity (7), the pairing and endpoint, and `Peel.limit_record` from the `Counts` hypotheses ([core](lean/checker.log), [transfer](lean/transfer_checker.log)) |
| [ideas/lean](ideas/lean/Dual311.lean) | 11 | Exact phase masses, the six strict inequalities, arbitrary lists with repetitions, and the infinite continuation ([log](ideas/lean/verify.log)) |
| [neighbor317](neighbor317/Frequent.lean) | 21 | `signed_density` and `unsigned_density`, conditional only on two explicit prime number theorem limits ([checker](neighbor317/checker.log)) |

The formal boundary is explicit. Lean proves the numerical endpoint from hypotheses on the record ratio, legal paths, three limiting counts and averaged inequalities; that actual reciprocal subsets satisfy those hypotheses (record extraction, the prime number theorem and the shift estimate) is proved on paper in [REPORT.md §§2–3](REPORT.md#2-reducing-small-errors-to-a-narrow-range-of-record-ratios). The integer products, the asymptotic construction and the grid converse are also paper proofs with exact checks. No formal proof of #311 is claimed.

## Verification

Two exact-arithmetic oracles share no application code. [oracle_a.py](oracle_a.py) works in $t=1/q$, propagates prefix costs and certifies signs by interval and homogeneous polynomial tests; [oracle_b.py](oracle_b.py) works in $q$, minimises suffixes, checks polynomial identities at 22 integer nodes and encloses the derivative by Horner arithmetic. Both verify [certificate.json](certificate.json) and both integer products. Every runner executes under `python3 -I -B`, `-I -O -B` and `-I -B -W error`, requires identical output, rejects crashes and timeouts as failures, and scans for floating-point literals, bare `assert` and bytecode caches.

| Evidence | Negative controls | Rejections |
|---|---:|---:|
| [Record](verification.log) | 66 | 396 |
| [Dual and continuation](ideas/verification.log) | 63 | 378 |
| [Density](neighbor317/verification.log) | 64 | 384 |
| [Non-product tests](nonproduct/verification.log) | 32 | 192 |
| [Baseline](baseline/verification.log) | 46 | 276 |

The [neighbour sweep](probe_311_neighbors.py) reproduces [311_NEIGHBORS_CERT.json](311_NEIGHBORS_CERT.json) byte for byte, including the hashes of every input file.

## Prior work

On 18 December 2026 the [forum thread](https://www.erdosproblems.com/forum/thread/311) had eight posts and no proof claims, and the [teorth registry](https://github.com/teorth/erdosproblems) lists #311 as open. The product method goes back to [Sawin](https://www.erdosproblems.com/forum/thread/311#post-7308), the plateau inequality of [iis:2612.00594](https://isitsolved.com/journal/2612.00594/an-unconditional-record-spacing-bound-for-erdos-problem-311) and the fifteen-factor manuscript; [baseline/PRIOR.md](baseline/PRIOR.md) records the repository searches. The cited preprints were not independently audited. This is a bounded search and no priority is claimed.

## Reproduction

The five Python runners below are run by [erdos-311-ci.yml](../../../.github/workflows/erdos-311-ci.yml) on every change to this folder. The four Lean replays are not.

```bash
export PYTHONDONTWRITEBYTECODE=1
timeout -k 5 300 python3 -I -B -W error verify.py               # record, three modes, 66 controls
timeout -k 5 200 python3 -I -B -W error ideas/verify_dual.py    # seven-word dual
timeout -k 5 250 python3 -I -B -W error neighbor317/verify.py   # density oracles
timeout -k 5 350 python3 -I -B -W error nonproduct/verify.py    # small exhaustive tests
(cd baseline && timeout -k 5 300 python3 -I -B -W error verify.py)
(cd lean && lake exe cache get && bash replay.sh)
(cd neighbor317 && lake exe cache get && bash replay.sh)
(cd ideas/lean && bash verify.sh)
(cd baseline/lean && lake exe cache get && bash verify.sh)
```

The Python runners take a few minutes in total. The Mathlib replays take up to about twenty minutes each, mostly in `leanchecker --fresh`.
