# Erdős problem 311: the rate bound 0.81272134509199892, where the method stops, and how rarely errors are small

Let $\delta(N)$ be the least nonzero value of $|1-\sum_{n\in A}1/n|$ over $A\subseteq\{1,\ldots,N\}$ and put $c_*=\liminf_{N\to\infty}(-\log\delta(N))/N$. [Problem 311](https://www.erdosproblems.com/311) asks whether $(-\log\delta(N))/N$ converges to a constant in $(0,1)$. It is open, and nothing here decides it, not even whether $c_*>0$. What this package proves in Lean 4 is the formal core of three results about $c_*$:

$$
c_*<0.81272134509199892,
$$

which lowers the $(\sqrt{25849}-73)/108=0.8127429817\ldots$ of the [fifteen-factor manuscript](https://isitsolved.com/journal/2612.01445/a-fifteen-factor-bound-for-reciprocal-subset-sums-in-erdos) (17 December 2026 revision) by about $2.164\cdot10^{-5}$; a dual witness showing that the method behind it cannot go below $0.8127213450919989$, about $2\cdot10^{-17}$ under the endpoint; and the statement that cutoffs with $-\log\delta(n)\ge(1-\alpha)n$ have upper density at most $4\alpha$ for $0\le\alpha<1/6$, so $\delta(n)>e^{-9n/10}$ on a set of lower density at least $3/5$.

The paper proof, the certificates and the original four Lean projects are in open pull request [Foundation-0/math0#185](https://github.com/Foundation-0/math0/pull/185), at [`studies/erdos-open-progress/erdos-311/`](https://github.com/Foundation-0/math0/tree/b6c35d7aa88fbc1d9c9698db423bee254894e7cb/studies/erdos-open-progress/erdos-311) in commit `b6c35d7`. This directory repackages the 72 theorems as one Lake project for the Palomar Registry, with a comparator challenge for the twelve headline statements.

## Why the bound moves

Any argument of this kind compares the assumed size of consecutive record errors $X,Y,Z$ with the primes that are forced to divide integer forms in them: at a prime $p\in(N/3,N]$ the coefficient of the pole at $p$ takes only a few values, and when two labels coincide $p$ drops out of a denominator. Short products lose information at their ends, because a window sees only part of the label word a prime carries through successive records, and minimising each window separately lets one prime choose incompatible continuations. The proof follows one prime through one word, from its first appearance until it crosses $3p$, and averages six weighted forms $X,\ X-Y,\ X-Z,\ X-Y+Z,\ X-Y-Z,\ X+Y-Z$ over an irregular sequence of records with a shift-invariant weight, so geometric growth of record heights is never assumed. Three crossing counts with leading terms $1,\tfrac12,\tfrac13$ from the prime number theorem are the only distributional input. A dynamic programme over the four possible crossing durations gives a closed form, and the bound reduces to the crossing of two rational functions of the record ratio $q$, between $1.0760850752812496849$ and $1.0760850752812496850$. The same endpoint follows from fixed integer exponents: a 655-record product of degree $757976713988725475901370$ whose boundary loss is below $2\cdot10^{-20}$.

The dual witness explains why this is where the architecture ends. Seven label words with exact rational masses satisfy every relaxed inequality at $c=0.8127213450919989$, strictly, for any nonnegative integer combination of the same six forms, and one infinite continuation avoids all six cancellations modulo every prime above 22, so neither more degree, longer records nor further cofactor layers take this method to 0.80. That is a statement about the relaxation, which discards exact completion of a common numerator; it is not a lower bound on $c_*$.

## What Lean proves

Every name below is stated in [`Challenge.lean`](Challenge.lean) with `sorry`, proved under the same name in the modules that [`Solution.lean`](Solution.lean) imports, and listed in [`comparator.json`](comparator.json).

| Declaration | Statement |
|---|---|
| `Gap311.gap_lower` | $1/\operatorname{lcm}(1,\ldots,N)\le\lvert\mathrm{err}\,A\rvert$ for every $A\subseteq[1,N]$ with $\mathrm{err}\,A=\sum_{n\in A}1/n-1\ne0$ |
| `Gap311.threshold_iff` | thresholds attainable by nonzero errors are exactly those attainable by sets with no exactly representing subset, so both usual definitions of $\delta$ agree |
| `Gap311.weighted_spacing` | weighted prime-saving product for integer linear forms in the errors, with multiplicities |
| `Gap311.three_factor` | [Sawin's](https://www.erdosproblems.com/forum/thread/311#post-7308) three-factor product with the gain from upper-half primes |
| `Peel.endpoint` | on $1.075\le q\le1.077$ the closed-form inequality and the pair bound force $c<0.81272134509199892$ |
| `Peel.record_bound` | the endpoint from a finite limiting profile of legal prime paths |
| `Peel.limit_record` | the endpoint from limiting crossing counts, the formal form of the record |
| `Dual311.valid` | the seven words are legal, total mass $M$, crossing moments $\tfrac12$ and $\tfrac13$, and $q=A/B$, $c=C/D$ lie in range |
| `Dual311.phases` | crossing phases of the witness at the cuts $q^{14}/3$ and $q^{9}/2$ |
| `Dual311.obstruction` | strict shortfall at $c=0.8127213450919989$ for every nonempty list of the six forms |
| `Dual311.extension` | an infinite label continuation avoiding all six cancellations modulo every $p>22$ |
| `Frequent.unsigned_density` | given the two prime number theorem limits, cutoffs with a nonzero error at most $e^{-(1-\alpha)n}$ have upper density at most $4\alpha$, $0\le\alpha<1/6$ |

The other 60 theorems are the lemmas these rest on: polynomial interval arithmetic, the transition tables and the four certified path minima, the identity behind the closed form, the cleared-denominator endpoint certificate, the prime-power divisibility lemmas and the density machinery. All 72 have no `sorry`, `admit` or `native_decide`, and every `#print axioms` result is a subset of `propext`, `Classical.choice` and `Quot.sound` ([list](scripts/theorems.txt)).

## Where the formal proof stops

Lean proves the endpoint from hypotheses: `Peel.Counts` bundles a record ratio in $[1.075,1.077]$, legal label paths, weights whose three crossing moments tend to $1,\tfrac12,\tfrac13$, and the averaged pair and cost inequalities with vanishing slack. That the record errors of actual reciprocal subsets supply such counts uses record extraction, the prime number theorem and a shift estimate, and is proved on paper in [REPORT.md §§2–3](https://github.com/Foundation-0/math0/blob/b6c35d7aa88fbc1d9c9698db423bee254894e7cb/studies/erdos-open-progress/erdos-311/REPORT.md#2-reducing-small-errors-to-a-narrow-range-of-record-ratios). The density theorem takes the two prime number theorem limits as the hypothesis `Frequent.PrimeLimits`, and the step from $4\alpha$ to the lower density $3/5$ at $\alpha=1/10$ is the complement, not stated in Lean. The 655-record and 69-record integer products are checked by the exact scripts below and on paper.

Also outside Lean is the opposite direction. With $b(N)=\min\{k:|V_k|\ge N\}$, where $V_k$ is the set of reciprocal subset sums from $\{1,\ldots,k\}$, the [baseline report](https://github.com/Foundation-0/math0/blob/b6c35d7aa88fbc1d9c9698db423bee254894e7cb/studies/erdos-open-progress/erdos-311/baseline/REPORT.md) proves

$$
-\log\delta(N)\ \ge\ (1-o(1))\,\frac{N}{b(N)}
$$

by sieving a small positive numerator and finishing the exact remainder with dyadic denominators, together with a matching converse for grids with many represented numerators. Since $b(N)=(\log N)^{1+o(1)}$, neither forces $c_*>0$.

The modules also contain `Frequent.signed_density`, a Lean proof of the upper density bound $6\alpha$ for the lcm-threshold variant of [problem 317](https://www.erdosproblems.com/317). That estimate is already in open pull request [Foundation-0/math0#165](https://github.com/Foundation-0/math0/pull/165) by the same author; it shares the density argument with the #311 result and is kept only so the source proofs compile unchanged. It is not a target here and is not claimed as new.

## Layout

| Path | Contents |
|---|---|
| `Challenge.lean` | `Erdos311/Defs.lean` verbatim, then the twelve statements with `sorry` |
| `Solution.lean` | imports the proof modules; the targets resolve to their proofs by name |
| `Erdos311/Defs.lean` | every definition the statements use, moved unchanged from the source proof files |
| `Erdos311/Gap311.lean` | finite arithmetic: lcm gap, residues, prime products, Sawin's three factors |
| `Erdos311/Paths.lean`, `Tables.lean`, `Scalar.lean`, `Peel.lean`, `Transfer.lean` | interval arithmetic, path tables, endpoint, profile and limit forms of the record |
| `Erdos311/Dual311.lean` | dual witness, obstruction and continuation |
| `Erdos311/Frequent.lean` | density of small errors |
| `scripts/check.sh` | every check below in order, including the axiom audit and the kernel comparison of `Challenge` and `Solution`, both fed to `lake env lean --stdin` |
| `scripts/theorems.txt` | the 72 theorem names for the axiom audit |
| `verification/record/` | two independent exact oracles for the endpoint certificate and both integer products |
| `verification/dual/` | integer and fraction checkers for the seven-word witness |
| `formalization.yaml`, `comparator.json`, `SHA256SUMS` | Palomar metadata, comparator configuration, file hashes |

The definitions were moved into `Erdos311/Defs.lean` so that the challenge and the solution elaborate the same constants; no proof changed. Step 5 of `scripts/check.sh` checks this directly: for each target it compares universe parameters, the elaborated type, and the kind, type and value of every local constant reachable from it, across the `Challenge` and `Solution` environments.

## Verification

```bash
scripts/check.sh            # everything; the kernel replay of Mathlib takes most of the time
scripts/check.sh --quick    # skips leanchecker --fresh
```

The script runs `lake exe cache get` and `lake build`, a source scan for escape hatches, the byte identity of `Challenge.lean`'s definitions with `Erdos311/Defs.lean`, the 72-theorem axiom audit, the parity check, `lake env leanchecker --fresh` on `Solution` and `Challenge`, both exact-arithmetic runners and `sha256sum -c SHA256SUMS`. The two record oracles share no application code: `oracle_a.py` works in $t=1/q$, propagates prefix costs and certifies signs by interval and homogeneous polynomial tests; `oracle_b.py` works in $q$, minimises suffixes, checks polynomial identities at 22 integer nodes and encloses the derivative by Horner arithmetic. Each runner executes both of its checkers under `python3 -I -B`, `-I -O -B` and `-I -B -W error`, requires identical output across the three, and must see every negative control rejected (66 for the record certificate, 63 for the dual witness); a crash or timeout counts as a failure. The core arithmetic uses integers and `Fraction` only, and the runners reject floating-point literals, bare `assert` and bytecode caches.

## Provenance

Ahraz Arifuddin chose the problem, directed the work and its scope, and is the sole human author and maintainer. The mathematical arguments, certificates, oracles and the original Lean proofs were produced in OpenAI Codex sessions (`gpt-6.3-astra`) under his direction. Claude Opus 5.5 (Claude Code) ran two blinded referee audits, which re-derived the reduction, the four path minima, the crossing and the density steps and found no critical gaps, packaged the pull request, and built this directory and its text. Correctness rests on the Lean kernel, the comparator and the two independent exact checkers, not on any of these systems.

## Prior work

On 18 December 2026 the [forum thread](https://www.erdosproblems.com/forum/thread/311) had eight posts and no proof claims, and the [teorth registry](https://github.com/teorth/erdosproblems) lists the problem as open. The product method goes back to [Sawin](https://www.erdosproblems.com/forum/thread/311#post-7308), the plateau inequality of [iis:2612.00594](https://isitsolved.com/journal/2612.00594/an-unconditional-record-spacing-bound-for-erdos-problem-311) and the fifteen-factor manuscript, whose density $2900/13279$ the $3/5$ improves. The cited preprints were not independently audited, the prior-art search was bounded, and no priority is claimed beyond it.

Apache-2.0, as the rest of the repository.
