---
title: "Stripping ant colonies and bees down to what exact proof search can use"
slug: stripping-aco-and-bees-for-exact-proof-search
date: 2026-12-22
category: systems-and-methodology
tags:
  - proof-search
  - ant-colony-optimisation
  - bees-algorithm
  - ablation
  - exact-arithmetic
  - lean4
summary: >-
  We grafted Ant Colony Optimisation and the Bees Algorithm onto Verge, a
  search engine whose results are checked in exact rational arithmetic, then
  removed the parts one at a time. Most of the gain came from symmetry, exact
  blame and keeping solved blocks. Pheromone trails that rewarded unverified
  progress made one family of traps harder to escape.
status: draft
---

[Verge](https://github.com/Foundation-0/verge/tree/21971f5032815b8e3c62d5e86549f393f66d34e9) searches for mathematical certificates and checks them with exact fractions. A certificate is a finite object, such as a [sum of squares](https://en.wikipedia.org/wiki/Sum-of-squares_optimization), that a short program can verify. The search decides where to look and the checker decides what counts.

We wanted to know which parts of two classic nature-inspired methods survive in that setting. [Ant Colony Optimisation (ACO)](https://doi.org/10.1109/3477.484436) leaves a numerical trail on choices that did well, so later attempts follow them. [The Bees Algorithm](https://doi.org/10.1016/B978-008045157-2/50081-X) keeps several promising sites, searches around each and abandons the ones that stall.

It is easy to add such parts, watch an aggregate score rise and credit the metaphor. So we [removed components one at a time](https://en.wikipedia.org/wiki/Ablation_(artificial_intelligence)) and compared the variants on paired random seeds. Most of the gain came from the algebra of the problems. Several biological parts did nothing we could detect, and some did harm.

## How we measured

The cost unit is one evaluation, meaning one call to the exact checker. Every method gets the same instances and budget. Comparisons use 20 seeds and an exact two-sided [sign-flip test](https://en.wikipedia.org/wiki/Permutation_test), which [counts all](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/benchmarks/confirm.py#L145) $2^{20}$ ways of flipping the signs of the paired differences. [Holm correction](https://en.wikipedia.org/wiki/Holm%E2%80%93Bonferroni_method) adjusts for the number of comparisons.

| Suite | Task |
|---|---|
| S1 | [Find the one correct recipe](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/benchmarks/layers.py#L107) among many near-proofs of a polynomial identity |
| S2 | Find the direction that fixes the [sharp threshold of a matrix family](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/benchmarks/layers.py#L199) |
| S3 | Find [three dependent columns](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/benchmarks/layers.py#L260) in a sparse matrix |
| S4a | S1 to S3 with the [answers shuffled](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/benchmarks/layers.py#L301), so symmetry information is wrong |
| S4b | S1 with the [crowded class of candidates](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/benchmarks/layers.py#L317) holding the answer |
| A | Round a sum of squares to [exact rational coefficients](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/benchmarks/products.py#L147) |
| B | Find [short column relations](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/benchmarks/products.py#L240) among dense decoys |
| C | [Colour 1 to 32 with four colours](https://en.wikipedia.org/wiki/Schur%27s_theorem#Ramsey_theory) so that no class contains $x+y=z$ |
| D | C with its [structure scrambled](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/benchmarks/products.py#L432), as a null control |
| $G(K,s)$ | $K$ hidden blocks of $s$ bits, each with a [wide trap beside a narrow correct basin](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/benchmarks/products.py#L465) |

We ran two prototype studies first, one for ants and one for a hybrid of bees and ants. What survived went into Verge, which was then tested on new seeds with the [prototypes rerun as controls](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/benchmarks/controls.json).

## Failure 1: repulsion that preferred refuted candidates

When a candidate fails, an ant colony can lower the weight of its whole orbit, meaning every candidate that [a symmetry of the problem maps it to](https://en.wikipedia.org/wiki/Group_action#Orbits_and_stabilizers). This negative update was the one ant operator that helped significantly on S1, S2, S3 and S4b.

We combined it with an idea from [electrical networks](https://en.wikipedia.org/wiki/Current_divider). Candidates sharing a port (a common entry point in the routing graph) split its current, so a crowded port gets no advantage from its size. On S1, where each port holds a single orbit, removing this routing raised the median from 49.5 evaluations to 128.

On S2 the same routing did harm. Removing it improved the median from 125.5 to 80.5 (Holm $p = 1.7\times10^{-4}$). The reason is a comparison of two fractions. Write $k_p$ for the number of candidates in a port and $w$ for the repulsion ratio, the factor by which a refuted candidate is weakened. An untested candidate in the port gets weight proportional to $1/k_p$, and a refuted candidate alone in its port gets $1/w$.

In the five-dimensional S2 problems $k_p = 16$ and $w = 11$. Since $1/16 < 1/11$, the search preferred a candidate already proved wrong to one it had never tried. This happens whenever $k_p > w$, which is now [a Lean theorem](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/lean/VergeCore/MetaSearch.lean#L342) in the repository.

[Figure 1](#figure-1) opens on those two numbers. Lower the port size to 11 and the two weights are equal, and at 10 every untested candidate is ahead of the refuted one. Raising $w$ has the same effect, since a refuted candidate is then weakened more.

:::figure 1 port-weights k=16 w=11
alt: >-
  Dots flow from a search node through one port to sixteen untested candidates, and through
  another port to a single refuted candidate. Two bars show that the refuted candidate gets
  1/11 and each untested one 1/16.

caption: >-
  The weight that reaches each candidate, drawn as a current. The upper port splits its current
  equally among $k_p$ untested candidates. The lower one holds a single refuted candidate,
  weakened by the factor $w$. The bars compare one candidate of each kind.
:::

Verge therefore [keeps the routing off](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/verge/meta_search.py#L110) unless the candidates are not already grouped by symmetry, each port holds one orbit, no port is larger than $w$, and the user has declared that crowded ports tend to fail. The final benchmark never switches it on, so only unit checks have exercised this guarded form.

What fixed S2 was algebra. Each candidate direction $v$ gives a lower bound on the threshold (a [Rayleigh quotient](https://en.wikipedia.org/wiki/Rayleigh_quotient)), so [the candidate with the largest bound](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/verge/meta_search.py#L92) is the one to test. That solves 80 of 80 layers with one evaluation each, or 4 per seed. With this step disabled, grouping candidates with equal bounds takes a median of 72.5 per seed. The ant colony takes 129.5.

## Failure 2: a tabu list that went round in circles

If symmetry guarantees that all members of an orbit share the same verdict, one failure [rules out the whole orbit](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/lean/VergeCore/MetaSearch.lean#L63). A plain loop that tests one candidate per orbit matched or beat the full ant colony on S1, S2, S3 and S4b in the first study. It then solved 2 of 80 problems on S4a, where the symmetry labels are wrong.

We first read this as evidence that hard exclusion is fragile. The cause was a bug: with [every orbit excluded](https://en.wikipedia.org/wiki/Tabu_search), the loop cleared its memory and restarted in the same order, so it retried the same few representatives until the budget ran out.

The repair tries one candidate per orbit, then [sweeps every candidate not yet visited](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/verge/meta_search.py#L157), without repeats. If the labels are right, the first stage finishes the job. If they are wrong, the cost is still at most one evaluation per candidate. [A Lean theorem](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/lean/VergeCore/MetaSearch.lean#L260) states this for an arbitrary labelling.

[Figure 2](#figure-2) runs both rules on 64 candidates in eight supposed orbits. With wrong labels the loop spends 64 evaluations on the same eight candidates, while the sweep goes on to new ones until it finds the answer. Switch to *Labels right* in the diagram below. Both rules now finish within eight evaluations because trying one representative from the winning orbit now suffices.

:::figure 2 orbit-sweep labels=wrong
alt: >-
  Two grids of 64 candidates in eight rows. In the left grid the same eight squares are tried
  again and again. In the right grid every square is tried at most once, until the one in gold
  is reached.

caption: >-
  A model of the two rules, not a run of the benchmark. Each row is one supposed orbit. A gold
  outline marks a candidate that passes the check, and a mark such as ×3 says how often a
  candidate has been tried. The button New order draws another order and another answer.
:::

On S4a with new seeds the repaired version solved 80 of 80 with median 458.5. The ant colony solved 48 of 80 with median 647.5. The raw $p$-value is $41/262144$, or $287/131072 \approx 0.0022$ corrected.

Shuffled answers leave no structure to exploit, so the advantage is over a method that revisits candidates. In the first study a greedy sweep without repeats also solved 80 of 80, with median 420. The two-stage rule makes a bad symmetry label harmless, not useful.

## Failure 3: trails that rewarded the trap

The hybrid's trail reinforced the best current site even when it was not a solution. Components the checker had blamed for the remaining error still received a quarter of the normal deposit. With decoys around, the best current site is often a decoy, so the trail sent later scouts back to it.

The first sign was on Suite B. Over 40 extra seeds the hybrid solved 13, against 25 with the trail off (raw $p = 0.032$, uncorrected). That switch also disabled its memory of solved blocks, so it could not isolate the trail.

For this post we isolated it by changing one rule in the hybrid: a component earns a deposit only if the checker has certified its block as solved.

| Problem | Seeds | Any progress earns credit | Verified only | Raw $p$ |
|---|---|---:|---:|---:|
| A | earlier | 11/20 | 15/20 | 0.15 |
| A | new | 12/20 | 15/20 | 0.087 |
| B | earlier | 3/20 | 4/20 | 0.77 |
| B | new | 4/20 | 7/20 | 0.063 |
| C | earlier | 17/20 | 20/20 | 0.36 |
| C | new | 16/20 | 19/20 | 0.40 |
| $G(16,8)$ | earlier | 13/20 | 20/20 | $3.8\times10^{-6}$ |
| $G(16,8)$ | new | 11/20 | 20/20 | $1.5\times10^{-5}$ |

On the trap blocks the harm survives correction over all eight rows. On A, B and C every row points the same way and none is significant. Crediting unverified progress is dangerous where traps are built in, and showed no benefit on A to C.

[Figure 3](#figure-3) takes one trap block and sends one scout at a time. Under the first rule a scout that stalls in the trap leaves trail on eight wrong bits, so the next scout gets each bit right with a chance below one half and is likelier to fall in again. Under the second rule nothing is laid down before the block is solved, and every scout starts from even odds.

:::figure 3 trap-block credit=any
alt: >-
  A curve of the defect against the number of matching bits, low at the trap on the left and
  zero at the answer on the right, with a dot for the scout. Eight squares show its bits, and
  red bars under them show trail building up on the wrong values.

caption: >-
  One block of eight hidden bits. The curve is the defect the checker reports, which is zero
  only when all eight bits match. The bars under the bits are the trail on the right value,
  upwards, and on the wrong value, downwards. Tap a bit to flip it. This is a model of the
  credit rule, much simpler than the hybrid.
:::

### Keeping what is already proved

Verge has [no positive trail](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/verge/meta_search.py#L197) at all. It keeps a block only when the checker says it is exactly solved, and a restart resamples everything else. If the blocks are [proved independent](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/lean/VergeCore/MetaSearch.lean#L356), every site shares a solved one. Switching parts of this off in the [public benchmark](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/benchmarks/confirm.py) gives:

| Problem | Full search | Without sharing across sites | Without keeping solved blocks |
|---|---:|---:|---:|
| A | 13/20 | 9/20 | 1/20 |
| B | 20/20, median 382 | 20/20, median 1128 | 8/20 |
| $G(16,8)$ | 20/20, median 527.5 | 20/20, median 2502 | 0/20 |

On $G(16,8)$ the hybrid solved 11 of 20 and plain Bees none.

[Figure 4](#figure-4) shows what a restart throws away. Both searches begin from the same bits. On the left the gold ridges survive each restart, and all 16 blocks are solved in the end. On the right they are wiped out with the rest. Set $K$ to 2 and the second search finishes too, after 2,606 evaluations against 26.

:::figure 4 traps K=16
alt: >-
  Two landscapes of sixteen ridges, each with a wide trap on the left and a narrow correct
  basin on the right. In the left landscape ridges turn gold and stay gold after each restart.
  In the right one every restart wipes them out.

caption: >-
  Sixteen hidden blocks of eight bits, the problem $G(16,8)$. Each ridge is one block,
  and its height is that block's share of the defect: a wide trap on the left, the narrow
  correct basin on the right. Both searches flip one bit at a time from the same start and
  restart when stuck. They differ only in what a restart throws away. This is a simplified
  model, not Verge itself.
:::

Suite B needed one more piece of algebra. Before searching, Verge [tests every possible short column relation](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/benchmarks/products.py#L283) and proves which groups of slots can interact. Without that decomposition the search solves 11 of 20. With it, 20 of 20, against 8 for plain Bees and 4 for the hybrid. Changing the credit rule alone never got the hybrid past 7.

### What the theory covers

An exact argument on $G(K,8)$ explains the gap for simplified searches that change one bit at a time. If a stalled site is discarded whole, some scout must land near the correct basin in every block at once, so the cost grows exponentially in $K$. For $K = 32$ it is at least $5.9\times10^{13}$ evaluations. If solved blocks are kept, the blocks are paid for one after another, and the exact mean is 4,020.

[Figure 5](#figure-5) draws both costs for every $K$ up to 32. The red line is a lower bound, and it overtakes the gold mean at $K=8$. To the left of that it does not say that discarding is cheaper, only that this argument proves nothing there.

:::figure 5 restart-cost K=32
alt: >-
  Two lines on a scale of powers of ten, against the number of blocks from 1 to 32. The red
  line climbs steadily to 5.9 times ten to the thirteenth. The gold line stays near a few
  thousand.

caption: >-
  Evaluations needed on $G(K,8)$. Each line of the scale is a hundred times the one below. Red
  is the lower bound when a stalled site is discarded whole, and gold is the exact mean when
  solved blocks are kept. Tap the lines or move the slider to read both at one $K$.
:::

The proof uses only abandonment and the memory of solved blocks, with no trails. It does not cover the [shipped engine](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/verge/meta_search.py), which uses several sites and larger moves.

A second theorem concerns the ant side, on the S1 family with $m$ layers of $m^2+2$ candidates. Blind retry and a simple ant colony both need $m(m^2+2)$ evaluations on average. Orbit repulsion and electrical routing together bring that below $3.5m$, and dropping either one costs a factor of order $m$.

Enumeration still beats it. Testing one candidate per orbit costs $m\left(\frac52 - \frac{1}{m^2+1}\right)$ on average. Summed over the benchmark sizes 4, 6 and 8, that predicts 44.48 evaluations, and the measured median was 44.5.

## Failure 4: search must not certify itself

A search engine accumulates scores, guesses and cached claims, and any of them can be wrong. In Verge every proposed solution leaves through [one function](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/verge/meta_firewall.py#L137). It receives the problem, its fixed settings and the proposed proof, and has no argument for scores, sites or any other search state. It replays the proof in exact arithmetic and rejects floating-point numbers.

It also checks which rules or axioms each goal used, [goal by goal](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/verge/reverse_math.py#L229). Comparing one combined list for all goals would let a proof [borrow an axiom](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/lean/VergeCore/MetaSearch.lean#L387) that only a different theorem was entitled to use.

- The [independent test script](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/tests/test_meta_search_independent.py) makes 1,671 checks and rejects 355 of 355 corrupted or false proposals, including searches fed false claims of success.
- [Seven guarantees](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/lean/VergeCore/MetaSearch.lean#L1) behind the search rules are proved in [Lean 4.36.0](https://lean-lang.org/doc/reference/latest/releases/v4.36.0/) using only its basic [`Init` library](https://github.com/leanprover/lean4/tree/v4.36.0/src/Init).
- All [128 theorems](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/README.md?plain=1#L23) in the core (87 public, 41 private) have an empty axiom list, and there is no [`sorry`](https://lean-lang.org/doc/reference/latest/Axioms/), Lean's marker for a missing proof.
- [`lake build`](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/) and a fresh replay with [`leanchecker`](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) both exit with code 0.

The Lean theorems concern the abstract rules. The Python code, and [the adapter](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/docs/meta-search.md#choosing-a-search) that tells Verge which symmetries and independent blocks a problem has, remain trusted.

## What we removed, and how sure we are

| Component | Evidence | Decision |
|---|---|---|
| Trail on unverified progress | Significant harm on trap blocks, no significant effect on A to C | Removed |
| Trail carried between layers | Helped on S1, where the good position often repeats, and hurt on S2 (Holm $p = 0.044$) | Removed |
| [Local evaporation](https://doi.org/10.1109/4235.585892) (weakening a choice as soon as it is used) | No detectable effect on any of S1 to S4b | Removed |
| [Physarum flow](https://doi.org/10.1016/j.jtbi.2006.07.015) (a slime-mould model) | Solved 2 of 100 problems on S1 to S3 and 2 of 60 on A to C | Removed |
| Repulsion from a single dead site | No detectable effect on A to D | Removed |
| Electrical routing | Helps on S1, hurts on S2 and S4b | Off by default |
| Exact feedback from the checker, mainly which components to blame | Significant benefit on C | Kept |

No detectable effect with 20 seeds is not proof of no effect, and Physarum was one untuned variant. Repulsion from a dead site looked useful on $G(16,8)$ in the prototype (13 of 20 with it, 2 without), a comparison we did not test formally.

The Bees Algorithm leaves several sites, extra effort on the best one, a search radius that shrinks after failure, and abandonment that spares solved blocks. Only the last has been isolated in the final engine.

## Where it still stalls

The final benchmark made [23 corrected comparisons](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/docs/meta-search.md#paired-comparison) and found no significant regression, but several results are weak.

- **Suite A** solved 13 of 20. The hybrid solved 12 with a better median, 2395.5 against 2892.5.
- **Suite C** solved 18 of 20. A [greedy search](https://en.wikipedia.org/wiki/Greedy_algorithm) that follows the checker's blame also solved 18, and the hybrid solved 16 with a better median, 923.5 against 1053.
- **Suite D** solved 0 of 20 by design: it is a [null control](https://en.wikipedia.org/wiki/Scientific_control) that cannot issue a certificate. None of its three comparisons was significant.

These seeds were our second confirmation run. The first missed three targets we had set: B solved 6 of 20, C solved 17, and S2 without its analytical step had a median of 87.5. We then added the decomposition for B, grouping by equal bounds for S2 and an earlier move on improvement for C, and drew new seeds.

The counts leave out the cost of symmetry labels, column decomposition and proof replay, so fewer evaluations need not mean less time.

The suites are small and synthetic, built to test specific failures, and do not measure theorem proving in general. Exact structure won on problems that have it. Whether a trail earns its place when no symmetry or independent block is known remains open.

The code, [Lean proofs](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/lean/VergeCore/MetaSearch.lean) and benchmark are in [Verge pull request 34](https://github.com/Foundation-0/verge/pull/34), open at the time of writing, at commit [`21971f5032815b8e3c62d5e86549f393f66d34e9`](https://github.com/Foundation-0/verge/commit/21971f5032815b8e3c62d5e86549f393f66d34e9). To rerun them:

```bash
python3 -I -B tests/test_meta_search_independent.py
python3 -I -B benchmarks/confirm.py
cd lean && LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh VergeCore
```

The prototypes are not in that repository, so the first-study figures and the credit table cannot be reproduced from it. The switched-off variants can: in [the `Product` class of `benchmarks/confirm.py`](https://github.com/Foundation-0/verge/blob/21971f5032815b8e3c62d5e86549f393f66d34e9/benchmarks/confirm.py#L46), empty `self.parts` to remove the decomposition, return an empty `closed` tuple to stop keeping solved blocks, or set the final feedback flag to `False` to stop sharing them.
