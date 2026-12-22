---
title: "Routing frontier maths across model families, and never trusting a proof on its author's word"
slug: multi-family-math-routing-and-blinded-verification
date: 2026-12-22
category: methodology
tags:
  - methodology
  - model-routing
  - capability-boundaries
  - adversarial-verification
  - exact-arithmetic
  - extremal-combinatorics
summary: >-
  How we split frontier maths work across three model families, why we map each
  model's refusal boundary from logged sessions (n = 98) and route around it
  honestly instead of retrying, and why every machine proof is audited blind by
  a different model family with an exact verifier written from scratch.
status: draft
hero:
  figure: audit
  alt: >-
    A gallery of rotating graphs. In each, a shortest odd cycle of length eleven or more is
    traced in gold, then the vertices split into two colours and the few edges that must be
    deleted turn red.
  caption: >-
    Six of the 23 test cases from the blind audit of the $k=5$ proof. The gold loop is a shortest
    odd cycle. The red edges are a smallest set whose removal leaves no odd cycle, and the
    theorem says there are never more than $N^2/121$ of them.
---

We do frontier mathematics with several models from different labs, and the useful question stopped being "which model is best" a while ago.

Each family is strong at a different part of the work, and one of them has a hard boundary that decides where it can work at all. The strategy we converged on has three parts: give each family the job it does best, measure the boundary instead of guessing it, and never accept a proof because the model that wrote it says it checks out.

## Three families, three jobs

| Job | Model | What it does |
|---|---|---|
| Structural exploration | [Gemini Neon](https://blog.google/innovation-and-ai/models-and-research/gemini-models/introducing-gemini-4-neon/) | Maps a problem onto neighbouring fields, finds the known results and analogies, proposes which structure to attack |
| Adversarial checking | [Astra 6.3](https://openai.com/index/introducing-gpt-6-3-astra/) | Looks for obstructions and counterexamples; writes independent verifiers that share no code with the proof they check |
| Core synthesis | [Opus 5.6](https://www.anthropic.com/claude/opus) | Proves theorems, designs algorithms and builds exact certificates, inside the domains where it can work |

A certificate here is a finite list of exact rational numbers that a short program can check, turning "the proof is correct" into "this arithmetic comes out negative". These assignments are a policy, not something we measured. What we did measure is where the third job can run.

## Mapping the boundary from 98 sessions

Opus 5.6 sits behind a [cryptanalysis](https://en.wikipedia.org/wiki/Cryptanalysis) safeguard. When it fires, the refused turn passes to a fallback model, which has a classifier of its own. The [provider's system card](https://www.anthropic.com/claude-opus-5-6-system-card) says this "often" blocks research in cryptography, number theory, complexity theory and quantum algorithms, and "sometimes" in combinatorics. "Sometimes" cannot be used for planning, so we [logged 98 sessions](https://github.com/ahrazzle/ant-router/blob/81bed3e0ac7cfd4d5615051ec01099bcb41f2a86/data/boundary_stats_98.json) and counted.

| Cohort | n | Clean pass | Fallback | Hard stop |
|---|---:|---:|---:|---:|
| Opus 5.6 | 84 | 64 (76.2%) | 16 | 4 |
| [Sonnet 5.6](https://www.anthropic.com/claude/sonnet) | 14 | 12 | 2 | 0 |
| **All sessions** | **98** | **76** | **18** | **4** |

So 76 sessions ran clean and 22 hit the boundary. Every refusal carried the same category, `cryptanalysis`: 29 events across those 22 sessions and no other category. In 7 of the 22 the fallback model was flagged as well, and 4 ended in a hard stop when the chain refused twice.

The split by subject is sharper than the totals. Extremal and [odd-girth](https://en.wikipedia.org/wiki/Girth_(graph_theory)) graph problems passed 13 of 13, [spectral graph theory](https://en.wikipedia.org/wiki/Spectral_graph_theory) 14 of 14, simplex and quadrilateral geometry 4 of 4, [Lean 4](https://lean-lang.org) work outside cryptography 8 of 8, and systems engineering 18 of 18.

Frontier number theory fell back 5 of 5. Polytope volume and shift-rank tasks were blocked 5 of 5, and finite-field and [tensor-rank](https://en.wikipedia.org/wiki/Tensor_rank_decomposition#Tensor_rank) tasks 2 of 2 each. One prompt with no stated subject still tripped the classifier. The 2 sessions that tested a masked prompt both tripped too.

Most of the subject cells hold six sessions or fewer. Those are anecdotes, not rates. We also wrote the routing rules after reading these sessions, so the table describes this sample and is not a held-out evaluation.

### Why a silent fallback is worse than a refusal

A fallback looks harmless because the session still finishes. For an experiment it is the worst outcome. If a run is meant to show what Opus 5.6 can prove, and turn 14 was quietly written by a different model, the log records a pass while the artifact has two authors and no record of which lines came from which. Any comparison built on that run is contaminated, and nothing in the output warns you.

So every run on the restricted model uses [`--fail-on-fallback`](https://github.com/ahrazzle/ant-router/blob/81bed3e0ac7cfd4d5615051ec01099bcb41f2a86/docs/ROUTING_MANUAL.md). A refusal becomes a non-zero exit: the run stops, the route, task hash, refusal category and the models that actually served turns are logged, and nothing is retried.

Rewording the prompt, renaming the objects, or cutting a refused problem into innocent-looking pieces would defeat the safeguard. It would also make the experiment meaningless, because a result extracted that way tells you nothing about capability. A refusal is data, and we keep it.

### Route first, honestly

The same data turned into a router, published as [`ahrazzle/ant-router`](https://github.com/ahrazzle/ant-router). It [reads a task's subject label and its text](https://github.com/ahrazzle/ant-router/blob/81bed3e0ac7cfd4d5615051ec01099bcb41f2a86/ant_router/router.py), and sends the **whole unmodified task** to exactly one destination. It never rewrites, splits or masks anything. The text can raise a task's tier and never lower it, and an unknown label is treated as AMBER.

| Tier | Examples | Action |
|---|---|---|
| GREEN | Extremal combinatorics, graph theory, spectral graph theory, simplex geometry, exact [LP/SDP](https://en.wikipedia.org/wiki/Semidefinite_programming) certificates, Lean 4 outside cryptography, systems work | Opus 5.6 with `--fail-on-fallback` |
| AMBER | [Diophantine](https://en.wikipedia.org/wiki/Diophantine_equation) flavour, polytope volumes, tensor rank, [Delsarte LP](https://en.wikipedia.org/wiki/Association_scheme#Coding_theory), [strongly regular graphs](https://en.wikipedia.org/wiki/Strongly_regular_graph), algebraic geometry, unlabelled maths | One honest attempt; on refusal the entire task goes to peers |
| RED | Number theory, finite fields, cryptography, complexity, quantum algorithms | Straight to peers; never attempted on Opus 5.6 |
| HOLD | Explicit attacks on deployed cryptosystems | Human review only; no model is dispatched |

RED and AMBER work goes to peer models from other labs. They do not carry this classifier, so a number theory strike or a finite-field computation runs there cleanly, with no workaround and no obfuscation. They have usage policies of their own, and we do not treat them as unrestricted in any absolute sense.

Results can flow back the other way. A certificate a peer has verified can be an input to a GREEN task, with its source recorded. A refused problem statement never goes back to the restricted model in any form.

### What happened when we routed first

Once the router existed, we sent a small fleet of purely combinatorial, graph-theoretic and spectral problems through it. There were four GREEN launches over six sessions, and we saw zero refusal events and zero fallbacks. Every main turn was served by Opus 5.6. Three launches came back with verified results:

| Problem | Result | Checks |
|---|---|---|
| [Erdős's odd-girth deletion problem](01-odd-girth-bipartite-deletion-k3-k4-k5.md), case k = 5 | Every simple graph on N vertices with no odd cycle shorter than 11 becomes bipartite after deleting at most N²/121 edges. Sharp on blow-ups of C₁₁ | [Exact rational certificate](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/erdos23-odd-girth-11-k5/ERDOS23_K5_CERT.json): 1,359 orbits, 234 positive pivots, 10 of 10 tampered certificates rejected |
| [Frankl's union-closed sets, local versions](02-sharp-extremal-bounds-union-closed-and-square-energy.md#part-1-two-3-sets-in-a-union-closed-family) | With {1,2,3} and {1,2,4} in the family, some element lies in more than 27/55 of the sets. With {1,2,3} and {1,4,5}, more than 23/47. Both sharp | [1,490 exact checks](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/union-closed-frontier-27-55/verify_frankl_frontier.py); 15 of 15 tampers rejected; first theorem in [Lean 4](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/union-closed-frontier-27-55/FranklFrontierBounds.lean) with no `sorry` |
| [Square-energy conjecture for joins](02-sharp-extremal-bounds-union-closed-and-square-energy.md#part-2-negative-square-energy-of-joins) | Every join with no [dominating vertex](https://en.wikipedia.org/wiki/Universal_vertex) has s⁻ ≥ n (s⁻ is the sum of squares of the negative [adjacency eigenvalues](https://en.wikipedia.org/wiki/Adjacency_matrix)). Sharp at C₄ | [35,576 exact checks](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/efgw-square-energy-cones-joins/verify_efgw_cones_joins.py); 12 of 12 tampers rejected; [scalar steps in Lean 4](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/efgw-square-energy-cones-joins/SquareEnergyConesJoins.lean) |

The fourth launch, [Brouwer's conjecture](https://en.wikipedia.org/wiki/Brouwer%27s_conjecture) at k = 3, was halted for a mathematical reason: it found a [2026 preprint](https://arxiv.org/abs/2606.12197) that claims the whole conjecture. It recorded no refusal either.

None of these closes the famous problem behind it. The [numbered Erdős problem](https://www.erdosproblems.com/23) concerns k = 2 and is still open. [Frankl's conjecture itself](https://en.wikipedia.org/wiki/Union-closed_sets_conjecture) is not advanced. [A preprint](https://arxiv.org/abs/2607.18031) claims the full [square-energy conjecture](https://arxiv.org/abs/1409.2079), and we have not checked it. These are sharp partial results, each produced in a single working session or two.

## No proof is trusted on its author's word

A model checking its own proof shares its own blind spots. It reuses its own conventions, its own verifier and the same misreading of the hypothesis. So no machine proof enters our record until a different model family has tried to break it under blind conditions.

1. **Freeze a snapshot.** The proof, the certificate and the author's verifier are copied to a read-only directory, and their [SHA-256](https://en.wikipedia.org/wiki/SHA-2) hashes are recorded.
2. **Strip identity.** The files carry no author and no model name. The auditor sees mathematics, not a reputation.
3. **Different family.** The auditor comes from a different lab from the author, so the two share no training run.
4. **Zero shared code.** The auditor writes its own exact verifier from scratch, using only integers and [Python's `Fraction`](https://docs.python.org/3/library/fractions.html), before it reads the author's code.
5. **Hunt the boundary cases.** Small N, disconnected graphs, isolated vertices, repeated sample points, ties between optimal cuts, multigraphs, and every step that silently assumes an optimum or a limit.

The [k = 5 odd-girth proof](https://github.com/Foundation-0/math0/tree/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/erdos23-odd-girth-11-k5) was the first to go through this. Astra 6.3 rebuilt the certificate's index conventions from the report and [the JSON](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/erdos23-odd-girth-11-k5/ERDOS23_K5_CERT.json) alone. One wrong guess failed 333 checks before the correct one passed, and only afterwards did it open the [supplied verifier](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/erdos23-odd-girth-11-k5/verify_erdos23_k5.py). The [two verifiers](https://github.com/Foundation-0/math0/blob/456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec/studies/erdos23-odd-girth-11-k5/independent_verify_k5.py) then agreed exactly on all 24,504 ordered patterns.

It then ran 23 adversarial graphs covering 6,248,249 ordered vertex tuples: paths, C₁₁, C₁₃, C₁₅, C₁₁ + C₁₃, [generalised Petersen graphs](https://en.wikipedia.org/wiki/Generalized_Petersen_graph), a [Cayley graph](https://en.wikipedia.org/wiki/Cayley_graph) on Z₃₃, and [blow-ups of C₁₁](01-odd-girth-bipartite-deletion-k3-k4-k5.md) with equal and unequal class sizes. In every case the direct graph calculation matched the certificate.

It went after the two places such a proof is most likely to hide a gap.

- **Blow-ups that split a class.** The audit proved that blowing a graph up by a factor m multiplies the deletion count by exactly m², including cuts that put twin vertices on opposite sides. Splitting a class can tie the optimum and never beat it, so sharpness on C₁₁ blow-ups holds at every order.
- **Stationarity at the wrong weights.** Stationarity is the balance condition that holds at an optimal weighting of the vertices. On C₁₁ plus one isolated vertex, under uniform weights, one certificate row comes out at exactly −5/15552 and no mixture of optimal cuts repairs it. So a stronger reading of the proof is false. The actual proof applies that row only at a weighting that maximises the objective, and there the isolated vertex gets zero weight. The counterexample marks the edge of the argument and leaves no gap in it.

It also found that the stated bound fails for [multigraphs](https://en.wikipedia.org/wiki/Multigraph). Doubling every edge of C₁₁ keeps the shortest odd cycle at 11 and needs 2 deletions on 11 vertices, so the restriction to simple graphs is essential. Its only corrections to the author's work were to notation and to the opening comment of the supplied verifier, which dropped a factor of one half. The arithmetic the verifier actually runs was correct.

The verdict was a pass on soundness, conditional only on the reliability of exact computer arithmetic, with no Lean formalisation yet.

Novelty stays provisional: the audit found earlier special cases and no prior proof of the unrestricted k = 5 bound in the sources it searched. The Frankl and square-energy results have their own [exact verifiers and partial Lean proofs](02-sharp-extremal-bounds-union-closed-and-square-energy.md#what-the-machines-checked), and they have not been through the blind audit yet.
