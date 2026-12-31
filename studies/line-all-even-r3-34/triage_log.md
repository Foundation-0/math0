# Triage and prior-art audit

Checked 27 December 2026 UTC. The target is Problem 5.1 in [Kalmanovich and Nivasch, Line-all-even sets in all dimensions](https://arxiv.org/abs/2612.11566), corresponding to `Arxiv.«2612.11566».smallest_non_planar_line_all_even`. The Lean file is in the arXiv collection, with AMS 52 and `category research open, question value`. The conclusion here is a record upper bound relative to located public evidence. The related conjecture about parallel hyperplanes is distinct.

## Gate

* The supplied shallow [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63) already existed. A depth-one fetch and a GitHub API check confirmed remote main, local HEAD and the problem blob. The original file is [archived locally](upstream/LineAllEvenSets.lean.txt). Its introductory paragraphs and both open statements were read in full. There is no Erdős database reference for this target.
* The first GitHub CLI snapshot contained 2,695 open PRs. The second contained 2,704 open PRs. The query used `gh pr list --repo google-deepmind/formal-conjectures --state open --limit 5000 --json number,title,body,files,url`. Search of the returned metadata and file paths for the arXiv ID, file name, line-all-even spelling variants, authors, and Seoane-Sepúlveda returned **zero matching open PRs** in the second snapshot. [PR 9800](https://github.com/google-deepmind/formal-conjectures/pull/9800) is the original statement formalization. [Issue 9799](https://github.com/google-deepmind/formal-conjectures/issues/9799) is the corresponding request.
* Searched fetched [solved-conjectures main](https://github.com/1337isnot1337/solved-conjectures/tree/a7e990ab5e3d5e00114d02b42570d87546a29863) and [research](https://github.com/1337isnot1337/solved-conjectures/tree/cf1bc0a826f91a44f7b20974bd8a15756e7e5679) trees, including file contents. No matching proof surfaced. [Issue 3214](https://github.com/1337isnot1337/solved-conjectures/issues/3214) concerns the separate hyperplane question and records an unsuccessful attempt.
* Reviewed `studies/formal-conjectures-lean4` in the local math0 checkout, including both findings reports and the open-problem, issue and PR ledgers. The relevant rows index the upstream declarations. The prior work covers period questions, Franel sums, polygonal tests and the Laver audit. There was no matching solution.
* The scope of the negative checks is the specified snapshots and searchable public material. These checks cannot certify universal priority, private work or the contents of every unrelated PR diff.

## First-pass screen

The following 27 files were among the open statements screened under `FormalConjectures/Arxiv/`. Each row identifies the subdirectory and Lean file stem. The shortlist was 2612.11566, 2612.11603 and 2611.22656. The reasons below concern feasibility for this session, and make no general priority claim about discarded targets.

| arXiv | File | Decision |
|---|---|---|
| 0911.2384 | HoneycombArrays | Exact orbit count needs exclusion at unbounded radii. |
| 1311.1679 | SonarSequences | A search at small orders would leave the all-orders assertion. |
| 1405.4535 | DisjointGolombRulers | Main assertion already targeted by [disproof PR 9022](https://github.com/google-deepmind/formal-conjectures/pull/9022). |
| 1701.04475 | CrossingPartitionRank | Asymptotic rank lower bound over every field. |
| 2112.15551 | NotSumPlusProduct | Infinitude needs a structural argument. |
| 2201.04225 | AlgebraicConnectivityEccentricity | Universal spectral inequality, exact algebraic comparisons possible but less direct. |
| 2208.08809 | LocalIrregularity2Multigraphs | Finite negative instances require color infeasibility certificates. |
| 2212.10953 | QuaternaryLegendrePairs | Existence in every even length. |
| 2412.05750 | CoprimeBurattiHorakRosa | Uniform Hamilton-path realizability. |
| 2501.03234 | ArithmeticSumS | Overlap with [PR 10586](https://github.com/google-deepmind/formal-conjectures/pull/10586), and the asymptotic declaration is already marked solved. |
| 2501.03754 | PerfectPowersRepelPartitionNumbers | Low expected yield from testing larger partition values. |
| 2502.11929 | PrimeDivisorsOrbitX2Minus1 | Equality of infinite prime supports cannot be certified by a finite prefix. |
| 2503.12223 | PosetSaturation | Uniform quantification over finite posets. |
| 2506.00360 | TilingTranspositions | Factorial search space. |
| 2512.22413 | SierpinskiH1 | Prime intervals, weak leverage from a small computation. |
| 2603.13178 | LocallyIrregularTotal | Two-color existence needs a universal construction or certified unsatisfiability. |
| 2603.16004 | PermutationAvoidanceGame | Eventual strategy for each parameter. |
| 2603.17434 | SquareRootsOfUnityChains | File reports checks below $10^{15}$. |
| 2606.11069 | RuzsaNumbers | Three asymptotic questions over extremizers. |
| 2607.05739 | TanArctanSum | Divisibility of rapidly growing integer products. |
| 2607.23662 | SelfPrefixPowersOfTwo | Neither infinitude nor the count asymptotic follows from finite counts. |
| 2609.30302 | CouplesAreForever | Eventual periodicity requires a forcing argument. |
| 2610.40694 | BarelyLonelyRunners | Rational extremum checks possible, but an unbounded search. |
| 2611.22656 | RealGolombRulers | Shortlist. [Notik](https://arxiv.org/abs/2611.22656) covers up to ten marks. An improvement needs an integer lower bound and a separated real competitor or full chamber exclusion. |
| 2612.08871 | MaximumDiversity | Exact extremal family search scales rapidly. |
| 2612.11566 | LineAllEvenSets | Selected. A finite witness suffices to improve the least-value upper bound, and all directions reduce to pair differences. |
| 2612.11603 | CentralBinomialGcd | Shortlist. [PR 11181](https://github.com/google-deepmind/formal-conjectures/pull/11181) and [the earlier refutation](https://the-omega-institute.github.io/trureturing-mdbook/Problems/chung-2026-central-binomial-gcd-conjecture-5-2.html) exclude the odd-row target. The remaining $2^r+2$ case needs control of ternary digits for unbounded $r$. |

## What the strongest public results actually say

1. The original problem (Problem 5.1) gives 10 and 40, and a construction with $8\cdot5^{d-2}$ points. [MathWorld](https://mathworld.wolfram.com/Line-All-EvenSet.html) also lists 10 to 40. Both endpoints have since been improved in public repositories.
2. [The Omega Institute's ten-point exclusion](https://github.com/the-omega-institute/trureturing/issues/42059) and [Aargau's certificates](https://github.com/Aargau/line-all-even-r3/tree/c7295218389b5bcd92bf1ea45a2a4fb1c2c67224) report the lower bound 12. We use this for context only. No lower-bound certificate from those works was rerun here.
3. [The archived 38-point construction](https://doi.org/10.5281/zenodo.25633670) uses equal caps of four and a planar layer of 30. [Its Lean coordinates](https://github.com/patators-commits/line-all-even-r3-record-38/blob/e006342e049332748266f7b0e52d94326af371ec/LineAllEvenRecord38/Core.lean) motivated the equal-cap search and supply the second seed for the higher-dimensional theorem. No priority is claimed for that seed.
4. [The 36-point construction](https://github.com/octopus-sios/math-killer/blob/93fd87bac30e321f2a6ce8e2d5199244c09368e3/results/line-all-even-nonplanar-min/PROOF.md) uses oriented coordinate diagonals and reports 68 in dimension four. It is the strongest previous three-dimensional upper bound located. The preliminary 36-point hits in this search are therefore omitted as records.
5. Queries included quoted variants of “line-all-even”, “non-planar”, “34-point”, “32 points”, “Problem 5.1”, “2612.11566”, author names, dimensional growth and linear constructions. Searches covered public web and arXiv results, DataCite title metadata, GitHub repository descriptions and READMEs, issues and PRs. [Jain's results](https://github.com/BhavJain07/open-problems-results/tree/main/results/all-even) include a half-turn obstruction for the hyperplane problem. [The planar Conjecture 9.1 counterexample](https://github.com/s66lem/conjectures/tree/main/results/kalmanovich-nivasch-alleven) addresses a different statement. No result of 34 or fewer in the spanning three-dimensional line problem surfaced.
6. A final GitHub code search located a [plane-concentration obstruction](https://github.com/Infinilux/xiaoti-kuangzuo/blob/7b480a51574cf3c9f59c0df7787ce2932a3e78fe/adjacent-math/line-all-even/paper/PlaneConcentrationObstruction.md). It rules out one or two points outside a plane using a finite-set homothety. This includes the single-point cap exclusion. The homothety step is related to Section 2 of the dimension supplement, where sparse relations replace the plane hypothesis. [One-point movement and finite-field transfer](https://github.com/Dugongue/MathProofs/tree/4721b36d2cabe9859c54a60f4054b11fda17c4d3/AllEvenSetsOneMovedPointAndFiniteFieldTransfer) treats the hyperplane version.

The new witness gives $m_3\le34$, with 12 to 34 the interval using the cited lower bound. The dimension-dependent results and the exact restricted grid minimum have their own proofs here. No claim of global minimum or exhaustive bibliographic coverage is made.
