# Union-closed families containing three 3-sets: exact classification

## 1. Results

Let L be a system of 3-sets with union U0, and let v*(L) be the largest constant such that every finite union-closed family containing L has a point **of U0** in at least v* of its members.

1. Several FC triples overlap the independent certificates in [Math0 #304](https://github.com/Foundation-0/math0/pull/304). All 12 isomorphism types of three distinct 3-sets are solved exactly. **Seven have v* = 1/2. Five are below 1/2:** 278/559, 27/55, 23/47, 233/469, 4/9.
2. Each value below 1/2 is sharp (families approach it) and strict (no finite family attains it).
3. All 66 types of four 3-sets are classified too: 56 have value 1/2 and 10 are below. The two new connected values are 2171/4345 and 1093/2189.
4. The two pair controls (reproduced from [Math0 #311](https://github.com/Foundation-0/math0/pull/311)) 27/55 (system 123,124) and 23/47 (system 123,145) are reproduced from 3 priced fibres each, out of 2,216 and 808,154 in total.
5. Lean 4 proves nine lower bounds: both pair controls, six of the seven winning triples, and 278/559.

**Novelty.** The seven winners are known (N0). The exact constants below 1/2 for triples and quadruples are N1 candidates: a short search did not find them, which is weak evidence of novelty.

## 2. Setup

A **fibre** is a nonempty union-closed family G of subsets of U0 such that A in G and l in L imply A | l in G. Fixing the part of a member outside U0 splits a family containing L into fibres. For weights w >= 0 of total 1,

    v*(L) = max over w of min over fibres G of  sum over A in G of w(A) / |G|.

**Lower bound.** Sum the fibre inequality over all exterior traces. Some base point has at least the weighted average frequency.

**Sharpness.** The LP dual gives fibres G_1, ..., G_q whose combined base frequencies all equal v*. Take an exterior set U with q points (m copies of the period). Put G_j over U minus point j, the full cube over U, and the span of L with the empty set over the empty trace. Two different traces U-j and U-k join to U, where every set is allowed, so the family F_m is union-closed. Its largest base frequency tends to v* as m grows.

**Strictness.** At equality every nonempty fibre would be tight. Let W be the fibre over the union of all exterior traces. Every tight fibre contains the empty set, so every fibre G of the family lies inside W. For each tight W the verifier finds weights whose average over every tight G inside W exceeds v*, a contradiction.

## 3. Classification of all triples

Generated = distinct fibres priced, including the starting full cube. Nodes = branch-and-bound nodes over all rounds. Every row passes the independent verifier.

| Triple | Points | v* | Weights (integer scale) | Generated | Nodes | Sharp family F_m, largest base frequency | Lean |
|---|---|---|---|---|---|---|---|
| 123,124,134 | 4 | **1/2** | 6,4,4,4 | 2 | 8 | full cube | yes |
| 123,124,125 | 5 | **1/2** | 3,3,2,2,2 | 2 | 16 | full cube | yes |
| 123,124,345 | 5 | **1/2** | 6,6,6,6,2 | 3 | 23 | full cube | yes |
| 123,124,235 | 5 | **1/2** | 5,6,5,2,2 | 5 | 43 | full cube | yes |
| 123,124,156 | 6 | **1/2** | 65,55,40,40,24,24 | 4 | 92 | full cube | yes |
| 123,345,256 | 6 | **1/2** | 4,6,6,4,6,4 | 3 | 63 | full cube | yes |
| 123,145,167 | 7 | **1/2** | 2,1,1,1,1,1,1 | 2 | 46 | full cube | no |
| 123,124,456 | 6 | 278/559 | 111,111,74,127,68,68 | 7 | 185 | (1112m+37)/(2236m+71) | yes |
| 123,456,367 | 7 | 233/469 | 102,102,195,102,102,195,140 | 7 | 533 | (3728m+70)/(7504m+136) | no |
| 123,124,567 | 7 | 27/55 | those of 123,124 | 5 | 407 | product fibres | pair only |
| 123,145,678 | 8 | 23/47 | those of 123,145 | 5 | 2081 | product fibres | pair only |
| 123,456,789 | 9 | 4/9 | those of 123 | 4 | 88 | product fibres | no |

The last three rows follow from one rule: for systems on disjoint ground sets, v*(L1 + L2) = max(v*(L1), v*(L2)). The larger weight vector still works, and products of dual fibres are balanced at that maximum. Direct pricing agreed on all three.

**What decides it.** Three 3-sets win exactly when they are connected and are neither the chain 123,124,456 nor the path 123,456,367. This is read off the table, not proved separately.

### Four 3-sets

| Outcome | Types |
|---|---|
| Connected and contains a winning triple | 43 (all 1/2) |
| Disjoint parts, settled by the maximum rule | 15 (7 equal 1/2, 8 below) |
| Connected with no winning triple, solved directly | 8 (6 equal 1/2, 2 below) |

New winners, none containing a winning triple: 123,234,156,456; 123,234,456,167; 123,234,456,567; 123,234,456,178; 123,456,367,258; 123,456,369,789.

Still below 1/2: **123,234,456,678 at 2171/4345** (8 points) and **123,456,678,389 at 1093/2189** (9 points, a path of four). Each misses 1/2 by exactly 3/(2q), where q is the denominator. For these two, F_m is too large to build explicitly, so the verifier checks the conditions of the general construction instead.

## 4. Pricing measurements

| Control | All fibres | Generated | Column ratio | Nodes | Node ratio | Tight fibres | Pricing time | Enumeration time | Time ratio |
|---|---|---|---|---|---|---|---|---|---|
| 123,124 | 2,216 | 3 | 739x | 13 | 170x | 3 | 0.00094 s | 0.002 s | about 2x |
| 123,145 | 808,154 | 3 | 269,385x | 23 | 35,137x | 9 | 0.0022 s | 1.56 s | about 700x |

Times are Python on one machine: the median of 5 pricing runs against one enumeration run. Enumeration time excludes solving any LP.

**Ablation of solved-block retention.**

| System | Generated, tight only / keep all | Nodes, tight only / keep all | Largest pool, tight only / keep all |
|---|---|---|---|
| 123,124 | 3 / 3 | 13 / 13 | 2 / 3 |
| 123,145 | 3 / 3 | 23 / 23 | 2 / 3 |
| 123,124,456 | 7 / 7 | 185 / 185 | 4 / 7 |
| 123,456,367 | 7 / 7 | 533 / 533 | 5 / 7 |
| 123,234,456,678 | 10 / 10 | 4556 / 4556 | 6 / 10 |

Retention shrinks the master problem and nothing else here: the generated fibres and node counts are identical with and without it. **The speedup comes from the exact oracle, not from retention.**

**Rejected targets.** Raising 27/55 by 1/10000 fails on fibre 0x88ff, and F_215 is a counterexample with largest base frequency 5816/11845. Raising 23/47 by 1/10000 fails on fibre 0xffd5d5d5, and F_294 is a counterexample with 6781/13854.

## 5. Why fixed weights stall

|Question|Obstacle|Change of representation|Dual or quotient|Certificate|Verdict|
|---|---|---|---|---|---|
|1. Pair averages stop at 27/55 and 23/47. Were the weights badly chosen?|Capacity: the LP optimum is exact|Symmetrised weights give the same value|The dual gives balanced fibres|Proof tree plus F_m|Settled for base-point conclusions|
|2. Few fibres are tight. Why 3 of 2,216 and 9 of 808,154?|Not a search artefact: the tight face is listed completely|One weight per point orbit|An optimal dual needs at most one fibre per weight orbit|Tight face matches full enumeration|Explained by LP dimension and complementary slackness|
|3. Pairs lose, some triples win. What does a third set change?|More closure rules leave fewer fibres|Venn region counts classify systems|The losing dual fibres are no longer fibres|7 trees at 1/2, 5 sharp families below|The pair bound is not final for 7 types; it is real for 5|
|4. Linear averaging might be the weak step. Would entropy or quadratic weights help?|No, if the conclusion is about base points|The conclusion matters, not the functional|F_m is an actual family, so it limits every method|F_m|Settled for the conclusion, open for wider ones|
|5. Enumeration explodes. Are all fibres needed?|Prototype limit|Fibres are closures under implications|Price the worst fibre by min cut|Oracle proof tree|No: the oracle replaces enumeration|

**Question 2.** An optimal basis uses at most one fibre orbit per free weight. The pair 123,124 has two weight orbits and the pair 123,145 has two, and each dual uses two fibre orbits. The full tight face can be larger than the dual support, as 9 against 3 (counting symmetric images) shows.

**Question 4: entropy and quadratic weights.** The sharp families settle the base-point version. F_m really exists, so no argument of any kind can prove a base-point constant above v*. The amounts that stay out of reach are exact:

| System | 1/2 minus v* |
|---|---|
| 123,124 | 1/110 |
| 123,145 | 1/94 |
| 123,124,456 | 1/1118 |
| 123,456,367 | 1/938 |
| 123,234,456,678 | 3/8690 |
| 123,456,678,389 | 3/4378 |

The entropy bound (3 - sqrt 5)/2, about 0.38197, concerns **some point of the whole ground set**. It is about 0.109 below 27/55 and 0.107 below 23/47, but the two statements differ in kind. In F_m the exterior points have frequency tending to 1 as m grows, so F_m says nothing against Frankl's conjecture. A nonlinear method can only gain by using exterior points. No entropy or quadratic bound conditioned on L was computed here.

**Where this stops.** The next step is a conclusion that allows exterior points. That is open.

## 6. How the oracle and the checks work

The oracle minimises sum over A in G of (w(A) - v). At each node it knows some sets in G and some not in G. The relaxation keeps only implications A -> A | g with g already known, a minimum closure problem solved by integer max flow. It branches on a violated union. A node is cut only when its exact bound permits, so no violated fibre is missed.

The verifier (`verify_union_closed_exact.py`) does not trust this search (`fibre_pricing.py`). It replays each proof tree with its own checker, which knows only the definition of a fibre. It also:

* enumerates every fibre directly for systems on at most 5 points and compares minimum and tight face;
* replays all 9 connected triples without symmetry reduction;
* checks explicit F_m for m up to 3 where small enough, and counts the 1, 3, 12 and 66 types independently;
* rejects 13 tampered inputs, each at the expected check.

It still uses the engine to propose trees and separating weights. The disjoint checks also call the engine for a cross-check.

**Reproducibility.** The modes `python3 -I -B`, `-I -O -B` and `-I -B -W error` all exit 0 with identical stdout: 1,782,918 checks, about 30 s each (see `README.md` for the hash).

**Family constants.** For 123,145 this construction gives (23m+19)/(47m+36), while the earlier family gives (23m+9)/(47m+16). The additive terms differ because the boundary fibres differ. Both tend to 23/47.

## 7. Lean 4

Lean 4.37.1, no imports, no placeholder proofs. Each file exits 0. Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`; `native_decide` is not used. Files `UnionClosedTriples6A`, `6B` and `6C` hold one theorem each; `UnionClosedTriplesBounds` holds six.

| File | Bounds proved |
|---|---|
| UnionClosedTriplesBounds.lean | 123,124 (27/55); 123,145 (23/47); 123,124,134; 123,124,125; 123,124,345; 123,124,235 (1/2 each) |
| UnionClosedTriples6A.lean | 123,124,156 (1/2) |
| UnionClosedTriples6B.lean | 123,345,256 (1/2) |
| UnionClosedTriples6C.lean | 123,124,456 (278/559) |

Lean covers the lower bounds only. Sharpness and strictness are checked in Python. **Two 7-point systems are not in Lean:** a file for 123,145,167 reached a 65 s limit, and one for 233/469 was stopped near 14 GB of memory. Neither counts as a Lean result, and neither file is included.

## 8. Prior art

| Source | What it already covers | Relation to this work |
|---|---|---|
| Poonen 1992 | The weight criterion for local systems that force 1/2 | Our LP at threshold 1/2 is this criterion |
| Wojcik; Bruhn and Schaudt survey | Sharp constant 4/9 for one 3-set | Our single-set value, N0 |
| Vaughan | Early sufficient counts of 3-sets | Superseded by the results below |
| Morris 2007 | Three 3-sets in a 5-set, or four in a 6-set, suffice | Covers our winners on 4 and 5 points, N0 |
| Markovic | Weight arguments for Frankl's conjecture | Background; not checked in detail this session |
| Pulaj, arXiv 1702.05947 and 1903.02317 | Cutting planes with exact rational integer programming; FC and Non-FC tables of 3-sets | Closest prior work, for both method and table |
| Pulaj and Wood, arXiv 2301.01331 | Local configurations and a generalised Poonen theorem | No matching constant found in what was read |

* **The winners are N0.** Pulaj's paper cites a theorem for three 3-sets with a common point and one for the triangle 135,236,456. Together with Morris, these cover all seven.
* **The losing triples agree.** Pulaj lists 123,124,356 and 123,124,567 and 126,347,567 as Non-FC. These are our 278/559, 27/55 and 233/469. His 8-point entry 123,124,356,678 is our 2171/4345.
* **One mismatch is unresolved.** The 9-point path 123,456,678,389 is absent from his 9-point table as we read it. Our balanced dual shows it is Non-FC. We did not determine why it is absent, and we do not claim an error there.
* **Column generation for this LP is not new.** Pulaj's cutting planes came first. What we add is the closure max-flow oracle and replayable proof trees, and we did not compare speed with his code.
* **Limits of the search.** It took three web queries and a partial reading of two papers. Pulaj's thesis, Vaughan's papers and Wojcik's paper were not read.
