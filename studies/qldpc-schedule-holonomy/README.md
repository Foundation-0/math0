# QldpcHolonomy

QldpcHolonomy is a Lean 4 package about running the check circuits of quantum error-correcting codes. Large codes are often built as symmetric copies (lifts) of a small one. The package proves when a gate schedule for the small code still works on the large code, and gives small examples where it fails or costs an extra round.

It uses no outside library. Every statement in the tables below is checked by the Lean kernel and depends only on the axioms `propext` and `Quot.sound`.

## The problem in plain words

A CSS code has data qubits, X-checks and Z-checks. The *Tanner graph* has one edge for each two-qubit gate between a check and a data qubit. The code is valid when every X-check and Z-check share an even number of data qubits. This is the rule H_X H_Zᵀ = 0 mod 2.

A *schedule* gives each edge a round. It has two duties:

* **No collision.** No check and no data qubit is used twice in one round.
* **Commutation.** For each X-check x and Z-check z, the number of shared qubits where the gate of x comes before the gate of z is even. If it is odd, the ancilla qubits of x and z end up entangled and the measured result is spoiled.

The parity rule alone does not model a circuit: an all-zero round assignment can pass parity while colliding. Interpreting `Commutes` as a commuting circuit therefore requires `Proper`, the no-collision condition. `Schedulable` and `LiftSchedulable` both enforce collision freedom and parity. CSS validity is a separate condition: `Orth` reduces edge multiplicities modulo two.

A *voltage lift* replaces every vertex by one copy for each element of a finite group G. An edge e with group label v(e) joins copy g of its check to copy g·v(e) of its qubit. A schedule of the base is *pulled back* by giving each copy of an edge the round of the original.

A path x → q → z in the base uses an X edge e and a Z edge f at the same qubit. Its *holonomy* is v(e)·v(f)⁻¹. Copies of x and z in the lift share only the paths with one given holonomy, so an even total in the base can split into odd parts.

## What this package proves

**A. The exact test.** T is any finite Tanner graph, parallel edges allowed, and G is any finite group.

| Lean name | Statement |
|---|---|
| `holonomy_criterion` | The lift is a CSS code and the pulled-back schedule commutes on it, exactly when, for every x, z and k in G, the number of paths with holonomy k is even and the number of those with X before Z is even. |
| `lift_orth_iff`, `lift_commutes_iff` | The two halves of this test, separately. |
| `orth_of_lift`, `commutes_of_lift` | Both properties pass from the lift down to the base. |
| `sequential_lifts` | A schedule that runs all X gates before all Z gates commutes on every lift that is a CSS code. |

**B. The smallest failures.** In each example the base and its ℤ₂-lift are CSS codes, the base schedule has no collision and commutes, and the pulled-back schedule fails to commute.

| Lean name | Statement |
|---|---|
| `fourQubit_obstructed` | One X-check and one Z-check on the same four qubits, 8 gates, depth 4. |
| `fourQubit_good` | Another depth-4 schedule of the same base does lift. |
| `minimal_obstruction` | Without parallel edges, every failure over every group needs at least 4 shared qubits, 8 gates, depth 4 and a group of order 2. The example meets all four bounds. |
| `oneQubit_obstructed` | With parallel edges, H_X = H_Z = [1 + x] fails with 4 gates on one qubit. |
| `obstruction_min_general` | With parallel edges allowed, 4 gates and a group of order 2 are still needed. |
| `twoQubit_obstructed` | H_X = [1, 1 + x] and H_Z = [1 + x, 1] fail at depth 3. |
| `commutes_lift_of_small_overlap` | If every X-check and Z-check share at most 3 paths, a commuting schedule commutes on every CSS lift. |

**C. Two-block codes.** These have H_X = [A, B] and H_Z = [Bᵀ, Aᵀ], where A is a sum of m group elements acting on the left and B a sum of n group elements acting on the right. The standard bivariate bicycle codes are the case m = n = 3 with G a product of two cyclic groups. A *label schedule* gives one round to each of the 2(m + n) terms.

It is *paired* when, for all s and t, the X gate a_s comes before the Z gate b_t on the left block exactly when the X gate b_t comes before the Z gate a_s on the right block.

| Lean name | Statement |
|---|---|
| `universal_iff_paired` | For m, n ≥ 1, a label schedule commutes for every finite group and every choice of terms exactly when it is paired. One test code over the cyclic group of order mn already decides this. |
| `universal_depth` | A collision-free paired label schedule of depth D exists exactly when m + n + (mn mod 2) ≤ D. |
| `no_degree_optimal_odd` | If mn is odd, no label schedule of depth m + n commutes on any such code, for any group. |
| `bravyi_universal`, `bravyi_optimal` | The published depth-7 cycle for bivariate bicycle codes is paired, so it works for every finite group. Depth 7 is the least possible for label schedules with m = n = 3. |
| `star_universal_iff`, `star_gap` | Let one X-check and one Z-check share n qubits, n even. A schedule commutes on every ℤ₂-lift that is a CSS code exactly when X and Z come in the same order on all qubits. For n ≥ 4 this costs one round: depth n + 1 instead of n. |

**D. A forced extra round.** Let H_X = [a, a] and H_Z = [b, b], where a and b are sums of w group elements. The base has two qubits, one X-check and one Z-check. Call a and b *separated* if the w² products a_s b_t⁻¹ are all different. Every check and every qubit then has degree 2w, in the base and in the lift.

| Lean name | Statement |
|---|---|
| `cross_linked_obstruction` | The general lemma, for any Tanner graph and group. If D > 0, x and z both have D gates and are *cross-linked* (defined below), no collision-free depth-D base schedule pulls back to a commuting one. |
| `pullback_gap` | For w > 0, if a and b are separated, the base has a depth-2w schedule exactly when w is even, and the lift has a pulled-back schedule of depth D exactly when 2w + 1 ≤ D. |
| `odd_order_gap` | For w > 0, if a and b are separated and G also has odd order, the lift has a collision-free commuting schedule of depth D of any kind, pulled back or not, exactly when 2w + 1 ≤ D. |
| `gap_family` | For every even w ≥ 2, the cyclic group of order w² + 1 gives such a code. |
| `z4_gap` | For w = 2 and the cyclic group of order 4, the base has depth 4 and the lift needs depth 5 for schedules of any kind. No smaller group has separated a and b for w = 2. |
| `z2_gap` | The same effect with 8 gates over ℤ₂. With H_X = [1, 1] and H_Z with rows [1 + x, 1 + x] and [1, 1], the base has depth 4 and the lift needs depth 5 for schedules of any kind. |
| `klein_symmetry_breaking` | For w = 2 and G = ℤ₂ × ℤ₂, the lift has a depth-4 schedule, but none that is pulled back from the base. |
| `twin_two_iff` | For w = 2 with `Separated a b`, a collision-free commuting depth-4 schedule of the lift exists exactly when G has a 2-colouring in which g·a₀, g·a₁ always differ and g·b₀, g·b₁ always differ. |

**E. What always lifts.**

| Lean name | Statement |
|---|---|
| `proper_lift_iff` | A pulled-back schedule has no collision exactly when the base schedule has none. |
| `strong_lift` | If the base has no parallel edges, the stronger crosstalk rule also lifts. That rule forbids two gates in one round when another gate joins them. |
| `not_strong_of_parallel` | If two parallel base edges on the same check and qubit carry different voltages, no pulled-back schedule obeys the crosstalk rule on the lift. |
| `local_global_dichotomy` | Both lifting results and the failure in B, in one statement. |

So the crosstalk rule does not lift to pulled-back schedules when parallel base edges carry different voltages. Protographs with entries such as 1 + x have such parallel edges, so no pullback of any base schedule obeys the crosstalk rule.

## Why the extra round is forced

Two checks x and z are *cross-linked* if, for every X edge e at x and Z edge f at z on different qubits, some holonomy belongs to just two paths, one using e and the other using f.

*Proof of the lemma.* Suppose x and z have D gates each and the depth is D. Then both are busy in the first round, through some edges e and f. They use different qubits, since a qubit cannot be used twice.

Take the two paths given by the cross-link. On the path through e, X comes first. On the path through f, Z comes first. So this holonomy has one path with X before Z, which is odd. By the test in A, the lift does not commute. ∎

In the family with H_X = [a, a] and H_Z = [b, b], holonomy a_s b_t⁻¹ belongs to one path on each qubit, so the checks are cross-linked. A schedule of depth 2w + 1 avoids the clash: each qubit alternates X and Z gates, and the second qubit runs one round behind the first.

## What was known before

The package does not claim the main ideas of A, B or the upper bounds in C as new.

* **Lifting test.** Durazo Rocha, Mostad, Lin and Rosnes (arXiv:2609.40319) lift schedules from orbits under a symmetry group, and their Theorem 2 contains the idea of part A. Their appendix has the four-qubit example of part B, with its [[8,4,2]] lift.

* **Pairing.** Nguyen, Rimbach-Russ and Bosco (arXiv:2608.19917) give the pairing condition as sufficient for every group, with schedules of depth m + 2⌈n/2⌉.

* **Odd case.** Li, Gan, Wu, Zhang, Zhang and Liu (arXiv:2509.26494) prove that no translation-invariant schedule of depth m + n exists when mn is odd. Their unrestricted depth-7 theorem for bivariate bicycle codes with three-term A and B assumes all nine products are distinct; depth-6 circuits exist when products collide.

* **Our depth-7 theorem.** The Lean theorem `bravyi_optimal` is the label-schedule statement for the 1×1 two-block construction, where m = n = 3.

* **Depth-7 cycle.** This is due to Bravyi and coauthors (Nature, 2024). It was taken here from later papers that quote it.

The exact universal label-depth formula m + n + (m*n mod 2) also follows by combining the upper bound of Nguyen, Rimbach-Russ and Bosco with the odd-product label obstruction of Li and coauthors. Our Lean theorem `universal_depth` certifies both directions of that formula in one `Init`-only Lean framework.

We did not find the following in the papers we read: the minimality theorem in B, the proof that pairing is necessary with a single test group, the ℤ₂-lift results for one pair of checks, and the infinite family, the 2-colouring test and the 8-gate examples in D.

The search was limited, so this is not a claim to be first.

## Limits

* Commutation is defined by the parity rule above. The package does not derive that rule from a model of quantum circuits in Lean. A separate Python simulation of the circuits agrees with it on eleven examples.

* Part C covers codes with a single A and a single B. It does not cover lifted products of larger matrices.

* The lower bounds in C are for label schedules. A schedule that treats copies differently may do better on codes not covered by the depth-7 theorem of Li and coauthors.

* The w = 2 codes in D that we computed have distance 2, such as [[8,3,2]] for ℤ₄. They show the effect and are not useful codes. That 8 gates is the least for D is a computer search, not a Lean theorem.

## Computer checks outside Lean

The scripts in `search/` need Python 3, and some need the package `python-sat`. Their results are evidence and are not used by any Lean proof.

* `minimal.py nx nz D E` looks for a base with nx X-checks, nz Z-checks, E gates or fewer and depth up to D where the pulled-back depth is larger. It covers all groups at once, for lifts without parallel edges. No base with at most 7 gates has such a gap, so the 8 gates of `z2_gap` and `z4_gap` are the least possible.

  Bases with five or fewer checks are enough here, since a gap needs one X-check and one Z-check that use at least 4 gates together.

* `z2gap.py` confirms `z2_gap` with a solver. That lift encodes no logical qubits.

* `colouring.py` compares the 2-colouring test with a solver on small abelian groups.

* `paired.py` compares pairing with brute force on 48,000 schedules, and the depth formula with a solver for m, n ≤ 5.

* `circuit.py` runs the lifted circuits on Pauli errors and computes code parameters.

* `gross.py` finds a depth-6 schedule for a base of the [[144,12,12]] code with group ℤ₂ × ℤ₂. The full code needs depth 7 by the theorem of Li and coauthors, so a forced extra round also occurs at distance 12.

## Checking the package

Lean 4.37.1 is fixed in `lean-toolchain`, and `lake-manifest.json` lists no packages.

```
lake build --wfail
lake env lean AxiomAudit.lean
lake env leanchecker --fresh QldpcHolonomy
sha256sum -c SHA256SUMS
```

The audit file goes through every constant of every module, and it stops with an error if any axiom other than `propext` and `Quot.sound` is used. It then prints the axioms of each main theorem. `leanchecker` replays all proofs in a fresh kernel.

| File | Content |
|---|---|
| `Sums.lean`, `Group.lean` | Finite sums, parity and finite groups, written without the axiom of choice. |
| `Tanner.lean` | Tanner graphs, schedules, lifts and holonomy. |
| `Holonomy.lean` | Part A. |
| `Minimal.lean`, `Witness.lean` | Part B. |
| `TwoBlock.lean`, `Depth.lean`, `Unstructured.lean` | Part C. |
| `FirstRound.lean`, `Twin.lean`, `TwinCover.lean`, `SmallGap.lean` | Part D. |
| `Local.lean` | Part E. |
| `Summary.lean` | The combined statements for parts D and E. |
