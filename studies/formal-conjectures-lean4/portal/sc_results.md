> Source extracts from 1337isnot1337/solved-conjectures. Copyright 2026 Repository contributors, MIT. See [license](SC_LICENSE). Relative references within extracts resolve against their linked upstream source files. Headings and selection are local.

## [results/alladi-erdos-hoggatt-additive-partitions/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/alladi-erdos-hoggatt-additive-partitions/FORMALIZATION.md)

#### Lean formalization

Source: [AlladiErdosHoggattPartitions.lean](../../lean/Conjectures/AlladiErdosHoggattPartitions.lean), namespace `AlladiErdosHoggattPartitions`. It formalizes Theorems 1, 2 and 3 of the [written proof](PROOF.md). It uses no `sorry`, custom axiom or `native_decide`; the theorems named below depend only on `propext`, `Classical.choice` and `Quot.sound`.

#### Model

A partition into two classes is a colouring of the positive integers with two colours. `Avoids S c` says that distinct positive integers with sum in $`S`$ get different colours. `SaturatedForSums S` says that $`S`$ is avoidable and that no missing $`m\ge3`$ can be added. `HasUniquePartition S` says that there is one avoiding colouring up to interchanging the colours. The inductive predicate `Len S` is the set $`T`$ of closed lengths, and `len_iff_mem_all_closed` shows that it is the intersection of all closed sets containing the initial lengths. `additiveGraph S` is $`G(S)`$, and for infinite $`S`$, `t S i` is the increasing enumeration of $`T`$ (for finite $`S`$ its values beyond the list are meaningless).

#### Theorem 1

**Lean excerpt**

```lean
theorem unique_iff_length_gaps_of_avoidable {S : Set ℕ+} (hS : Avoidable S) :
    HasUniquePartition S ↔
      ∀ a : ℕ, 0 < a → Len S a → ∃ b : ℕ, Len S b ∧ a < b ∧ b ≤ 2 * a
```

This is stronger than the written statement of Theorem 1, which assumes saturation: avoidability is enough. `unique_iff_length_gaps` is the saturated case. For saturated $`S`$, `unique_iff_enumeration_gaps` states the criterion as $`t_{i+1}\le 2t_i`$ for $`i\ge1`$, and `unique_iff_sum_gaps` states it on the closed list of sums: every $`u\ge2`$ in the list is followed by some $`v`$ of the list with $`u\lt v\lt 2u`$. `sums_iff` shows that this list (`Sums S`) is $`T+1`$.

`SaturatedForSums.infinite` proves that every saturated set is infinite, and `avoids_union_one_two` that the sums 1 and 2 impose no condition.

#### Theorem 2

- `isComponentMin_iff`: for every $`S`$, a vertex $`n`$ is the least in its component exactly when every $`t\in T`$ with $`t\ge n`$ satisfies $`2n\le t+1`$.
- `isComponentMin_iff_intervals`: for infinite $`S`$, the component minima are the integers with $`t_i\lt n\le\lceil t_{i+1}/2\rceil`$ for some $`i`$.
- `card_components`: for infinite $`S`$, the number of components (possibly infinite) is the sum over $`i`$ of the lengths of these intervals.

**Lean excerpt**

```lean
theorem card_components {S : Set ℕ+} (hS : S.Infinite) :
    (ENat.card (additiveGraph S).ConnectedComponent : ℝ≥0∞) =
      ∑' i, (((t S (i + 1) + 1) / 2 - t S i : ℕ) : ℝ≥0∞)
```

The subtraction is truncated, so each term equals

```math
\max\{0,\lceil (t_{i+1}-2t_i)/2\rceil\}.
```

The count of partitions used in the proof of Theorem 1 is also checked. For avoidable $`S`$, the avoiding colourings that give 1 the first colour represent the unordered partitions; `card_partitions` gives $`2^{k-1}`$ of them when there are finitely many components, $`k`$ in number, and `mk_partitions_of_infinite` gives continuum many when there are infinitely many.

#### Theorem 3

`Prof S a h` says that the profile $`h`$ has a derivation at length $`a`$, and `Conflict S` says that two derived profiles of one length differ at some position $`1\le i\le a`$.

**Lean excerpt**

```lean
theorem avoidable_iff_no_conflict (S : Set ℕ+) : Avoidable S ↔ ¬ Conflict S

theorem saturated_iff_conflicts (S : Set ℕ+) :
    SaturatedForSums S ↔
      ¬ Conflict S ∧ ∀ m : ℕ+, 2 < m → m ∉ S → Conflict (insert m S)
```

#### The periodic example

Let $`S`$ consist of 1, 2, 6 and the integers $`6j+1`$ with $`j\ge1`$. `avoids_exampleColoring` shows that the colouring repeating $`000111`$ avoids $`S`$, and `saturated_exampleSet` and `hasUniquePartition_exampleSet` show that $`S`$ is saturated with a unique partition.

#### Difference from the written argument

The written proof of Theorem 2, and the sufficiency half of Theorem 3, extend words from one closed length to the next. The Lean proof uses the descent described on the [review page](REVIEW.md): while some $`t\in T`$ lies in $`[n,2n-2]`$, reflect $`n`$ to $`t+1-n`$. The terminal position and the accumulated colour difference do not depend on the choices.

#### Also proved

- `saturated_iff_maximal`: saturation is equivalent to $`S\cup\{1,2\}`$ being maximal among avoidable sets.
- `Conflict.finite_support` and `len_le_of_bound`: a conflict uses finitely many sums, and no new length exceeds the original maximum.
- `unique_iff_enumeration_gaps_of_infinite`: the enumeration form for every infinite avoidable set.

#### Not covered

- The word-level steps of the written proof of Theorem 2: the equivalence between constant component labels and prescribed palindromic prefixes, Fischler's overlap lemma, and the extension of every admissible word with free symbols.
- The forced length-3 prefix example, the descent certificate for the first $`N`$ vertices and the procedural stopping rule after Theorem 3.
- The remarks on the review page: Evans's example, the two finite examples, the deduction from period results and the complexity discussion.
- Attribution, novelty and the statements about earlier literature. No decision procedure for infinite inputs is claimed.


---

## [results/alladi-erdos-hoggatt-additive-partitions/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/alladi-erdos-hoggatt-additive-partitions/README.md)

#### When does a saturated set determine a unique additive partition?

OpenAI Codex and Cinna Davis · 26 December 2026

Split the positive integers into two classes. The split **avoids** a set $`S`$ if no two distinct members of one class have a sum in $`S`$. Call $`S`$ **saturated** if some split avoids it and no split avoids any enlargement by a missing sum $`m\ge3`$. The sums 1 and 2 impose no conditions. Interchanging the classes gives the same partition.

Alladi, Erdős and Hoggatt ended their 1978 paper with two questions. Does saturation force uniqueness? Evans answered **no** in 1981 with a saturated set admitting exactly two partitions. The final, conditional question asks which saturated sets do give uniqueness. See p. 211 at <https://users.renyi.hu/~p_erdos/1978-16.pdf#page=11> and Evans's construction on pp. 244–245 at <https://mathweb.ucsd.edu/~revans/Additive.pdf#page=6> and <https://mathweb.ucsd.edu/~revans/Additive.pdf#page=7>.

**Criterion.** Start with $`S\cup\{1,2\}`$. Whenever $`u\lt v\lt2u`$ are present, insert $`2u-v`$. Include all integers obtainable by finitely many such steps. A saturated set determines a unique partition exactly when every consecutive pair $`u,v`$ in the resulting set with $`u\ge2`$ satisfies

```math
v\lt2u.
```

For example, consider $`S=\{1,2,6,7,13,19,25,\ldots\}`$, where the terms from 7 onward increase by six. The gap from 2 to 6 looks too large. But 6 and 7 give 5, then 5 and 6 give 4, and 4 and 5 give 3. The resulting list passes the test.

In fact the partition is given by repeating $`000111`$ from position 1. For a sum $`6j+1`$ the two residues lie in opposite classes, and at 6 the only exception would be the excluded pair $`3+3`$. The missing sums 3, 4 and 5 occur among the first three zeros. Each larger missing sum is $`6j+x+y`$ with $`j\ge1`$ and $`1\le x,y\le3`$, so the distinct positions $`x`$ and $`6j+y`$ are both zeros. The gap test gives uniqueness for every infinite avoidable set. Thus this partition is the only one that could avoid an enlargement, and the missing sums show that $`S`$ is saturated.

Chow and Long already counted the partitions from the number of connected components of the additive graph, <https://timothychow.net/add.pdf#page=14>. The proof here finds the least vertex of every component directly from the gaps. It applies Fischler's overlap lemma to component labels and shows that every free choice in the closed list extends indefinitely. A separate rule tracks color differences to characterize avoidability and saturation. The review also derives the gap formula from earlier work on words with prescribed periods.

OpenAI Codex developed the argument and wrote the proof. Separate OpenAI Codex reviews examined the mathematics and prior work. The theorems were later [verified in Lean](FORMALIZATION.md). The proof has no external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/alladi-erdos-hoggatt-additive-partitions/PROOF.md>
- Mathematical review and prior work · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/alladi-erdos-hoggatt-additive-partitions/REVIEW.md>
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/alladi-erdos-hoggatt-additive-partitions) states the main one with a proof placeholder.



**Proof map**

The question and the criterion → Counting the components → Testing existence and saturation

---

## [results/babson-steingrimsson-integrality/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/babson-steingrimsson-integrality/FORMALIZATION.md)

#### Lean verification of the vincular-pattern counterexamples

#### Every mean degree above three

Prove2Me accepted the [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/babson-steingrimsson-integrality.lean) by [@queelius](https://prove2.me/submissions/c12b7c47-3216-42fa-9337-02a1afb9bacb) on 26 December 2026. We matched the [statement](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/babson-steingrimsson-integrality/goal.lean) and its [definitions](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/Definitions/Def_Prove2MeVincularMeans.lean) to the [theorem](https://prove2.me/theorems/7a6388e3-f5eb-5aa8-818b-8848c7f16a67?view=graph) and checked the archived bytes against the submission. Verification uses Prove2Me’s Lean 4.33.1 check with [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The unchanged file has SHA-256 `e46fe813c7d2a49d53e852ac9e90018eb712c47278a8a9b57bf85295e49e4016`.

For every integer $`j\ge4`$, set $`d=7j-2`$. A single natural-valued statistic on permutations of all sizes has mean eventually equal to a rational polynomial of degree exactly $`j`$. An open vincular pattern chooses a subsequence and prescribes its relative order and certain adjacencies. Neither endpoint of the permutation is forced. The list of patterns of lengths at most $`d`$ evaluates to twice the statistic. Repetitions allow all nonnegative integer weights, so halving the list gives a half-integral expression. No list at that cutoff evaluates to the statistic itself.

[@queelius](https://prove2.me/submissions/c12b7c47-3216-42fa-9337-02a1afb9bacb) formalized the [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/results/babson-steingrimsson-integrality/PROOF.md) of [NSXSHINOBI’s construction with Codex](https://github.com/1337isnot1337/solved-conjectures/pull/1268). The [earlier length-26 proof](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/lean/Conjectures/VincularPermutation.lean) covers the obstruction and a quartic growth bound. The [earlier verification record](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/shared-lean-20261218.md#vincularpermutation) applies to that module alone. The accepted proof adds the exact mean degree and quantifies over every $`j\ge4`$. The cutoff on the competing expression is essential.


---

## [results/baek-laced-cups/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/baek-laced-cups/FORMALIZATION.md)

#### Lean formalization of Baek's laced cups

The written result of [PROOF.md](PROOF.md) is formalized in
[`BaekLacedCups.lean`](../../lean/Conjectures/BaekLacedCups.lean), namespace `BaekLacedCups`. It
uses no `sorry`, custom axiom or `native_decide`; the axioms of the theorems below are
`propext`, `Classical.choice` and `Quot.sound`.

#### Main theorem

**Lean excerpt**

```lean
theorem interweaving (n k N : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hN : Nat.choose (n - 1) 2 + k ≤ N) (C : Coloring N)
    (hcap : ∀ p q : Fin N, ¬ Chain C false 3 p q)
    (hcup : ∀ p q : Fin N, ¬ Chain C true (n - 1) p q) :
    ∃ p q : Fin k → Fin N, StrictMono p ∧ StrictMono q ∧
      (∀ i j : Fin k, p i ≤ q j) ∧
      ∀ i : Fin k, Laced C n (p i) (q i)
```

This is Baek's Conjecture 5 for every $`n\ge3`$, every $`k\ge1`$ and every number $`N`$ of
ordered vertices at least $`\binom{n-1}{2}+k`$. It concerns arbitrary two-colourings of the
triples, with no geometric condition.

#### Definitions

* `Coloring N` is a function `Fin N → Fin N → Fin N → Bool`. Only increasing triples are
  inspected. `true` is the cup colour and `false` is the cap colour.
* `Chain C b m p q` says that there is an increasing sequence of $`m+1`$ vertices from
  $`p`$ to $`q`$ whose consecutive triples all have colour $`b`$. So `Chain C false 3` is a
  cap on four vertices and `Chain C true (n - 1)` is a cup on $`n`$ vertices.
* `Laced C n p q` says that there is a cup on $`n-1`$ vertices from $`p`$ to $`q`$, a cup
  ending at $`p`$ and a cup starting at $`q`$, the last two with vertex counts adding to
  $`n-1`$.

These agree with the definitions of the
[formalization goal](../../integrations/prove2me/Definitions/Def_Prove2MeBaekLacing.lean), and the
goal statement follows from `interweaving` by direct application.

#### Statements of the written proof

| Written claim | Lean name |
| --- | --- |
| Labels on a cap triple are 2 then 1 | `cap_labels` |
| Every admissible path is a cup | `chain_of_path` |
| $`a\le b`$, $`c\le d`$, $`a+d\le u`$, $`b+c\le u`$ | `rankA_le_rankB`, `rankC_le_rankD`, `rankA_add_rankD`, `rankB_add_rankC` |
| Strict increase of the ranks along edges | `rankA_lt`, `rankD_lt`, `rankB_lt`, `rankC_lt` |
| Lacing witnesses exist exactly when $`b(p)+d(q)\ge u-1`$ | `witnesses_iff` |
| One-cup lemma for every ordered graph with two edge labels | `one_path` |
| No end precedes a start | `start_le_end` |
| Cell bounds, strict increases, distinct cells, product order | `cell_bounds`, `cell_step`, `cell_inj`, `lt_of_cell_le` |
| The rules agree at a vertex that is a start and an end | `rules_agree` |
| At most $`\binom{u+2}{2}`$ vertices | `card_le`, `card_le_choose` |
| Cells of starts and ends | `cell_start`, `cell_end` |
| Turn of a path in the reordered graph, and the length bounds in every restriction | `new_path`, `bounded_new`, `turned_of_path`, `length_le_of_end`, `length_le_of_start` |
| Transfer of paths of length $`u`$ to the old graph | `transfer`, `old_path` |
| Matching of $`k`$ starts and ends | `matching` |
| Exchanging pieces of paths to sort the starts, then the ends | `sort_paths`, `sorted_paths` |
| Sorted indices satisfy $`j_r\le i_r+1`$ | `sorted_le` |

Here $`u=n-2`$. The one-cup case is also stated for colourings as `one_laced_cup`.
`lt_of_hypotheses` shows that the hypotheses force $`k\lt n`$. `mutually_interweaved_iff` shows
that for $`k\ge2`$ the indexed order of endpoints is equivalent to pairwise interweaving in the
sense of Definition 4.4, stated here as `Interweaved`. `three_vertex_example` is the case
$`n=3`$, $`k=2`$ where the last start equals the first end.

#### Route

The proof follows the written one. Kőnig's theorem is taken from
`RainbowSevenCycle.konig_bipartite_matching` in the shared package. The two sortings are one
exchange lemma, `sort_paths`, applied to the rightward parts read by columns and to the upward
parts read from the top row downwards. Instead of exchanging adjacent inversions one at a time
until none remain, it takes an arrangement that maximizes a weighted sum of the start heights.

#### Further claims of the written pages

| Lean theorem | Statement |
|---|---|
| `witnesses_iff_cells`, `restricted_witnesses_le`, `equal_increments` | the witness criterion in cell coordinates and the increment rule |
| `R1_new`, `R2_new`, `turned_isPath` | the sorted paths are admissible in the new graph |
| `Chain.shorten`, `laced_of_le` | witnesses may be shortened |
| `extremal_example`, `interweaving_sharp` | the hypotheses hold on $`\binom{n}{2}`$ vertices, so the theorem applies with $`k=n-1`$ for every $`n\ge3`$ |

#### Not covered

The literature comparison in [REVIEW.md](REVIEW.md) is not formalized; this includes its account
of earlier boundary cases and the relation to the planar convex polygon problem. The remark that shorter
paths of the reordered graph need not transfer is not used and is not formalized.


---

## [results/baek-laced-cups/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/baek-laced-cups/README.md)

#### Baek’s laced cups

OpenAI Codex and Cinna Davis · 26 December 2026

[Jineon Baek’s Conjecture 5](https://arxiv.org/pdf/2206.04260v2#page=15) asks for several long cups in one ordered triple colouring. A cup is an increasing sequence in which every consecutive triple has the first colour. In a cap the consecutive triples have the other colour.

**Theorem.** Let $`n\ge3`$ and $`k\ge1`$. Colour all triples of at least $`\binom{n-1}{2}+k`$ ordered vertices. If there is no four-vertex cap or $`n`$-vertex cup, there are $`k`$ laced cups of size $`n-1`$. Their starts and ends can be indexed so that

```math
p_1\lt\cdots\lt p_k\le q_1\lt\cdots\lt q_k.
```

Lacing means that one cup ends at $`p_i`$ and another starts at $`q_i`$, with their sizes adding to $`n-1`$. These witnesses can depend on the index. The middle endpoints may coincide. The colouring can be arbitrary.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/baek-laced-cups/PROOF.md) uses coordinates that record how long a cup can be on either side of an endpoint. A matching gives distinct starts and distinct ends. Exchanging pieces of paths in the coordinate diagram puts both lists in order while keeping enough length for the lacing witnesses.

The [source comparison and reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/baek-laced-cups/REVIEW.md) separate the previously known boundary cases from the range $`3\le k\le n-2`$. Two independent OpenAI Codex reviews checked the written argument. The general statement is [proved in Lean](FORMALIZATION.md).

This answers the lacing question. [Erdős 107](https://www.erdosproblems.com/107) asks for a sharp convex polygon threshold in the plane and remains open.
**Lean status:** complete. The general theorem is [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/baek-laced-cups) is a statement with a proof placeholder.



**Proof map**

Statement → Labels and ranks → Finding one laced path → Keeping both endpoint ranks → Changing the order → Selecting and sorting the paths

---

## [results/bollobas-erdos-fixed-irrational/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/bollobas-erdos-fixed-irrational/README.md)

#### Common neighbors in the Bollobás–Erdős graph for a fixed irrational parameter

OpenAI Codex and Cinna Davis · 26 December 2026

Join distinct integers $`i,j\in\{1,\ldots,p\}`$ if the fractional part of $`\alpha(i-j)^2`$ is less than $`d`$. Fix an irrational $`\alpha`$. At $`d=1/2`$ every vertex has $`p/2+o(p)`$ neighbors. For any fixed positive difference $`j-i`$, the two vertices have $`p/4+o(p)`$ common neighbors. How far can the count move if we choose the pair after seeing the graph?

Along one sequence of orders there are pairs whose proportion of common neighbors tends to a limit at most $`9/40`$. Along another sequence the corresponding limit is at least $`11/40`$. This happens for **every fixed irrational** $`\alpha`$. At every fixed threshold $`0\lt d\lt1`$ there are deviations on both sides of $`d^2`$, with constants depending on $`d`$.

#### Consequence for short paths

Bollobás and Erdős wanted at least $`k`$ paths of length at most two between every pair at order $`p=\lfloor ck\rfloor`$. See the definition on p. 281 and Remark 2 on p. 283 of *An extremal problem of graphs with diameter 2* (1975), <https://users.renyi.hu/~p_erdos/1975-04.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1975-04.pdf#page=3>.

Take $`1\lt c\lt (3+\sqrt5)/2`$ as in the paper and put $`d_0=c^{-1/2}`$. For every fixed irrational $`\alpha`$, infinitely many $`k`$ admit a pair with fewer than $`k`$ short paths, even with the direct edge counted. At each of these orders the same pair works simultaneously for all

```math
d=d_0+\epsilon,\qquad
0\le\epsilon\le\frac{\min(d_0,1-d_0)^2}{100}.
```

The graph has the expected $`dp^2/2+o(p^2)`$ edges throughout. This answers the fixed-irrational question in Remark 2 in the negative. The paper's extremal theorem stands.

#### Why the pair matters

For a potential common neighbor $`t`$, the two quadratic expressions differ by

```math
2\alpha(j-i)\left(t-\frac{i+j}{2}\right).
```

Choose $`j-i`$ so that the coefficient of $`t`$ is very close to an integer. Modulo one, the difference then moves slowly across the circle. Center the vertices and choose the graph order so that the difference travels one and a half turns, then use the same gap at another order for two and a half turns. The last half turn samples opposite halves of the circle in the two cases. This changes the sign of the error.

For each fixed $`\eta>0`$, only $`o(p)`$ vertex differences can give an error of at least $`\eta p`$. The graph remains $`(d,o(p))`$-jumbled. The proof gives an estimate valid for all pairs and compares it with the bounds in Thomason's Theorem 5.3 and Bollobás's Theorem 13.17.

A parameter chosen separately at each order can give the uniform count for all pairs. The original paper credits Cassels with a varying rational choice. Section 6 gives varying **irrationals** that work even when their irrational limit is prescribed.

#### Proof and review

- Written proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bollobas-erdos-fixed-irrational/PROOF.md>
- Sources, comparisons and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bollobas-erdos-fixed-irrational/REVIEW.md>

Earlier approximation results already give both signs for almost every parameter, as explained in the review. The proof here includes badly approximable irrationals. OpenAI Codex developed and wrote the argument. Separate OpenAI Codex readings checked the original question and the two deviations. This is a written proof without formal verification or external refereeing.

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/bollobas-erdos-fixed-irrational) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. The graph and the two deviations → 2. An overlap formula uniform in the vertices → 3. Two orders for the same vertex difference → 4. The short paths required by Bollobás and Erdős → 5. Exceptional differences and jumbledness → 6. Varying irrational parameters can succeed → 7. Comparison with two printed bounds

---

## [results/burr-erdos-perturbed-sequences/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/burr-erdos-perturbed-sequences/FORMALIZATION.md)

#### Lean formalization of the Burr–Erdős perturbation results

The Lean source is [BurrErdosPerturbedSequences.lean](../../lean/Conjectures/BurrErdosPerturbedSequences.lean),
in the namespace `BurrErdosPerturbedSequences`. It covers both theorems of the
[written proof](PROOF.md). It uses no `sorry`, no `native_decide` and no added axioms; the main
theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

#### Model

A sequence is a function `ℕ → ℕ` indexed from zero, so the Lean term `s n` is the written
$`s_{n+1}`$. `IsIndexedSum s m` says that $`m`$ is the sum of `s i` over a finite set of
distinct indices, including the empty set.

- `IsCompleteSequence`: every sufficiently large integer is an indexed sum.
- `IsSubcompleteSequence`: the indexed sums contain $`a+k d`$ for all $`k`$, with $`d \gt 0`$.
- `IsUpwardPerturbation s t X`: `s n ≤ t n ≤ s n + X n` for all `n`.
- `GoldenRatioGrowth s`: the successive ratios tend to Mathlib's `Real.goldenRatio`.
- `HasSubcompletenessObstruction X`: some positive sequence with that ratio limit has no
  subcomplete `X`-perturbation.

#### Theorem 1

**Lean excerpt**

```lean
theorem subcompleteness_threshold :
    (∀ B : ℕ, HasSubcompletenessObstruction (fun _ => B)) ∧
    (∀ β : ℝ, 0 < β → β < φ →
      (HasSubcompletenessObstruction (fun n => ⌊β ^ (n + 1)⌋₊) ↔ β ≤ 1))
```

`obstruction_iff` gives the equivalence for every $`\beta \gt 0`$, including
$`\beta \ge \varphi`$.

`no_subcomplete_bounded` is assertion 1 in its stronger form. For each $`B`$ the sequence
`boundedS B` is positive, has ratio limit $`\varphi`$, and every $`B`$-perturbation misses
arbitrarily large integers in every residue class of every modulus. `boundedS_asymptotic` shows
that `boundedS B n` divided by $`\varphi^n`$ tends to a positive constant.

`exists_progression_of_power` is assertion 2.

**Lean excerpt**

```lean
theorem exists_progression_of_power (s X : ℕ → ℕ) (hs : ∀ n, 0 < s n)
    (hr : GoldenRatioGrowth s) (p : ℝ) (hp : 1 < p)
    (hX : ∀ᶠ n : ℕ in atTop, ⌊((n : ℝ) + 1) ^ p⌋₊ ≤ X n) :
    ∃ t : ℕ → ℕ, IsUpwardPerturbation s t X ∧
      ∃ r d : ℕ, r < d ∧ ∀ k : ℕ, IsIndexedSum t (r + k * d)
```

#### Theorem 2

- `example_three`: for $`s_n=3(F_{n+2}-1)`$ the indexed sums are exactly the multiples of 3,
  the ratios tend to $`\varphi`$, $`s_n=o(2^n)`$, and no 1-perturbation is complete.
- `example_eight`: for $`s_n=8 b_n`$ the indexed sums are exactly the multiples of 8, with the
  same two limits, and no perturbation with bounds $`\lfloor\varphi^n\rfloor`$ is complete.
- `no_complete_unit_perturbation`: the existence statement drawn from the first example.

#### Intermediate statements

- `gap_lemma` is Section 2: the $`J`$ integers below each alternating sum are missing.
- `exists_linear_holes`: under increases of at most $`\lfloor n^p\rfloor`$ some perturbation
  has $`O(n)`$ missing integers between zero and the total of its first $`n`$ terms.

#### Differences from the written proof

- In Section 4 the block with modulus $`D`$ consists of the written odd indices $`2k+1`$ with
  $`D=\lfloor\sqrt{k}\rfloor`$. It has $`2D+1`$ terms, where the written schedule uses blocks of
  length $`D`$.
- Ratio limits come from one lemma on recurrences with a small surplus. `bigB_asymptotic` gives
  $`b_n\sim n\varphi^{n-3}/\sqrt5`$ for the second example.
- In Section 5.3 the proof counts the holes which have two children, without following
  individual descendants. In Section 5.4 the bound on central holes has the constant 14 in
  place of 8, and the sums $`M_j`$ are shown to be bounded.

#### Not covered

The historical and priority remarks in [README.md](README.md) and [REVIEW.md](REVIEW.md) are not
formal statements. The cases the written review leaves open, such as linear perturbation bounds,
are not addressed.


---

## [results/burr-erdos-perturbed-sequences/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/burr-erdos-perturbed-sequences/README.md)

#### Two questions of Burr and Erdős on perturbed sequences

OpenAI Codex and Cinna Davis · 26 December 2026

Take a sequence of positive integers and form all sums over finite sets of distinct indices. Equal values at different indices can both be used. We include zero as the empty sum. The sequence is **complete** if these sums contain every sufficiently large integer and **subcomplete** if they contain an infinite arithmetic progression of positive step.

Stefan A. Burr and Paul Erdős asked two questions at the end of *Completeness properties of perturbed sequences*, Journal of Number Theory **13** (1981), 446–455, <https://doi.org/10.1016/0022-314X(81)90036-6>. See p. 455 at <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=10>.

#### Can every perturbation fail to produce a progression?

Put $`\varphi=(1+\sqrt5)/2`$. At each index $`n\ge1`$ we may add any integer from 0 through $`\lfloor\beta^n\rfloor`$. For $`0\lt\beta\lt\varphi`$, Theorem 3.6 gives a sequence with $`s_{n+1}/s_n\to\varphi`$ for which every such perturbation fails to be complete. See <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=8>.

Can every such perturbation fail even to be subcomplete? **Yes exactly when $`0\lt\beta\le1`$.**

- For each fixed integer $`B\ge0`$ we construct a sequence of this ratio limit for which every choice of increases from 0 through $`B`$ leaves arbitrarily large missing sums in every residue class of every modulus. This includes the unit bound at $`\beta=1`$.
- For $`1\lt\beta\lt\varphi`$, every sequence of this ratio limit admits a perturbation whose sums contain a whole residue class from its least nonnegative member onward. Even the smaller bounds $`\lfloor n^p\rfloor`$ suffice eventually, for any fixed $`p>1`$. This also gives the progression for bases at or above $`\varphi`$.

For the second part, a greedy choice leaves only $`O(n)`$ missing sums between zero and the total of the first $`n`$ terms. Stop at a large prefix with $`h`$ missing sums. At least one residue class modulo $`h+1`$ is full in that interval. Rounding each later term up to a multiple of $`h+1`$ keeps that same class full as the interval grows.

#### Can every unit perturbation of a subcomplete sequence be incomplete?

**Yes, even with growth slower than $`2^n`$.** Let $`F_n`$ be the Fibonacci numbers starting with $`F_1=F_2=1`$. Take

```math
s_n=3(F_{n+2}-1),\qquad n\ge1.
```

The sequence starts $`3,6,12,21,36,60,\ldots`$. Its sums are exactly the nonnegative multiples of 3. It satisfies $`s_n=o(2^n)`$, yet every independent choice of adding 0 or 1 at each index leaves infinitely many missing integers. A second example allows increases up to $`\lfloor\varphi^n\rfloor`$ with the same conclusion. Both examples have successive ratios tending to $`\varphi`$.

OpenAI Codex developed the constructions and wrote the proof. Separate OpenAI Codex reviews checked the underlying mathematical arguments. The theorems were later [verified in Lean](FORMALIZATION.md). There is no external refereeing.

- Proof and constructions · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/burr-erdos-perturbed-sequences/PROOF.md>
- Source comparison and checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/burr-erdos-perturbed-sequences/REVIEW.md>
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/burr-erdos-subcompleteness-threshold) states them with proof placeholders.



**Proof map**

1. Statements → 2. Gaps at alternating sums → 3. A subcomplete sequence with no complete perturbation → 4. Bounded perturbations can all fail to be subcomplete → 5. Choosing a perturbation when a fixed power suffices

---

## [results/chung-erdos-graham-ulam-decompositions/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/chung-erdos-graham-ulam-decompositions/README.md)

#### Exact maxima for common edge decompositions of graphs

OpenAI Codex and Cinna Davis · 26 December 2026

Take two graphs with the same numbers of vertices and edges. Partition their edges into as few parts as possible so that corresponding parts are isomorphic. Each part may use its own vertex bijection. How many parts can the worst pair require?

Chung, Erdős and Graham also asked what happens if a single list of parts must work for **every** graph with those vertex and edge counts. Both questions appear at the end of their 1984 paper, p. 178, <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=8>.

#### The two answers

Use simple undirected graphs on exactly $`n`$ vertices, allowing isolated vertices. Maximize over the common edge count. For all sufficiently large $`n`$, the maximum for pairs and the maximum for the whole family are respectively

```math
U_2(n)=\left\lfloor\frac{2n-1}{3}\right\rfloor,\qquad
U(n)=\left\lfloor\frac{3n-1-\sqrt{n-1}}{4}\right\rfloor.
```

For each fixed integer $`k\ge3`$ the maximum over sets of $`k`$ graphs equals $`U(n)`$ for all sufficiently large $`n`$, with the threshold allowed to depend on $`k`$. All these maxima are attained with $`n-1`$ edges. The formulas give no uniqueness assertion about the maximizing edge count.

#### Why a third graph changes the answer

Start with a spanning star. Every piece of it is a star. To cut a second graph into stars, we need a set of centers meeting every edge. For instance, when $`n=3a+1`$, take $`a`$ disjoint triangles and an isolated vertex. Each triangle needs two centers. This is the example of Chung, Erdős, Graham, Ulam and Yao (1979), pp. 6–7, <https://mathweb.ucsd.edu/~ronspubs/79_08_graph_decomposition.pdf#page=4>.

For the three-graph construction, put a cycle of length $`n-1`$ and an isolated vertex alongside the spanning star. Now the stars in every part have at most two edges. In a third graph each component with an odd number of edges forces at least one single-edge part. Many isolated edges do this efficiently, but the remaining vertices must still hold enough edges to bring the total to $`n-1`$. Counting how many vertices that takes gives the square root. The parity of the remaining edge count determines the rounding.

Chung, Erdős and Graham used triangles in place of the cycle in their 1981 construction, pp. 14–15, <https://users.renyi.hu/~p_erdos/1981-10.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1981-10.pdf#page=3>. The upper bounds must also handle graphs with many more edges. The proof gives a common list for every edge count and shows that one triple already forces the full family maximum.

#### Proof and scope

- Written proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/chung-erdos-graham-ulam-decompositions/PROOF.md>
- Sources, checks and comparison with the printed estimates · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/chung-erdos-graham-ulam-decompositions/REVIEW.md>

For each fixed $`k\ge3`$ the deficit from $`3n/4`$ grows as $`\sqrt n/4`$. This answers the bounded-error question on p. 24 of the 1981 paper, <https://users.renyi.hu/~p_erdos/1981-10.pdf#page=12>, in the negative.

For the whole family the same deficit agrees with the final bounds on p. 178 of the 1984 paper but differs from the bounded error announced on p. 172, <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=2>. The pair formula differs from the strict lower estimate on p. 178. Section 10 of the proof checks both comparisons directly.

OpenAI Codex developed and wrote the argument. Separate OpenAI Codex reviews checked the underlying mathematics and the sources. This written proof has no formal verification or external refereeing. It leaves small orders and the separate question for a prescribed quadratic edge count untreated.
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/chung-erdos-graham-ulam-decompositions) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. The question and the two maxima → 2. A star and a vertex cover → 3. A preliminary bound for sparse pairs → 4. Finishing the pair bound → 5. Odd components and the extremal triple → 6. Extra edges beyond a spanning star → 7. Two ways to choose common pieces → 8. The remaining linear range → 9. Larger edge counts → 10. Comparison with the printed estimates

---

## [results/cilleruelo-infinite-quasi-sidon/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/cilleruelo-infinite-quasi-sidon/FORMALIZATION.md)

#### Lean formalization: complete

The [theorem of this result](README.md) is formalized and kernel-checked in Lean 4 with Mathlib. The statement is `CillerueloQuasiSidon.Goal`, the restatement of the mission statement `Prove2MeQuasiSumSidon.quadratic_growth`, and the theorem is `CillerueloQuasiSidon.goal_proved : Goal`.

* [Lean entry module](../../lean/Conjectures/CillerueloQuasiSidon.lean), which brings in the complete development through its imports.
* [Folder of the development](../../lean/Conjectures/CillerueloQuasiSidon/).
* [Written proof](README.md), with the parts [roles.md](roles.md), [planes.md](planes.md), [joins.md](joins.md) and [positions.md](positions.md), and the [review notes](REVIEW.md).

#### The statement

The sums of the first $`N`$ terms are defined in [PrefixCount](../../lean/Conjectures/CillerueloQuasiSidon/PrefixCount.lean).

**Lean excerpt**

```lean
def prefixSums (a : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  ((Finset.range N) ×ˢ (Finset.range N)).image fun p => a p.1 + a p.2

def Goal : Prop :=
  ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧
    (∃ C : ℕ, ∀ i, a i ≤ C * (i + 1) ^ 2) ∧
    Tendsto (fun N : ℕ => ((prefixSums a N).card : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 (1 / 2 : ℝ))
```

The final theorem is in [StageCycleData](../../lean/Conjectures/CillerueloQuasiSidon/StageCycleData.lean).

**Lean excerpt**

```lean
theorem goal_proved : Goal := cycleData.goal
```

In words: there is a strictly increasing sequence $`a_0\lt a_1\lt\cdots`$ of positive integers and a natural number $`C`$ with $`a_i\le C(i+1)^2`$ for all $`i`$, such that, writing $`A_N=\{a_i:i\lt N\}`$,

```math
\frac{\lvert A_N+A_N\rvert}{N^2}\longrightarrow\frac12\qquad(N\to\infty).
```

**Indexing.** Lean indices start at $`0`$. The $`N`$-th set of the written proof, with $`N`$ terms, is `Finset.range N`, so `prefixSums a N` is the set of the sums $`a_i+a_j`$ with $`i,j\lt N`$, and the bound $`a_i\le C(i+1)^2`$ is the bound $`a_N=O(N^2)`$ for the term of position $`N=i+1`$ in 1-based counting.

**Axioms and hypotheses.** The theorem takes no hypotheses. The proof uses only `propext`, `Classical.choice` and `Quot.sound`. The lemma `many_primes` supplies the primes needed for the construction without assuming the prime number theorem.

#### Architecture of the development

The files are listed in the order of the argument. Every name below is a declaration of the folder above.

1. **Counting reduction** ([PrefixCount](../../lean/Conjectures/CillerueloQuasiSidon/PrefixCount.lean)). `card_prefixSums_le` gives at most $`\binom{N+1}2`$ sums, and `card_prefixSums_ge` gives at least $`\binom{\lvert S\rvert+1}2-\lvert B\rvert`$ sums when the pair sum is injective on the unordered pairs from a set $`S`$ of indices outside a set $`B`$ of exceptional pairs. `tendsto_of_good_pairs` and its level form `tendsto_of_window` conclude the limit $`1/2`$ from a window condition on the levels, and `growth_of_levels` converts the level sizes into the bound $`a_i\le C(i+1)^2`$. This part does not depend on the construction.

2. **Levels and stages** ([Levels](../../lean/Conjectures/CillerueloQuasiSidon/Levels.lean), [Stages](../../lean/Conjectures/CillerueloQuasiSidon/Stages.lean)). A `LevelFamily` is a family of finite sets $`B_l\subset[\kappa4^l,\kappa4^{l+1})`$ of size comparable to $`2^l`$, with a relation `Good` on which the sum is injective and which fails for at most $`\varepsilon4^l`$ pairs between levels within a fixed window. `goal_of_levels` gives the goal from a `LevelFamily`. A `StageFamily` keeps only the pairs inside one stage or between two consecutive stages, using the residue modulo $`4`$ of the sum (`StageFamily.toLevelFamily`), and `goal_of_stages` gives the goal from a `StageFamily`. This is the passage "All prefixes" of the written proof.

3. **Role-separating code and algebra** ([RolesAlgebra](../../lean/Conjectures/CillerueloQuasiSidon/RolesAlgebra.lean), [RolesRank](../../lean/Conjectures/CillerueloQuasiSidon/RolesRank.lean), [RolesOrbits](../../lean/Conjectures/CillerueloQuasiSidon/RolesOrbits.lean), [RolesFinal](../../lean/Conjectures/CillerueloQuasiSidon/RolesFinal.lean), [WordDecoding](../../lean/Conjectures/CillerueloQuasiSidon/WordDecoding.lean)). The finite coding lemma of [roles.md](roles.md) is `roles_coding_lemma`, with the balancing step `balance` and the assembly `assemble`. The decoding of a pair of words from their sum is in `WordDecoding`.

4. **Planes and simultaneous approximation** ([PlaneProjection](../../lean/Conjectures/CillerueloQuasiSidon/PlaneProjection.lean), [PlaneStage](../../lean/Conjectures/CillerueloQuasiSidon/PlaneStage.lean), [LabelPositions](../../lean/Conjectures/CillerueloQuasiSidon/LabelPositions.lean), [PlaneBoundary](../../lean/Conjectures/CillerueloQuasiSidon/PlaneBoundary.lean)). The simultaneous projections of [planes.md](planes.md) are `simultaneous_projection`, and the decoding of a pair of marks at a change of plane is `plane_boundary_decode`.

5. **Joins and transitions** ([Transition](../../lean/Conjectures/CillerueloQuasiSidon/Transition.lean), [Kloosterman](../../lean/Conjectures/CillerueloQuasiSidon/Kloosterman.lean), [RandomShifts](../../lean/Conjectures/CillerueloQuasiSidon/RandomShifts.lean), [TauChoice](../../lean/Conjectures/CillerueloQuasiSidon/TauChoice.lean), [TransitionTau](../../lean/Conjectures/CillerueloQuasiSidon/TransitionTau.lean), [InsertionSteps](../../lean/Conjectures/CillerueloQuasiSidon/InsertionSteps.lean), [SeparatedPrimes](../../lean/Conjectures/CillerueloQuasiSidon/SeparatedPrimes.lean), [ManyPrimes](../../lean/Conjectures/CillerueloQuasiSidon/ManyPrimes.lean)). The deterministic part of the transition argument of [joins.md](joins.md) is `transition_same_word` and `transition_one_conflict`. The Kloosterman bound is `kloosterman_bound`, the random shifts are `exists_shifts`, the numbers $`\tau`$ are `exists_tau_of_neighbors`, and the choice of steps at an insertion is `exists_insertion_steps` (equidistribution) or `exists_separated_primes` (counting prime divisors). The written proof uses many primes in $`[N,2N]`$ from the prime number theorem, which the pinned Mathlib does not provide. `many_primes` gives them in $`(N,4N]`$ from Chebyshev-type bounds, at the cost of changing only constants.

6. **Positions and radices** ([Packing](../../lean/Conjectures/CillerueloQuasiSidon/Packing.lean), [StageUpper](../../lean/Conjectures/CillerueloQuasiSidon/StageUpper.lean), [CrossDecode](../../lean/Conjectures/CillerueloQuasiSidon/CrossDecode.lean), [CrossInject](../../lean/Conjectures/CillerueloQuasiSidon/CrossInject.lean), [LowerLayout](../../lean/Conjectures/CillerueloQuasiSidon/LowerLayout.lean), [StageMarks](../../lean/Conjectures/CillerueloQuasiSidon/StageMarks.lean), [StageInject](../../lean/Conjectures/CillerueloQuasiSidon/StageInject.lean)). `pack_inj` and `pack_add_digits` formalize the mixed-radix packing of [positions.md](positions.md), `word_sum_decode` and `index_decode` the decoding inside one stage, `cross_decode` and `cross_inj` the decoding and the injectivity of the sum at a change of stage, and `lower_decode` the decoding of the lower positions. A `Stage` is the structure of marks of one stage and `Stage.Crs` the relation of retained pairs between consecutive stages.

7. **Stage chains and insertions** ([StageSeq](../../lean/Conjectures/CillerueloQuasiSidon/StageSeq.lean), [StageInsertion](../../lean/Conjectures/CillerueloQuasiSidon/StageInsertion.lean), [StageInsertionChain](../../lean/Conjectures/CillerueloQuasiSidon/StageInsertionChain.lean), [Approx](../../lean/Conjectures/CillerueloQuasiSidon/Approx.lean)). A `StageSeq` is a chain of stages with the retained pairs of the written proof, and `goal_of_stageSeq` gives the goal from it. `exists_insertion_line_chain` builds an ordinary boundary, an insertion boundary and a chain of line stages. `approx_goal` is the weaker statement with density $`1/2-\delta`$, a different sequence for each $`\delta\gt0`$, used as a check of the assembly.

8. **Consolidation and the mirror layout `swap02`** ([Options](../../lean/Conjectures/CillerueloQuasiSidon/Options.lean), [CompatibleSublists](../../lean/Conjectures/CillerueloQuasiSidon/CompatibleSublists.lean), [ConsolidationLists](../../lean/Conjectures/CillerueloQuasiSidon/ConsolidationLists.lean), [ConsolidationDecode](../../lean/Conjectures/CillerueloQuasiSidon/ConsolidationDecode.lean), [ConsolidationBoundary](../../lean/Conjectures/CillerueloQuasiSidon/ConsolidationBoundary.lean), [ConsolidationRadix](../../lean/Conjectures/CillerueloQuasiSidon/ConsolidationRadix.lean), [StageKeyBoundaryC](../../lean/Conjectures/CillerueloQuasiSidon/StageKeyBoundaryC.lean)). The options position, the compatible sublists (`exists_biclique`, `exists_compatible_sublists`) and the consolidation of three positions into one (`exists_consolidation_lists`, `consolidation_dec`, `exists_consolidation_boundary`) formalize the consolidation step of [positions.md](positions.md). The consolidated position carries a radix incompatible with that of a stage with a fresh label, so the next generation is entered through the exchange of positions $`0`$ and $`2`$, written `swap02` (`Stage.Path0 C e u.swap02 w.swap02` in [StageGenLast](../../lean/Conjectures/CillerueloQuasiSidon/StageGenLast.lean)).

9. **The generation step and its stages** (files with the suffix `Opt` and `StageGen*`). Each generation is a path of stages with an options position from its first stage: `exists_optify_core`, `exists_plane_insertion_opt`, `exists_line_insertion_opt`, `exists_plane_generation_opt`, `exists_leave_path_opt`, `exists_same_path_opt` and `exists_last_path`. The theorem `generation_step` ([StageGenStep](../../lean/Conjectures/CillerueloQuasiSidon/StageGenStep.lean)) assembles them into one step from a state `GenCur` ([StageCycle](../../lean/Conjectures/CillerueloQuasiSidon/StageCycle.lean)) to a next state, with `GenCur.exists_next`.

10. **The cycle of generations** ([StageSchedule](../../lean/Conjectures/CillerueloQuasiSidon/StageSchedule.lean), [StageCycleSched](../../lean/Conjectures/CillerueloQuasiSidon/StageCycleSched.lean)). A `GenerationSchedule` (`goal_of_schedule`) is a statement about one generation at a time, built from composable paths by `GenerationSchedule.ofPaths`. `CycleData` packages a predicate `Valid` on states, a choice of parameters for the step and the proof that the step preserves `Valid`. `CycleData.goal` gives the goal by iterating the step, with `CycleData.schedule` as the schedule.

11. **Parameters of the cycle** ([StageCycleData](../../lean/Conjectures/CillerueloQuasiSidon/StageCycleData.lean), [StageCycleNum](../../lean/Conjectures/CillerueloQuasiSidon/StageCycleNum.lean), [StageBdNumerics](../../lean/Conjectures/CillerueloQuasiSidon/StageBdNumerics.lean)). The sequences of the generation $`e`$ are `epsSeq e = 1 / (16 (e + 1))`, `kk e = 64 (e + 1)` (option steps) and `totalP e = 13 * kk e + 8 * kk (e + 1)` (primes used). The state of generation $`e`$ satisfies `GenCur.Valid e`. The definition `cycleData : CycleData (1000000000 : ℝ) 0` has `start := exists_start`, `free` from `GenCur.exists_free` and `next` from `GenCur.valid_next`. The theorem `goal_proved` is `cycleData.goal`.

#### Corrections found by the formalization

Making the intermediate statements precise in Lean showed two internal parameter inconsistencies between the formal interface of successive steps, which are not in the written proof and were repaired in the Lean statements:

* **Two size conditions on the labels that could not hold together.** In the interface of one generation, the conditions on the label positions, the plane and the number of labels (`ha'`, `hDD`, `hKS` and the bound `hK₃S`) together forced $`46L\le32L`$, so the interface was unsatisfiable. The condition `hK₃S` was relaxed to $`K_3n_3\le11(K'S)`$ in `GenFree` and in the generation, leave and same-path stages ([StageGenFree](../../lean/Conjectures/CillerueloQuasiSidon/StageGenFree.lean), [StageLeavePathOpt](../../lean/Conjectures/CillerueloQuasiSidon/StageLeavePathOpt.lean), [StageSamePathOpt](../../lean/Conjectures/CillerueloQuasiSidon/StageSamePathOpt.lean)). Only the proof of the bound `hVB` in `StageLeavePathOpt` used it, and it was rewritten.
* **The size of the next plane.** The condition of the consolidation on the plane prime of the next generation depends on the number of option steps of that generation, so `generation_step` could not give only $`P\lt P'`$. It now gives $`\max(P,B_d)\lt P'`$ for an extra free parameter `Bd` (`GenFree.Bd`, with `f.Bd < c'.P` in `GenCur.IsNext`), with `bd_numerics` as the numerical lemma.

Neither repair changes the written theorem or the claim of the written proof. They change only the parameters passed between the formal steps.

#### Scope and limits

* The Lean development formalizes the theorem stated in [README.md](README.md) exactly as written above, in the form `Goal`. It does not formalize any statement beyond it.
* The written proof itself has had no independent human review. The Lean statement `Goal` was reviewed adversarially by an automated agent, which checked that it states the intended theorem (strict monotonicity, positivity, the quadratic bound with a natural-number constant for every $`i`$, and the limit of the ratio with the correct definition of the sums). This is not independent human review of either the statement or the proof. The kernel check removes the need to trust the written proof for the correctness of the theorem, not the need to read the statement.

#### How to check

From the repository root, `scripts/verify_lean.sh` rebuilds the package, audits the project axioms and replays the kernel. To check the final declaration separately, run the following commands from the repository root.

```bash
cd lean
lake build Conjectures.CillerueloQuasiSidon
printf '%s\n' 'import Conjectures.CillerueloQuasiSidon' '#print axioms CillerueloQuasiSidon.goal_proved' | lake env lean --stdin
```

The output should list only `propext`, `Classical.choice` and `Quot.sound`. The [Lean status table](../../docs/lean-status.md) summarizes coverage.


---

## [results/conway-croft-erdos-guy-angle-distribution/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/conway-croft-erdos-guy-angle-distribution/FORMALIZATION.md)

#### Lean formalization

The results of [PROOF.md](PROOF.md), and the two counterexamples to Theorem 6 as printed that are described in [REVIEW.md](REVIEW.md), are proved in Lean. The main file is [ConwayCroftAngles.lean](../../lean/Conjectures/ConwayCroftAngles.lean), with namespace `ConwayCroftAngles`.

#### Model

A point set is a finite subset of the Euclidean plane, `EuclideanSpace ℝ (Fin 2)`, with no three distinct points collinear (`noThreeCollinear`). Angles are Mathlib's unoriented angles in radians. `angleCount P p` is the number of ordered triples of distinct points whose angle at the middle point satisfies `p`, divided by two, so each vertex and unordered pair counts once. `IsLimitOfMinima p L` says that for every $`n\ge3`$ the least count over $`n`$ points is attained, and that this minimum divided by $`3\binom n3`$ tends to $`L`$.

`F α` and `G α` are these limits for angles strictly greater than $`\alpha`$ and strictly less than $`\alpha`$. `isLimitOfMinima_limFrac` proves that the limit exists for every predicate, and `limit_unique` that any number satisfying `IsLimitOfMinima` equals it.

The definitions and the statement `two_orders` agree with the formalization goal `Prove2MePlanarAngleTails.two_orders`, which follows from `ConwayCroftAngles.two_orders` by `exact`.

#### Statements

In the first three rows $`0\lt\varepsilon\lt\pi/3`$, $`k=\lceil\pi/\varepsilon\rceil`$, $`s=k-1`$ and $`M=2^k`$.

| Lean theorem | Statement |
|---|---|
| `explicit_bounds` | $`1/(3\binom M2)\le F(\pi-\varepsilon)\le\frac{16}{3}4^{-k}`$ and $`\frac1{2k}+\frac k6\sin^2\frac{\pi}{2k}\le G(\varepsilon)\le\frac1s-\frac1{3s^2}`$ |
| `two_sided` | $`\frac16 4^{-\pi/\varepsilon}\le F(\pi-\varepsilon)\le\frac{16}{3}4^{-\pi/\varepsilon}`$ and $`\varepsilon/(2\pi)\le G(\varepsilon)\le3\varepsilon/(2\pi)`$ |
| `two_orders` | the limits exist for every $`\alpha`$ in $`(0,\pi)`$, and common positive constants give both orders |
| `log_F_limit` | $`\varepsilon\log F(\pi-\varepsilon)\to-\pi\log4`$ as $`\varepsilon\downarrow0`$ |
| `G_constants` | for every $`\delta\gt0`$, $`\frac12+\frac{\pi^2}{24}-\delta\le\pi G(\varepsilon)/\varepsilon\le1+\delta`$ for all small enough $`\varepsilon\gt0`$ |
| `theorem6_points` | for every integer $`h\ge2`$ there are $`2^{2h}`$ points with no three collinear and no angle above $`\pi-1/h`$ |
| `theorem6_limit` | for every integer $`h\ge2`$, $`F(\pi-1/h)\le1/(3\cdot16^h)\lt2/8^h`$ |

**Lean excerpt**

```lean
theorem two_orders :
    ∃ F G : ℝ → ℝ,
      (∀ α : ℝ, 0 < α → α < Real.pi →
        IsLimitOfMinima (fun θ => α < θ) (F α) ∧
        IsLimitOfMinima (fun θ => θ < α) (G α)) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ ε : ℝ, 0 < ε → ε < Real.pi / 3 →
          c * Real.rpow 4 (-(Real.pi / ε)) ≤ F (Real.pi - ε) ∧
          F (Real.pi - ε) ≤ C * Real.rpow 4 (-(Real.pi / ε)) ∧
          c * ε ≤ G ε ∧ G ε ≤ C * ε
```

#### Files

| File | Contents |
|---|---|
| [Basic.lean](../../lean/Conjectures/ConwayCroftAngles/Basic.lean) | definitions, transfer to $`\mathbb C`$, sampling and existence of the limits |
| [Covering.lean](../../lean/Conjectures/ConwayCroftAngles/Covering.lean) | de Caen's covering bound for triples (`deCaen`), proved here |
| [LargeAngles.lean](../../lean/Conjectures/ConwayCroftAngles/LargeAngles.lean) | binary labelling and the translation construction |
| [SmallAngles.lean](../../lean/Conjectures/ConwayCroftAngles/SmallAngles.lean) | projection ranks, a discrete Wirtinger inequality and the circle construction |

The small-angle lower bound groups the rays at a point into $`2k`$ sectors of width $`\pi/k`$. This is the same count as the incoming and outgoing edges in the $`k`$ direction classes of the written proof.

#### Further remarks of the written pages

| Lean lemma | Statement |
|---|---|
| `F_lower_exceeds`, `F_recurrence_bound` | the lower bound for $`F`$ exceeds $`\frac23 4^{-k}`$, and hence the recurrence bound $`\frac8{27}4^{-k}`$ |
| `G_two_thirds` | $`G(\varepsilon)\ge 2/(3k)`$ |
| `G_sector`, `G_polygon` | the sector bound $`G(\varepsilon)\ge1/\lceil 2\pi/\varepsilon\rceil`$ and the polygon bound $`G(\varepsilon)\le 2\varepsilon/\pi`$, for $`0\lt\varepsilon\lt\pi/3`$ |
| `G_liminf_limsup` | the $`\liminf`$ and $`\limsup`$ form of the bounds on $`\pi G(\varepsilon)/\varepsilon`$ |
| `log_error_bounded` | $`\log F(\pi-\varepsilon)+(\pi/\varepsilon)\log4`$ stays bounded |
| `large_count_bound` | de Caen's bound for the large-angle count of one point set |
| `thin_triangle` | in the triangle $`(0,0),(a,a^2),(1,0)`$ the middle angle tends to $`\pi`$ |
| `repeated_cloud` | the fraction of triples with a repeated cloud tends to $`3/q-2/q^2`$ |

#### Not covered

The cited forcing theorem of Erdős and Szekeres at $`2^h`$ points, the steps of the recurrence $`b_j`$, Theorem 7(i) and the remarks about the literature and priority are not formalized. The estimates for arc counts are proved as upper bounds, which is what the construction uses. The optimal constants are not determined, as in the written proof.


---

## [results/conway-croft-erdos-guy-angle-distribution/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/conway-croft-erdos-guy-angle-distribution/README.md)

#### Small and nearly straight angles in planar point sets

OpenAI Codex and Cinna Davis · 26 December 2026

Among the angles formed by a large planar point set, what fraction must be smaller than $`\varepsilon`$? What fraction must lie within $`\varepsilon`$ of a straight angle?

Take $`n`$ distinct points with no three collinear. Count all $`3\binom n3`$ angles of their triangles, with multiplicity. Minimize the fraction strictly above $`\alpha`$ and the fraction strictly below $`\alpha`$ separately. Let $`F(\alpha)`$ and $`G(\alpha)`$ be the respective limits as $`n\to\infty`$ at fixed $`\alpha`$, in radians.

As $`\varepsilon\downarrow0`$, we prove

```math
F(\pi-\varepsilon)=\Theta(4^{-\pi/\varepsilon}),
\qquad
G(\varepsilon)=\Theta(\varepsilon).
```

This answers §9(iii) of J. H. Conway, H. T. Croft, P. Erdős and M. J. T. Guy, *On the distribution of values of angles determined by coplanar points*, Journal of the London Mathematical Society (2) **19** (1979), 137–143, <https://doi.org/10.1112/jlms/s2-19.1.137>. See the question on p. 143 at <https://users.renyi.hu/~p_erdos/1979-13.pdf#page=7> and the definitions on p. 137 at <https://users.renyi.hu/~p_erdos/1979-13.pdf#page=1>.

For $`0\lt\varepsilon\lt\pi/3`$, set $`k=\lceil\pi/\varepsilon\rceil`$, $`s=k-1`$ and $`M=2^k`$. The bounds are

```math
\frac1{3\binom M2}\le F(\pi-\varepsilon)\le\frac{16}{3}\,4^{-k},
\qquad
\frac1{2k}+\frac{k}{6}\sin^2\!\left(\frac{\pi}{2k}\right)
\le G(\varepsilon)\le\frac1s-\frac1{3s^2}.
```

The factor of four comes from doubling a set. Start with many points on a shallow parabola so that their secants all point nearly in one direction. Adjoin a distant translated copy in a new direction. The two copies together have twice as many nearly straight angles and about eight times as many angles in total. Repeat with well-separated directions. This adapts the construction of Erdős and Füredi, also described by Lim and McCann. For the reverse bound we apply de Caen's covering inequality to triples containing a nearly straight angle.

For small angles, rotating a line through a point relates the count to changes in the point's rank in a projection. Short arcs around the vertices of a regular polygon give the upper bound. The estimates leave the optimal constants undetermined.

In radians, the construction contradicts Theorem 6 as printed on p. 142, <https://users.renyi.hu/~p_erdos/1979-13.pdf#page=6>. The review gives a counterexample for every $`\varepsilon=1/h`$ with integer $`h\ge2`$.

OpenAI Codex developed the density argument and wrote the proof. A separate OpenAI Codex review checked the underlying estimates. The theorems are [proved in Lean](FORMALIZATION.md). There has been no external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-croft-erdos-guy-angle-distribution/PROOF.md>
- Mathematical review and prior work · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-croft-erdos-guy-angle-distribution/REVIEW.md>
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/planar-angle-tails) is a statement with a proof placeholder.



**Proof map**

The two minima → Nearly straight angles from a sequence of translations → How many triples must have a large angle? → Small angles and ranks of projections → Short arcs on a circle → Passage to the two orders

---

## [results/csaki-erdos-revesz-excursion-coverage/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/csaki-erdos-revesz-excursion-coverage/README.md)

#### When do the longest excursions cover a prescribed fraction of a random walk?

OpenAI Codex and Cinna Davis · 26 December 2026

Cut a simple symmetric random walk at every return to zero. At time $`n`$ keep the last piece up to $`n`$, even if the walk has yet to return. Take the $`f(n)`$ longest pieces and call the number of steps left over $`R_{f(n)}(n)`$.

For a fixed $`0<x<1`$, which counts guarantee $`R_{f(n)}(n)\le xn`$ for all sufficiently large $`n`$, almost surely? Csáki, Erdős and Révész ask this in Question 1 on p. 367 of *On the Length of the Longest Excursion* (1985), <https://users.renyi.hu/~p_erdos/1985-19.pdf#page=3>.

#### What happens at equality?

Hu and Shi computed the Brownian exponential rate $`I(x)`$ and the exact Brownian limsup at constant multiples of $`\log\log t`$ in *Shortest excursion lengths* (1999), <https://www.numdam.org/article/AIHPB_1999__35_1_103_0.pdf#page=14> and <https://www.numdam.org/article/AIHPB_1999__35_1_103_0.pdf#page=15>. At multiplier $`1/I(x)`$ the limsup of the uncovered fraction is exactly $`x`$. Does the walk still exceed $`x`$ infinitely often?

Yes. More precisely, for all sufficiently large $`n`$ set

```math
f(n)=\left\lfloor
\frac{\log\log n+b\log\log\log n}{I(x)}
\right\rfloor .
```

Almost surely, **eventual coverage holds exactly for $`b>3/2`$**. At $`b=3/2`$, as at $`b=0`$, the uncovered fraction strictly exceeds $`x`$ infinitely often.

#### The test for any deterministic count

For each integer $`k\ge1`$ count the distinct values of $`\lfloor k\log n\rfloor`$ at positive integers $`n`$ with $`f(n)=k`$. Let that number be $`N_k`$, allowing infinity. The rate is given by

```math
B(s)=\int_1^\infty(e^{s/v^2}-1)\,dv,\qquad
e^{-I(x)}=\min_{\substack{s>0\\ B(s)<1}}
\frac{\displaystyle\int_0^1\exp\!\left(-\frac{sx}{(1-x)u^2}\right)du}{1-B(s)} .
```

For each prescribed sequence of nonnegative integer counts, eventual coverage holds almost surely if and only if the counts are eventually positive and

```math
\sum_{k\ge1} N_k\,\frac{e^{-kI(x)}}{\sqrt k}<\infty .
```

If either condition fails, strict failures occur infinitely often almost surely. The count can rise and fall without restriction. Ties retain their multiplicities and missing lengths count as zero. For $`x\ge1`$ the inequality always holds.

At rank $`k`$, the failure probability at a single large time is comparable to $`e^{-kI(x)}/\sqrt k`$ in the range needed for the test. A unit interval of log time contains $`k`$ cells of width $`1/k`$. If the count stays at $`k`$ throughout that interval, it can occupy all of them. A single visit occupies just one. The proof bounds joint failures across cells, even when the ranks differ.

#### Proof and sources

- Written proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/csaki-erdos-revesz-excursion-coverage/PROOF.md>
- Source comparisons, prior implications and checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/csaki-erdos-revesz-excursion-coverage/REVIEW.md>

Question 2 asks when the covered fraction tends to one. Let $`b_j`$ be the minimum count on $`j\le\log n<j+1`$. The answer is convergence of $`\sum_{j\ge0}e^{-c b_j}`$ for every $`c>0`$. This consequence also follows from earlier results of Hu and Shi and the approximation of Csáki and Hu, <https://www.emis.de/ft/41600#page=3>. The review gives that deduction.

OpenAI Codex developed and wrote the proof. Separate OpenAI Codex reviews checked the underlying argument and the source comparisons. The written proof has no formal verification or external refereeing.

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/csaki-erdos-revesz-excursion-coverage) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. The coverage test → 2. The Brownian ratios and the rate → 3. The probability at one time → 4. Passing to the walk → 5. Which times count? → 6. Failures at two times → 7. Divergence and strict failure → 8. Monotone counts and the second-order threshold → 9. Convergence of the covered fraction

---

## [results/erdos-167-fan-gain/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-167-fan-gain/README.md)

#### The fan-gain criterion for triangle covers

OpenAI Codex and Cinna Davis

Vamshi Jandhyala asked whether one can always choose a maximum triangle packing and a vertex set $T$ for which the gain in his equation (2) reaches $|D|$. See Section 7, page 16 of https://hexagonmath.org/pdf/2612.03499v1#page=16 .

For every graph with an independent set meeting every triangle, the numerical inequality already follows from [Puleo’s reduction](https://arxiv.org/pdf/1308.2211v3#page=10). The [short induction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/SOURCES.md#the-numerical-inequality-follows-from-earlier-work) places no bound on the lists. Here we ask which packings can achieve the prescribed gain.

**The answer is no for unrestricted lists.** There are graphs with an independent set meeting every triangle in which every maximum packing and every permitted $T$ give

```math
 \sum_{x\in T}d_x-|E(B[T])| < |D|.
```

Even the largest ratio of this gain to $|D|$ can tend to zero. The independent set meeting every triangle can be made unique. The particular covers produced from these choices cost more than twice the packing number, even when their cost is counted exactly.

The construction starts with copies of a triangle-free graph of small independence ratio. Connecting edges contribute to $D$ in every maximum packing. A path of consecutive color pairs at each center forces its fan closure to contain all the incident colors of one type. This puts nearly every edge inside a copy into the conflict graph $B$. A set large enough to collect the required degree sum then pays too much for its internal conflicts.

Every example has a triangle cover as small as the packing itself. The obstruction concerns the method. [Tuza’s conjecture for arbitrary graphs](https://www.erdosproblems.com/167) remains open.

**Six colors suffice.** Fix the base edges of any maximum packing. Suppose that at each vertex outside the independent set, either its list has size at most six or at most five of the fixed edges there have at least two common list colors at their ends. There is a recoloring on exactly those edges with enough gain. The proof builds on the [five-list argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/five.md) and the [six-list count](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/six.md). The [extension](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/degree-five.md) gives the alternative at five incident edges.

**The first possible failure is between 7 and 46 colors per list.** The [bounded construction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/forty-eight.md) first gave 48. A [pairing argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/forty-six.md) brings that number down to 46. No maximum packing in these examples permits sufficient gain, even though the maximum packing size equals the minimum cover size.

The [review of the extensions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/EXTENSION-REVIEW.md) describes the comparison with earlier work, the endpoint counts and the new bound for random pairings.

OpenAI Codex developed the construction and the ratio estimate. An independent Codex reviewer checked both and suggested the observations about the unique independent set and the exact cost. Those observations were cross-checked in the addendum. The proofs are written arguments. No external refereeing or Lean verification is claimed.

#### Proof and checks

* [Five-list review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/FIVE-REVIEW.md) and [six-list and 48-color review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/SIX-REVIEW.md)
* [Construction and gain bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/fan.md)
* [Vanishing ratio](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/fan-ratio.md)
* [Unique independent transversal and exact cover cost](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/fan-addendum.md)
* [Source interpretation, prior work and search limits](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/SOURCES.md)
* [Small-case predictions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/CHECKS.md) and [Python verifier](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/check_fan.py)

**Lean status:** none. The written proofs have separate formalization goals. Each theorem is a statement with a proof placeholder.

[jandhyala-bounded](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/jandhyala-bounded) · [jandhyala-six-lists](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/jandhyala-six-lists)



---

## [results/erdos-177-discrepancy/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-177-discrepancy/FORMALIZATION.md)

#### Lean formalization: the necessity half of the entropy threshold

This is a **partial** formalization of the [entropy threshold](ENTROPY.md). It covers necessity:
positive entropy forces the reciprocal squares of the envelope to be summable. It also covers the
singularity of the spectral measures in the divergent case. The converse, that a convergent series
gives positive entropy, is not formalized. The written converse relies on an unpublished preprint.
Also not formalized: the statement that monotonicity is unnecessary in the convergent case,
inequality (1) and the limit (3) in their written form, and the finite estimates, fixed-step
and orthogonality theorems of this package.

The square-root endpoint of [Erdős problem 177](https://www.erdosproblems.com/177) stays open.

Source: [`Erdos177EntropyNecessity.lean`](../../lean/Conjectures/Erdos177EntropyNecessity.lean).

#### Definitions

- A sign is a Boolean, read as $`+1`$ or $`-1`$. The envelope is a function `g : ℕ → ℝ`; only its
  values at positive integers matter.
- `Admissible C g x` says that the two-sided sequence `x` satisfies the bound $`Cg(d)`$ on every
  progression with start in $`\mathbb Z`$, length $`m\ge1`$ and difference $`d\ge1`$.
- `factors C g N` is the set of words read at positions $`0,\ldots,N-1`$ of admissible sequences.
  The admissible sequences are closed under shifts, so these are the words of length $`N`$ that
  occur anywhere in them. Its cardinality is $`p_C(N)`$.
- `internalWords C g N` is the set of words of length $`N`$ that satisfy the bound on every
  progression inside the word. No extension to an infinite sequence is assumed.
- `IsSpectralMeasure ν μ` says that $`\mu`$ on the circle $`\mathbb R/\mathbb Z`$ has
  $`\int e(nt)\,d\mu(t)=\mathbb E_\nu X_0X_n`$ for every integer $`n`$.

#### Theorems

All declarations are in the namespace `Erdos177EntropyNecessity`. Every theorem below except
`entropy_limit_exists` and `exists_isSpectralMeasure` assumes that `g` is positive and
nondecreasing on the positive integers. No sign condition is put
on `C`.

**Lean excerpt**

```lean
theorem summable_of_positive_entropy (g : ℕ → ℝ) (hg : ∀ d, 1 ≤ d → 0 < g d)
    (hmono : MonotoneOn g (Set.Ici 1))
    (hpos : ∃ C H : ℝ, 0 < H ∧
      Tendsto (fun N : ℕ => Real.log (factors C g N).card / N) atTop (𝓝 H)) :
    Summable fun d : ℕ => 1 / g (d + 1) ^ 2
```

- `entropy_limit_exists`: for every `C` and `g` the sequence $`N^{-1}\log p_C(N)`$ converges.
- `entropy_zero_of_not_summable`: if $`\sum_{d\ge1}g(d)^{-2}`$ diverges then the limit is zero for
  every `C`.
- `card_internalWords_lt_exp`: in the divergent case, for every `C` and every $`h\gt0`$ the number
  of internally admissible words of length $`N`$ is less than $`e^{hN}`$ for all large $`N`$.
- `spectralMeasure_mutuallySingular`: in the divergent case, if a shift-invariant probability law
  is concentrated on admissible sequences then every finite spectral measure of it is mutually
  singular with Lebesgue measure.
- `exists_isSpectralMeasure`: every shift-invariant probability law on sign sequences has a
  spectral measure, and it is a probability measure.
- `innov_eq_zero`: in the divergent case, under a shift-invariant law with the second-moment bounds,
  the coordinate at time zero lies in the closed linear span in $`L^2`$ of the earlier coordinates.

No example is known here of a divergent `g` and a constant `C` with an admissible sequence, so
`spectralMeasure_mutuallySingular` may apply to no law. For $`g(d)=\sqrt d`$ such a sequence
would attain the Erdős 177 endpoint. `exists_isSpectralMeasure` only shows that the
spectral-measure hypothesis can be met. The formalization also constructs no `g` and `C` with
positive entropy.

#### How the proof differs from the written one

The singularity argument follows the written one, using the overlaps and Fourier coefficients
of the arcs around reduced fractions. The arc bound and the word count are proved differently.

- The arc bound uses a lower bound for the Dirichlet kernel on each arc. This gives the bound
  $`576C^2g(d)^2u^2`$ for arcs of radius $`u/d`$ with $`u\le1/12`$, and needs neither the Cesàro
  average nor Fatou's lemma.
- Words are counted without Shannon entropy or martingales. In the divergent case the limit law is
  linearly deterministic, so finitely many past signs predict the present sign with arbitrarily
  small error probability. A word with few prediction errors is determined by its first letters and
  the set of error positions, and there are few such sets.

The mean of $`\varphi(d)/d`$ is bounded below rather than evaluated. Only a positive lower bound is
needed.

#### Checks

The module was built with the repository's pinned Lean toolchain and Mathlib. The axioms of the
theorems listed above are `propext`, `Classical.choice` and `Quot.sound`. There is no independent
review of this formalization.


---

## [results/erdos-450-divisor-windows/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-450-divisor-windows/README.md)

#### How dense can a translated divisor window be?

**Erdős 450 · Quantitative partial result · Written proof**

OpenAI Codex and Cinna Davis, 24 November 2026

Mark each positive integer with a divisor strictly between $`n`$ and $`2n`$. How much can the number of marks in a window increase if we move the window arbitrarily far from the origin? Once both $`n`$ and the ratio of the window length to $`n`$ are large, the increase is bounded by an absolute factor.

For positive integers $`n,y`$, let $`D_n(y)`$ be the largest number of marks in $`(x,x+y)`$, over all nonnegative integer starts $`x`$, divided by $`y`$. There are $`y-1`$ available integers. Put

```math
H=\min(n,y/n),\qquad \delta=1-\frac{1+\log\log 2}{\log 2}.
```

For all sufficiently large $`H`$, with absolute comparison constants,

```math
D_n(y)\asymp \frac{1}{(\log H)^\delta(\log\log H)^{3/2}}.
```

The upper bound holds even in $`(x,x+y]`$ for real $`x\ge0`$. The lower bound already holds at $`x=0`$. For example, when $`y=n^2`$ the scale is $`H=n`$, and increasing the length further leaves the order unchanged.

Let $`Y_\epsilon(n)`$ be the least positive integer from which **every** integer length satisfies $`D_n(y)\le\epsilon`$, with value infinity if no such threshold exists. For every sufficiently small positive $`\epsilon`$ and all sufficiently large $`n`$ depending on it,

```math
\log\!\left(\frac{Y_\epsilon(n)}{n}\right)
 \asymp \epsilon^{-1/\delta}\bigl(\log(1/\epsilon)\bigr)^{-3/(2\delta)}.
```

The constants here are also absolute. This determines the order of the logarithm. It gives neither a leading constant nor a uniform estimate as the tolerance approaches the period density with vanishing relative gap.

[Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-450-divisor-windows/UNIFORM-WINDOW-ORDER.md) · [Source comparison and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-450-divisor-windows/REVIEW.md)

#### Where the estimate comes from

Kevin Ford obtained the order at the origin. His short-interval theorem requires a lower bound on the length in terms of the far endpoint. OpenAI Codex developed the proof in this collection by stopping at the first prime whose full power pushes the accumulated small-prime part past a cutoff. This leaves enough room to sieve both factors of a marked integer, independently of the starting point.

- Ford, Corollary 2 and Theorem 2, printed p. 372, <https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n2-p01.pdf#page=6>
- Written proof, including both estimates, <https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/erdos-450/UNIFORM-WINDOW-ORDER.md>
- Original record, <https://github.com/1337isnot1337/solved-conjectures/issues/464>

#### Which question this answers

Erdős and Graham asked about the necessary length, leaving the starting-point quantifier implicit. Erdős later asked about a translate of length proportional to $`n`$. The separate question on intervals contained in $`(n^2,n^3)`$ requires a different lower bound.

- Erdős and Graham, 1980, p. 89, <https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=85>
- Erdős, 1982, pp. 70–71, <https://old.renyi.hu/~p_erdos/1982-32.pdf#page=21>
- Current problem statement, <https://www.erdosproblems.com/450>

Colin Snyder had already proved linear order in $`n`$ for fixed tolerance. His report also states the period-density criterion for a finite threshold. The November theorem quantifies the dependence on tolerance by controlling the worst translate at each length. Plasma AI treated the half-open periodic reduction in October. Open Math Agents recorded an exact finite rule for open integer windows on 27 November. Adam Henriksson's December preprint gives the same large-scale order and an explicit range of varying tolerances. The 16 December draft by mrigankswork extends the logarithmic estimate to every fixed positive relative margin above the period density.

- Snyder, <https://www.erdosproblems.com/forum/thread/450/proof-claims#proof-claim-35> and <https://www.starfleetmath.com/solutions/84485327-f75e-4876-a9de-651a67efe31a>
- Plasma AI, <https://erdosproblems.ai/wiki/research/divisor_interval_window_thresholds>
- Open Math Agents, <https://github.com/lefttosolve2/open-math-agents/pull/9481>
- Henriksson, Theorems 1 and 2, <https://github.com/adkn-ox/erdos-number-theory-preprints/blob/47a81628bd5b3e09309c3fa13199d28c908edf21/erdos-450/Erdos-450-divisor-windows.pdf#page=1>
- mrigankswork, Theorem B on T3, <https://github.com/mrigankswork/erdos-450-divisor-windows/blob/9417bb6149711d6f189ef5883a974e6443716334/paper/erdos-450.pdf#page=14>

A second project agent reviewed the written analytical argument. No Lean verification of these two estimates is claimed.
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-450-divisor-windows) is a statement with a proof placeholder. The result has a written proof only.



---

## [results/erdos-503-isosceles/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-503-isosceles/README.md)

#### Isosceles sets in dimensions 26, 34 and 42

An isosceles set has at least two equal distances in every triple of distinct points. Its triples can be equilateral. Write $`I(d)`$ for the largest size of such a set in Euclidean $d$-space. We obtain three exact values.

```math
I(26)=352,\qquad I(34)=596,\qquad I(42)=904.
```

[Paul Erdős, III.1, p. 244](https://combinatorica.hu/~p_erdos/1961-22.pdf#page=24) asked how many points force a scalene triple. In that convention the answers are 353, 597 and 905. The maximum in general dimension remains open in [Erdős 503](https://www.erdosproblems.com/503).

#### Construction and upper bound

Take the midpoints of the edges of a regular simplex and add its center. The midpoints alone have just two distances. In any triple containing the center the two distances from it agree. This gives $`B+1`$ points, where $`B=d(d+1)/2`$.

For the upper bound we use [Yi’s reduction](https://arxiv.org/abs/2611.05421v2) to sets with just two distances. In these dimensions the remaining case has squared distances 4 and 6 after rescaling. An arithmetic argument gives the following bound in infinitely many dimensions.

**Two-distance bound.** Let $`d=8s+2`$ for a positive integer $s$. Suppose $`0<a<b`$ are integers and $`ab\equiv2\pmod4`$. If every squared distance between distinct points of a set in $`\mathbb R^d`$ belongs to $`\{2a,2b\}`$, the set has at most $`B+1`$ points. No common sphere is required.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-503-isosceles/PROOF.md) uses a congruence modulo four to control relations between the points. In dimensions 26, 34 and 42 it leaves two possibilities, $B$ and $`B+1`$, for the maximum in the two-distance problem [Erdős 502](https://www.erdosproblems.com/502). Adding the center for problem 503 avoids the need to distinguish them.

#### Sources and verification

OpenAI Codex developed the proof for Cinna Davis. Separate Codex reviewers checked the argument, the generalized distance hypothesis and the numerical consequences. The [review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-503-isosceles/REVIEW.md) records the inputs and limits of the prior-work search.

[Kevin Russell](https://github.com/techno-optimist/erdos-frontier-atlas/pull/229) had already obtained the odd-dimensional results in our earlier draft. The [correction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-503-odd/README.md) explains how the two formulations agree after scaling.

**Lean status:** none. The [Prove2Me statements](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-503-isosceles) give formalization goals. Both theorems have written proofs only.


**Proof map**

The space of quadratic relations → A rank observation → When the symplectic matrix is outside D → When the symplectic matrix belongs to D → Three isosceles maxima

---

## [results/erdos-628-antiprismatic/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-628-antiprismatic/README.md)

#### Erdős–Lovász Tihany splits in claw-free graphs

OpenAI Codex and Cinna Davis · 26 December 2026

**Theorem.** Let $`G`$ be a finite simple claw-free graph with $`k=\chi(G)>\omega(G)`$.

* For every pair of integers $`2\le s\le t`$ with $`s+t=k+1`$, there is a partition $`V(G)=S\mathbin{\dot\cup}T`$ with $`\chi(G[S])\ge s`$ and $`\chi(G[T])\ge t`$.
* For each integer $`2\le r\le\omega(G)`$ there is a clique $`L`$ of order $`r`$ with $`\chi(G-L)\ge k-r+1`$.

The proof first finds an edge whose two ends can be deleted at a cost of at most one colour. It uses the result for fuzzy antiprismatic graphs at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/THICKENINGS.md>. The claw-free reduction is at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/CLAW-FREE.md> and the deduction of both conclusions is at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/SIZES.md>.

The unrestricted partition question remains open. Two earlier papers announce double-critical results that would imply both claw-free conclusions. We make no priority claim. For the statements, proof dependencies and limits of verification see <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/CLAW-REVIEW.md>.

#### Ordinary antiprismatic graphs

**Theorem.** Let $`G`$ be a finite simple graph whose complement is prismatic, meaning that every vertex outside a triangle has exactly one neighbour on it. For every pair of integers $`s,t\ge2`$ with
```math
\omega(G)\lt \chi(G)=s+t-1,
```
there is a partition $`V(G)=S\cup T`$ with $`\chi(G[S])\ge s`$ and $`\chi(G[T])\ge t`$.

This proves the ordinary antiprismatic case of **Erdős problem 628**. The general problem remains open. See <https://www.erdosproblems.com/628> and Erdős, Problem 2, p. 361, <https://www.renyi.hu/~p_erdos/1968-15.pdf#page=1>.

Peng and Wu proved the non-orientable case for $`\min(s,t)\ge4`$ and identified the remaining orders two and three in Section 9 of <https://doi.org/10.5281/zenodo.25025160>. The theorem covers those orders and all prescribed pairs in the orientable case.

#### How the ordinary antiprismatic proof works

In a minimal counterexample, deleting the endpoints of **any** edge must lower the chromatic number by two, even when the smaller prescribed side requires more than two colours. Six edges between two triads then force at least four disjoint triads to survive every such deletion. This excludes the small transversals in the structure theorems. In the remaining ordered decomposition, counting common neighbours across each pair of consecutive triads gives incompatible bounds on the total number of vertices between them.

The proof is at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/PROOF.md>.

#### Two earlier extensions

**Clique blowups.** Replace each base vertex by a clique of arbitrary positive size, joining two cliques completely exactly when their base vertices are adjacent. The reduction to double criticality holds for all such blowups of antiprismatic graphs. If the independent triples of the base are pairwise vertex-disjoint, we prove all prescribed splits. The proof includes examples outside the ordinary antiprismatic and quasi-line classes. See <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/WEIGHTED.md>.

**Packing independent triples.** For a claw-free graph of independence number at most three and the stated chromatic gap, assume $`s\le t`$. A set of five vertices meeting every independent triple suffices when $`s=3`$, and seven suffice when $`s=4`$. See the general packing bound at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/PACKING.md>.

#### The Schläfli graph with arbitrary multiplicities

Replace each vertex of the Schläfli graph of degree 16 by a clique of any size, including zero. Join two cliques completely when their labels are adjacent and leave them anticomplete otherwise. For the resulting graph $`G`$ we prove

```math
                    \chi(G)=\lceil \chi_f(G)\rceil .
```

The [rounding proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/ROUNDING.md) works for every nonnegative integral demand. It also gives integer decomposition of the stable set polytope. The proof derives eight types of maximal dual vertices by hand and uses the possible sums on individual lines. Earlier computations at ZIB had already enumerated the facets.

If $`2\le s\le t`$ and $`\omega(G)\lt\chi(G)=s+t-1`$, there is a clique of size $`s`$ whose deletion leaves chromatic number at least $`t`$. The [proof of the prescribed splits](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/SPLITS.md) answers the arbitrary-weight case $`s=2`$ in [Peng and Wu’s closing discussion](https://doi.org/10.5281/zenodo.25025160). Their results already give the prescribed partitions for $`s\ge3`$, for unit multiplicities on the support, and for blowups covered by three cliques. See the [independent written checks and prior work](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/ROUNDING-REVIEW.md) for the scope of the advance.

#### Verification

The earlier antiprismatic and Schläfli proofs and the new claw-free arguments each received a separate internal mathematical review. There is no Lean proof. The earlier sources, checks and search limits are recorded at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/REVIEW.md>. The research discussion is at <https://github.com/1337isnot1337/solved-conjectures/issues/546>.

**Lean status:** none. The written proofs have separate formalization goals. Each theorem is a statement with a proof placeholder.

[claw-free-tihany](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/claw-free-tihany) · [claw-free-tihany-cliques](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/claw-free-tihany-cliques)



**Proof map**

1. From a prescribed split to double criticality → 2. Six edges between two triangles → 3. The structure of the complement → 4. Paths and cycles of triangles → 5. Rook terms and the remaining hubs → 6. Counting the gaps

---

## [results/erdos-901-property-b/ROUNDS.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-901-property-b/ROUNDS.md)

#### A square-root lower bound for Property B

OpenAI Codex and Cinna Davis · 25 December 2026 · [Erdős 901](https://www.erdosproblems.com/901) · [Issue 1607](https://github.com/1337isnot1337/solved-conjectures/issues/1607)

**Partial theorem.** Write $m(n)$ for the minimum number of edges of a finite $n$-uniform hypergraph without a proper two-coloring. For all sufficiently large $n$,

```math
 m(n)>10^{-18}\,2^n\sqrt n .                                            \tag{1}
```

This improves the [capped second moment bound](https://github.com/1337isnot1337/solved-conjectures/blob/bc442581c0553d9904910a2cf6bb2c48d3c9c080/results/erdos-901-property-b/CAPPED.md) by removing the iterated logarithm. It leaves open the order $`n2^n`$ suggested by [Erdős and Lovász, page 610](https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2).

The main change is how we handle an edge whose vertices are being queried too often. Pause along the query history and start another round on a smaller family, renormalizing by its total weight. We use dyadic intervals of the sum of squared query weights to decide where to pause. There are many short intervals, but acquiring many positive likelihood factors in a short interval has an exceptionally small probability after a change of measure. All rank cuts use the same queries.

#### 1. The cut and scale of a failure

Suppose a counterexample has $m$ edges. Use natural logarithms unless specified and put

```math
 c=10^{-18},\quad M=m2^{-n}\le c\sqrt n,\quad L=\log n,\quad b=\log L,\quad
 l=\tfrac12-L/(4n),\quad h=\tfrac12+L/(4n),\quad p_* =1-l .
```

Give all vertices independent uniform ranks $T_x$ in $`[0,1]`$. As in [Cherkashin and Kozik](https://arxiv.org/pdf/1310.1368#page=2), process them in increasing order, giving each the positive sign unless that would complete an all-positive edge. An all-negative edge $F$ must result. For each $`x\in F`$ there is a witness edge meeting $F$ just at $x$ with its other vertices earlier. Call those other vertices a link at $x$. Except with probability at most $`ml^n\le c`$ no edge lies below $l$, so by its first witness any failing edge has all ranks above $l$.

For fixed $F$ and fixed outside ranks, let $b_x$ be the earliest completion time of any link at $x$, clamped to $`[l,h]`$ and set to $h$ if no link exists. A failure with minimum above $l$ requires $`T_x\ge b_x`$ for all $`x\in F`$. This box has conditional probability $P$. Write

```math
 P=\prod_{x\in F}(1-b_x),\qquad R=\frac1n\sum_{x\in F}(1-b_x)^n .
```

For $`l\le y\lt h`$ call a vertex early if its rank is at most $y$ and active in $F$ if it has a link of entirely early vertices. If $d_F$ edges meet $F$ just once, the expected number active is at most $`d_F y^{n-1}`$. Integrating the derivative of $`(1-y)^n`$ from each $b_x$ to $h$ gives

```math
 \sum_F \mathbb E R\le m(1-h)^n+m^2(h-l)4^{1-n}\le c+2c^2 L.
```

Discard boxes with $`P\lt R/L`$ at cost at most $`c/L+2c^2`$.

Order the $b_x$ increasingly as $b_1,\ldots,b_n$. Put $`u_i=n\log(1-b_i)`$ and $`k_0=\lceil n/(4b)\rceil`$. Choose the first $`k\ge k_0`$ satisfying

```math
 u_k\ge \log P+4\log(n/k)-6 .
```

Such a $k$ exists. By Jensen the sum of $`u_i-\log P`$ over the first $k_0$ terms is at most $`k_0\log(nL/k_0)=(1/4+o(1))n`$. If the inequality fails at every later index, the remaining sum is at most $`4n-6(n-k_0)`$, since $`\sum_{i=1}^n\log(n/i)\le n`$. The total must be zero.

Take a grid of spacing $1/n$ with independent uniform offset in $`[0,1/n)`$. Choose the first grid point $`y\ge b_k`$, put $p=1-y$, and use the scale $`a=2^{-j}`$ with integer $`j\ge0`$ and $`an/2\lt k\le an`$. These choices use only the grid and outside ranks. As $`p\ge1/3`$,

```math
 P\le e^9(k/n)^4p^n .                                                   \tag{2}
```

Set $`h_a=1/2+(L+4\log a)/(4n)`$. Discard choices with $`y\ge h_a`$. At scale $a$ this costs at most $`e^9 a^4 m(1-h_a)^n\le e^9 c a^2`$. Also discard samples with more than $`an/256`$ edges entirely below $h_a$ for any scale. This costs at most $`\sum_a 256ca`$, since $`m h_a^n\le cna^2`$. Only scales with $`a\ge1/(4b)`$ are needed.

With probability greater than $0.99$ some $F$ therefore satisfies its box constraints at its chosen cut $`l\le y\lt h_a`$ and scale, with at least $k$ active vertices and at most $`an/256`$ early edges disjoint from $F$. We call such an edge eligible. We will upper bound this probability.

#### 2. A tree of query histories

Fix the scale $a$. A query reveals just whether $`T_x>l`$. With $j_F$ queried vertices of $F$ along a history put

```math
 Y_F=p_*^{-j_F}\mathbf1_{\{\text{all queried members of }F\text{ exceed }l\}} .
```

The weight of a family is $`\sum_{F}Y_F/m`$ over its members. The root starts with all edges, weight one and no queries. Every node starts with a history and a family $`\mathcal G`$ of positive weight $w$. Its depth is $i$ and its integer parameter is $q$. At the root $i=0$ and $q=1+j$. Put

```math
 T=\lfloor L/32\rfloor,\quad B=10^4 q,\quad
 J=\left\lfloor\frac{an}{128\,2^i}\right\rfloor,\qquad
 d=\frac{10^{16} q\,2^i}{an}.
```

Nodes with $`q>T`$ are leaves where we stop immediately. In all other nodes, $`i\le q\le T`$. In particular $`J\ge an/(256\,2^i)`$ and $J$ grows faster than $`(\log n)^3`$, uniformly over these nodes.

During the round at a node keep its family fixed and use the updated $Y_F$ to form

```math
 S=1+\frac{\sum_{F\in\mathcal G}Y_F}{mw},\qquad
 W_x=\frac{\sum_{F\in\mathcal G:\ x\in F}Y_F}{mwS}.
```

Initially $S=2$. Query any unqueried vertex with $`W_x>d`$, by a fixed rule, until none remains. At the end we count all eligible members with at most $J$ queries of their vertices **in this round**. To cover the others we form additional nodes starting at prefixes of this same round.

At a step write $W$ for the chosen pre-query $W_x$, $`X=\mathbf1_{\{T_x>l\}}/p_*-1`$, and $Q$ for the sum of $W^2$ in this round through the step. Crucially, the new value of $Q$ is known before the answer. For $`1\le r\le R_*=\lceil4\log_2 n\rceil`$ divide $`(0,B]`$ into $2^r$ intervals of length $`\epsilon=B2^{-r}`$, open on the left and closed on the right. Each interval gives a block of consecutive steps according to the new values of $Q$. Omit empty blocks.

At the end of each block start one child with depth $i+1$ and parameter $q+r$. Give it the history only through that block and the members $F$ of $`\mathcal G`$ of positive current weight satisfying both conditions below.

* $F$ has at most $J$ queries of its vertices so far in this round.
* At least $`J/(2r^2)`$ of them lie in this block.

Omit children of zero weight. The endpoint of a block is a stopping time because the next $W$ and the decision to stop are predictable. Every path to any fixed node label thus queries fresh ranks adaptively without looking at any other branch. All branches use the same original ranks. An edge may be counted more than once.

If $`Q\le B`$ throughout the round, this covers every eligible $F$ in the node. Indeed, if it reaches its $(J+1)$-st query, follow the dyadic intervals containing that step's $Q$ value, starting from $`(0,B]`$. At level zero there are no steps before the interval. At level $`R_*`$ there are exactly $J$ queries in $F$ before the interval, since $`B2^{-R_*}\lt d^2`$ and consecutive values are separated by more than $d^2$. The increase at each refinement counts the queries in $F$ in the left half when the designated step lies in the right half, and is zero otherwise. Since $`\sum_{r\ge1}1/(2r^2)\lt1`$, one of these left halves gives the requisite child. Eligibility implies $`Y_F>0`$ all along. At any counted terminal history or leaf the total queried in $F$ is at most $`\sum_{i\ge0} an/(128\,2^i)=an/64`$.

#### 3. Why the children have small weight

We prove that with probability at least $0.99$ all expanded nodes at all scales have $`Q\le B`$ throughout and each child has weight at most

```math
 w\exp(-400(q+r)).                                                     \tag{3}
```

All estimates in one node condition only on its starting history. In particular we impose no requirements on the rest of its parent's round.

The multiplier of $S$ in a step is $`1+WX`$. For large $n$, $`2/3\le |X|\le 1.5`$, and $X$ has conditional mean zero. Put $`H=\sum(WX-\log(1+WX))`$ in this round. Then $`\sqrt S\exp(H/16)`$ is a nonnegative supermartingale. Its multiplier $`(1+z)^{7/16}e^{z/16}`$ at $z=WX$ is concave on $`-1\lt z\le1.5`$ since the sign of its second derivative is that of $`(8+z)^2-112`$. Also $`z-\log(1+z)\ge z^2/5`$ there, so $`Q\le12H`$. As $`S\ge1`$, the probability that $Q$ exceeds $B$ is at most $`\sqrt2 e^{-B/192}`$.

Fix one block at level $r$. Omit its first step and write $Z$ for the sum of $WX$ on the remaining steps. Their total squared weight is at most $`\epsilon`$ because both the first and last values of $Q$ in the block lie in the same interval. Membership after this omission is predictable. Hoeffding's bound gives

```math
 \Pr\{Z>100\sqrt{\epsilon(q+r)}\}\le e^{-2500(q+r)}.                    \tag{4}
```

Indeed the conditional exponential moment of $`\theta WX`$ is at most $`\exp(\theta^2 W^2)`$, using a range of length at most $`2.5W`$. Multiplying these bounds with the predictable indicators gives the stated tail, also for an empty sum.

For a fixed $`F\in\mathcal G`$ of positive starting weight, tilt the law up to the block endpoint by the ratio of its endpoint $Y_F$ to its starting $Y_F$. This simply forces all fresh queries in $F$ to answer above $l$. All other steps still have the old conditional law. The same lower-tail inequality as in (4) applies to the sum in $Z$ over steps outside $F$, under this tilted law.

For membership in the child, even after the omission there must be at least $`J/(4r^2)`$ steps in $F$ in the sum for $Z$, since $`J\ge4R_*^2`$. Under the tilt their contribution is at least

```math
 \frac{Jd}{6r^2}\ge\frac{10^{16}q}{1536r^2}
 \ge 200\sqrt{\epsilon(q+r)} .
```

For example $`r^2\sqrt{1+r}\,2^{-r/2}\le 10^3`$ for integers $`r\ge1`$, by bounding the first 16 terms directly and taking successive ratios thereafter. Membership together with $`Z\le100\sqrt{\epsilon(q+r)}`$ therefore has tilted probability at most $`e^{-2500(q+r)}`$. Summing with the starting weights gives an expected child weight on the event $`Z\le100\sqrt{\epsilon(q+r)}`$ of at most $`w e^{-2500(q+r)}`$. Markov's inequality and (4) bound the chance that (3) fails by $`2e^{-2100(q+r)}`$.

For one root write $`s=\sum r`$ along a path. There are at most $4^s$ labels with that sum, since the positive parts form a composition of $s$ and the interval choices have product $2^s$. Including all root scales, the number of labels of parameter $q$ is at most $4^q$. Summing $`4^q\sqrt2 e^{-10^4q/192}`$ and $`4^q 2e^{-2100q}`$ over $`q\ge1`$ proves the simultaneous assertion. There is no independence requirement between labels.

We now use only local consequences of that assertion. Every reached node has starting weight at most $`e^{-400s}`$. For a leaf, $`q>T`$ and $`1+j=o(T)`$, so $`s\ge q/2`$ for large $n$. Given its starting history, the expected number of edges in the leaf entirely above $l$ is $`mp_*^n w\le c n w`$. Indeed every remaining member of each edge has a fresh rank. Hence the probability of an eligible edge at any leaf on the simultaneous good event is at most

```math
 cn\sum_{q>T}4^q e^{-200q}=o(1).
```

Here we retained only the starting weight bound before conditioning. The simultaneous event itself is never used as a conditional law.

#### 4. Counting a terminal family

Fix one expanded label and a grid point $`l\le y\lt h_a`$. Retain only the condition $`w\le e^{-400s}`$ on its starting history. At the terminal history consider $`F\in\mathcal G`$ with positive $Y_F$ and at most $J$ queries of its vertices in the last round. Given that history the queried ranks are independent uniforms on their indicated sides of $l$, and all unqueried ranks are fresh. Given also the ranks outside $F$, eligibility at this point and scale has probability at most

```math
 P Y_F\le e^9 (k/n)^4 p^n Y_F,                                        \tag{5}
```

and is impossible unless the outside data select this cut and scale. We need at least $`k/2`$ unqueried active vertices and at most $`an/256`$ early edges disjoint from $F$. Both conditions depend only on the history and outside ranks. Indeed at most $`an/64\le k/32`$ vertices of $F$ were queried.

After integrating out the box conditions, redraw the ranks on $F$ from their ordinary laws given the history. With probability at least $1/2$ at least $`k/8`$ of the unqueried active vertices are early, by independence and $`y\ge0.4`$. This gives distinct early edges with distinct singleton contacts in $F$. We can thus bound (5) with the outside conditions by twice its contribution on such successful redraws. When averaged, these are ordinary samples from the same conditional distribution for every $F$.

Let $D_F$ count the early edges containing some queried vertex in $F$ in this sample. For each fixed label, $E,F$ and cut,

```math
 \mathbb E\left[Y_F\mathbf1_{\{E\text{ early, a query in }E\cap F\}}\right]
 \le y^n\rho,\qquad
 \rho=\frac{y-l}{yp_*}=O(L/n).                                        \tag{6}
```

To see this, follow just the specified path, stopping if its label is absent. In addition to the answers used for the decisions, record whether each queried rank is early. If $j_E$ members of $E$ have been queried, set $`X_E=y^{-j_E}\mathbf1_{\{\text{all queried members of }E\text{ early}\}}`$. The conditional probability that $E$ is early at the end is $`y^n X_E`$. Before the first common query $X_EY_F$ is a nonnegative martingale. At that predictable step its conditional mean multiplier is $`\rho`$ and thereafter it is a supermartingale. All stopping times are bounded by the number of vertices. This proves (6), dropping any restrictions to reached labels or eligible edges for the upper bound.

The contribution with $`D_F>an/256`$ is at most $`512 e^9 M^2\rho/(an)`$ per label and grid point, by (5), (6) and $`yp\le1/4`$. There are $O(L)$ grid points and at most $`\sum_{q\le T}4^q=O(n^{1/20})`$ expanded labels across all scales. Since $`a\ge1/(4b)`$, this error sums to $o(1)$.

Let $A$ be the early set of an ordinary sample, $U$ the number of edges in $A$ and $m_x$ the number of them through $x$. On the remaining successful redraws,

```math
 U\ge k/8,\quad U-m_x\ge k/16\ (x\in F),\qquad
 \sum_{x\in F\text{ unqueried}}m_x\ge U/2 .
```

The first two inequalities follow from the singleton contacts. The last uses that at most $`2an/256`$ early edges avoid all the unqueried members of $F$. Define

```math
 \gamma_x(A)=\frac{n m_x(U-m_x)}{(n+U)(n+U-m_x)},\qquad
 \Gamma(A)=\sum_x\gamma_x(A).
```

As $`k\le n`$, these inequalities give

```math
 \sum_{x\in F\text{ unqueried}}\gamma_x(A)
 \ge \frac{nU}{2(n+U)}\frac{k}{16n+k}\ge\frac{k^2}{306n}.
```

In the terminal family each unqueried vertex has total incident weight at most $wSd$. Multiply by the weights $Y_F/m$, use $`(k/n)^4\le a^2(k/n)^2`$ and sum over successful $F$. Thus after the factor two the remaining probability for this label and cut is at most

```math
 612 e^9 m p^n \frac{a^2 d}{n}\,
 \mathbb E\left[\mathbf1_{\{\text{label reached},\ w\le e^{-400s}\}}w S\Gamma(A)\right].
                                                                         \tag{7}
```

#### 5. Integration over all cuts and labels

We recall two facts from the [capped second moment proof, Sections 4 and 5](https://github.com/1337isnot1337/solved-conjectures/blob/bc442581c0553d9904910a2cf6bb2c48d3c9c080/results/erdos-901-property-b/CAPPED.md).

First, $`A\subseteq A'`$ implies $`\Gamma(A)\le2\Gamma(A')`$. For any $n$-set $C$ write $`g_x=n(U-m_x)/(n+U-m_x)`$ and $`f_A(C)=\sum_{x\in C}g_x`$. In $`(n+U)\Gamma(A)=\sum_x m_xg_x`$ the sum on $C$ is at most $`Uf_A(C)`$. The sum outside is at most

```math
 \frac{nU}{n+U}\sum_{x\notin C}m_x
 =\frac{nU}{n+U}\sum_{x\in C}(U-m_x)\le Uf_A(C).
```

Now $g_x$ increases with $A$ because $U-m_x$ counts edges avoiding $x$. Average over the edges $C$ in $A'$ and use monotonicity of $`U/(n+U)`$ to obtain the comparison. An empty early family is immediate.

Fix a starting history of the node in (7). The excess $S-1$ is a convex combination, with normalized starting weights, of the individual ratios of terminal to starting $Y_F$. Under any such ratio we can generate the new ranks by replacing the fresh uniform $t$ at each query in $F$ with $`l+p_*t`$, leaving all other ranks alone. Decisions use the resulting answers. This is exactly the tilted law, and it only shrinks the early set. The conditional expectation of $`S\Gamma(A)`$ is therefore at most three times the ordinary conditional expectation of $`\Gamma(A)`$. Using the starting weight bound in (7) and averaging over starting histories, we can bound the expectation there by

```math
 3e^{-400s}\mathbb E\Gamma(A).
```

Here the right side uses the original product measure. Reaching a fixed label and its weight at entry are determined by the history up to entry, so the tower property applies before dropping the entry restrictions.

Second, for an ordinary early set with inclusion probability $y$ let $`\Phi(u)=u^2/(n+u)`$ and $`f(y)=\mathbb E\Phi(U)`$. Differentiating the finite product expectation one vertex at a time gives

```math
 y f'(y)-n f(y)
 =\mathbb E\sum_x\left(\Phi(U)-\Phi(U-m_x)-\frac{m_x}{U}\Phi(U)\right)
 =\mathbb E\Gamma(A).
```

The derivative counts the loss on deleting present vertices, $`\sum_xm_x=nU`$, and summands are zero for $U=0$. As $`0\le f(y)\le m y^n`$ we obtain

```math
 \int_l^h y^{-n}\mathbb E\Gamma(A)\,\frac{dy}{y}
 =[y^{-n}f(y)]_l^h\le m .
```

Average the grid sum of (7) over its uniform shift. This gives $n$ times the integral, bounded using $`y^n p^n\le 4^{-n}`$. The total remaining probability is at most

```math
 \begin{aligned}
 10^8 M^2\sum_{\text{expanded labels}} a^2 d e^{-400s}
 &\le 10^{24} c^2 \sum_{j,s\ge0} 2^{-j}(1+j+s) 8^s e^{-400s}
 \\ &\le 5\cdot 10^{24}c^2 .
 \end{aligned}
```

We used $`3\cdot612e^9\lt10^8`$, the count $4^s$ for one root and $`i\le s`$. Even including the exceptional probability in Section 3 and the vanishing errors, this is less than $0.02$. Section 1 required probability greater than $0.99$, proving (1).

OpenAI Codex developed this argument for Cinna Davis. It is an unrefereed partial result. See the [independent internal review](ROUNDS-AUDIT.md), the [block and likelihood tests](check_rounds.py) and the [restart test](check_restarts.py). The tests cover small examples. The asymptotic bound rests on the written proof.


---

## [results/erdos-adjacent-gcd-permutations/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-adjacent-gcd-permutations/README.md)

#### A counterexample to the adjacent gcd prediction of Erdős, Freud and Hegyvári

OpenAI Codex and Cinna Davis · 26 December 2026

There is a permutation $`b_1,b_2,\ldots`$ of all positive integers for which

```math
\liminf_{i\to\infty}\frac{\gcd(b_i,b_{i+1})}{i}
=\frac{125}{248}=\frac12+\frac1{248}.
```

This disproves the prediction that $`1/2`$ is the sharp universal upper bound for this liminf. P. Erdős, R. Freud and N. Hegyvári made the prediction immediately after equation (7) of Theorem 5 in *Arithmetical properties of permutations of integers* (1983), p. 170, <https://users.renyi.hu/~p_erdos/1983-02.pdf#page=2>. Both inequalities they proved in Theorem 5 stand.

#### Five entries from a finite example

The first construction uses the block $`(9,36,12,24,8)`$. It appears multiplied by $`6j`$ in positions 4–8 of the authors’ twelve-term example in Remark 1, p. 175, <https://users.renyi.hu/~p_erdos/1983-02.pdf#page=7>. We also use their idea of joining entries by a common multiple, p. 174, <https://users.renyi.hu/~p_erdos/1983-02.pdf#page=6>.

For each $`k`$ coprime to 6 we take a copy of the block multiplied by $`k`$. Its four internal gcds are all at least $`8k`$. This lets us list five entries at once when we reach $`8k`$, with just one common multiple needed to reach the next block. Counting the positions saved gives a liminf of $`108/215`$, already above $`1/2`$. A different choice of scales leaves room for a second family of blocks and gives $`125/248`$.

For every $`c\lt125/248`$ the second permutation satisfies $`\gcd(b_i,b_{i+1})>ci`$ for all sufficiently large $`i`$. Both examples fail the authors’ separate inequality (6) at $`i=18`$, where the gcd is 8.

#### Proof and review

Sections 1–3 give the first counterexample. Section 4 gives the second. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-adjacent-gcd-permutations/PROOF.md>

Chengshuang Ji reported a universal upper bound of $`13/20`$ in 2011, <https://www.oalib.com/research/5141837>. Appendix A proves $`13/24`$. Appendix B gives finite approximations to the supremum with an error bound and proves that some permutation attains it. We do not identify a closed form for the supremum.

The source comparison and checks are at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-adjacent-gcd-permutations/REVIEW.md>. OpenAI Codex developed the constructions and bounds, wrote the proof and checked the arguments in separate reviews. This is a written proof without Lean verification or external refereeing.
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-adjacent-gcd-liminf) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. Which constant? → 2. Joining blocks into one permutation → 3. A single family suffices → 4. Two families at once → Appendix A. A universal upper bound → Appendix B. Finite approximation and attainment

---

## [results/erdos-aggregate-power-sums/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-aggregate-power-sums/FORMALIZATION.md)

#### Lean formalization of the finite proof

[Lean source](../../lean/Conjectures/ErdosAggregatePowerSums.lean), namespace `ErdosAggregatePowerSums`.

#### Status

The theorem of [PROOF.md](PROOF.md) is verified in Lean, including the finite estimate (F), the
limit superior form and the upper bound for the rotation by $`\sqrt2`$. No published result is
assumed. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

The sharp weighted minimum and the asymptotic coefficient for limit superiors in
[SHARP.md](SHARP.md) are **not** formalized.

#### Conventions

The points are `z : ℕ → ℂ` with every value of modulus one, indexed from zero, so `z 0` is the
written $`z_1`$. `S z k m` is $`\sum_{j \lt m} z_j^k`$, the written $`S_m(k)`$. All logarithms
are natural. `prefixSup` and `prefixLimsup` take values in the extended nonnegative reals, so
they may be infinite. `R z n k b` is the written $`R_k`$ with centre `b`, and $`q=n+1`$.

#### The inequality

`aggregate_prefix_bound` proves (2) of Erdős with $`c=1/(2\pi)`$ for every $`n\ge1`$, with each supremum over all positive prefix lengths.

**Lean excerpt**

```lean
theorem aggregate_prefix_bound (z : ℕ → ℂ) (hz : IsUnitSequence z) (n : ℕ) (hn : 0 < n) :
    ENNReal.ofReal ((n : ℝ) * Real.log (n : ℝ) / (2 * Real.pi)) <
      ∑ k ∈ Finset.Icc 1 n, prefixSup z k
```

`aggregate_max_bound` is the stronger form with maxima over the lengths $`1\le m\le n`$. The
length attaining the maximum may depend on $`k`$.

**Lean excerpt**

```lean
theorem aggregate_max_bound (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ = 1) (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * Real.log n / (2 * π) <
      ∑ k ∈ Icc 1 n, (Icc 1 n).sup' (nonempty_Icc.mpr hn) fun m => ‖S z k m‖
```

`sum_max_le_sum_prefixSup` states that the sum of these maxima is at most the sum of the
suprema. `aggregate_limsup_bound` is the same strict lower bound for the sum of the limit
superiors `prefixLimsup z k`.

#### The finite estimate

`finite_estimate` is (F), both inequalities, for arbitrary complex centres.

**Lean excerpt**

```lean
theorem finite_estimate {z : ℕ → ℂ} (hz : ∀ j, ‖z j‖ = 1) {n : ℕ} (hn : 1 ≤ n) (b : ℕ → ℂ) :
    Real.sqrt (((n : ℝ) + 1) / n) *
        (((n : ℝ) + 1) * (∑ k ∈ range n, 1 / ((k : ℝ) + 1)) - π * n / (2 * ((n : ℝ) + 1)))
      ≤ 2 * π * ∑ k ∈ Icc 1 n, R z n k (b k) ∧
    ((n : ℝ) + 1) * Real.log n <
      Real.sqrt (((n : ℝ) + 1) / n) *
        (((n : ℝ) + 1) * (∑ k ∈ range n, 1 / ((k : ℝ) + 1)) - π * n / (2 * ((n : ℝ) + 1)))
```

Only the first `n` points enter the sum of the `R z n k (b k)`.

#### Order of growth

`rot j` is $`\exp(2\pi i (j+1)\sqrt2)`$. The single sequence serves every $`n`$.

**Lean excerpt**

```lean
theorem rotation_upper_bound (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, prefixSup rot k
      ≤ ENNReal.ofReal (4 * n * ∑ k ∈ range n, 1 / ((k : ℝ) + 1))
```

#### One difference from the written proof

The written proof defines $`P=(DD^*)^{-1/2}`$ and obtains nonnegative entries from a binomial
series. The Lean file defines the entries of $`P`$ by the sine eigenbasis. It proves that they
are nonnegative through a telescoping identity: with $`q=n+1`$ and
$`F(d)=\sum_{l=1}^{n}\cos(dl\pi/q)/\sin(l\pi/(2q))`$,

```math
F(d)-F(d+2)=\cot\frac{(d+\frac12)\pi}{2q}+\cot\frac{(d+\frac32)\pi}{2q}\ge0
\qquad(0\le d,\ d+2\le q),
```

together with the symmetry $`F(2q-d)=F(d)`$. The Lean proof uses only the inequality. The norm
identity $`\lVert PD\rVert=1`$ is replaced by the bilinear bound that the argument needs, from
Parseval for the sine system and Bessel for the half-integer cosine system.

#### Mission statement

`aggregate_prefix_bound` has the same statement as the goal of the
[maximal prefix power sums mission](../../integrations/prove2me/missions/erdos-maximal-prefix-power-sums),
with identical copies of its definitions in the namespace of this module. The
[limit superior mission](../../integrations/prove2me/missions/erdos-limsup-power-sums) concerns
SHARP.md and is not covered.

#### Check

From `lean/`:

```sh
lake build Conjectures.ErdosAggregatePowerSums
```


---

## [results/erdos-aggregate-power-sums/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-aggregate-power-sums/README.md)

#### Erdős’s aggregate question on maximal power sums

OpenAI Codex and Cinna Davis

For any sequence of unit complex numbers, add up the largest modulus reached by each of the first $`n`$ power sums. Even if we stop after just $`n`$ points, the total satisfies

```math
\sum_{k=1}^n\max_{1\le m\le n}
\left|\sum_{j=1}^m z_j^k\right|>\frac{n\log n}{2\pi}
\qquad(n\ge1).
```

The maximizing length may vary with $`k`$. This answers (2) on p. 488 of P. Erdős, *Problems and results on polynomials and interpolation* (1983), where the supremum for each $`k`$ runs over **all** positive prefix lengths. A quadratic irrational rotation, as suggested by Erdős, gives the matching order $`O(n\log n)`$ for one fixed infinite sequence.

- Definition on p. 487, <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=3>
- Question on p. 488, <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=4>

#### Proofs and scope

The finite proof takes consecutive differences of the prefixes. The resulting matrix gives a logarithmic trace bound. Pairing its entries with the nonnegative Fejér kernel lets us keep the diagonal even when points coincide. The same proof works on any block with arbitrary centers, so it also bounds the sum of the prefix limsups.

- Finite proof and the rotation example, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-aggregate-power-sums/PROOF.md>
- Weighted minimum and unweighted asymptotic for limsups, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-aggregate-power-sums/SHARP.md>
- Source comparison, dependencies and review record, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-aggregate-power-sums/REVIEW.md>

The second proof concerns $`L_k=\limsup_{m\to\infty}|\sum_{j=1}^m z_j^k|`$. It gives the exact minimum

```math
\min_z\sum_{k=1}^{q-1}\left(1-\frac{k}{q}\right)L_k
=\frac14\sum_{r=1}^{q-1}\frac1{\sin(\pi r/q)}
\qquad(q\ge2).
```

For the **unweighted limsups**, the infimum of the total through $`n`$ is asymptotic to $`n\log n/(2\pi)`$. The sequence may vary with $`n`$. This establishes optimality of the uniform coefficient for limsups. The construction uses an initial segment whose transient maxima can affect the original suprema, so their best coefficient remains undetermined here.

#### Review status

OpenAI Codex developed the arguments and checked the source scans. The finite matrix proof arose in a review of the original candidate. Further independent Codex reviews checked the finite and weighted proofs. The finite proof was later [formalized in Lean](FORMALIZATION.md); the weighted theorem has no Lean verification. There is no external referee report. It makes no claim of priority.
**Lean status:** partial. The finite prefix bound, the limsup lower bound and the rotation upper bound are [proved in Lean](FORMALIZATION.md); the sharp weighted theorem is not. The two mission files below state the theorems with proof placeholders.

[erdos-maximal-prefix-power-sums](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-maximal-prefix-power-sums) · [erdos-limsup-power-sums](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-limsup-power-sums)



**Proof map**

Statement → A finite estimate → From a block to the sequence → Order of growth

---

## [results/erdos-balog-distinct-circumradii/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-balog-distinct-circumradii/README.md)

#### The minimum number of distinct circumradii

OpenAI Codex and Cinna Davis · 26 December 2026

How few distinct circumradii can $`n`$ points in the plane determine? Assume the points do not all lie on one line or all lie on one circle. Count each radius once, using only noncollinear triples.

**For all sufficiently large $`n`$, the regular $`(n-1)`$-gon with its center is optimal except when $`6\mid n`$.** In that case, start with a regular $`n`$-gon, delete a vertex and add the center. This saves exactly one radius.

#### The minimum and all configurations attaining it

Put $`m=n-1=6q+j`$ with $`0\le j\le5`$. Take the center of a regular $`N`$-gon and **any** $`m`$ of its vertices. The table lists the least possible supporting polygon orders for the minimizers. A multiple of a supporting order also works for the same configuration. There are no other minimizers for sufficiently large $`n`$.

| $`j`$ | Vertices omitted, $`N-m`$ | Minimum number of radii |
|---|---|---|
| 0 | 0 | $`3q-1`$ |
| 1 | 0, 1, 2 | $`3q+1`$ |
| 2 | 0, 1 | $`3q+1`$ |
| 3 | 0 | $`3q+1`$ |
| 4 | 0, 2 | $`3q+2`$ |
| 5 | 1 | $`3q+2`$ |

The count depends on which angles the chosen vertices make at the center. More than half the vertices suffice to realize every angular difference. Antipodal vertices and the center are collinear, and vertices a third of a turn apart give the same circumradius with the center as three outer vertices do. The resulting minimum is

```math
\min_{N\ge m}\left(\left\lceil\frac N2\right\rceil-\mathbf 1_{3\mid N}\right).
```

**Structure.** For each fixed $`B>0`$ and all sufficiently large $`n`$ depending on $`B`$, a set with at most $`Bn`$ radii has $`n-1`$ points on a circle and the remaining point at its center, or all but one or two points on a line. Two points off the line must be reflections across it.

**Stability.** For large $`n`$, fewer than $`3m/4-1`$ radii force the center and $`m`$ vertices of a regular polygon of order below $`3m/2`$. In particular, at most $`(1/2+o(1))n`$ radii force all but $`o(n)`$ vertices of the polygon to be present. The proof also gives the exact minimum when we exclude the center with vertices of any single regular polygon. It is attained by selecting vertices from two regular polygons on the same circle with an irrational turn between them and adding the center.

#### Which question?

Erdős asks about relaxing general position after defining $`h(n)`$ on p. 3 of *Some problems on elementary geometry* (1975), <https://users.renyi.hu/~p_erdos/1975-41.pdf#page=2>. He explicitly excludes only wholly concyclic sets there. With that condition alone, collinear sets give zero. The two global exclusions above are Balog's formulation, recorded in Brass, Moser and Pach, *Research Problems in Discrete Geometry*, §6.2, Problem 5, p. 273, <https://doi.org/10.1007/0-387-29929-7_7>. Elekes proved linear order of growth, <https://doi.org/10.1556/sscmath.40.2003.1-2.17>.

Individual collinear triples and concyclic quadruples are allowed here. Erdős Problem 831 forbids both, <https://www.erdosproblems.com/831>. Its general-position minimum and the small orders in Balog's problem are outside this result. The proof gives no numerical cutoff.

#### Proof and review

* The proof derives the inverse theorem, counts the radii and classifies the extremizers. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-balog-distinct-circumradii/PROOF.md>
* The review checks the source wording, earlier work on distances, the unrestricted unit-circle theorem and the equality cases. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-balog-distinct-circumradii/REVIEW.md>

OpenAI Codex developed the argument and checked it in separate review passes. The proof uses the unrestricted solution of Erdős Problem 104 from ThVerg's project. The circumradius result is a written proof without Lean verification or external refereeing.
**Lean status:** none. The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-balog-radii-minimum) groups the statements from this paper. Each theorem awaits a proof.



**Proof map**

1. Statements → 2. Finding a line or circle with at least half the points → 3. A bound for incidences on a Cartesian product → 4. When a line contains at least half the points → 5. When a circle contains at least half the points → 6. Counting angles and finding all minimizers → 7. The first minimum outside all centered regular polygons

---

## [results/erdos-continuum-lemniscate-area/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-continuum-lemniscate-area/README.md)

#### Area of polynomial lemniscates with zeros in a continuum

OpenAI Codex and Cinna Davis · 26 December 2026

How small can the area of $`\{z:|P(z)|\le1\}`$ be if $`P`$ is monic and all its zeros lie in a connected set of transfinite diameter $`1-c`$?

**The optimal order is $`c^2`$.** Let $`a(c)`$ be the infimum of the planar area over all positive degrees, all compact connected sets of logarithmic capacity $`1-c`$ and all choices of zeros in the set, with repetitions allowed. Write $`s(c)`$ for the same infimum with the particular segment $`[-2(1-c),2(1-c)]`$ as the set. Theorem 1 gives an absolute $`C>0`$ such that

```math
Cc^2\le a(c)\le s(c)\le16\pi c^2\qquad(0\lt c\lt1).
```

Every degree satisfies the lower bound. For each $`c`$ the upper bound is witnessed by some finite degree. Every monic linear polynomial gives area $`\pi`$, so the choice of degree matters.

Erdős asked for an estimate in *Extremal problems on polynomials* (1976), §2, pp. 347–348, <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=1> and <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=2>. Theorem 1 answers the area part. The best constant and the companion question about the largest disk guaranteed inside the lemniscate are outside the result.

#### How the proof works

The lower bound compares two functions that vanish on different sets. One is the exterior Green function of the continuum. The other is the positive part of the normalized logarithm of the polynomial's modulus. Section 4 bounds the Dirichlet energy of their difference using integrals over the polynomial sublevel. Connectedness forces each sufficiently small circle centered on the continuum to meet it. The Green function has a zero there, which controls its average on the circle.

The gradient estimate needed for this argument follows from a weak fourth-power bound for inverse derivatives, Theorem 2. A smooth truncation in the count of Binder, Ivrii, Prause and Smirnov, equation (2.10), <https://arxiv.org/pdf/2610.23853v2#page=8>, gives the endpoint in Bishop's Question 5.1, <https://archive.ymsc.tsinghua.edu.cn/pacm_download/116/7780-11512_2006_Article_BF02384499.pdf#page=16>.

For the upper bound we move part of a probability measure on a shorter interval to a new endpoint. Outside the resulting segment its logarithmic potential is positive except possibly in a disk of radius less than $`4c`$. Approximation by finite sets of roots gives the claimed area. Tzachristas proves this passage to polynomials for arbitrary compact sets in Proposition 5.2, <https://arxiv.org/pdf/2609.06050v1#page=6>. Jaime Nistal and Codex (OpenAI) used endpoint relocation for a separate degree-dependent result on the capacity-one interval, <https://conjectures.nist.al/papers/ghra-interval-lemniscate-area/paper.pdf#page=1>.

#### What changes in a disk?

For zeros of modulus at most $`1-c`$, Geng and Qiu's variance disk already yields area at least $`\pi(2c-c^2)>\pi c^2`$. This answers Erdős's subsequent sharpness test negatively for every fixed $`c`$. See Lemma 3.1, (3.2) and its proof, <https://arxiv.org/pdf/2609.06461#page=5>.

Proposition 3 applies earlier methods to give the order of the infimum at degree $`n`$, both for the disk and for its boundary circle,

```math
\frac{1}{\log(2+\min(n,\log(1/c)))}.
```

#### Proof and review

OpenAI Codex developed the argument and wrote the manuscript. Separate OpenAI Codex readings checked the underlying arguments and compared the sources. This is a written proof. The theorem has no formal proof or external referee report here. We make no priority claim.

- Full proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-continuum-lemniscate-area/PROOF.md>
- Source comparison and checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-continuum-lemniscate-area/REVIEW.md>
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-continuum-lemniscate-area) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. How small can the area be? → 2. A weak endpoint for the inverse derivative → 3. Capacity and the exterior gradient → 4. Localizing the energy on the polynomial sublevel → 5. An upper bound on a segment → 6. Zeros in a disk

---

## [results/erdos-contracted-zeros/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-contracted-zeros/README.md)

#### Contracted zeros of orthogonal polynomials with rapidly decaying weights

OpenAI Codex and Cinna Davis · 26 December 2026

Erdős conjectured that a weight on the real line decaying faster than every $`e^{-|x|^k}`$ forces the zeros of its orthogonal polynomials to approach the arcsine law after rescaling. **The conjecture is false.** One fixed weight gives a semicircle limit along a subsequence, even with an entire, uniformly convex potential. A different entire weight gives a point mass at zero through all degrees.

The question follows (3) on p. 146 of P. Erdős, *On the distribution of the roots of orthogonal polynomials* (1972), <https://users.renyi.hu/~p_erdos/1972-15.pdf#page=2>. V. Totik records the conjecture and credits D. S. Lubinsky with doubts about it without further regularity, <https://publicatio.bibl.u-szeged.hu/3299/1/Erdos.pdf#page=19>.

#### A single arc detects the failure

Use the measure $`w(x)\,dx`$ with $`w`$ bounded, strictly positive and measurable, and all absolute moments finite. For $`n\ge2`$ map the smallest and largest zeros $`u_n,v_n`$ of the monic degree-$`n`$ orthogonal polynomial to $`-1,1`$ by the increasing affine map. Give each mapped zero $`t`$ mass $`1/n`$. The arcsine law $`dt/(\pi\sqrt{1-t^2})`$ makes $`\arccos t`$ uniform on $`[0,\pi]`$.

In particular the open arc $`(\pi/3,2\pi/3)`$ should contain a limiting fraction $`1/3`$ of the angles. Both examples satisfy

```math
 w(x)=o(e^{-|x|^k})\qquad (|x|\to\infty)\quad\text{for every fixed }k>0.
```

* In Theorem 1, $`w=e^{-Q}`$ with $`Q`$ even and entire, $`Q''\ge2`$ on the real line and $`Q'(x)/x`$ nondecreasing for $`x>0`$. Set $`R_1=4`$, $`R_{j+1}=R_j^3`$. At degrees $`n_j=2^{R_j}R_j^4`$ the contracted law tends to $`(2/\pi)\sqrt{1-t^2}\,dt`$. The fraction in the arc tends to $`1/3+\sqrt3/(2\pi)`$.
* In the appendix the weight has narrow peaks at signed powers of two. The extreme zeros grow so much faster than most zeros that the contracted law tends to $`\delta_0`$. The fraction in the arc tends to one. This weight lacks eventual monotonicity.

#### The exact criterion for monotone tails

Suppose both $`w(x)`$ and $`w(-x)`$ are nonincreasing for $`x\ge X>0`$. Define the two radii and the width for large $`s`$ by

```math
 b_\pm(s)=\sup\{x\ge X:w(\pm x)\ge e^{-s}\},\qquad
 W(s)=b_-(s)+b_+(s).
```

Theorem 2 gives three equivalent conditions.

1. The contracted zeros converge to the arcsine law.
2. The span $`D_n=v_n-u_n`$ satisfies $`D_{\lfloor cn\rfloor}/D_n\to1`$ for every $`c>0`$.
3. The width satisfies $`W(cs)/W(s)\to1`$ for every $`c>0`$.

Then $`D_n\sim W(n)`$, and the two extremes differ from $`-b_-(sn), b_+(sn)`$ by $`o(W(n))`$ for every fixed $`s>0`$. The criterion allows jumps, unequal tails and arbitrary behavior on the central interval under the standing assumptions.

For even weights in this class it reduces to $`Q(\lambda x)/Q(x)\to\infty`$ for every $`\lambda>1`$, where $`Q=-\log w`$. This is the stronger dilation hypothesis of Erdős with the intended positive $`\varepsilon`$. Without symmetry one radius can fail to vary slowly while the sum still does.

#### Proof and sources

OpenAI Codex constructed the weights and developed the proofs. The source comparison explains the sign in the 1972 theorem and the selected degrees in the 1974 example of Erdős and Freud.

* Proof and appendix — <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-contracted-zeros/PROOF.md>
* Sources and mathematical review — <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-contracted-zeros/REVIEW.md>
**Lean status:** none. The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-contracted-zeros) groups the statements from this paper. Each theorem awaits a proof.



**Proof map**

1. The conjecture and the two main results → 2. Zeros and multiplication by the variable → 3. A fixed weight with a semicircle subsequence → 4. Polynomial bounds on an interval → 5. Necessity in Theorem 2 → 6. Sufficiency in Theorem 2 → 7. Dilation on a ray and the role of symmetry → Appendix. A different entire weight with a point-mass limit

---

## [results/erdos-faudree-rousseau-schelp-tree-splits/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-faudree-rousseau-schelp-tree-splits/README.md)

#### Complete bipartite graphs in complements of trees

OpenAI Codex and Cinna Davis · 26 December 2026

Erdős, Faudree, Rousseau and Schelp ask how large $`m=f(n)`$ can be if the complement of **every** tree on $`n`$ vertices must contain $`K_{a,b}`$ for **each** positive pair $`a+b=m`$. The two vertex sets may depend on the pair. See Problem 2 on p. 325 of <https://users.renyi.hu/~p_erdos/1988-03.pdf#page=7>.

The answer to bounded additive error is

```math
f(n)=n-\log_3 n+\log_3\log_3 n+O(1).
```

Bollobás, Chung and Graham proved the leading logarithm for the deficit $`n-f(n)`$ and developed the balanced ternary construction. See <https://fanchung.ucsd.edu/mypaps/fanpap/27bipartite.pdf#page=2> and <https://fanchung.ucsd.edu/mypaps/fanpap/27bipartite.pdf#page=7>.

#### Reading the proof

Delete $`h`$ vertices and divide the rest into two parts with no edge between them. Let $`N_h(w)`$ be the least tree order at which $`w`$ consecutive sizes of the first part are impossible. Theorem 1 gives

```math
N_h(w)=(2h+w+O(1))3^h
```

uniformly for $`h,w\ge1`$. By Theorem 2, if $`n/3^h=2h+w+O(1)`$ and a gap of width $`w`$ occurs, then for large $`h`$ the tree has three nearly equal branches at its centroid. This holds recursively through every fixed fraction below $`2/11`$ of the $`h`$ levels. Sections 2–6 prove the lower bound and this structural conclusion.

Theorem D of *The least tree order with a gap in the split sizes* determines the first order at which $`w`$ consecutive sizes can be missing. For integers $`h\ge3`$, $`w\ge1`$ and $`B_0=2h+w`$ sufficiently large,

```math
 N_h(w)=(B_0-7/6)3^h-1/2 .
```

For two width-$`w`$ gaps in one tree whose starts differ by an integer $`0\le D\le B_0/3-C`$, the least order increases by exactly $`D3^h`$, with $`C`$ absolute. The theorem describes every tree attaining that order. Corollary E counts separated starts under an order cap. The cutoffs are implicit. See <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-rousseau-schelp-tree-splits/EXACT.md>.

Section 7 gives matching witnesses and the exact vertex isoperimetric peak of each complete ternary tree. Readers interested in this special case can go from the definitions and Lemma 6 directly to the proof of Theorem 3.

Sections 8–9 narrow the deficit to two adjacent possibilities for all sufficiently large orders and give an exact $`n^{O(1)}1.88^n`$-time recurrence for every order. **The general analytic determination remains open.** At order two the original definition admits no value, and the recurrence uses the vacuous extension $`f(2)=1`$.

The [main proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-rousseau-schelp-tree-splits/PROOF.md) gives the inverse threshold. The [companion on the number of missing sizes](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-rousseau-schelp-tree-splits/SPECTRUM.md) treats simultaneous exclusions, the count at its critical scales and the diameter of trees close to the least obstruction. The [source and review notes](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-rousseau-schelp-tree-splits/REVIEW.md) explain the conventions, prior bounds, checks by hand and limits of the result.

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-faudree-rousseau-schelp-tree-splits) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. The problem and the results → 2. Passing gaps to branches → 3. Families of excluded sizes → 4. What a large defect forces → 5. Moving the deletion → 6. Rigidity near the least order → 7. Exact gaps in ternary trees with equal-order grafts → 8. Bounds at each order → 9. An exact exponential recurrence → References

---

## [results/erdos-faudree-subdivided-stars/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-faudree-subdivided-stars/README.md)

#### Matchings versus stars with one edge subdivided

OpenAI Codex and Cinna Davis · 26 December 2026

Start with a star with $`d`$ edges and insert one vertex into one edge. Call the resulting tree $`T_d`$. How many edges must a graph have to force either $`t`$ disjoint red edges or a blue $`T_d`$ in every red–blue coloring?

For every $`d\ge3`$ and $`t\ge1`$ the exact minimum is

```math
\hat r(tK_2,T_d)=(d+1)t.
```

The host can be any finite simple undirected graph. A copy may have extra edges among its vertices. Taking $`t`$ disjoint copies of the tree attains the minimum. For example, two copies of the five-vertex tree $`T_3`$ suffice, and every host with at most seven edges admits a coloring that avoids both outcomes. Lortz and Mengersen tabulate this value of eight in [Table 1, p. 11](https://ajc.maths.uq.edu.au/pdf/18/ocr-ajc-v18-p3.pdf#page=9).

#### Why fewer edges cannot work

In any host with $`m`$ edges we can meet every $`T_d`$ with at most $`\lfloor m/(d+1)\rfloor`$ vertices. Color all edges touching those vertices red. Each red matching uses a different selected vertex for each edge, and the remaining blue graph has no $`T_d`$.

The key is what can survive the deletions. A vertex may still have degree $`d`$ if all its neighbors have become leaves. This lets us count the edges needed to extend a star, even when the host has many potential centers. The proof uses the domination bound of Shan, Sohn, Yuan and Henning, Theorem 2, <https://doi.org/10.1007/s10114-009-7617-6>.

Yuan Si proved the same formula for $`t=2,\ d\ge4`$ and for $`t\ge2,\ d\ge t(t+3)/2`$ in *Size Ramsey Numbers Involving Double Stars and Brooms* (2021), Theorems 2.2.4 and 2.2.6, <https://doi.org/10.57709/23973288>. The argument here works for arbitrarily large matchings at each fixed $`d\ge3`$. We could not verify the full range of Si's 2025 article <https://doi.org/10.1142/S1793557124501365> and make no priority claim.

#### Connected examples at every feasible order

Erdős and Faudree asked for an infinite family of graphs without a universal vertex for which the ratio

```math
\hat r_\infty(G)=\lim_{t\to\infty}\frac{\hat r(tK_2,G)}{t\,e(G)}
```

equals one. Here $`e(G)`$ counts edges. See the question after Theorem 15 on p. 260 of *Size Ramsey numbers involving matchings*, <https://users.renyi.hu/~p_erdos/1984-20.pdf#page=14>.

Yaping Mao answered this question with a single edge and isolated vertices. Mao also constructed connected bipartite graphs with ratios tending to one as the order grows. See Corollaries 2.7 and 3.6, <https://arxiv.org/pdf/2604.16012#page=6> and <https://arxiv.org/pdf/2604.16012#page=11>.

We obtain equality at **each fixed order**. Take $`C_4`$ at order four, the classical case of Erdős and Faudree, and $`T_{n-2}`$ at every order $`n\ge5`$. Each graph is connected and bipartite, has maximum degree $`n-2`$, and already gives ratio one for every matching size before taking the limit. No smaller connected graph with an edge lacks a universal vertex.

OpenAI Codex developed the uniform deletion argument and wrote the proof. Separate OpenAI Codex reviews checked the argument and its sources. This is a written proof without formal verification or external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-subdivided-stars/PROOF.md>
- Mathematical review and earlier results · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-subdivided-stars/REVIEW.md>
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-faudree-subdivided-stars) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. The exact minimum → 2. A dominating set with prescribed vertices → 3. Counting the possible centers → 4. The remaining two-edge paths → 5. The connected examples and the first orders

---

## [results/erdos-fowler-sos-wilson-lines/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-fowler-sos-wilson-lines/FORMALIZATION.md)

#### Lean formalization: a sharp line bound for finite linear spaces

Source: [`ErdosFowlerSosWilsonLines.lean`](../../lean/Conjectures/ErdosFowlerSosWilsonLines.lean) and [`Core.lean`](../../lean/Conjectures/ErdosFowlerSosWilsonLines/Core.lean), namespace `ErdosFowlerSosWilsonLines`. Written proof: [`PROOF.md`](PROOF.md).

Theorem 1, Theorem 2 with constructions A, B and C as written, and the statements about two disjoint lines are verified.

#### Definitions

Points are `Fin (n ^ 2 + n + 1)` and a line family (`LineFamily n`) is a finite set of finite sets of points.

* `IsTwoDesignOn S lines`: every line is a subset of $`S`$ with at least two points, and each pair of distinct points of $`S`$ lies on exactly one line. A linear space is `IsTwoDesignOn univ lines`.
* `IsNearPencil`: a linear space with a line containing all points but one.
* `IsProjectivePlane n`: $`n\ge 2`$ and a linear space on $`n^2+n+1`$ points with all lines of size $`n+1`$.
* `IsOneLineBreak n`: a plane of order $`n`$ with one line replaced by a linear space, with at least two lines, on its points.
* `IsTwoLineBreak n` (construction A): a plane of order $`n`$ with two different lines replaced by linear spaces with exactly $`n+1`$ lines each.
* `IsPlaneDeletion n`: there are a plane of order $`n+1`$, an injection of the $`n^2+n+1`$ points into its points, and two different plane lines that each contain at most one image point, such that the lines are the preimages of plane lines with at least two points.

The first four agree with the definitions of the Prove2Me mission [`erdos-two-designs-line-bound`](../../integrations/prove2me/missions/erdos-two-designs-line-bound).

#### Theorems

**Lean excerpt**

```lean
theorem line_bound (n : ℕ) (hn : 3 ≤ n) (lines : LineFamily n)
    (hdesign : IsTwoDesignOn univ lines) (hb : 2 ≤ lines.card) (hnear : ¬ IsNearPencil lines)
    (hplane : ¬ IsProjectivePlane n lines) (hbreak : ¬ IsOneLineBreak n lines) :
    n ^ 2 + 3 * n + 1 ≤ lines.card

theorem equality_iff (n : ℕ) (hn : 5 ≤ n) (lines : LineFamily n) :
    (IsTwoDesignOn univ lines ∧ lines.card = n ^ 2 + 3 * n + 1 ∧ ¬ IsNearPencil lines ∧
        ¬ IsProjectivePlane n lines ∧ ¬ IsOneLineBreak n lines) ↔
      IsTwoLineBreak n lines ∨ IsPlaneDeletion n lines

theorem equality_possible_iff (n : ℕ) (hn : 5 ≤ n) :
    (∃ lines : LineFamily n, IsTwoDesignOn univ lines ∧ lines.card = n ^ 2 + 3 * n + 1 ∧
        ¬ IsNearPencil lines ∧ ¬ IsProjectivePlane n lines ∧ ¬ IsOneLineBreak n lines) ↔
      (∃ plane : LineFamily n, IsProjectivePlane n plane) ∨
        ∃ plane : LineFamily (n + 1), IsProjectivePlane (n + 1) plane

theorem disjoint_line_bound (n : ℕ) (hn : 3 ≤ n) (lines : LineFamily n)
    (hdesign : IsTwoDesignOn univ lines) {A B} (hA : A ∈ lines) (hB : B ∈ lines)
    (hAc : A.card = n + 1) (hBc : B.card = n + 1) (hAB : Disjoint A B) :
    n ^ 2 + 3 * n + 1 ≤ lines.card

theorem disjoint_equality_iff (n : ℕ) (hn : 5 ≤ n) :
    (∃ lines : LineFamily n, IsTwoDesignOn univ lines ∧
      lines.card = n ^ 2 + 3 * n + 1 ∧
      ∃ A ∈ lines, ∃ B ∈ lines,
        A ≠ B ∧ A.card = n + 1 ∧ B.card = n + 1 ∧ Disjoint A B) ↔
    (∃ plane : LineFamily (n + 1), IsProjectivePlane (n + 1) plane)

theorem disjoint_line_bound_of_no_plane (n : ℕ) (hn : 5 ≤ n)
    (hno : ¬ ∃ plane : LineFamily (n + 1), IsProjectivePlane (n + 1) plane)
    (lines : LineFamily n) (hdesign : IsTwoDesignOn univ lines) {A B} (hA : A ∈ lines)
    (hB : B ∈ lines) (hAc : A.card = n + 1) (hBc : B.card = n + 1) (hAB : Disjoint A B) :
    n ^ 2 + 3 * n + 2 ≤ lines.card
```

The statements of `line_bound` and `disjoint_equality_iff` are the two goals of the Prove2Me mission.

#### Constructions B and C

`AffinePlane q` is an affine plane of order $`q`$, given by its $`q+1`$ parallel classes. Constructions B and C are stated from it as in the written proof, up to a relabelling of the points.

| Lean theorem | Statement |
|---|---|
| `planeDeletion_iff` | for $`n\ge3`$, `IsPlaneDeletion` is equivalent to construction B or C |
| `equality_iff_written` | for $`n\ge5`$, the equality cases are exactly constructions A, B and C |
| `disjoint_classification` | for $`n\ge5`$, equality with two disjoint lines of size $`n+1`$ occurs exactly in construction C |
| `deBruijn_erdos_eq`, `replacement_nearPencil_or_plane` | each replacement in construction A is a near pencil or a projective plane |
| `exists_plane_of_prime` | there is a projective plane of every prime order |

#### Not covered

* The existence of projective planes of composite order. The equality statements are equivalences with the existence of a plane.
* The exact minimum for disjoint lines when there is no plane of order $`n+1`$, which the written result also leaves open.
* The remarks in the written pages on the theorems of Totten and Batten and on earlier examples.

#### Differences from the written proof

* The de Bruijn–Erdős inequality comes from Mathlib (`Configuration.HasLines.card_le`). Its equality case is proved in the module.
* The missing pairs in the case $`D=2`$ are reconstructed by the counting argument noted in the review, without a Gram representation.
* The completion of Section 8 adds two coordinates to the rows. The plane obtained from all $`n+2`$ coordinates is written down directly in dual form (`dual_plane`), without first forming the affine plane.

#### Check

From `lean/`:

```sh
lake build Conjectures.ErdosFowlerSosWilsonLines
```

The theorems above depend only on `propext`, `Classical.choice` and `Quot.sound`. The files use no `sorry` and no `native_decide`.


---

## [results/erdos-fowler-sos-wilson-lines/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-fowler-sos-wilson-lines/README.md)

#### A sharp line bound for finite linear spaces

**OpenAI Codex and Cinna Davis**

Let $`n\ge 3`$ be an integer. On $`v=n^2+n+1`$ points take $`b\ge 2`$ lines of size at least two, with every pair of points on exactly one line. Unless the space is a projective plane, a near pencil, or a projective plane with one line broken up, we prove

```math
b\ge n^2+3n+1.
```

A near pencil has a line of size $`v-1`$. A break replaces one line by any nontrivial linear space on its own points. For example, breaking two lines of a projective plane of order $`n`$ into near pencils adds $`2n`$ lines, attaining the bound. There is no prime-power hypothesis.

This answers Problem 1 of P. Erdős, J. C. Fowler, V. T. Sós and R. M. Wilson, *On 2-designs*, Journal of Combinatorial Theory, Series A **38** (1985), 131–142, <https://doi.org/10.1016/0097-3165(85)90064-0>. On p. 141 they ask for $`b\ge n^2+3n+O(1)`$ under the exclusions of Theorem 4 on p. 133. See <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=11> and <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=3>.

The condition $`b\ge 2`$ matters. The definition on p. 131 alone admits the single full line. The minimum-line discussion on p. 132 invokes $`b>1`$, and the proof of Lemma 1 on p. 135 calls the one-line case degenerate. See <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=1>, <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=5>.

#### When equality is possible

For $`n\ge 5`$ we classify all spaces attaining the bound under the stated exclusions. One construction breaks two lines in a plane of order $`n`$. The others use $`n`$ parallel classes in an affine plane of order $`n+1`$. Thus equality is possible exactly when there is a projective plane of order $`n`$ or $`n+1`$. The proof forces the degree restrictions under which earlier theorems of Totten and Batten already give the latter embedding. See <https://doi.org/10.1017/S1446788700013331> and <https://doi.org/10.1017/S1446788700034595>.

Problem 5 asks for the minimum or a better estimate when two disjoint lines each have size $`n+1`$, <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=12>. The same lower bound holds for every $`n\ge 3`$. An affine plane of order $`n+1`$ attains it after deleting all but one point of a line and dropping the singleton. Metsch records both this example and the two-break example in *Linear Spaces with Few Lines*, Section 9, p. 86, <https://doi.org/10.1007/BFb0083254>.

For $`n\ge 5`$ the disjoint-line minimum equals $`n^2+3n+1`$ if and only if a projective plane of order $`n+1`$ exists. Without such a plane we obtain $`b\ge n^2+3n+2`$. The exact higher minimum is undetermined here.

#### Proof and verification

OpenAI Codex developed the argument and wrote the proof. The key rank estimate uses only the lines through points of minimum possible degree in the case of maximum line size $`n+1`$. Selecting every line of that size can fail because two of them may be disjoint.

Separate written reviews covered the lower bound and the equality argument. The proof includes the incidence and completion lemmas it uses. The results are also [proved in Lean](FORMALIZATION.md).

* Proof and constructions A–C · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-fowler-sos-wilson-lines/PROOF.md>
* Source comparisons and review · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-fowler-sos-wilson-lines/REVIEW.md>
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-two-designs-line-bound) holds statements with proof placeholders.



**Proof map**

1. The constructions → 2. Two elementary facts about planes → 3. Bounding the longest line → 4. A rank bound for intersecting lines → 5. Three points of minimum degree → 6. The remaining degree patterns → 7. Recovering the groups with marks present → 8. Completing the rows to a plane

---

## [results/erdos-galvin-hajnal-strong-valency/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-galvin-hajnal-strong-valency/README.md)

#### Strong valency and countable colorings

OpenAI Codex and Cinna Davis · 26 December 2026

In Problem 1 (1975, p. 441), every edge is an uncountable subset of $\omega_1$. If no uncountable family of edges has all pairwise intersections equal to the same singleton, is there a countable coloring with no monochromatic edge? See <https://users.renyi.hu/~p_erdos/1975-24.pdf#page=17>.

The transversal hypothesis gives an affirmative answer. Among $\aleph_2$ functions $\omega_1\to\omega$ with pairwise countable agreement sets, one can choose a single function and refine it to a proper countable coloring. Solovay's theorem and Galvin's argument supply such functions under $V=L$, so the affirmative answer is consistent relative to ZFC alone. Woodin's consistency theorem and Máté's conditional counterexample give the other direction. The question is independent of ZFC assuming the consistency of ZFC with infinitely many Woodin cardinals.

#### Which implication is new here

The key step is to turn countably many exceptional rows at each vertex into one coloring of the entire hypergraph. We discard at most $\aleph_1$ of the $\aleph_2$ rows. For a remaining row, each vertex has a countable initial segment that meets the rest of any monochromatic edge through it. Dividing $\omega_1$ into countable intervals closed under these bounds gives a second coordinate that separates two points of each such edge.

The original paper already credits Máté with the conditional counterexample. The consistency of a suitable dense ideal follows from Woodin's theorem. These results supply an upper bound on the consistency strength needed for a negative answer. Its exact strength remains unresolved here.

* [Proof of the global coloring and both consistency implications](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-galvin-hajnal-strong-valency/TRANSVERSALS.md)
* [Sources, comparisons and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-galvin-hajnal-strong-valency/SOURCES.md)
* [Earlier reduction to colorings of vertex links](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-galvin-hajnal-strong-valency/LOCAL-COLORINGS.md)

The proposed Lean statement covers the transversal implication and awaits proof. Independent mathematical reviews checked both directions of the relative consistency argument.
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-galvin-hajnal-strong-valency) is a statement with a proof placeholder. The result has a written proof only.



---

## [results/erdos-girth-six/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-girth-six/README.md)

#### The girth-six question of Erdős, Faudree, Gyárfás and Schelp

OpenAI Codex and Cinna Davis · 26 December 2026

**For every $`n\ge 26`$ there is a simple graph on $`n`$ vertices with $`2n-7`$ edges, girth six and minimum degree three in which every nonempty proper induced subgraph has a vertex of degree at most two.** We give examples at orders 14 and 24 as well. All the examples just described are bipartite except the one at 27.

This answers the unnumbered infinitude question on p. 199 of *Cycles in graphs without proper subgraphs of minimum degree 3* (1988), <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=5>. The authors had already excluded $`2n-6`$ edges and stated existence for infinitely many orders at $`2n-8`$. Their Example 5 on p. 198 explains why we read “proper subgraph” as a subgraph on fewer vertices, equivalently a proper induced subgraph for this purpose. See <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=4>. The separate cycle-length conjecture on p. 195 has $`2n-2`$ edges.

#### What changes if deleting edges alone is allowed?

For finite simple graphs of girth at least six, forbid every nonempty proper subgraph of minimum degree at least three, including a proper spanning one. The sharp maximum for $`n\ge 10`$ is then

```math
\begin{cases}
21=2n-7 & n=14,
\\ 2n-8 & n\ne 14.
\end{cases}
```

For $`n\ge10`$, only the Heawood graph attains $`2n-7`$ under this reading. At all the other orders the lower count is attained by 2-degenerate graphs. The source definition allows the host to have minimum degree two. Among literal maximizers there are three isomorphism types at 10, one at each order from 11 to 14, and at least two at every larger order.

#### How the proof works

Deleting one edge from the Heawood graph leaves a graph in which no subgraph has minimum degree three. Attach a path so that all its vertices have degree three. Any subgraph of minimum degree at least three must then contain the path and its neighbours. The choice of neighbours forces all the old vertices while keeping short cycles out.

Conversely, reversing a deletion order shows that every graph attaining $`2n-7`$ above order 14 under the induced condition contains this same starting graph as an induced subgraph. At equality the whole graph has minimum degree three. Under the literal condition, deleting an edge between vertices of degree at least four would preserve this minimum. The resulting restrictions rule out every possible final insertion.

The order bound 26 is sufficient. We do not claim it is the least possible threshold or give a complete list of orders for the induced condition.

#### Proof and checks

* Written proof and explicit constructions, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-girth-six/PROOF.md>
* Source checks, mathematical review and limits of the literature search, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-girth-six/REVIEW.md>

OpenAI Codex developed the constructions and the classification, wrote the proof and checked the arguments in separate review passes. The finite cases are given directly. This is a written proof. It uses no computational enumeration.
**Lean status:** none. The written proofs have separate formalization goals. Each theorem is a statement with a proof placeholder.

[erdos-girth-six-induced](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-girth-six-induced) · [erdos-girth-six-literal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-girth-six-literal)



**Proof map**

1. Statement and interpretation → 2. The edge bound and the deletion order at equality → 3. Constructions for the induced condition → 4. Why the Heawood graph occurs → 5. The literal condition excludes every larger equality case → 6. Attainment and uniqueness at the lower bound

---

## [results/erdos-hajnal-countable-cliques/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-hajnal-countable-cliques/README.md)

#### Countable cliques in finite edge partitions on $`\omega_1`$

OpenAI Codex and Cinna Davis · 26 December 2026

Under the continuum hypothesis we construct a graph on $`\omega_1`$ and color its edges red and blue. In every uncountable set of vertices the graph contains a clique of each countable order type. Both colors reach $`\omega+1`$ in each such set. Neither reaches $`\omega+2`$ anywhere.

The order is the usual order of the ordinals. A clique of type $`\omega+2`$ consists of an increasing infinite sequence followed by two more points, with every pair joined. Its last two points explain the cutoff in the construction.

#### Which question this answers

P. Komjáth, *The Erdős–Hajnal problem list* (2025), Problem IV, <https://doi.org/10.1017/bsl.2025.1>, asks about a graph $`X\subseteq[\omega_1]^2`$ containing cliques of every countable order type inside every uncountable subset of $`\omega_1`$. If its edges are split into finitely many parts, must a single part contain cliques of every countable order type? Those cliques can lie anywhere in $`\omega_1`$.

**The answer is independent of ZFC, assuming ZFC is consistent.** CH implies a negative answer with two parts. For the positive direction, Todorčević's consistency theorem gives all the partition relations $`\omega_1\to(\omega_1,\alpha)^2`$ for countable $`\alpha`$ simultaneously. In that model one part works even under the weaker hypothesis that every uncountable set contains an edge. The same reduction with the Erdős–Rado theorem guarantees $`\omega+1`$ in ZFC. This is the sharp unconditional bound.

The original printing has a different conclusion. On p. 283 of Erdős and Hajnal (1974), Problem IV, <https://users.renyi.hu/~p_erdos/1974-36.pdf#page=15>, the hypothesis uses $`\alpha\lt\omega_1`$ and the conclusion uses $`\alpha\lt\omega`$. This asks only for all finite sizes. By infinite Ramsey, coloring the pairs of an $`\omega`$-clique gives one infinite monochromatic subset, which supplies every finite size.

#### What the construction embeds

In fact every uncountable set induces copies of **all** countable well-ordered red-blue graphs omitting monochromatic $`\omega+2`$. The copies preserve order, colors and nonedges. To see why this gives the required cliques, inject any countable ordinal into the natural numbers. Color a pair red when the injection increases along it and blue when it decreases. Red cliques have type at most $`\omega`$, and blue cliques are finite. This complete colored graph is therefore among the patterns that occur in every uncountable set.

We assign an ordinal to each finite monochromatic clique of at least three points. Adding a point immediately before its final pair must decrease the ordinal. A monochromatic $`\omega+2`$ would force an infinite descent. To embed a permitted graph we first prepare successive countable sets of candidates in ordinal order. We then choose the images in an enumeration with only finitely many previous choices at each step. The construction preserves enough candidates to make a choice below previously chosen points.

#### Sources and proof status

The endpoint is Erdős and Rado, Corollary 1 to Theorem 34, <https://users.renyi.hu/~p_erdos/1956-02.pdf#page=33>. The positive consistency input is S. Todorčević, Theorems 1 and 5, <https://doi.org/10.1090/S0002-9947-1983-0716846-0>. For the earlier use of a finite bound at the final pair see P. Komjáth, <https://matwbn.icm.edu.pl/ksiazki/fm/fm155/fm15517.pdf#page=2>.

OpenAI Codex developed the direct CH construction and wrote the proof. Separate OpenAI Codex reviews checked the underlying argument and source statements. This is a written result without Lean verification or external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hajnal-countable-cliques/PROOF.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hajnal-countable-cliques/REVIEW.md>
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-hajnal-countable-cliques) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. The counterexample under CH → 2. Finite diagrams and the last pair → 3. Constructing the graph → 4. Choices inside an arbitrary uncountable set → 5. Embedding the countable graph → 6. The sharp ZFC guarantee → 7. Positive consistency and independence

---

## [results/erdos-hajnal-finite-coloring-number/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-hajnal-finite-coloring-number/README.md)

#### The sharp finite coloring number bound at $`\aleph_{\omega+1}`$

OpenAI Codex and Cinna Davis · 26 December 2026

A graph on $`\aleph_{\omega+1}`$ vertices can have coloring number **four** even though every subgraph on at most $`\aleph_\omega`$ vertices has coloring number at most **three**. More generally, for each finite $`k\ge 2`$ the largest possible coloring number under the local bound $`k`$ is

```math
 2k-2.
```

The examples exist in ZFC. In each example a finite induced subgraph already attains the local bound $`k`$.

**This answers two formulations of one question in the negative.** In 1966 P. Erdős and A. Hajnal asked whether some finite $`k\ge 3`$ allows an improvement below $`2k-2`$ at this cardinal. See Problem 10.3, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=26>. Their 1971 Problem 49 assumes the generalized continuum hypothesis and asks for a bound $`\ell\lt 2k-2`$ in the notation of Symbol VII, <https://users.renyi.hu/~p_erdos/1971-28.pdf#page=21> and <https://users.renyi.hu/~p_erdos/1971-28.pdf#page=22>. They attribute the underlying question to R. Rado.

The universal upper bound is Erdős and Hajnal’s Theorem 9.1, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=20>. It needs only the finite subgraphs. The issue here is whether equality can persist when the local hypothesis also covers **every** smaller infinite subgraph, including those of size $`\aleph_\omega`$.

#### Why an order exists on every smaller subgraph

Coloring number at most $`k`$ means that the vertices can be well-ordered so that each has fewer than $`k`$ earlier neighbors. At $`k=2`$ a single edge and isolated vertices suffice. For $`k\ge 3`$ we take many copies of a countable graph of Erdős and Hajnal. Each copy has a private core and two types of leaves. Leaves in different copies can represent the same vertex.

To get the local bound, it suffices at each copy to leave all but finitely many leaves of one type until after its core. Sections 2–3 construct the sets of shared vertices using a theorem of M. Magidor and S. Shelah. For any collection of fewer than $`\aleph_{\omega+1}`$ copies, we can order the copies so that each has one type with only finitely many leaves already used. The type may depend on the copy and on the collection.

For a small vertex set, we need only the copies whose cores it meets. A shared vertex can belong to many additional copies. None of those copies contributes an edge on the chosen vertices, since every edge touches its own core.

#### Why a global order costs more

In any proposed order witnessing a bound of $`2k-3`$, every copy would need a leaf that comes later than its neighbor in that copy. Choose one per copy. A shared vertex can be chosen at most $`2k-4`$ times, since each choice contributes a distinct earlier neighbor. But two applications of the pressing-down lemma show that **every** such choice function has an infinite fiber.

The proof also gives an order witnessing $`2k-2`$ directly. Put all shared vertices first, then list the cores in their natural orders.

#### Sources and proof status

The countable graph and the use of overlapping copies come from Erdős and Hajnal, Lemmas 10.4–10.5, <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=26> and <https://users.renyi.hu/~p_erdos/1966-07.pdf#page=28>. Sections 4–5 give the edges and verify the orders. The set-theoretic input is Magidor and Shelah’s §1, Theorem 4, <https://shelah.logic.at/files/95399/204.pdf#page=5> and <https://shelah.logic.at/files/95399/204.pdf#page=6>. Their Corollary 5 and proof of Theorem 1 use products and pressing down. S. Shelah’s Theorem 3.10 gives a general precedent for the ordering of smaller families, <https://shelah.logic.at/files/95824/161.pdf#page=22> and <https://shelah.logic.at/files/95824/161.pdf#page=23>.

OpenAI Codex wrote the proof and the comparison with earlier work. Separate OpenAI Codex readings checked the underlying construction and source statements. This is a written proof without Lean verification or external refereeing. The source comparison makes no priority claim.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hajnal-finite-coloring-number/PROOF.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hajnal-finite-coloring-number/REVIEW.md>

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-hajnal-finite-coloring-number) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. The two formulations → 2. Two countable sets at each index → 3. Ordering any smaller family → 4. A countable graph with two types of leaves → 5. The blocks for larger bounds → 6. Identifying equal labels

---

## [results/erdos-hajnal-ordinal-pentagon/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-hajnal-ordinal-pentagon/README.md)

#### A relative counterexample to Erdős’s ordinal pentagon problem

OpenAI Codex and Cinna Davis · 26 December 2026

Erdős asked whether every graph on $`\alpha=\omega_1^{\omega+1}`$ contains a pentagon or an independent set of order type $`\alpha`$. A pentagon consists of five distinct vertices joined cyclically, with any extra edges allowed. The independent set must have the prescribed order in the original well-order. Just one of the $`\omega_1`$ consecutive columns of type $`\omega_1^\omega`$ already has the cardinality of the whole graph.

**Adding $`\aleph_1`$ Cohen reals to any ground model of ZFC gives a counterexample.** The resulting graph has neither a triangle nor a pentagon. Each column is independent, yet no independent set has type $`\alpha`$. The same existence conclusion holds after adding any uncountable number of Cohen reals.

The forcing with $`\aleph_1`$ coordinates preserves CH if it holds initially. Thus if ZFC is consistent, even ZFC + CH cannot prove the proposed positive relation. **The original truth question remains open.** The construction does not prove failure in ZFC or from CH alone. Independence would also require a model of the positive relation.

#### Why five is the boundary

In ZFC, a graph on $`\alpha`$ has an independent set of type $`\alpha`$ whenever the vertices within distance three of each center admit a finite coloring. A graph omitting any one fixed odd cycle of length at least seven has this property. In the Cohen example every ball of radius two is bipartite, but some ball of radius three has infinite chromatic number.

This gives the exact list of ordinary cycle lengths for which the positive assertion is provable in ZFC, assuming consistency.

- All even lengths from four onward follow from the complete bipartite alternative of Erdős, Hajnal and Milner. See Laver, p. 116, <https://www.cs.umd.edu/~gasarch/TOPICS/ramseydegrees/LaverSca.pdf#page=22>.
- All odd lengths from seven onward follow from the radius-three theorem and the level ordering of Erdős, Faudree, Rousseau and Schelp, <https://users.renyi.hu/~p_erdos/1978-18.pdf#page=4>.
- The triangle assertion is false in ZFC by Larson, <https://doi.org/10.1007/BF02762052> and <https://people.clas.ufl.edu/jal/files/jal30g.pdf#page=150>. For the pentagon we obtain relative consistency of failure.

#### How the graph is built

Each column is divided into successive levels of types $`\omega_1,\omega_1^2,\omega_1^3,\ldots`$. We allow edges to go forward in column and down in level, subject to inequalities on ordinal labels. These restrictions give a countable coloring by level.

Above any fixed level, a proposed independent set of full type must meet some higher level uncountably often in each of unboundedly many columns. We use this twice to choose endpoints in two finite graphs. Keeping a copy of one graph inside the other lets us map their union into a graph already known to omit triangles and pentagons. One endpoint lies at distance at least three from the common vertices and the other at distance at least two. Adding the edge between them therefore cannot close a pentagon.

#### Sources and proof status

Erdős posed the problem in 1975, Section I, p. 183, <https://users.renyi.hu/~p_erdos/1975-33.pdf#page=1>. He credits Hajnal and himself with the positive result for $`\omega_1^\omega`$ in Section 2, p. 135, <https://users.renyi.hu/~p_erdos/1982-24.pdf#page=5>. Komjáth and Shelah’s Theorem 5 gives a forcing precedent, <https://shelah.logic.at/files/95727/303.pdf#page=7>. Their Theorem 7 gives a positive result at $`\omega_1^2`$, <https://shelah.logic.at/files/95727/303.pdf#page=9>.

OpenAI Codex developed the forcing construction and the radius-three argument and wrote the proof. Separate OpenAI Codex reviews examined the finite conditions, the Cohen equivalence and the source statements. This is a written partial result without Lean verification or external refereeing.

- Paper · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hajnal-ordinal-pentagon/PENTAGON.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hajnal-ordinal-pentagon/REVIEW.md>

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-hajnal-ordinal-pentagon) is a statement with a proof placeholder. The result has a written proof only.



---

## [results/erdos-hanani-signed-cesaro/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-hanani-signed-cesaro/FORMALIZATION.md)

#### Lean formalization of the signed Cesàro construction

The written result is [PROOF.md](PROOF.md). The root module is [ErdosHananiSignedCesaro.lean](../../lean/Conjectures/ErdosHananiSignedCesaro.lean). All names below are in the namespace `ErdosHananiSignedCesaro`.

#### What the definitions model

[Framework.lean](../../lean/Conjectures/ErdosHananiSignedCesaro/Framework.lean) defines the objects of §1.

* `cesaroMean a ε N` is the average of the first $`N`$ partial sums of $`\sum_{j\ge1}\varepsilon_ja_j`$. The value at index zero is not used.
* `cesaroAttainable a` is $`SC(a)`$: all finite limits of those averages over sign sequences with values in $`\{-1,1\}`$.
* `evenIntegers` is $`2\mathbb Z`$ inside the reals.
* `IsLSeries δ a n` says that $`\delta\gt0`$, that `n` is a strictly increasing sequence of positive indices, that $`a_j\ge0`$, that $`a_{n_i}\ge\delta`$ and that $`a_j=0`$ away from the range of `n`.

#### Main statements

The theorem of §1 is `main_theorem`.

**Lean excerpt**

```lean
theorem main_theorem (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ < 1) :
    ∃ a : ℕ → ℕ, ∃ n : ℕ → ℕ,
      IsLSeries 1 (fun j => (a j : ℝ)) n ∧ Tendsto n atTop atTop ∧
      cesaroAttainable (fun j => (a j : ℝ)) = evenIntegers ∧
      (fun i => (a (n i) : ℝ)) =o[atTop] (fun i => (n i : ℝ) ^ (1 - γ)) ∧
      (γ = 0 → n = Nat.succ) ∧
      (0 < γ → (fun i => (n (i + 1) : ℝ) - n i) =o[atTop] (fun i => (n i : ℝ) ^ γ))
```

| Lean name | Statement |
| --- | --- |
| `full_support` | There are positive integers $`a_j=o(j)`$, $`j\ge1`$, with $`SC(a)=2\mathbb Z`$. |
| `rescale` | If $`a`$ has lower bound one and $`SC(a)=2\mathbb Z`$, then for $`0\lt\delta\le c`$ the sequence $`ca`$ has lower bound $`\delta`$ and $`SC(ca)=2c\mathbb Z`$, which is neither empty nor the whole line. |
| `problem_four_a_false` | Part (a) of Problem 4 of Erdős and Hanani has a negative answer for every $`0\lt\gamma\lt1`$. |
| `problem_four_b_false` | Part (b) has a negative answer for every $`0\le\gamma\lt1`$. |
| `signingConjecture_false` | The signing conjecture recorded by Erdős in 1961, stated as `SigningConjecture`, is false. |
| `signingConjecture_iff` | That conjecture is equivalent to `FullSupportPartB`, part (b) at $`\gamma=0`$ for full support. |
| `identity_one` | Identity (1). |

#### The separate constructions

* §2. `short_example` gives gaps at most $`2n_i^{1/2}`$ and terms at most $`n_i^{3/8}`$ with $`SC(a)=2\mathbb Z`$. `short_example_isLittleO` states the consequence with little-o of $`n_i^{9/16}`$ and $`n_i^{7/16}`$.
* §§3 and 4. `block_lemma` gives, for each $`D\ge10`$, arbitrarily large even $`M`$ and nonzero integers $`c_0,\ldots,c_{M+1}`$ with total zero, $`\lvert c_j\rvert\le32M/D`$, error sum at most $`1/D`$ and $`\lvert x_k\rvert\le56/D`$ for $`k\le M`$. The limit (5), in the form of `numbers_small`, is proved in [BlockNumbers.lean](../../lean/Conjectures/ErdosHananiSignedCesaro/BlockNumbers.lean); the induction of §4 is in [Block.lean](../../lean/Conjectures/ErdosHananiSignedCesaro/Block.lean).
* §5. `full_range` is the infinite sequence, in [FullRange.lean](../../lean/Conjectures/ErdosHananiSignedCesaro/FullRange.lean).
* §6. `power_saving` takes $`0\lt\alpha`$ and $`\max\{1-2\alpha,2(1-\alpha)/3\}\lt\beta\lt1-\alpha`$ and gives gaps $`O(n_i^\alpha\log n_i)`$, terms $`O(n_i^\beta)`$ and $`SC(a)=2\mathbb Z`$. `power_saving_interior` gives, for every $`0\lt\gamma\lt1`$, both bounds with powers strictly below $`\gamma`$ and $`1-\gamma`$. It uses [Cells.lean](../../lean/Conjectures/ErdosHananiSignedCesaro/Cells.lean) and [PowerSaving.lean](../../lean/Conjectures/ErdosHananiSignedCesaro/PowerSaving.lean) and does not use the block lemma.

#### Differences from the written argument

The statements above are those of the written result. Some internal estimates are proved differently.

* In §4 the bound on the set-aside sites uses a larger constant than (10); $`M`$ is chosen accordingly.
* In §6 the indicator of $`\lVert qx\rVert\le s`$ is replaced by the triangle function of half-width $`s`$, the divisor sums are bounded using $`\tau(n)^K=O_K(n)`$ for a large fixed $`K`$, and the moving-interval argument is an instance of the general theorem `Blocks.limit_even`.

#### Further claims of the written pages

| Lean theorem | Statement |
|---|---|
| `identity_one_middle`, `identity_one_tendsto` | the middle equality of identity (1) and the limit of its left side |
| `explicit_1961` | the explicit counterexample to the 1961 conjecture |
| `main_theorem_delta` | the theorem with any positive lower bound, keeping both growth bounds |
| `product_littleO` | the review's remark on the product bound |

#### Not covered

The positive answer to part (a) at $`\gamma=1`$ is Corollary 1(a) of Erdős and Hanani and is not formalized here. The unrestricted examples from earlier work mentioned in the landing page are not formalized either. The other calculations on the review page and the internal estimates of the proof are not all stated as separate theorems. No published theorem is taken as a hypothesis.

#### Checks

The modules compile with `lake env lean -j1 -DwarningAsError=true -M4500`. The main statements depend only on `propext`, `Classical.choice` and `Quot.sound`.


---

## [results/erdos-hanani-signed-cesaro/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-hanani-signed-cesaro/README.md)

#### Signed Cesàro sums under the gap and size bounds of Erdős and Hanani

OpenAI Codex and Cinna Davis · 26 December 2026

There is a sequence of **positive integers** $`a_n=o(n)`$ for which changing signs gives exactly the even integers as finite Cesàro sums. One choice of signs gives zero. No choice gives one.

Here a Cesàro sum is the limit of the averages of the first $`N`$ partial sums. We choose a single infinite sequence of signs and keep the terms in their original order. Write $`SC(a)`$ for the set of all such limits.

#### The question of Erdős and Hanani

Allow zeros. Suppose the positive terms occur at $`n_1\lt n_2\lt\cdots`$ and are bounded below by a fixed $`\delta\gt0`$. Put $`g_i=n_{i+1}-n_i`$. In Problem 4 of *On C₁-summability of series* (1962), p. 11, Paul Erdős and Haim Hanani ask whether $`SC(a)`$ must be empty or the whole real line under either of the following conditions. <https://users.renyi.hu/~p_erdos/1962-11.pdf#page=11>

| Part | Exponents | Gaps | Terms |
| --- | --- | --- | --- |
| (a) | $`0\lt\gamma\le1`$ | $`o(n_i^\gamma)`$ | $`O(n_i^{1-\gamma})`$ |
| (b) | $`0\le\gamma\lt1`$ | $`O(n_i^\gamma)`$ | $`o(n_i^{1-\gamma})`$ |

For **each fixed** $`0\lt\gamma\lt1`$ we construct one sequence satisfying both little-o bounds with $`SC(a)=2\mathbb Z`$. The sequence can depend on $`\gamma`$. At $`\gamma=0`$ the positive integer example above answers (b) negatively even with $`g_i=1`$. At $`\gamma=1`$ Erdős and Hanani already proved that (a) gives the whole line, by Corollary 1(a). <https://users.renyi.hu/~p_erdos/1962-11.pdf#page=6>

The example without zeros also disproves the general signing conjecture of Erdős and Hanani recorded in Erdős’s *Some unsolved problems* (1961), IV.10, p. 250. Take the terms with the signs that give zero. The resulting series is already Cesàro summable and every term has absolute value at least one. Changing its signs still gives just $`2\mathbb Z`$. <https://users.renyi.hu/~p_erdos/1961-22.pdf#page=30>

#### How the construction works

If the averages tend to $`t`$, so does the average of the partial sums numbered $`N+1`$ through $`2N`$. On selected intervals we make this last average close to an even integer for **every** signing. The main difficulty is to keep all the intermediate averages small for **one** signing while putting a nonzero term at every index.

The construction in Erdős and Hanani’s Theorem 4 already yields $`SC(a)=2\mathbb Z`$ without the strict growth bounds. See <https://users.renyi.hu/~p_erdos/1962-11.pdf#page=11>. Another unrestricted example follows from Jaime Nistal’s sparse-pair formula, Lemma 3 of *Analytic-complete attainable sets for signed Cesàro-summable series*. The gap and term bounds are essential here. <https://conjectures.nist.al/papers/erdos-hanani-1962-problem5/paper.pdf#page=2>

* For a short example at $`\gamma=9/16`$, see §§1–2 of the proof. Sections 3–5 cover the full range, including the case without zeros. Section 6 gives a separate proof with power savings for interior exponents. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hanani-signed-cesaro/PROOF.md>
* Source comparison, earlier work and mathematical checks appear at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hanani-signed-cesaro/REVIEW.md>.

OpenAI Codex developed the constructions, wrote the proof and checked the arguments in separate review passes.
**Lean status:** complete. The results of the paper are [proved in Lean](FORMALIZATION.md). The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-hanani-problem-four) groups the statements with proof placeholders.



**Proof map**

1. The statement and two facts about signs → 2. A short example at $`\gamma=9/16`$ → 3. A finite construction for full support → 4. Choosing the signed integers → 5. The infinite sequence and the 1961 conjecture → 6. A separate construction with power savings

---

## [results/erdos-harary-klawe-residual-graphs/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-harary-klawe-residual-graphs/FORMALIZATION.md)

#### Lean formalization of the connected residual graph theorem

[Lean source](../../lean/Conjectures/HararyKlaweResidualGraphs.lean), namespace `HararyKlaweResidualGraphs`.

The formalization covers the main theorem of [the written proof](PROOF.md) and the bounds for the least cutoff in [the review](REVIEW.md). It contains no `sorry` and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

#### Definitions

A move at a vertex $`v`$ of the surviving set keeps the vertices of that set which differ from $`v`$ and are not adjacent to it. The predicate `ResidualOn G n k S` says that every sequence of fewer than $`k`$ moves in $`S`$ leaves a nonempty set and every sequence of $`k`$ moves leaves an induced copy of $`K_n`$. `IsConnectedResidual m n G` adds connectivity of the initial graph. `productGraph m n` is Mathlib's box product of the complete graphs on $`m+1`$ and $`n+m`$ vertices. These match the definitions of the prove2me goal for this result.

The 1980 paper does not say that the graphs in the recursion are nonempty. As in the review, we require it; otherwise $`K_1`$ would qualify for every $`m\ge2`$.

#### Main theorem

**Lean excerpt**

```lean
theorem connected_residual_minimum (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hlarge : 2 * m * (m + 1) < n) :
    IsConnectedResidual m n (productGraph m n) ∧
    Nat.card (Fin (m + 1) × Fin (n + m)) = (m + 1) * (n + m) ∧
    ∀ (V : Type*) (G : SimpleGraph V), Finite V → IsConnectedResidual m n G →
      (m + 1) * (n + m) ≤ Nat.card V ∧
      (Nat.card V = (m + 1) * (n + m) ↔
        Nonempty (SimpleGraph.Iso G (productGraph m n)))
```

For positive $`m, n`$ with $`n \gt 2m(m+1)`$ the product is connected and residual, every finite connected residual graph has at least $`(m+1)(n+m)`$ vertices, and a graph attains this order exactly when it is isomorphic to the product. This has the same statement as the prove2me goal `Prove2MeErdosHararyKlawe.connected_residual_minimum`.

`classification` is the underlying step: a finite connected residual graph with at most $`(m+1)(n+m)`$ vertices is isomorphic to the product.

#### Least cutoff

`UniqueMinimizer m n` says that every finite connected residual graph with at most $`(m+1)(n+m)`$ vertices is isomorphic to the product. `cutoffs m` is the set of $`N`$ such that this holds for every $`n \ge N`$. The graphs in `UniqueMinimizer` have vertex types in `Type`.

**Lean excerpt**

```lean
theorem cutoff_bounds (m : ℕ) (hm : 0 < m) :
    ∃ P, IsLeast (cutoffs m) P ∧ 1 + max (2 * (m + 1)) ((m ^ 2 + 1) / 2) ≤ P ∧
      P ≤ 2 * m * (m + 1) + 1

theorem cutoff_one : IsLeast (cutoffs 1) 5
```

The lower bound uses two families.

- `tie`: for every $`m \ge 1`$ there is a connected residual graph with $`n = 2(m+1)`$ and the order of the product which is not isomorphic to it. It replaces each vertex of Example 3 of Erdős, Harary and Klawe by a clique of order $`m+1`$. The paper states without proof that Example 3 is $`m`$-$`K_2`$-residual; `example3_res` proves it, by induction on the graph with three vertices added at each step.
- `quadratic`: for $`m \ge 2`$ and $`n \ge 2`$ there is a connected $`m`$-$`K_n`$-residual graph of order $`4n+(m-1)(n+1)`$ which is not isomorphic to the product. The bound `lower_cutoff` takes $`n = \lfloor (m^2+1)/2 \rfloor`$ when $`m \ge 5`$. There $`n`$ exceeds $`2(m+1)`$ and the order is at most that of the product.

Both proofs of non-isomorphism use two adjacent vertices with the same other neighbors, which the product does not have. The review argues instead from non-regularity and, for $`m = 1`$, from a 5-cycle in the complement.

#### Why exact clique sizes are needed

`marked_cliques` treats $`m+1`$ cliques of order $`n+1`$ with one vertex of each marked and the marked vertices joined, for $`n \ge 1`$. It is connected, every independent set of fewer than $`m`$ vertices leaves a vertex, and every independent set of $`m`$ vertices leaves a clique of order at least $`n`$. It has $`(m+1)(n+1)`$ vertices, which is fewer than $`(m+1)(n+m)`$ when $`m \ge 2`$. `marked_cliques` states these three properties in terms of independent sets; the vertex count is that of the type `Fin (m + 1) × Fin (n + 1)`. `marked_exact` shows that the number of survivors is exactly $`n`$ or $`n+1`$, and `marked_small` gives the order comparison.

#### Further statements

- `conjecture_two`: for $`n>2m(m+1)`$ there is a unique smallest connected $`m`$-$`K_n`$-residual graph, without naming it.
- `uniqueAlone_le`: the least cutoff for uniqueness alone is at most $`P(m)`$.
- `cutoff_quadratic`: $`m^2\le 2P(m)`$ and $`P(m)\le 5m^2`$.
- `productGraph_degree` and `UniqueMinimizer.all_universes`: the product is regular of degree $`n+2m-1`$, and restricting vertex types to `Type` loses nothing.

#### Relation to the written proof

The structure is that of the written proof: recovering the rows, the two-row count, constant degrees into short rows, the equation for two short rows with a common neighbor, the payment of deficient components by distinct long rows, and the column matching. The random choice in bound (2) is replaced by a deterministic averaging induction.

#### Not covered

- The alternative derivation of the row partition from the hypergraph theorem of Liu, Ren and Wang, mentioned in the review.
- The survey of earlier literature and the remarks on conventions for the empty graph.
- The exact value of either least cutoff for $`m\ge2`$, which the written pages do not claim.

The written pages make no priority claim: Liao, Long and Li announced the large-$`n`$ conclusion in 2012, and the review found no published proof for general $`m`$.


---

## [results/erdos-harary-klawe-residual-graphs/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-harary-klawe-residual-graphs/README.md)

#### The smallest connected residually complete graphs

OpenAI Codex and Cinna Davis · 26 December 2026

Choose any vertex of a graph and delete it together with all its neighbors. Repeat in the remaining graph. How few vertices can a connected graph have if every sequence of $`m`$ moves leaves a clique of order $`n`$? Is the smallest graph unique?

Take positive integers $`m,n`$ and finite simple undirected graphs. We require that every sequence of fewer than $`m`$ moves leave a nonempty graph. The remaining graphs need not be connected.

**For $`n\gt 2m(m+1)`$, the minimum is $`(m+1)(n+m)`$ vertices.** The only graph attaining it, up to isomorphism, is

```math
K_{m+1}\square K_{n+m}.
```

Arrange the vertices in $`m+1`$ rows and $`n+m`$ columns. Join two distinct vertices whenever they share a row or a column. Each move erases a row and a column, leaving a single row of length $`n`$ after $`m`$ moves.

P. Erdős, F. Harary and M. Klawe gave this construction in Example 2 of *Residually-Complete Graphs*, Annals of Discrete Mathematics **6** (1980), 117–123, <https://doi.org/10.1016/S0167-5060(08)70698-8>. See p. 122, <https://users.renyi.hu/~p_erdos/1980-37.pdf#page=6>. Their Conjecture 2 asks for eventual uniqueness at minimum order, <https://users.renyi.hu/~p_erdos/1980-37.pdf#page=7>. The theorem answers this for every fixed $`m`$ and identifies the minimizer.

To recover the grid from the deletion rule, we first partition any graph at or below the proposed order into large cliques. These are the rows. With only two rows left, counting missing edges shows that their surviving sizes agree. We use this fact to control the degrees into each short row. If some rows were shorter than $`n+m`$, the extra vertices forced in other rows would exceed the total number saved. Once the rows have equal size, the edges between them form perfect matchings that agree on the columns.

J. Liao, G. Long and M. Li announced the general large-$`n`$ conclusion in 2012, <https://www.jcomputers.us/vol7/jcp0706-27.pdf#page=5>. Their paper gives results for two and three moves. [Liao (2018)](https://cqnuj.cqnu.edu.cn/cqsfdxxbzrb/article/pdf/180514#page=2) also states eventual uniqueness and the minimum order. We found no proof for arbitrary $`m`$ in either article. The proof here gives an explicit sufficient range. We make no priority claim.

The least $`N`$ such that this product is the unique minimizer for all $`n\ge N`$ grows quadratically in $`m`$. The lower bound comes from earlier constructions that tie or beat the product. It leaves open how soon uniqueness alone must hold.

OpenAI Codex developed the proof and checked the sources. The theorems were later [verified in Lean](FORMALIZATION.md). There is no external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-harary-klawe-residual-graphs/PROOF.md>
- Mathematical review, earlier results and cutoff bounds · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-harary-klawe-residual-graphs/REVIEW.md>
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-harary-klawe-connected-residual-graphs) states the main one with a proof placeholder.



**Proof map**

Statement and construction → Recovering the rows → What survives in a row → Degrees into a small row → Two small rows with a common neighbor → Ruling out undersized rows → Recovering the columns

---

## [results/erdos-herzog-piranian-univalent-series/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-herzog-piranian-univalent-series/README.md)

#### A restriction on the exponents of univalent Taylor series

OpenAI Codex and Cinna Davis · 26 December 2026

Suppose a Taylor series represents a one-to-one holomorphic function in the unit disk and converges uniformly but fails to converge absolutely on the circle. Erdős, Herzog and Piranian observed that the positive exponents $`E`$ must satisfy $`\sum_{n\in E}1/n=\infty`$. They asked whether the exponents satisfy any stronger restriction. See the question after (2) on p. 75 of their 1951 paper, <https://msp.org/pjm/1951/1-1/pjm-v1-n1-p07-s.pdf#page=2>.

**Yes.** Count how many of the first $`J`$ intervals $`(1,2],(2,4],(4,8],\ldots`$ contain an exponent from $`E`$. If the count is $`D(J)`$, then

```math
d_E=\limsup_{J\to\infty}\frac{D(J)}{J}
\ \ge\ \frac1{\log_2 64828}\ >\ \frac1{16}.
```

To see what this rules out, start with exponent 1. For each $`k\ge2`$ take every $`k`$th integer in $`(2^{k^2},2^{k^2+1}]`$, starting at $`2^{k^2}+1`$. Each block contributes at least $`1/(2k)`$ to the reciprocal sum. The gaps tend to infinity, just as in the authors' second example. Yet only square-indexed intervals are occupied, giving $`d_E=0`$. Every univalent series supported on this set converges absolutely on the circle.

#### Where the reciprocal sum must diverge

Bieberbach's distortion inequality bounds the growth of the sum of squared moduli of the derivative coefficients when the degree cutoff doubles. An empty interval contributes no growth. Iterating from different starting degrees gives a restriction even when the occupied intervals have density one.

Write $`S_J`$ for the sum of $`1/n`$ over $`n\in E`$ with $`2^{J-1}\lt n\le2^J`$, and put $`D(0)=0`$. Then

```math
R_J=\max_{0\le i\le J}\{J-i-16(D(J)-D(i))\},
\qquad
\sum_{J\ge1}2^{-R_J}S_J=\infty .
```

An interval following $`g`$ empty ones receives weight at most $`2^{15-g}`$. Section 3 gives an example with $`D(J)/J\to1`$ for which this weighted sum is finite even though the ordinary reciprocal sum diverges.

#### A sharp endpoint

At $`d_E=0`$ every univalent series satisfies $`\sum_{n\ge1}n^s|a_n|\lt\infty`$ for $`0\le s\lt1/2`$. Section 4 constructs an example with divergence at $`s=1/2`$ and an injective continuous extension to the closed disk. For small positive densities the loss in the guaranteed exponent has linear order in $`d_E`$.

OpenAI Codex developed the argument and wrote the proof. Separate OpenAI Codex reviews checked the underlying estimates, examples and source question. The proof is written mathematics without Lean verification or external refereeing. The literature review leaves historical priority unsettled.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-herzog-piranian-univalent-series/PROOF.md>
- Mathematical review and earlier results · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-herzog-piranian-univalent-series/REVIEW.md>
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-herzog-piranian-univalent-series) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. The question and the answer → 2. Growth of the derivative coefficients → 3. The weighted reciprocal sum → 4. Sharpness for weighted absolute convergence

---

## [results/erdos-interpolation-length/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-interpolation-length/README.md)

#### Erdős’s question on superlevel lengths for Lagrange interpolation

OpenAI Codex and Cinna Davis · 26 December 2026

**For every $`0<c_2<2`$, the largest coefficient $`c_1`$ guaranteeing length at least $`c_2`$ for every row size is $`(2-c_2)/\pi`$.** The same answer holds if the guarantee is required only for all sufficiently large rows. The boundary coefficient works in both cases. The Chebyshev roots proposed by Erdős give a strictly larger limiting length at every level $`0<c_1<2/\pi`$.

Take any $`n`$ distinct nodes $`X`$ in $`[-1,1]`$. Let $`L_X`$ be the sum of the absolute values of their Lagrange cardinal polynomials of degree at most $`n-1`$. The question follows the first (3) on p. 492 of P. Erdős, *Problems and results on polynomials and interpolation* (1983), <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=8>. The inequality at a point is strict. Length is ordinary Lebesgue measure and logs are natural.

#### A counterexample

Set $`c_1=2/(\pi\sqrt3)`$. For the zeros of $`T_n`$, the length where $`L_X(x)>c_1\log n`$ tends to $`(4/\pi)\arccos(1/\sqrt3)>1`$. For the zeros of $`T_n-1/2`$ it tends to one. Other rows get down to $`2-2/\sqrt3`$ in the limit.

#### Three quantifiers

* **As the row size grows**, for every fixed measurable $`E\subset[-1,1]`$ of positive length and every fixed $`c_1\ge0`$,

```math
\lim_{n\to\infty}\inf_{\#X=n}
\frac{|\{x\in E:L_X(x)>c_1\log n\}|}{|E|}
=\max\{1-\pi c_1/2,0\}.
```

* **For every sufficiently large row** the full-interval length is at least $`\max\{2-\pi c_1,0\}`$. It strictly exceeds this bound when $`0<c_1<2/\pi`$. This uses an additive improvement in the denominator of the small-value estimate. The limit by itself would leave the boundary coefficient undecided.
* **Over all positive sizes** the infimum on the full interval is also $`\max\{2-\pi c_1,0\}`$. The source gives no cutoff for (3). A separate argument in Section 9 proves that every finite row gives strictly more than the infimum when $`0<c_1\le2/\pi`$. This leaves the optimum at an individual size undetermined.

For example, at $`c_1=2/\pi`$ the infimum over sizes is zero. Yet (34) in the proof gives a length greater than $`(12\pi/25-11/10)/(\log n-11/20)`$ for every $`n\ge5`$.

The rows matching the limit have a rapidly varying amplitude in angular coordinates. The Lagrange sum averages its reciprocal while the polynomial at the evaluation point retains the local amplitude. The construction can depend on the level. It requires no nesting of successive rows.

#### Sources and proof

Erdős and Vértesi credited G. Halász for help with their exceptional-set theorem. Vértesi obtained linear dependence on exceptional length up to an absolute factor. See <https://users.renyi.hu/~p_erdos/1981-18.pdf#page=2> and <https://real-j.mtak.hu/7437/1/MTA_ActaMathHung_40.pdf#page=28>. Qiyuan Gu's Corollary 3 already implies eventual uniform positivity at each subcritical level. We use his Cauchy transform setup and Bernstein–Szegő representation. See <https://hexagonmath.org/pdf/2612.00152v1#page=2>, <https://hexagonmath.org/pdf/2612.00152v1#page=4> and <https://hexagonmath.org/pdf/2612.00152v1#page=17>.

* Written proof, matching rows and bounds for every size, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-interpolation-length/PROOF.md>
* Sources, checks and limitations, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-interpolation-length/REVIEW.md>

OpenAI Codex developed the estimates and examples, wrote the proof and checked the arguments in separate passes. The written argument uses no finite enumeration.
**Lean status:** none. The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-lebesgue-all-orders) groups the statements from this paper. Each theorem awaits a proof.



**Proof map**

1. Statements → 2. A sum over perturbed angular grids → 3. Chebyshev roots and an explicit counterexample → 4. Rows matching the sharp fraction → 5. From a polynomial kernel to a bound on length → 6. A polynomial below reciprocal distance → 7. The additive term in the energy → 8. Restriction to an interval or a fixed measurable set → 9. A bound for every row size

---

## [results/erdos-irregular-path-hosts/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-irregular-path-hosts/FORMALIZATION.md)

#### Lean formalization of the path irregular host theorems

[Lean source](../../lean/Conjectures/ErdosIrregularPathHosts.lean). The namespace is `ErdosIrregularPathHosts`. The module formalizes the theorems of the written proof (`PROOF.md` in this folder). It checks under Lean 4.35.0 and Mathlib 4.35.0, and the declarations named below depend only on `propext`, `Classical.choice` and `Quot.sound`.

#### Attribution

The question is Problem 3 of Alavi, Boals, Chartrand, Oellermann and Erdős, *K-Path Irregular Graphs* (1988). The case $`k=2`$, including the two-row construction formalized here, is Theorem 1 of Alavi, Chartrand, Chung, Erdős, Graham and Oellermann, *Highly Irregular Graphs* (1987). The tree construction for even $`k\ge4`$ and the bounds of Sections 5 and 6 are from the written result by OpenAI Codex and Cinna Davis.

#### Definitions

Graphs are Mathlib `SimpleGraph`s and induced embeddings are graph embeddings `G ↪g H`. A path is a walk with no repeated vertex, so chords are allowed. Degrees are counted in the host.

- `EndsDiffer H k`: the two ends of every path of exactly $`k`$ edges have different degrees.
- `IsPathIrregular H k`: $`k\ge1`$, $`H`$ is connected and `EndsDiffer H k`.

A host with no path of $`k`$ edges satisfies `EndsDiffer H k` trivially (`endsDiffer_of_card_le`). The theorems are not made trivial by this: the host contains the arbitrary graph $`G`$, a clique on $`k+1`$ vertices has a bad path (`clique_not_endsDiffer`), and `even_induced_host_nonvacuous` gives even hosts that contain a path of $`k`$ edges.

- `InS t L`: $`L=2t`$, or $`L`$ is odd and $`L\le 3t-2`$.
- `cone G`: the graph $`G`$ with one added vertex joined to all others.
- `host B deg`: the base graph $`B`$ with a rooted tree at each vertex, where `deg` prescribes the degrees. A tree vertex is a base vertex together with the list of child indices leading to it.
- `deg2 t N ord`: the degrees of Section 2. `Fresh t N B ord` says that the other degrees exceed $`2N`$ and are not repeated. The theorems hold for every such choice. The written rule of taking the next unused integer is such a choice, although that rule itself is not defined in Lean; `freshOrd` is an explicit instance.
- `deg6 t N`: the degrees of Section 6.

#### Statements

The main theorem, for every even length:

**Lean excerpt**

```lean
theorem even_induced_host (k : ℕ) (hk : 2 ≤ k) (he : Even k) (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      Nonempty (SimpleGraph.Embedding G H) ∧ IsPathIrregular H k
```

One host for several lengths, for $`t\ge2`$:

**Lean excerpt**

```lean
theorem simultaneous_induced_host (t : ℕ) (ht : 2 ≤ t) (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      Nonempty (SimpleGraph.Embedding G H) ∧ IsPathIrregular H (2 * t) ∧
      ∀ k : ℕ, Odd k → k ≤ 3 * t - 2 → IsPathIrregular H k
```

These two have the same statements as the goals in the mission files under `integrations/prove2me/missions/erdos-path-irregular-even-host`.

Sections 2 and 3:

- `tree_endsDiffer`: for $`t\ge2`$, any base graph $`B`$, any admissible `ord` and any $`L\ge1`$ in $`S_t`$, the tree host has `EndsDiffer` at $`L`$. Connectivity is `host_connected`, the prescribed degrees are `ncard_neighborSet`, and the depth bound $`Nt`$ is `depth_lt`.
- `connected_host`: if $`G`$ is connected it can be the base. One host then preserves distances between vertices of $`G`$, every path between two of them stays in $`G`$, every edge with an end outside $`G`$ is a bridge, $`\lvert E(H)\rvert+\lvert V(G)\rvert=\lvert E(G)\rvert+\lvert V(H)\rvert`$, and `EndsDiffer` holds for every $`L\ge1`$ in $`S_t`$. The general forms are `host_structure` and `card_edgeSet_host`.

Section 4:

- `two_row_host`: for $`n\ge2`$ the two-row graph contains $`G`$ as an induced subgraph, is $`2`$-path irregular and has $`4n-4`$ vertices. Its degrees are computed in `twoRow_degree_column` and `twoRow_degree_added`, with columns numbered from $`0`$.
- `two_path_induced_host`: the case $`k=2`$ for every $`n`$. `endsDiffer_two_iff` is the reformulation through distinct neighbor degrees.

Section 5:

- `clique_leaves`: for $`t\ge2`$, $`L\ge1`$ outside $`S_t`$ and a clique base on $`N\ge L+2`$ vertices, two different vertices of degree $`1`$ are joined by a path of length $`L`$.
- `guaranteed_lengths`: for $`t\ge2`$ and $`L\ge1`$, `EndsDiffer` holds at $`L`$ over every `cone G` with every admissible `ord` exactly when $`L\in S_t`$.

Section 6, with $`N=n+1`$, $`D=tN+(N-1)(tN+2t)`$ (`bound6 t N`) and $`t\ge2`$:

- `bounded_host`: there is a host for length $`2t`$ and every odd length at most $`2t-1`$, with all degrees at most $`D`$ and at most $`N\sum_{j\lt Nt}D^j`$ vertices.
- `order_bound_le_pow`: for $`N\ge2`$ that expression is at most $`N^{(t+4)Nt}`$. This makes the written $`N^{O_t(N)}`$ explicit.
- `bounded_host_fails`: for $`t\ge3`$, over `cone` of $`K_2`$ the degrees of Section 6 give two vertices of equal degree joined by a path of length $`2t+1`$, a length in $`S_t`$. This is the example at the end of `REVIEW.md`.

#### Differences from the written proof

- Base vertices and columns are numbered from $`0`$.
- In Section 6 the written proof gives integers to the children of $`w`$ that lead to the group. The Lean definition gives the $`c`$-th smallest allowed integer to the $`c`$-th child, whether or not it leads there. The exclusions and the bound $`D`$ are unchanged.
- The path arguments use the lemmas `tree_path` and `cross_path`, obtained by following a path upward from a vertex. The inequalities are the written ones, although the intermediate bounds $`2t+2`$ and $`3t`$ of Section 3 are not stated separately.

#### Not covered

Results that the written pages only cite are not formalized: the odd-length results of the 1988 paper, its Proposition 2 on imposing lengths $`2`$ and $`4`$ together, and the related work listed in `REVIEW.md`. Neither are the introductory three-vertex path example, the remarks in `REVIEW.md` on the four-vertex path at $`n=2`$ and on adding leaves, the one-vertex order of the host when $`n\le1`$, or the source and literature checks.


---

## [results/erdos-irregular-path-hosts/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-irregular-path-hosts/README.md)

#### Induced embeddings in path irregular graphs for each even length

OpenAI Codex and Cinna Davis · 26 December 2026

**Every even integer $`k\ge2`$ works.** Given a finite simple graph $`G`$ and such a $`k`$, we construct a finite connected simple graph $`H`$ containing $`G`$ as an induced subgraph. The two ends of every path of exactly $`k`$ edges in $`H`$ have different degrees in $`H`$. The path may have chords. The host may depend on both $`G`$ and $`k`$.

This answers Problem 3 of Y. Alavi, A. J. Boals, G. Chartrand, O. R. Oellermann and P. Erdős, *K-Path Irregular Graphs* (1988), p. 209, <https://users.renyi.hu/~p_erdos/1988-15.pdf#page=9>. The authors treated odd lengths. Alavi, Chartrand, Chung, Erdős, Graham and Oellermann proved the case $`k=2`$ in 1987, <https://fanchung.ucsd.edu/ron/papers/87_03_highly_irregular.pdf#page=4>.

#### Several lengths in one graph

For $`k=2t\ge4`$, the same host works for length $`2t`$ and **every positive odd length at most $`3t-2`$**. For example, if $`k=6`$ it works for lengths 1, 3, 5, 6 and 7.

Adding leaves can give the original vertices distinct degrees. But attach a leaf to each end of a path of length $`2t-2`$ and we have a path of length $`2t`$ with both ends of degree 1. We let the branches grow instead. At intervals of $`t`$ levels we give each branch a smaller positive integer. This forces the trees to stop. Two vertices of the same degree can then be compared by looking back $`t-1`$ steps along their branches.

For a connected input we can grow the trees directly from its vertices. Every added edge is then a bridge, so the embedding preserves all distances between original vertices and introduces no cycles.

#### Proof and checks

* The proof of Problem 3 is in §§1–4. Section 5 gives examples showing exactly which lengths this construction guarantees over all inputs. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-irregular-path-hosts/PROOF.md>
* The source comparison, mathematical checks and limits of the literature search are at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-irregular-path-hosts/REVIEW.md>.

A separate construction in §6 bounds the maximum degree by a quadratic in $`|V(G)|+1`$ for fixed $`t`$. It guarantees length $`2t`$ and every shorter positive odd length.

OpenAI Codex developed the tree construction, wrote the proof and checked the arguments in separate review passes. The theorems were later [verified in Lean](FORMALIZATION.md). There is no external refereeing.
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-path-irregular-even-host) states them with proof placeholders.



**Proof map**

1. The question → 2. Growing the trees → 3. Paths between vertices of equal degree → 4. The known case of two edges → 5. Which lengths does the tree construction guarantee? → 6. A separate bound on the order

---

## [results/erdos-kleitman-maximal-unions/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-kleitman-maximal-unions/README.md)

#### Counting maximal unions of intersecting families

OpenAI Codex and Cinna Davis · 26 December 2026

Starting with an empty collection, add nonempty subsets of $`[n]`$ one at a time. At each step you must be able to color the collection with $`k`$ colors so that disjoint sets have different colors. You can recolor the entire collection. How many different collections can you end up with when no more sets can be added?

For $`n\ge k`$ this counts the families maximal by inclusion among unions of $`k`$ distinct maximal intersecting families. Write $`M_k(n)`$ for the number of these unions on the labelled ground set. Count each union once, however many choices of the intersecting families produce it.

#### The logarithm for two colors

Let $`W_n=\binom n{\lfloor n/2\rfloor}`$. For two colors we obtain

```math
\log_2 M_2(n)=\bigl(\tfrac12+o(1)\bigr)W_n .
```

Erdős and Hindman obtained the same leading term for one maximal intersecting family, <https://users.renyi.hu/~p_erdos/1984-05.pdf#page=4>. With a third color even the lower bound has a larger constant. For **every fixed** $`k\ge3`$,

```math
\liminf_{n\to\infty}\frac{\log_2 M_k(n)}{W_n}
   \ge\frac{\log_2 3}{3}>\frac12.
```

The sharp asymptotic for these larger fixed $`k`$ remains open here.

#### Why the colors matter

In a two-family representation call a set red or blue if it belongs exclusively to the first or the second family, respectively. Maximality implies that blue sets are exactly those comparable by inclusion to no red set. Complementation swaps red and blue. After a short preliminary description of the two families, a carefully chosen coordinate lets us recover the union from red membership on one side of the cube and a small number of further bits.

For the lower bound we need choices that remain visible after recoloring. We keep $`k`$ disjoint sets in the collection, one for each color up to relabelling. Other sets block unwanted colors at the places where we make choices. With two colors this yields many pairs of candidates, of which exactly one can remain. With three colors we arrange triples in which any two candidates can remain and the third is then excluded. Each triple records one of three outcomes.

#### What the count covers

Erdős and Kleitman ask about the smallest maximal union in question (2), then about the number of such families in (3), <https://users.renyi.hu/~p_erdos/1974-09.pdf#page=5>. We count **all** maximal unions in the asymptotics. The precision for two colors is level (4) on p. 283, <https://users.renyi.hu/~p_erdos/1974-09.pdf#page=3>.

For all positive $`n,k`$, Theorem 6 gives an exact finite formula for a polynomial whose coefficient of $`x^r`$ counts maximal unions with $`r`$ members. Its value at one counts all sizes. When unions exist, its first nonzero coefficient counts the smallest ones. We give no asymptotic for this last coefficient and no ratio asymptotic for $`M_2(n)`$ itself.

#### Proof and review

- Written argument · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-kleitman-maximal-unions/PROOF.md>
- Sources, distinctions between counting questions and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-kleitman-maximal-unions/REVIEW.md>

OpenAI Codex developed and wrote the argument. A separate OpenAI Codex reading checked the underlying notes and the scope of the question. This is a written proof without formal verification or external refereeing.

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-kleitman-maximal-unions) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. Which unions to count → 2. Private members and a short description of a monotone function → 3. Recording red on half the cube → 4. Choices that survive recoloring → 5. Alternating links and the lower bound for two colors → 6. Three choices for every three positions → 7. Exact counts by size

---

## [results/erdos-lemniscate-component-deficit/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-lemniscate-component-deficit/README.md)

#### The component deficit of polynomial lemniscates on two ovals

OpenAI Codex and Cinna Davis · 26 December 2026

Can the zeros of a monic degree-$`n`$ polynomial be placed on a fixed set of transfinite diameter one so that its unit lemniscate has at least $`n-C`$ connected components in every degree? Erdős asked about this bounded loss in *Extremal problems on polynomials* (1976), §2, pp. 347–348, <https://users.renyi.hu/~p_erdos/1976-12.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1976-12.pdf#page=2>.

**On the two ovals $`T_0=\{z:|z^2-100|=1\}`$, the smallest possible loss has order $`\sqrt n`$ through odd degrees.** The set is fixed and has transfinite diameter one.

For either $`|P|\lt1`$ or $`|P|\le1`$, write $`\Delta_n(T)`$ for $`n`$ minus the largest component count among monic degree-$`n`$ polynomials with all zeros in $`T`$. Repeated zeros are allowed. Theorem 1 gives an absolute $`C>0`$ such that

```math
\frac{\sqrt n}{100}-1\le\Delta_n(T_0)\le C\sqrt n
\qquad(n\text{ odd}).
```

The upper bound on loss holds in every positive degree with distinct zeros. Even degrees behave differently. With $`Q(z)=z^2-100`$, the composition $`Q^m+1`$ of Ghosh and Ramachandran, <https://arxiv.org/pdf/2312.13673#page=17>, gives all $`2m`$ open components here. Their closures meet over $`Q=0`$, leaving only two closed components for this polynomial. Composing a polynomial of Erdős, Herzog and Piranian, <https://users.renyi.hu/~p_erdos/1958-05.pdf#page=12>, with $`Q`$ gives closed loss at most two for large even degrees. See Section 3.

#### Why parity matters

Suppose the most populated open component contains $`M`$ zeros, counting multiplicities. Section 2 shows that the numbers of zeros on the two ovals differ by at most a constant times $`M^2/n`$. In odd degree this difference cannot vanish. Hence a single component accounts for at least $`\sqrt n/100`$ zeros.

For the matching construction we prescribe a logarithmic potential that is positive except on a short arc of each oval. We divide each circle in the $`Q`$ coordinate into arcs of unit mass and put a zero at each mean angle. This choice cancels the linear term in the discretization error. It leaves a strict barrier $`|P|>1`$ around every zero except for $`O(\sqrt n)`$ of them.

#### Several curves

Theorem 2 treats a finite union $`T`$ of real-analytic Jordan curves enclosing pairwise disjoint closed domains, with $`T`$ of capacity one. Let $`p_j`$ be the equilibrium mass of the $`j`$-th curve and let $`\kappa_n`$ be the largest distance of $`np_j`$ from an integer. For constants depending on $`T`$,

```math
c_T\sqrt{n\kappa_n}-1\le\Delta_n(T)\le C_T\sqrt n.
```

For two or more curves this gives order $`\sqrt n`$ on a set of degrees of positive lower density. For every $`\epsilon>0`$ some fixed system has loss at least $`n^{1/2-\epsilon}`$ in all sufficiently large degrees. V. Totik used this discrepancy in the study of Chebyshev norms and supplied suitable systems of circles, <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=3> and <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=11>. Section 6 also gives explicit level curves.

**The estimate in every degree.** Theorem 3 of *Harmonic measure and the component deficit in every degree*, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lemniscate-component-deficit/ARITHMETIC.md>, sharpens the preceding upper bound. For either choice of sublevel,

```math
1+\Delta_n(T)\asymp_T 1+\sqrt{n\kappa_n}.
```

Thus a sequence of degrees has bounded loss exactly when $`n\kappa_n`$ stays bounded. This includes every degree on a single analytic Jordan curve of capacity one. The estimate allows zero loss and does not decide exact separation in general.

#### Earlier work and scope

@tbarton16 gave the two-circle counterexample to universal exact separation, <https://github.com/lefttosolve2/open-math-agents/pull/16365>. @Cameron-Lyons gave a shorter proof, <https://github.com/lefttosolve2/open-math-agents/pull/126047>. Moving all the zeros of one component in their argument already yields a square-root obstruction on a symmetric pair of circles in odd degrees. The review explains this extension. Section 2 gives both the reflected estimate and a version of their argument for $`T_0`$.

The weaker loss $`o(n)`$ for compact sets of capacity one follows from Jaime Nistal and Codex (OpenAI), <https://conjectures.nist.al/results/ghra-capacity-one/>. Their separating circles also work for the closed convention. The present bounds concern the rate of loss in the 1976 question. We make no claim of priority or of resolving a separately indexed problem.

#### Proof and review

OpenAI Codex developed the arguments and wrote the manuscript. Separate OpenAI Codex readings examined the mathematical inputs and earlier sources. This is a written proof without a formal proof or external referee report here.

- Two ovals and the general obstruction, Theorems 1–2 · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lemniscate-component-deficit/PROOF.md>
- The estimate in every degree, Theorem 3 · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lemniscate-component-deficit/ARITHMETIC.md>
- Source comparison and checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lemniscate-component-deficit/REVIEW.md>

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-lemniscate-component-deficit) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. How many components must be lost? → 2. The obstruction in odd degrees → 3. Placing zeros on the two ovals → 4. The role of harmonic measure on several curves → 5. Bounding the discrepancy by the size of a component → 6. Construction on several curves and the all-degree examples

---

## [results/erdos-lemniscate-integral-maximum/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-lemniscate-integral-maximum/README.md)

#### The maximum of Erdős’s area integral on a polynomial lemniscate

OpenAI Codex and Cinna Davis · 26 December 2026

**The maximizing roots are equally spaced on a circle.** For every fixed degree $`n\ge2`$, there is a unique number $`0<a_n<1`$ such that the maximizers are exactly

```math
P(z)=(z-c)^n+b,\qquad c,b\in\mathbb C,\quad |b|=a_n.
```

Erdős asked for the largest and smallest values of the area integral

```math
I(P)=\int_{E(P)}|P(z)|\,dA(z),\qquad E(P)=\{z:|P(z)|\le1\},
```

among monic complex polynomials of degree $`n`$ with $`E(P)`$ connected. He suggested $`z^n`$ for the maximum. See P. Erdős, *Extremal problems on polynomials* (1976), §5, pp. 351–352, <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=5> and <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=6>.

Already $`z^n-1/4`$ gives a strictly larger integral than $`z^n`$ for every $`n\ge2`$. Its sublevel set is star-shaped about 0. The same improvement holds for arbitrarily small positive shifts. In degree one every monic polynomial gives $`2\pi/3`$.

#### How to find the maximum

Put $`J(a)=I(z^n+a)/\pi`$ for real $`a\ge0`$. The equation

```math
(n+2)\pi J(a)=\int_0^{2\pi}|e^{i\theta}-a|^{2/n-2}\,d\theta
```

has just one solution $`a_n`$ in $`(0,1)`$. The answer is $`\pi J(a_n)`$. Equation (6) of the proof gives another way to find the radius using only unweighted areas.

For any Borel set, its preimage area under $`P`$ is an average of its preimage areas under $`z^n+b`$. The same probability measure on $`b`$ works for every set. Consequently $`I(P)/\pi`$ is an average of $`J(|b|)`$. Unless $`P`$ is a translated power plus a constant, the measure gives zero mass to every circle, including the one where $`J`$ is largest.

All maximizers have connected sublevel sets, even if we drop connectedness from the hypotheses. The general minimum under the connectedness condition remains open here.

#### Proof and checks

* The direct counterexample is in §2, the scalar maximization in §3 and the representation and equality cases in §§4–7 of <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lemniscate-integral-maximum/PROOF.md>.
* The source pages, related results and mathematical checks are in <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lemniscate-integral-maximum/REVIEW.md>.

OpenAI Codex developed the proof, wrote the manuscript and checked the arguments in separate mathematical reviews. No Lean verification was performed.
**Lean status:** none. The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-lemniscate-weighted-area-maximum) groups the statements from this paper. Each theorem awaits a proof.



**Proof map**

1. The question and the answer → 2. A counterexample in every degree → 3. Choosing the shift → 4. From all polynomials to one family → 5. Why the density is nonnegative → 6. Controlling the critical values and infinity → 7. Inversion in a circle → Appendix. The first correction for large degrees

---

## [results/erdos-linial-moran-dihedral-displacement/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-linial-moran-dihedral-displacement/README.md)

#### The exceptional lengths for maximum displacement under rotation and reversal

OpenAI Codex and Cinna Davis · 26 December 2026

Arrange the numbers from 1 to $`n`$ around a circle. Cut it open and read the resulting word. How small can you make the largest difference between a number and its position, in absolute value? Let $`G(n)`$ be the worst answer over all arrangements. Let $`H(n)`$ be the corresponding worst answer if you can also choose which way to read.

Allowing reversal lowers the worst case by one for a set of lengths of density one. Yet there are arbitrarily long runs of consecutive lengths where it makes no difference.

#### Where the exceptions occur

For $`k\ge3`$ and $`k(k-1)\le n\lt k(k+1)`$, the cyclic answer is $`G(n)=n-k`$. The lengths where $`H(n)=G(n)`$ form an initial interval starting at $`k(k-1)`$. We prove that its **last length** is

```math
N(k)=k(k-1)+2\sqrt{2}\,k^{1/4}+O(1).
```

For the rest of the interval $`H(n)=n-k-1`$. Summing the lengths of the equality intervals gives

```math
\#\{1\le n\le X:H(n)=G(n)\}
=\frac{8\sqrt{2}}5 X^{5/8}+O(\sqrt X).
```

We have no simple rounding formula for the endpoint. An exact algorithm in §9 of the proof finds $`H(n)`$ and an attaining permutation in $`2^{O(n^{1/4}\log n)}`$ bit operations. It compresses the positions of the extreme letters into paths with monotone weights.

#### Earlier results

Erdős, Linial and Moran determined the cyclic answer and proposed a formula for the dihedral one <https://users.renyi.hu/~p_erdos/1987-04.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1987-04.pdf#page=11>. Erdős, Koren, Moran, Silberman and Zaks predicted strict improvement at every length greater than three <https://users.renyi.hu/~p_erdos/1988-17.pdf#page=9>.

Karni and Schwartz's bounds already imply $`H(8)=G(8)=5`$, contradicting both predictions <https://arxiv.org/pdf/1703.00500#page=13>. Wei and Zhang's Theorem V.2 gives the two adjacent answers and equality at every $`k(k-1)`$ for $`k\ge3`$. For $`k\ge4`$ these equalities refute both predictions on an infinite family. Their Table I and placement algorithm appear at <https://arxiv.org/pdf/1905.08098#page=12>.

A December 2026 posting by Abhi Dinkale reports further values through 36 <https://github.com/abhidinkale/combinatorial-discoveries/blob/17f994dc4eaf78c11f4a360638f4044a645a7d03/math-audit-and-certificates/OEIS-submissions.md#a332613>. The proofs here use no computed values.

#### Proof and review

* The proof derives the two alternatives in §§1–3, bounds the last exceptional length in §§4–7, constructs matching circles and counts exceptions in §8, and gives the exact test in §9. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-linial-moran-dihedral-displacement/PROOF.md>
* The review checks the earlier predictions, the deletion argument, the constants and the algorithm. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-linial-moran-dihedral-displacement/REVIEW.md>

OpenAI Codex developed the written proof and checked the arguments in separate review passes. There has been no Lean verification or external refereeing.
**Lean status:** none. The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-linial-moran-displacement-threshold) groups the statements from this paper. Each theorem awaits a proof.



**Proof map**

1. When does reversal change the answer? → 2. Cuts, covers and deletion → 3. Constructions for the two possible answers → 4. Excess and clean markers → 5. Separating the two colours → 6. First count, bounding the number of marked sites → 7. Second count, bounding the gain in length → 8. A matching construction and the exceptional count → 9. An exact algorithm using monotone paths

---

## [results/erdos-lovasz-simmons-straus-line-crossings/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-lovasz-simmons-straus-line-crossings/README.md)

#### How many edges can one line cross?

OpenAI Codex and Cinna Davis · 26 December 2026

Draw **97 edges on 16 points** in the plane, with no three points collinear. Use straight segments, at most one per pair of points. Some line missing the points crosses **at least 43 edges**, and there is a drawing where no such line crosses more. The drawing may have edge crossings, and the points need not be in convex position.

Consider any such drawing with $`n\ge 1`$ vertices and $`e`$ edges. Let $`C`$ be the largest number of edges crossed by one line avoiding all the vertices. For integers $`N\ge 0`$, $`m\ge 1`$, divide $`N`$ objects as evenly as possible among $`m`$ boxes. Let $`S(N,m)`$ count the unordered pairs within boxes. Empty boxes are allowed.

**Theorem 1** gives, for every integer $`p\ge 1`$ and each $`d\in\{1,2\}`$,

```math
 (3p+d)C\ge 3e-S(3n,6p+2d).
```

For the example take $`p=d=1`$. There are eight boxes of size six, so $`4C\ge 291-120=171`$. For equality in the rounded bound, take all chords of cyclic lengths one through six on a convex 16-gon, including the sides, and add one more edge. A line crosses at most $`2i`$ edges of cyclic length $`i`$ for $`1\le i\le 6`$. Including the extra edge gives at most $`2(1+2+3+4+5+6)+1=43`$.

#### A partial answer to a question of Erdős, Lovász, Simmons and Straus

Conjecture 5.4 asks whether more than $`nk`$ edges force a line crossing at least $`k^2`$ edges, for a positive integer $`k`$. Problem 5.3 asks for the minimum edge count forcing a given number of crossings. Both appear on p. 149, <https://users.renyi.hu/~p_erdos/1973-07.pdf#page=11>.

With $`nk+1`$ edges the sharp guarantee is **$`k(k+1)+1`$** whenever $`n\ge 2k+2`$ and

```math
 \left\lfloor\frac{2jk}{3}\right\rfloor\le n\le
 \left\lceil\frac{2j(k+1)}{3}\right\rceil
 \quad\text{for some integer }j\ge 3.
```

In these ranges $`nk+1`$ is also the least edge count forcing $`k(k+1)+1`$ crossings. The ranges include every feasible $`n\ge\lfloor 2k(k-2)/3\rfloor`$.

Alon and Perles proved the bound with $`d=0`$ and the sharp conclusion for $`j=3p`$. See Theorems 4.4 and 4.7, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=8>. They also stated further cases in the remarks on p. 84, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=10>.

The two further choices of $`d`$ give bounds for every edge count. Even taken together with $`d=0`$, the inequalities allow fewer than $`k^2`$ crossings when $`n=7a`$, $`k=3a`$, $`e=nk+1`$ and $`a\ge 32`$. This describes a gap in the bounds. We have no counterexample to the conjecture.

#### Two additional ranges

For every positive integer $`k`$ with $`e\gt nk`$, the two companion proofs give the following bounds.

- [Six cuts](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lovasz-simmons-straus-line-crossings/SIX-CUTS.md) give $`C\ge k^2`$ for $`1\le k\le404`$. For $`n\le4k`$, the stronger conclusion $`C\ge k(k+1)+1`$ holds for every $`k`$.
- [The sparse case](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lovasz-simmons-straus-line-crossings/SPARSE.md) gives $`C\ge(2k/n)(e+n/2)-k^2`$ for $`n\ge23k`$, even without the edge threshold. With $`nk+1`$ edges this gives the sharp integer bound $`k(k+1)+1`$.

Together these results leave possible gaps for $`k\ge405`$ and $`4k\lt n\lt23k`$. The three-cut inequalities above cover some of those intermediate sizes.

#### How the proof uses three cuts

Average the numbers of crossings of two lines. An edge that has just one endpoint changing sides contributes a half. In one count this leads to subtracting half the sum of the degrees of the vertices changing sides. A second count with one more line gives the same degree term with a plus sign. Its proof tracks edges incident to vertices that change sides twice.

We choose three oriented lines so the vertices changing sides at the first step are disjoint from those changing at the second. The degree sum between the first and last lines then equals the other two sums combined. This lets us cancel all three terms. Choosing the two change sizes separately makes the final box sizes differ by at most one, even when $`n`$ is odd.

The proof includes the splitting argument of Alon and Perles and derives the needed case of J. G. Ceder’s six-sector partition, Theorem 3, <https://boletin.math.org.mx/pdf/2/9/BSMM%282%29.9.28-32.pdf#page=3>. It also gives the passage from continuous masses to cuts avoiding every vertex.

#### Proof and checks

OpenAI Codex developed the inequalities and wrote the proof. Separate OpenAI Codex readings checked the underlying degree estimates and integer rounding. The proof is written mathematics without Lean verification. The comparison with prior work makes no priority claim.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lovasz-simmons-straus-line-crossings/PROOF.md>
- Sources and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lovasz-simmons-straus-line-crossings/REVIEW.md>

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-lovasz-simmons-straus-line-crossings) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. A bound for every edge count → 2. Splitting two sets and counting edges → 3. Changing the sign of the degree term → 4. Three cuts with prescribed changes → 5. Cancelling the degree sums → 6. Equitable parts for all residues → 7. Sharp consequences and the remaining gap

---

## [results/erdos-loxton-chain-sums/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-loxton-chain-sums/FORMALIZATION.md)

#### Lean formalization of the primorial power bound

The module [`ErdosLoxtonChainSums.lean`](../../lean/Conjectures/ErdosLoxtonChainSums.lean) proves an affirmative answer to the Erdős–Loxton primorial power question, the power-bound consequence drawn at the end of [PROOF.md](PROOF.md), §3: for every fixed exponent $`0\lt\delta\lt1`$, all sufficiently large primorials $`m`$ have at least $`m^\delta`$ different integers $`1\le n\le m`$ that are sums of strictly increasing divisor chains of $`m`$.

**Lean excerpt**

```lean
theorem ErdosLoxtonChainSums.primorial_power_lower_bound (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
      (firstPrimeProduct h : ℝ) ^ δ ≤ (chainSumCount (firstPrimeProduct h) : ℝ)
```

The definitions are the ones used by the formal statement of the problem.

**Lean excerpt**

```lean
noncomputable def firstPrimeProduct (h : ℕ) : ℕ :=
  ∏ i ∈ Finset.range h, Nat.nth Nat.Prime i

def HasChainSum (m n : ℕ) : Prop :=
  ∃ (k : ℕ) (a : Fin (k + 1) → ℕ),
    (∀ i, 0 < a i) ∧ StrictMono a ∧
    (∀ i j : Fin (k + 1), i < j → a i ∣ a j) ∧
    a (Fin.last k) ∣ m ∧ (∑ i, a i) = n

noncomputable def chainSumCount (m : ℕ) : ℕ :=
  Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ m ∧ HasChainSum m n}
```

Here `firstPrimeProduct h` is the product of the first $`h`$ primes, a chain has $`k+1\ge1`$ parts, and `chainSumCount m` is $`R(m)`$ from the written proof. The threshold `H` depends on $`\delta`$.

#### What the proof formalizes

* For a list `u` of primes, `chainList u` lists the products of its proper suffixes, and `csum u` is their sum. Reversed, this is a chain $`a_1\mid\cdots\mid a_k\mid m`$ of strictly increasing divisors (`hasChainSum_csum`), with $`\mathtt{csum}\,u\lt m`$ (`csum_tail`).
* The group of a prime is `grp`: the prime $`2`$ alone, and every odd prime $`p`$ in the dyadic group $`\lfloor\log_2 p\rfloor`$. Two different orderings of the same primes whose groups weakly increase have different sums (`csum_inj`). At the first disagreement $`p\lt r`$ both are odd primes of one group, so $`r\ge p+2`$ and $`r\lt2a`$ where $`a=2^{\lfloor\log_2 r\rfloor}`$ is the lower endpoint of the dyadic group. A geometric-series estimate (`csum_tail`) bounds the remaining sum below $`aM/((a-1)r)\le M/p`$. This is the argument of PROOF.md §2, with $`2`$ in its own group instead of the case split for $`\{2,3\}`$.
* If the primes fall into at most $`J`$ groups, at least $`h!/J^h`$ orderings have weakly increasing groups (`card_sortedOrders`, by induction on the number of groups using $`\binom{a+b}{b}J^b\le(J+1)^{a+b}`$). This replaces the weighted multinomial count of PROOF.md §2 by a coarser one that is still enough for every $`\delta\lt1`$.
* `factorial_le_mul_chainSumCount`: if the first $`h`$ primes are at most $`n`$, then $`h!\le(\lfloor\log_2n\rfloor+1)^h\,R(m)`$.
* Mathlib's Chebyshev lower bound `Chebyshev.pi_ge'` gives, for fixed $`\theta\gt1`$ and large $`h`$, that the first $`h`$ primes are at most $`h^\theta`$ (`nth_prime_le`). Taking $`\theta=(1+\delta)/(2\delta)`$ gives $`m\le(h^\theta)^h`$ and a number of groups $`J=O(\log h)`$. With $`h^h\le e^h h!`$ this yields $`m^\delta\le R(m)`$.

#### Scope

Covered: the power question, $`m^\delta\le R(m)`$ for each fixed $`0\lt\delta\lt1`$ and all sufficiently large $`h`$, with $`R(m)`$ counting all chain lengths. Not covered: Theorem 1's estimate $`\log(m/A)=h\log\log h+O(h)`$, the maximum-length count $`R_h(m)`$, a single positive exponent valid for every $`h\ge1`$, the finite bounds (1), and Theorem 2 with the rest of PROOF.md §§4–9, including $`R(m)^{1/h}\sim h/(e\log2)`$.

The module depends only on Mathlib and has no unproved assumptions.

#### Checks

The module builds with `lake build Conjectures.ErdosLoxtonChainSums` and compiles with `-DwarningAsError=true`. `#print axioms ErdosLoxtonChainSums.primorial_power_lower_bound` reports `propext`, `Classical.choice` and `Quot.sound`. The formal statement was also checked to agree with the `primorial_power_lower_bound` goal of the mission `erdos-loxton-primorial-powers`, using the same definitions.


---

## [results/erdos-loxton-chain-sums/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-loxton-chain-sums/README.md)

#### Erdős and Loxton’s question on distinct sums of divisor chains of a primorial

OpenAI Codex and Cinna Davis · 26 December 2026

**Every fixed exponent $`0<\delta<1`$ works for all sufficiently large primorials.** Let $`m`$ be the product of the first $`h`$ primes. At least $`m^\delta`$ different integers $`1\le n\le m`$ can be written as

```math
n=a_1+\cdots+a_k,\qquad
1\le a_1<\cdots\lt a_k,\qquad
a_1\mid a_2\mid\cdots\mid a_k\mid m.
```

We can even require $`k=h`$, the maximum possible number of terms. The threshold for $`h`$ may depend on $`\delta`$.

Erdős and Loxton asked whether some fixed $`\delta>0`$ works. Their question is the last paragraph of §2, p. 323 of *Some problems in partitio numerorum* (1979), <https://www.renyi.hu/~p_erdos/1979-19.pdf#page=5>. The parts are positive and distinct. There is no prescribed first term or length. The sum $`m`$ itself occurs as the singleton $`(m)`$.

Write $`R(m)`$ for the number of different sums and $`R_h(m)`$ for the count at maximum length. For either count $`A`$ we prove

```math
\log\frac mA=h\log\log h+O(h).
```

Thus the proportion of integers represented tends to zero even though $`\log A/\log m\to1`$. All logarithms are natural.

#### How the proof works

Start with $`m`$ and divide out its prime factors one at a time. Sum the $`h`$ resulting quotients, including 1. Group the primes into intervals $`(t,2t]`$ and use the intervals from left to right. When two orders first differ, the smaller prime gives the larger sum. Permuting within the intervals gives enough different sums to answer the question.

#### Sharper growth estimates

Allowing shorter chains changes the growth by an exponential factor in $`h`$. We prove

```math
R(m)^{1/h}\sim\frac{h}{e\log 2},
\qquad R_h(m)^{1/h}\sim\frac he.
```

A chain starting at 1 groups primes into blocks according to the successive ratios. Subtracting 1 from the sum reveals all primes of the first block among its divisors, sometimes along with extras. We bound how often extra primes occur as we recover the blocks. The estimates leave open whether either count is asymptotic to a positive constant times the corresponding number of chains.

#### Proof and checks

* Written proof, with the answer to the power question in §§1–3, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-loxton-chain-sums/PROOF.md>
* Source, mathematical checks and limits of the literature search, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-loxton-chain-sums/REVIEW.md>

OpenAI Codex developed the proofs, wrote the manuscript and checked the arguments in separate review passes. The power question has a [Lean proof](FORMALIZATION.md). No external refereeing is claimed.
**Lean status:** partial. The power lower bound is [proved in Lean](FORMALIZATION.md); the growth asymptotics are not. The mission files below state both theorems with proof placeholders.

[erdos-loxton-primorial-powers](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-loxton-primorial-powers) · [erdos-loxton-primorial-root](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-loxton-primorial-root)



**Proof map**

1. The question → 2. Separating prime orders → 3. Proof of Theorem 1 → 4. A sharper count for primorials → 5. Reading the blocks from the sum → 6. A congruence estimate → 7. How often a later prime is extra → 8. Counting the information needed for recovery → 9. Returning to the whole primorial

---

## [results/erdos-moser-bilevel-subgraphs/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-moser-bilevel-subgraphs/README.md)

#### The largest guaranteed bilevel subgraph

OpenAI Codex and Cinna Davis · 26 December 2026

How many edges can we always keep in a graph with $`m`$ edges if every remaining component must be complete bipartite? The components must be vertex-disjoint. We can discard any unwanted edges and leave isolated vertices.

Erdős and Moser asked for the largest single count $`s(m)`$ that works in every such graph. See *On the representation of directed graphs as unions of orderings* (1964), p. 127 for the definition and p. 132 for the question, <https://users.renyi.hu/~p_erdos/1964-22.pdf#page=3> and <https://users.renyi.hu/~p_erdos/1964-22.pdf#page=8>.

With natural logarithms, the answer satisfies

```math
s(m)=\frac{\mathrm e}{2\sqrt2}\sqrt m\log m
-\Theta(\sqrt m\log\log m).
```

An exact count poses a separate problem. A four-cycle itself qualifies, yet deleting one edge leaves a path on four vertices. We prove a lower bound for **every count up to a common threshold** and give an upper example that bounds even the largest packing.

Put $`X=\sqrt m`$, $`h=\log X`$ and $`c=\mathrm e/\sqrt2`$. For absolute constants $`C_1,C_2>0`$ and all sufficiently large $`m`$,

- every graph with $`m`$ edges realizes every integer from zero through $`\lfloor cX(h-2\log h-C_1)\rfloor`$,
- some graph with $`m`$ edges has no bilevel subgraph with more than $`cX(h-\log h+C_2)`$ edges.

These bounds leave the coefficient of the second term undetermined.

#### How the constant arises

We build complete bipartite components in decreasing order of the size of their small side. A vertex already used on a large side may move to a later small side. This rule lets us estimate how many edges can run between classes of vertices used at different stages. The key inequality $`z^2\exp(-z)\le4/\mathrm e^2`$ is sharp only at $`z=2`$. A star set aside at the outset fills the gap when the next whole component would overshoot the requested edge count.

The equality case also explains the shape of graphs near the minimum. If the longest initial interval of attainable counts ends at $`(c+o(1))Xh`$, then $`(\sqrt2\,\mathrm e+o(1))X`$ vertices span all but $`o(m)`$ edges. Within this set the edge density is $`\mathrm e^{-2}+o(1)`$ between any two subsets of positive limiting relative size.

For graphs with a prescribed number $`n`$ of vertices, including isolates, suppose $`2m/n^2\to p`$ with $`0\lt p\lt1`$. The largest guaranteed exact count is $`(F(p)+o(1))n\log n`$, where

```math
F(p)=
\begin{cases}
\mathrm e\sqrt p/2 & 0\lt p\le\mathrm e^{-2},
\\ 1/\log(1/p) & \mathrm e^{-2}\le p\lt1.
\end{cases}
```

A deterministic polynomial-time construction attains the leading term in both settings. It finds an exact requested count up to its guarantee using counts of common neighbors.

#### Earlier bounds and proof status

Erdős and Moser announced a lower bound of order $`\sqrt m\log m`$ on p. 132. The random graph argument of Chung, Erdős and Spencer in *On the decomposition of graphs into complete bipartite subgraphs* (1983), p. 97, <https://fanchung.ucsd.edu/mypaps/fanpap/fc29decomposition.pdf#page=3>, gives the corresponding upper order. Changing the density to $`\mathrm e^{-2}`$ in their argument gives the leading upper constant. The packing argument supplies the matching lower constant.

The upper order also follows immediately from the graph estimates of Block, Brânzei, Maji, Mehta, Mukherjee and Nguyen in *P₄-free Partition and Cover Numbers & Applications*, ITC 2021, pp. 16:13–16:14, <https://drops.dagstuhl.de/storage/00lipics/lipics-vol199-itc2021/LIPIcs.ITC.2021.16/LIPIcs.ITC.2021.16.pdf#page=13> and <https://drops.dagstuhl.de/storage/00lipics/lipics-vol199-itc2021/LIPIcs.ITC.2021.16/LIPIcs.ITC.2021.16.pdf#page=14>. The review gives both deductions for exactly $`m`$ edges.

OpenAI Codex developed the packing argument and wrote the proof. Separate OpenAI Codex reviews checked the underlying arguments. This is a written proof without Lean verification or external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-moser-bilevel-subgraphs/PROOF.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-moser-bilevel-subgraphs/REVIEW.md>
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-moser-bilevel-subgraphs) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. The exact edge count → 2. An upper bound with exactly the prescribed number of edges → 3. A packing and the densities it controls → 4. The leading constant → 5. Reducing the loss in the lower bound → 6. Structure near the minimum → 7. Fixing the number of vertices → 8. Finding the packings in polynomial time

---

## [results/erdos-nathanson-squarefree-partitions/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-nathanson-squarefree-partitions/FORMALIZATION.md)

#### Lean formalization

Source: [ErdosNathansonSquarefreePartitions.lean](../../lean/Conjectures/ErdosNathansonSquarefreePartitions.lean). All names below are in the namespace `ErdosNathansonSquarefreePartitions`. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`, and no published theorem is taken as a hypothesis.

#### Definitions

- `Q` is the set of positive squarefree natural numbers.
- `IsBasis S` says that every sufficiently large natural number is $`x+y`$ with $`x,y\in S`$, allowing $`x=y`$. `IsBasisFor U S` asks this only for the sufficiently large members of $`U`$.
- `r X n` counts the pairs $`x\lt y`$ in $`X`$ with $`x+y=n`$.
- `Reflects X U` is condition (1) of Theorem 2: for every finite $`H\subseteq X`$ there are arbitrarily large $`w\in U`$ with $`w-h\in X`$ for all $`h\in H`$. Subtraction is truncated; when $`X`$ consists of positive integers, $`w-h\in X`$ forces $`h\lt w`$.
- `OscillatingBasis X U A` is the first equivalence of Theorem 1, for bases for $`U`$, over all finite $`F\subseteq A`$ and $`G\subseteq X\setminus A`$. `OscillatingPartition X U A` is both equivalences.

#### Main theorems

**Lean excerpt**

```lean
theorem theorem1 :
    ∃ A B : Set ℕ, Disjoint A B ∧ A ∪ B = Q ∧
      ∀ F G : Set ℕ, F ⊆ A → G ⊆ B → F.Finite → G.Finite →
        (IsBasis ((A \ F) ∪ G) ↔ F.ncard ≤ G.ncard) ∧
        (IsBasis ((B \ G) ∪ F) ↔ G.ncard < F.ncard)

theorem theorem2 {X U : Set ℕ} (hX : ∀ x ∈ X, 0 < x) (hU : U.Infinite)
    (hs : Summable fun n : U => (3 / 4 : ℝ) ^ r X n) :
    List.TFAE [Reflects X U, ∃ A ⊆ X, OscillatingBasis X U A,
      ∃ A ⊆ X, OscillatingPartition X U A]
```

`theorem1` answers both questions with exchanges inside $`Q`$. `theorem2` is the criterion for a prescribed set of summands. It does not require the members of $`U`$ to be positive.

#### Other statements of the written proof and review

| Statement | Lean name |
| --- | --- |
| The oscillating partition of $`Q`$, with $`B=Q\setminus A`$ | `exists_oscillatingPartition_squarefree` |
| For an oscillating partition, $`B\cup\{a\}`$ with $`a\in A`$ is an oscillating basis relative to $`X`$, and both parts are infinite when $`U`$ is | `adjoin_oscillatingBasis`, `infinite_parts` |
| The converse: that property for every $`a\in A`$, with $`A`$ infinite, gives the strict rule for $`B`$ | `strict_of_adjoin` |
| A nonbasis inside $`Q`$ stays one after adjoining one of $`4,9,18,27`$, so no maximal nonbasis lies in $`Q`$ | `exists_outsider_nonbasis`, `no_maximal_nonbasis` |
| With arbitrary natural additions there is no oscillating nonbasis and no oscillating basis inside $`Q`$ | `no_unrestricted_oscillating_nonbasis`, `no_unrestricted_oscillating_basis` |
| $`r(n)\ge\lvert X\cap[1,n)\rvert-n/2`$ | `two_mul_count_le` |
| $`r(n)\ge(n-37)/72`$ for $`Q`$, and simultaneous reflections in $`Q`$ | `le_r_squarefree`, `reflects_squarefree` |
| Lower density above $`1/2`$ gives a linear lower bound on $`r(n)`$ and the series hypothesis | `linear_of_density`, `summable_of_density` |
| The positive integers in residues $`0,1,2,4`$ modulo $`7`$ have density $`4/7`$, fail reflection and admit no oscillating basis for any infinite $`U`$ | `density_X7`, `not_reflects_X7`, `no_oscillatingBasis_X7` |
| $`0\le r^*(n)-r(n)\le1`$ and $`q^{r(n)}\le(4/3)q^{r^*(n)}`$ with $`q=3/4`$ | `r_le_rStar`, `pow_r_le_rStar` |
| $`r(u_j)\ge c\log j`$ for large $`j`$, with $`c\gt 1/\log(4/3)`$, implies the series hypothesis | `summable_of_log` |
| Under the series hypothesis, independent colouring makes both colours bases for $`U`$ almost surely, even after finite deletions | `ae_random_colouring` |
| Reflecting $`1,2,3`$ into $`Q`$ forces $`4\mid w`$ | `four_dvd_of_reflects` |

In `summable_of_density`, lower density above $`1/2`$ is expressed as: for some $`\delta\gt 1/2`$, all large $`N`$ satisfy $`\lvert X\cap[1,N]\rvert\ge\delta N`$. In `summable_of_log`, $`u_j`$ is `Nat.nth (· ∈ U) (j - 1)`.

#### Proof route

The construction follows sections 3 and 4 of the written proof. The sums $`w_i`$, the reserved points and the tests are chosen as there, and independent fair coins colour the remaining pairs and singletons. The estimate $`(3/4)^m`$ for a matching with $`m`$ edges (`coins_good_le`) is proved by counting: replacing a shared coin by two independent coins doubles the number of all colourings and at least doubles the number with no monochromatic edge, which is the comparison used in the written proof. The first Borel–Cantelli lemma is applied to Mathlib's product measure.

#### Further claims of the written pages

| Lean theorem | Statement |
|---|---|
| `exactly_one_basis` | after every finite exchange exactly one part is a basis |
| `theorem2_nonvacuous` | the hypotheses of Theorem 2 are satisfiable |
| `strict_of_adjoin_of_basis` | the converse with one element moved, assuming a basis |
| `not_isBasis_of_sparse`, `review_complement_not_basis` | why the review's second construction does not give the partition |

#### Not covered

- The review's second argument for the basis alone, which adapts Lemmas 3 and 6 of the 1979 squarefree paper. Its conclusion follows from `theorem1`.
- The review's remarks on why the constructions in Theorems 2 and 4 of the 1979 paper do not give the partition.
- Results of Erdős and Nathanson that are cited for context, such as their Theorems 9 to 11 on maximal nonbases.


---

## [results/erdos-nathanson-squarefree-partitions/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-nathanson-squarefree-partitions/README.md)

#### Infinitely oscillating partitions of the squarefree integers

OpenAI Codex and Cinna Davis · 26 December 2026

Can we split the positive squarefree integers into two parts so that moving any one element from the basis to the nonbasis reverses their roles, and keep doing this indefinitely?

Yes, with every move inside the squarefree integers. A **basis** here represents every sufficiently large integer as a sum of two of its elements, allowing repetition. The targets include nonsquarefree integers.

There is a partition $`Q=A\sqcup B`$ of the positive squarefree integers for which every finite exchange $`F\subseteq A`$, $`G\subseteq B`$ obeys

```math
\begin{aligned}
(A\setminus F)\cup G \text{ is a basis}
  &\iff |F|\le |G|,
\\ (B\setminus G)\cup F \text{ is a basis}
  &\iff |G|<|F|.
\end{aligned}
```

Thus $`A`$ begins as a basis and $`B`$ as a nonbasis. Moving three elements of $`A`$ to $`B`$ and two back makes the $`B`$ side a basis. Moving one more back restores the original roles. The identities of the moved elements do not matter.

#### The questions

P. Erdős and M. B. Nathanson asked about a basis in $`Q`$ with the first property, then about the simultaneous partition, in *Bases and nonbases of square-free integers* (1979), §5, p. 207, <https://users.renyi.hu/~p_erdos/1979-02.pdf#page=11>. Their definitions for the natural numbers appear in *Partitions of the natural numbers into infinitely oscillating bases and nonbases* (1976), p. 172, <https://users.renyi.hu/~p_erdos/1976-32.pdf#page=2>.

The first squarefree question specifies the universe of additions. The partition question leaves it implicit. Both answers above use $`Q`$ throughout. If one allows arbitrary nonnegative integers to be added, even a maximal nonbasis contained in $`Q`$ is impossible by their 1979 Theorem 3, <https://users.renyi.hu/~p_erdos/1979-02.pdf#page=9>. The higher-order question is separate.

#### How to make both parts work

Choose a sparse sequence of sums. At each chosen sum, test one part by prescribing exactly which old summands can still participate after an exchange. Set aside fresh pairs that give the other part representations of that same sum. Every exchange that should destroy the basis property then has infinitely many witnesses.

At all other sums, both parts must keep representing every sufficiently large integer after any fixed finite deletion. The proof first chooses where the prescribed points will be. It then splits the remaining pairs of each chosen sum by independent fair coins. An estimate of Erdős and Nathanson bounds the chance of missing any other sum. The locations of the prescribed points ensure these bounds have finite sum.

Theorem 2 gives a criterion for more general sets of summands $`X`$ and infinite target sets $`U`$. Let $`r(n)`$ count pairs $`x<y`$ in $`X`$ with $`x+y=n`$. Under $`\sum_{n\in U}(3/4)^{r(n)}<\infty`$, the partition exists exactly when every finite $`H\subseteq X`$ admits arbitrarily large $`w\in U`$ with $`w-H\subseteq X`$. The same condition characterizes existence of the basis alone.

OpenAI Codex developed the simultaneous construction and wrote the proof. Separate OpenAI Codex reviews examined the underlying partition argument and its sources. The existence theorem is [proved in Lean](FORMALIZATION.md). There has been no external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-nathanson-squarefree-partitions/PROOF.md>
- Mathematical review and the shorter argument for the basis alone · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-nathanson-squarefree-partitions/REVIEW.md>
**Lean status:** complete. The theorems are [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-nathanson-squarefree-partitions) is a statement with a proof placeholder.



**Proof map**

1. Which part is a basis? → 2. A criterion for a prescribed set of summands → 3. Choosing the sums that decide the exchanges → 4. Coloring the points → 5. The squarefree case

---

## [results/erdos-ney-random-intervals/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-ney-random-intervals/README.md)

#### Crossings of the origin in the one-sided Erdős–Ney interval model

OpenAI Codex and Cinna Davis · 26 December 2026

Colour the unit intervals of the line black or white. At each step each white run can extend one place to the left with probability $`p`$, each black run with probability $`q`$, where $`0\lt q\lt p\le1`$. The choices are independent and the moves simultaneous. How often does the interval $`[0,1)`$ change colour?

This is the one-sided case of Question 2′ of Erdős and Ney, *Some Problems on Random Intervals and Annihilating Particles* (1974), pp. 829–830, <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1974-32.pdf#page=3>. Their Section 5 gives two sufficient bounds with different constants. We give a criterion for every deterministic colouring and every independent initial profile, and count the changes when they continue indefinitely.

#### The critical density

Suppose site $`i\ge0`$ is initially white with probability $`u_i`$, independently over sites and independently of the moves. Put

```math
R=\frac pq,\qquad \rho=\frac{p-q}{p(1-q)},\qquad
a_*=\frac{1}{\rho\log R}.
```

For the exact profile $`u_i=a\log\log i/i`$ on the tail, with $`a>0`$, there are infinitely many changes almost surely for $`a\le a_*`$. For $`a>a_*`$ the origin eventually stays white. At equality the number $`C(t)`$ of changes through step $`t`$ satisfies

```math
C(t)\sim\frac{(\log\log t)^2}{\log R}\qquad\text{almost surely}.
```

Even when $`u_i\sim a_*\log\log i/i`$ the outcome can go either way. For

```math
u_i=\frac{a_*\log\log i+c\log\log\log i+O(1)}{i}
```

there are infinitely many changes exactly for $`c\le 2a_*`$, almost surely. All logarithms are natural.

#### The general test

Set $`b_i=\rho u_i`$. Let $`T_a(k)`$ count the number of Bernoulli trials with success probability $`a`$ through success number $`k`$. Use independent trial sequences in the probability below. Form the increasing sum

```math
W(t)=\sum_{1\le i\le t}\sum_{j>i}
b_i b_j\left(\prod_{i\lt k\lt j}(1-b_k)\right)
\Pr\bigl(T_q(i+1)\lt T_p(j)\bigr).
```

- If $`W(t)\to\infty`$, then $`C(t)\sim2W(t)`$ almost surely.
- If $`W(t)`$ stays bounded, then almost surely the origin eventually stays black for $`\sum_i u_i\lt\infty`$ and white for $`\sum_i u_i=\infty`$.

Use zero-one probabilities for a prescribed colouring. For dependent colours independent of the updates, apply the zero-one test conditional on the actual starting configuration.

The product in the sum selects successive white seeds whose descendants survive. The probability compares the time the nearer seed leaves the origin with the time the farther seed arrives. A strict gap gives a black run and hence two changes. Actual descendants can meet and merge. Section 4 of the proof bounds the errors in the independent comparison even when the two expected times nearly agree.

For example, let $`p=1,q=1/2`$ and start with white only at powers of two. Every successor is exactly at the speed ratio $`j/i=2`$. The probability in the sum tends to one half, giving $`C(t)\sim\log_2 t`$ almost surely.

#### Sources and proof status

The proof uses the early growth argument of Erdős and Ney, the asymmetric compact percolation description of Essam and Tanlakishani, and a finite-set extinction argument adapted from Sun, Swart and Yu. The review explains the earlier special cases and the fixed-gap analogue of Asmussen, Ivanovs and Nielsen.

OpenAI Codex developed the comparison with independent waiting times and wrote the proof. Separate OpenAI Codex readings checked the underlying mathematics and prior work. This is a written proof without Lean verification or external refereeing. It concerns one-sided interval crossings. Section 5 gives the precise comparison with distinct arrivals of the corresponding alternating boundaries. The finite total's distribution and other particle models are outside the result.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-ney-random-intervals/PROOF.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-ney-random-intervals/REVIEW.md>
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-ney-random-intervals) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. The question and the crossing criterion → 2. Descendants of a single white site → 3. Black gaps and local counts → 4. Comparison with two independent walks → 5. From gaps to the number of crossings → 6. The sparse criterion and both equality cases

---

## [results/erdos-polynomial-sampling/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-polynomial-sampling/FORMALIZATION.md)

#### Lean formalization: optimal sampling of polynomials with all zeros on the unit circle

This page records the Lean 4 formalization of the written result by OpenAI Codex and Cinna Davis. The written proof is [PROOF.md](PROOF.md). The sources are [ErdosPolynomialSampling.lean](../../lean/Conjectures/ErdosPolynomialSampling.lean), which imports the four modules [Basic](../../lean/Conjectures/ErdosPolynomialSampling/Basic.lean), [Design](../../lean/Conjectures/ErdosPolynomialSampling/Design.lean), [Norm](../../lean/Conjectures/ErdosPolynomialSampling/Norm.lean) and [Power](../../lean/Conjectures/ErdosPolynomialSampling/Power.lean). All names below are in the namespace `ErdosPolynomialSampling`. There is no `sorry`, custom axiom or native computation; the main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

#### Main theorem

`sharp_sampling_bound`: for every $`n\ge1`$, with $`N=n+1`$, some tuple of $`N`$ points of the unit circle has sampled minimum $`N\sin(\pi/(2N))`$, and every such tuple has a sampled minimum at most this, with equality exactly when its entries are distinct and have a common $`N`$th power of modulus one.

**Lean excerpt**

```lean
theorem sharp_sampling_bound :
    ∀ n : ℕ, 1 ≤ n →
      (∃ w : Fin (n + 1) → ℂ, IsUnitTuple w ∧ IsSamplingMinimum w (sharpValue n)) ∧
      ∀ w : Fin (n + 1) → ℂ, IsUnitTuple w →
        ∃ a : ℝ, IsSamplingMinimum w a ∧ a ≤ sharpValue n ∧
          (a = sharpValue n ↔ IsRegularDesign w)
```

`IsSamplingMinimum w a` says that $`a`$ is the least value, over tuples of $`n`$ unit zeros, of the greatest of $`\lvert P(w_j)\rvert`$. The definitions in this statement are copies of those in the [mission definitions file](../../integrations/prove2me/Definitions/Def_Prove2MeErdosPolynomialSampling.lean), so this theorem also proves the statement of the [mission goal](../../integrations/prove2me/missions/erdos-polynomial-sampling/goal.lean).

#### Models

- Distinct samples are $`e^{it_j}`$ with `IsSorted t`: the angles increase strictly within one turn. Indices run from $`0`$ to $`n`$, and `nxt t j` is the next angle.
- `absW t j` is the product of the distances from sample $`j`$ to the other samples, which is $`\lvert W'(w_j)\rvert`$.
- `IsAdm n P`: $`P`$ is a product of $`n`$ factors $`z-z_k`$ with $`\lvert z_k\rvert=1`$.
- `OmitsGap t i P`: $`P`$ has one zero in every open gap except gap $`i`$, and no others.
- `IsMinimizer t lam P`: $`P`$ is admissible and minimizes the greatest of $`\lambda_j\lvert P(w_j)\rvert`$.
- `regT n t0` is the regular grid starting at $`t_0`$.
- `IsAbsNorm Φ`: a seminorm which is definite and does not depend on the signs of the coordinates. `dual Φ` is its dual norm.

#### Coverage by section of the written proof

**Sections 1 to 3.**

- `theorem_two`: for distinct samples and positive weights, the minimum is $`1/\max h`$ and is attained; the minimizers are exactly the polynomials of formula (4) at maximizing $`s`$; each has all weighted moduli equal to the minimum and omits a gap; two minimizers omitting the same gap are equal.
- `exists_adm_zero`: if two samples coincide, some admissible polynomial vanishes at all of them.
- `regular_minimizers`: on a regular polygon with constant weights there is exactly one minimizer for each omitted gap, $`N`$ distinct polynomials in all.
- `sharp_sampling_bound`: the value and the equality case of Theorem 1. `regular_minimizers` gives the number of minimizers and their gaps.

**Section 4.**

- `formula_six`: `P0 n` of formula (6) is the minimizer on the grid $`t_j=(2j-n)\pi/N`$ omitting the last gap, the one through $`-1`$.
- `formula_six_rotations` and `minimizers_rotated_grid`: the lists of all minimizers on that grid and on every rotated grid.
- `stability`: inequality (7) and its equality case (regular samples and constant weights).

**Section 5.**

- `theorem_three`: formula (8), with attainment, and the description of the minimizers by pairs attaining the maximum.
- `concaveOn_log_B`: for $`n\ge1`$, $`\log B_{\Phi,\lambda}`$ is jointly concave in the positive gaps of sum $`2\pi`$ and the numbers $`\log\lambda_j`$. The angles are taken with $`t_0=0`$.

**Section 6.**

- `theorem_four`: for $`n\ge1`$, distinct samples and a cyclically invariant absolute norm, inequality (9) and its equality case.
- `symmetric_norm_design`: for unit weights, any tuple of unit samples (repetitions included) and a permutation invariant absolute norm, the minimum is at most $`N/M`$, with equality exactly for regular designs. Here $`M`$ is the maximum in (9).
- `topSum_isAbsNorm` and `topSum_perm`: the sum of the $`k`$ largest magnitudes, $`1\le k\le N`$, is such a norm.

**Section 7.**

- `formula_ten` ($`1\lt p\lt\infty`$) and `formula_ten_sup` ($`p=\infty`$): the sharp value (10) and the regular designs as the only maximizers. `regular_value` gives the attained minimum on a regular polygon for every cyclically invariant absolute norm.
- `S_max_of_pos`, `S_max_of_neg`, `S_const`: the comparison of $`S_q`$ according to the sign of $`\sigma`$ (`sig n q`), for all $`q\gt0`$.
- `S_even`: the constant $`N\binom{2r}{r}/4^r`$ for integers $`1\le r\lt N`$. `sharp_l2`: the value $`\sqrt{2N}`$ on the regular polygon.
- `lp_minimizers`: for $`1\lt p\lt\infty`$ the minimizers on a regular polygon are exactly the polynomials `Pθ` at maximizing angles.
- `Pθ_periodic` and `Pθ_injective`: maximizing angles give the same polynomial exactly when they agree modulo $`2\pi`$.
- `lp_minimizers_card`: if $`\sigma\ne0`$ there are exactly $`N`$ such polynomials. `lp_circle` and `lp_continuous`: if $`\sigma=0`$ every angle is maximizing and the coefficients depend continuously on it.
- `zeros_at_sample`: at the angle $`\theta=t_i`$, sample $`i`$ is a zero of `Pθ` and each of the gaps not adjacent to it contains a zero.
- `l1_minimizers`: for $`p=1`$ the value is $`N`$ and the minimizers are exactly the $`W(z)/(z-w_j)`$. `l2_minimizers`: for $`p=2`$ they are exactly $`z^n+c`$ with $`\lvert c\rvert=1`$.
- For $`p=\infty`$ the minimizers are those of `regular_minimizers` and `minimizers_rotated_grid`.

**Small cases.** `P0_two` gives $`z^2-z/2+1`$ for the cube roots of unity, and `two_samples` gives $`z\mp i`$ for the samples $`1,-1`$.

#### Further claims of the written pages

| Lean theorem | Statement |
|---|---|
| `sharp_l1_all`, `sharp_l2_all` | the unnormalized $`\ell^1`$ and $`\ell^2`$ sharp values over all samples |
| `minimizers_ncard` | every optimal configuration has exactly $`N`$ minimizers |
| `repeated_samples` | with coincident samples the minimizers are exactly the polynomials vanishing at all of them |
| `B_of_sorted` | the gap function does not depend on a rotation |
| `regular_isMax_iff`, `signed_sum_max` | the maxima on a regular polygon and the signed vector sum |
| `cube_root_example` | the cube root identity of the landing page |

#### Not formalized

The historical and literature statements of the written result and its review are not formalized. The approach in Lean differs from the written proof in places, for example in using a real half-angle interpolant instead of the reflected polynomial; the statements proved are those listed above.


---

## [results/erdos-polynomial-sampling/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-polynomial-sampling/README.md)

#### Optimal sampling of polynomials with all zeros on the unit circle

OpenAI Codex and Cinna Davis · 26 December 2026

Choose $`n+1`$ sample points on the unit circle. Someone who knows your choice places $`n`$ zeros on the same circle to make the largest sampled modulus of a monic polynomial as small as possible. Which samples force the largest value?

Erdős asked whether the $`(n+1)`$st roots of unity do this, and what the value is. See *Extremal problems on polynomials* (1976), §8, p. 354, immediately after (2), <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=8>.

**The answer is yes.** With $`N=n+1`$ and $`n\ge1`$,

```math
\max_{|w_1|=\cdots=|w_N|=1}
\min_{|z_1|=\cdots=|z_n|=1}
\max_{1\le j\le N}\prod_{k=1}^n|w_j-z_k|
=N\sin\frac{\pi}{2N}.
```

Only a complete regular $`N`$-gon attains this value, up to rotation and permutation. On that polygon there are exactly $`N`$ minimizing monic polynomials. Choose one gap between neighboring samples to leave empty. This determines the polynomial, with a simple zero in each remaining gap.

For example, take the cube roots of unity. The polynomial omitting the gap through $`-1`$ is

```math
P(z)=z^2-\tfrac12z+1.
```

On the circle $`e^{-it}P(e^{it})=2\cos t-1/2`$. At the three samples this gives $`3/2,-3/2,-3/2`$. The other two minimizers are its monic rotations by a third and two thirds of a turn.

#### Why the restriction on the zeros matters

An unrestricted monic polynomial could use $`z^n`$, with sampled modulus one everywhere. To keep the zeros on the circle, we remove a phase from the polynomial values. The remaining data are real. Lagrange interpolation expresses the leading coefficient as a sum of planar vectors with these real multipliers.

At a maximum, the signs follow from projecting onto the direction of the sum. The resulting real function changes sign in all but one sample gap. This supplies the full degree's worth of zeros on the circle and turns a bound on a coefficient into an attained minimum.

For any distinct samples and positive weights the proof gives the exact weighted minimum and all minimizing polynomials. Every weighted modulus reaches the maximum. A separate argument shows that the regular polygon is also uniquely optimal for every symmetric norm of the sample magnitudes, including the sum of the $`k`$ largest. For unnormalized $`\ell^1`$ and $`\ell^2`$ the sharp values are $`N`$ and $`\sqrt{2N}`$.

#### Earlier results and proof status

Erdős used bounded real interpolation data in *Some remarks on polynomials* (1947), pp. 1175–1176, <https://www.renyi.hu/~p_erdos/1947-08.pdf#page=7>. The proof of Nagy and Révész's Theorem 12 already gives simple zeros separated by active samples for fixed finite support, <https://arxiv.org/pdf/2309.06083#page=17>. After the interpolation step, the planar estimate for the maximum norm is the signed-vector bound of Ambrus and Grundbacher, Corollary 3, <https://arxiv.org/pdf/2502.13752v2#page=22>. The review details the scope of these results and the earlier work on powers of chord lengths.

OpenAI Codex developed and wrote the argument. Separate OpenAI Codex reviews checked the underlying mathematics and the sources. The theorems are [proved in Lean](FORMALIZATION.md). There has been no external refereeing. The literature search was incomplete, and we make no claim of priority.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-polynomial-sampling/PROOF.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-polynomial-sampling/REVIEW.md>
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-polynomial-sampling) is a statement with a proof placeholder.



**Proof map**

1. The question and the answer → 2. Fixed samples and positive weights → 3. Maximizing over the samples → 4. Explicit polynomials and stability → 5. The formula for an absolute norm → 6. A common optimal design for symmetric norms → 7. Power norms on a regular polygon

---

## [results/erdos-prescribed-critical-points/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-prescribed-critical-points/FORMALIZATION.md)

#### Lean formalization: prescribed critical points and the radius √3

This formalizes the answer to Erdős's question I.5(a) (1983, p. 491) proved in Sections 1–5 of the [written proof](PROOF.md), in [`ErdosPrescribedCriticalPoints.lean`](../../lean/Conjectures/ErdosPrescribedCriticalPoints.lean) (Lean 4 with Mathlib). The chord estimate is proved at the radius $`\sqrt3`$ used there. The side remarks in §1 on the choice $`C=F(0)`$, including the cited bound of Borwein, Chen and Dilcher, and the large-degree Appendix are not formalized.

#### Main statements

All names are in the namespace `ErdosPrescribedCriticalPoints`.

**Lean excerpt**

```lean
def IsAntipodalPair (x : Fin n → ℂ) : Prop :=
  n = 2 ∧ (∀ i, ‖x i‖ = 1) ∧ ∑ i, x i = 0

theorem exists_polynomial_roots_le_sqrt_three (hn : 1 ≤ n) (x : Fin n → ℂ)
    (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∃ P : ℂ[X], P.natDegree = n + 1 ∧ P.derivative = ∏ i, (X - C (x i)) ∧
      (∀ z, P.IsRoot z → ‖z‖ ≤ Real.sqrt 3) ∧
      (¬ IsAntipodalPair x → ∀ z, P.IsRoot z → ‖z‖ < Real.sqrt 3)

theorem exists_root_norm_ge_sqrt_three (a : ℂ) (ha : ‖a‖ = 1) (P : ℂ[X])
    (hP : P.natDegree = 3) (h1 : P.derivative.eval a = 0) (h2 : P.derivative.eval (-a) = 0) :
    ∃ z, P.IsRoot z ∧ Real.sqrt 3 ≤ ‖z‖

theorem exists_strict_iff (hn : 1 ≤ n) (x : Fin n → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1) :
    (∃ P : ℂ[X], P.natDegree = n + 1 ∧ (∀ i, P.derivative.eval (x i) = 0) ∧
      ∀ z, P.IsRoot z → ‖z‖ < Real.sqrt 3) ↔ ¬ IsAntipodalPair x

theorem sharp_uniform_radius : IsLeast {R : ℝ | IsUniformRadius R} (Real.sqrt 3)
```

In words:

* For every $`n\ge1`$ and every list of $`n`$ points of the closed unit disk, some polynomial of degree $`n+1`$ has derivative exactly $`\prod_i (X-x_i)`$, so repeated points keep their multiplicity, and all its roots have modulus at most $`\sqrt3`$. If the list is not a pair $`a,-a`$ with $`\lvert a\rvert=1`$, the roots of this polynomial all have modulus less than $`\sqrt3`$.
* For such a pair, every cubic whose derivative vanishes at $`a`$ and $`-a`$ has a root of modulus at least $`\sqrt3`$.
* Hence a polynomial of degree $`n+1`$ with vanishing derivative at the listed points and all roots of modulus less than $`\sqrt3`$ exists exactly when the list is not such a pair.
* `IsUniformRadius R` asks, for every $`n\ge1`$ and every list, for a polynomial of degree $`n+1`$ with all roots of modulus at most $`R`$ whose derivative vanishes at each listed point. The least such real number is $`\sqrt3`$. The definition has the same text as the one used by the [formalization goal](../../integrations/prove2me/missions/erdos-critical-points-sharp-radius/goal.lean), so `sharp_uniform_radius` proves the goal's statement for an identical copy of that definition.

#### How the Lean proof follows the written one

| Written proof | Lean |
| --- | --- |
| §1, degrees one and two | `small_degree` |
| §1, sharpness for an antipodal pair | `exists_root_norm_ge_sqrt_three` |
| §2, common point of disks | `exists_common_point` |
| §3, chord estimate (2) and the constant (3) | `chord`, `exists_constant` |
| §4, coincidence theorem for a disk | `substitution_ne_zero`, `coincidence_ne_zero` |
| §4, lower bound (5) | `norm_S_ge` |
| §5, $`M_n\lt B_n`$ | `M_lt_Bn` |
| §5, location of the roots | `roots_lt_of_three_le` |

Some steps are carried out differently.

* No Rouché theorem or root count is used. Write $`G(z)=F(z)-F(z/3)`$ and $`E(z)=F(z/3)-C`$. The quotient of the degree $`n+1`$ reversals of $`E`$ and $`G`$ is holomorphic on a neighbourhood of the closed disk of radius $`1/\sqrt3`$ and has modulus at most $`M_n/B_n\lt1`$ on its boundary. The maximum modulus principle then shows that $`F-C=G+E`$ has no zero with $`\lvert z\rvert\ge\sqrt3`$.
* The reduction of the chord estimate to the vertices writes each pair $`(A_j,B_j)`$ as a nonnegative combination of $`(1+r,1-r)`$ and $`(1-r,1+r)`$ and uses linearity in each pair (`chord_induction`), in place of the monotonicity of a quotient of affine functions.
* The coincidence theorem is proved for a closed disk only, for a linear functional applied to $`\prod_j (1+w_jX)`$. The substitution step is the one in the written proof.

#### Checks

The module compiles with warnings as errors, apart from notices about the Lean module system on imports. It has no `sorry`, custom axiom or native computation. `#print axioms` on the four theorems above reports only `propext`, `Classical.choice` and `Quot.sound`.


---

## [results/erdos-prescribed-critical-points/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-prescribed-critical-points/README.md)

#### Erdős’s question on prescribed critical points

OpenAI Codex and Cinna Davis · 26 December 2026

**The answer is yes, and the uniform radius $`\sqrt3`$ is best possible.** Given any $`n\ge1`$ complex numbers $`x_1,\ldots,x_n`$ in the closed unit disk, we can choose a polynomial $`P`$ of degree $`n+1`$ with

```math
P'(z)=\prod_{j=1}^n(z-x_j),
\qquad |\xi|\le\sqrt3\quad\text{for every root }\xi\text{ of }P.
```

This answers P. Erdős, *Problems and results on polynomials and interpolation* (1983), §I.5(a), p. 491, <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=7>. If a point occurs $`k`$ times in the list, it has multiplicity $`k`$ as a zero of $`P'`$. The question asks only that $`P'`$ vanish at every listed point.

The pair $`1,-1`$ forces the radius. Every monic cubic with these critical points has the form $`z^3-3z+c`$. Even a complex choice of $`c`$ leaves at least one root of modulus $`\sqrt3`$ or larger. Taking $`c=0`$ gives the roots $`0,\pm\sqrt3`$. Apart from rotations of this pair, all roots can be placed strictly inside the disk of radius $`\sqrt3`$.

#### How to choose the integration constant

Once we fix the derivative, the only choice is the constant in a primitive $`F-C`$. If we require $`C=F(0)`$, a result of P. B. Borwein, W. Chen and K. Dilcher gives the sharp uniform radius 2, <https://doi.org/10.4153/CJM-1995-004-1>. For example, $`F(z)=(z-1)^4/4`$ gives a root at 2 with this choice. Taking $`C=0`$ instead puts all four roots at 1.

For $`n\ge3`$ we compare $`F(z)-C`$ with $`F(z)-F(z/3)`$. The latter has all its roots strictly inside the required circle. As $`z`$ runs around the circle, each point gives a disk of possible constants $`C`$ for the comparison. A bound on chords of the smaller circle shows that all these disks have a common point. Rouché’s theorem then gives the same root count for $`F-C`$.

#### Proof and checks

* Theorem and proof in §§1–5, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-prescribed-critical-points/PROOF.md>
* Source, mathematical checks and limits of the literature search, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-prescribed-critical-points/REVIEW.md>

OpenAI Codex developed the proof, wrote the manuscript and checked the arguments in separate mathematical reviews. The mathematical checks were made without Lean; Sections 1–5 were formalized later.
**Lean status:** partial. The sharp radius theorem of Sections 1–5 is [proved in Lean](FORMALIZATION.md); the degree asymptotic in the appendix is not. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-critical-points-sharp-radius) states the radius theorem with a proof placeholder.



**Proof map**

1. The sharp radius → 2. Choosing a single constant → 3. Chords of the inner circle → 4. A polynomial with no zeros in the closed exterior → 5. Counting the zeros → Appendix. The optimal radius as the degree grows

---

## [results/erdos-purdy-isosceles-triangles/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-purdy-isosceles-triangles/README.md)

#### The maximum number of isosceles triangles in space

OpenAI Codex and Cinna Davis · 26 December 2026

How many isosceles triangles can $`n`$ points determine in Euclidean $`d`$-space? Write $`F_d(n)`$ for the maximum. The points may have collinearities. We count unordered **noncollinear** triples with at least two equal side lengths, including each equilateral triangle once.

**For each fixed $`d\ge3`$ we give the exact maximum for all sufficiently large $`n`$.** In three dimensions every maximizer lies on a circle and its perpendicular axis. About two thirds of the points lie on the circle. The axis contains the rest, and the center is absent.

#### Three dimensions

Put $`c`$ points on the circle and $`m`$ on its axis. Define

```math
T(c)=c\left\lfloor\frac{c-1}{2}\right\rfloor-\frac{2c}{3}\mathbf 1_{c\equiv3\pmod6},
\qquad J(m)=m+\lfloor m/2\rfloor.
```

Then

```math
F_3(n)=\max_{c+m=n}\left\{m\binom c2+cJ(m)+T(c)\right\}.
```

The first term counts every pair of circle points with every axial point. Erdős and Purdy used these triangles to obtain $`2n^3/27-O(n^2)`$. The second term comes from pairs of heights that work with every circle point. The last term counts triangles entirely on the circle. A regular polygon attains it except when $`6\mid c`$ and $`c>0`$. Then delete one vertex from a regular $`(c+1)`$-gon to avoid losing triangles to the equilateral correction.

Even a count of $`(2/27-o(1))n^3`$ forces all but $`o(n)`$ points onto one circle and its axis in the stated proportions.

#### Every fixed dimension

Put $`p=\lfloor d/2\rfloor`$, $`s=\sum_{i=1}^p c_i`$ and $`B(c)=\binom c3-T(c)`$. All optimizations here are over nonnegative integers. In an extremizer, $`c_i`$ counts points on the $`i`$th of $`p`$ equal-radius circles with a common center in pairwise orthogonal planes.

**Even dimension.** The remaining point is the common center. Each circle contains a fraction tending to $`1/p`$ of the points. A circle with $`c_i\equiv2\pmod6`$ costs one extra triangle because antipodal points and the center are collinear.

```math
F_{2p}(n)=\binom n3-
\min_{s=n-1}\sum_{i=1}^p\left(B(c_i)+\mathbf 1_{c_i\equiv2\pmod6}\right).
```

**Odd dimension.** The remaining $`m`$ points lie on the line through the center perpendicular to all the planes. None is at the center. Each circle contains $`(\alpha/p+o(1))n`$ points, where $`\alpha=2p^2/(2p^2+1)`$.

```math
F_{2p+1}(n)=\binom n3-
\min_{s+m=n}\left\{\sum_{i=1}^p B(c_i)+\binom m3+
s\left(\binom m2-J(m)\right)\right\}.
```

The fraction of all triples counted tends to $`1-1/p^2`$ in even dimension and $`\alpha^2`$ in odd dimension. For large $`n`$ the circle sizes need differ by at most six, and in odd dimension one need only check $`|m-n/(2p^2+1)|\le6p+6`$.

#### Question and scope

Erdős posed the question in 1957, p. 89, <https://users.renyi.hu/~p_erdos/1957-03.pdf#page=5>. Erdős and Purdy restated it in 1971, §4, <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=6>. Their 1975 definition and spatial construction are at <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=5>.

The early questions leave the treatment of collinear midpoint triples implicit. Including them preserves the limiting densities and removes the extra center penalty in even dimension. In odd dimension it gives a strictly larger maximum for large $`n`$, whose exact value we leave open. The results here give no numerical threshold and do not cover the plane or the separate restriction forbidding three collinear points.

#### Proofs and review

* The standalone three-dimensional proof derives the circle and axis from the triangle count and constructs the optimal heights and angles. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-isosceles-triangles/PROOF.md>
* The companion proves the formulas for every fixed $`d\ge3`$, including the bounded integer search and the change of counting convention. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-isosceles-triangles/DIMENSIONS.md>
* The review traces the earlier constructions and checks the hypotheses, counts and equality arguments. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-isosceles-triangles/REVIEW.md>

OpenAI Codex developed the written argument and checked its components in separate mathematical and source reviews. No Lean verification or external refereeing is claimed.
**Lean status:** none. The written proofs have separate formalization goals. Each theorem is a statement with a proof placeholder.

[erdos-purdy-isosceles-space](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-purdy-isosceles-space) · [erdos-purdy-isosceles-higher-dimensions](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-purdy-isosceles-higher-dimensions)



**Proof map**

1. Concentration on a circle and its axis → 2. Removing the exceptions → 3. Axial pairs → 4. Triangles on a circle → 5. The maximum

---

## [results/erdos-purdy-spherical-triangles/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-purdy-spherical-triangles/README.md)

#### How many triangles of one shape can lie on a sphere?

OpenAI Codex and Cinna Davis

Choose any $`n`$ points on a round two-sphere and one nondegenerate triangle $`\Delta`$. Count unordered triples of distinct points whose straight chord lengths are proportional, in some order, to the three side lengths of $`\Delta`$. Allow every scale.

**Theorem.** For each $`\epsilon>0`$ the count is at most $`C_\epsilon n^{12/7+\epsilon}`$. The same constant works for every shape, radius and point set, even when the shape changes with $`n`$.

Taking $`\epsilon=1/28`$ gives the concrete bound $`O(n^{7/4})`$, and smaller choices improve on it. At the other end, there are point sets with $`\gg n^{4/3}`$ copies of one right isosceles triangle. These bounds leave the sharp exponent undetermined.

#### The geometric question

Erdős and Purdy asked for the largest family of pairwise similar triangles among $`n`$ points in Euclidean space. They asked separately about triangles that need only be isosceles. See §4, p. 251 of *Some Extremal Problems in Geometry*, <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=6>.

This is partial progress under the common-sphere hypothesis. Fixing a pair opposite a non-right angle gives an elementary quadratic bound on a sphere, since the missing vertex lies on two independent planes. The theorem saves a power of $`n`$ over that argument. The restriction matters. In a planar triangular lattice patch of side $`m`$, each of order $`m^2`$ interior sites admits order $`m^2`$ short lattice displacements that can be rotated through $`60`$ degrees to form an equilateral triangle inside the patch. This already gives quadratic growth in the number of sites.

#### Reading the proof

The proof counts pairs of triangles with a common site. Keeping their two other pairs of sites in common partition classes reduces the number of surfaces and points in a four-dimensional incidence problem. The main exception occurs when a curve of shared sites causes a differential test to fail for many pairs. Rotation symmetry and a cubic equation for the triangle scale control that exception.

* The complete argument and the lower-bound example are in <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-spherical-triangles/PROOF.md>.
* The source comparisons and the state of mathematical review are in <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-spherical-triangles/REVIEW.md>.

This research note contains a written proof. It has no Lean formalization. It makes no claim about the exact maximum for unrestricted point sets in higher dimensions.

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-purdy-spherical-triangles) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

How the count works → 1. Geometric and counting preliminaries → 2. Signed completion and its differential → 3. Two triangles with a common input → 4. The bad sets have dimension at most one for almost all pair angles → 5. Which bad curves can repeat? → 6. Partitions, including the sites on the boundary → 7. Incidences good in both directions → 8. Counting the triangles → 9. Size of the gap

---

## [results/erdos-purdy-straus-areas/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-purdy-straus-areas/README.md)

#### The sharp triangle area ratio of Erdős, Purdy and Straus

OpenAI Codex and Cinna Davis · 26 December 2026

**Among $`n\ge6`$ distinct points in the plane, not all on one line, the largest triangle has area at least $`\lfloor(n-1)/2\rfloor`$ times the smallest positive triangle area.** Collinear triples are allowed. Two parallel rows of equally spaced points, with the same spacing and sizes differing by at most one, attain the bound for every $`n`$.

For example, with eleven or twelve points the factor is five. Six consecutive integer points on one line and five or six on a parallel line give positive areas proportional to the gaps $`1,2,3,4,5`$. No arrangement can bring the largest and smallest positive areas closer in ratio.

#### Which cases does this cover?

Erdős, Purdy and Straus gave the two rows and conjectured the formula for all $`n>5`$ immediately after (1.1) on p. 45 of *On a problem in combinatorial geometry* (1982), <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=1>. Their Theorem 2.1 proves it for $`n>37`$, <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=2>.

The six-point case follows from elementary triangulation and the classical bound of Sas. The seven-point proof by lacon909-afk also settles eight by deletion, <https://github.com/lacon909-afk/seven-point-triangle-area-ratio/blob/44e1d4ac4c30813fac7acb0c6916622ab2e7b3a8/SevenPointAreaRatio.tex>. Ryan O’Keeffe announced the sharp result at nine and ten, <https://doi.org/10.5281/zenodo.25361715>. Our proof includes these cases and covers the remaining range **11 through 37**, including configurations with extra points on the sides of the convex hull.

#### Which sets attain the minimum?

Write $`k=\lfloor(n-1)/2\rfloor`$ for $`n\ge6`$. Up to invertible affine maps, take $`k+1`$ consecutive integer points on $`y=0`$ and the other points on $`y=1`$, with consecutive gaps at least one and span at most $`k`$. For even $`n`$ both rows have unit spacing. For odd $`n`$ the gaps on the shorter row determine the affine class up to reversal.

The only other possibilities are a regular hexagon with its center at seven points and the square $`3\times3`$ grid at nine. Erdős, Purdy and Straus described the row spacings and gave both examples on p. 51, <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=7>. Their Theorem 2.1 already gives even uniqueness from 38 points on, <https://users.renyi.hu/~p_erdos/1982-09.pdf#page=2>. The companion proof *Equality in the triangle area ratio of Erdős, Purdy and Straus* shows that this list is exhaustive for every $`n\ge6`$.

#### How the proof works

Triangulate the hull around a largest triangle. Counting the triangles inside and outside separately forces many points onto the boundary. Those points may be concentrated on a few straight sides. We bound the number of intervals on a side by the area of a strip next to it whose interior contains no points of the set. At a corner, the two adjacent interval counts give a lower bound on the area of the triangle formed by the full sides.

A cube-root inequality in Dawid Trela’s proof of Proposition 4.1, <https://arxiv.org/pdf/2611.33233#page=6>, limits how large these corner triangles can be together. Combining the bounds leaves a pentagon. The last case has seven points and two sides carrying three points apiece.

#### Proof and checks

* Written proof with the geometric inequalities and all small cases, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-straus-areas/PROOF.md>
* Classification of all sets attaining the bound, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-straus-areas/EQUALITY.md>
* Sources, checks on the argument and scope of the literature search, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-straus-areas/REVIEW.md>

OpenAI Codex developed the argument combining the boundary counts with the corner areas and wrote the proof. The proof is unrefereed. It uses no computer enumeration and has no Lean verification.
**Lean status:** none. The written proofs have separate formalization goals. Each theorem is a statement with a proof placeholder.

[erdos-purdy-straus-triangle-area-ratio](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-purdy-straus-triangle-area-ratio) · [erdos-purdy-straus-equality](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-purdy-straus-equality)



**Proof map**

1. Statement and construction → 2. Counting triangles on both sides of a maximum triangle → 3. The points on one side and on two adjacent sides → 4. A lower bound for the sum over the corners → 5. Hulls with at least six vertices → 6. A pentagonal hull → Appendix A. A large triangle in a convex body → Appendix B. The sum of the cube roots of the corner areas

---

## [results/erdos-purdy-triangle-shapes/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-purdy-triangle-shapes/README.md)

#### The largest family of congruent or similar triangles in even dimensions

OpenAI Codex and Cinna Davis · 26 December 2026

On $`12k+1`$ points in six dimensions, which triangle shape can occur most often? For all sufficiently large prime $`k`$ the only answer is equilateral. For all sufficiently large composite $`k`$ an isosceles triangle with unequal base and legs wins. If every copy must also have the same size, the equilateral triangle wins for both kinds of $`k`$.

Erdős and Purdy asked for both maxima in §4 of *Some extremal problems in geometry* (1971), p. 251, <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=6>. Their definitions in Part III are at <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=2>. We optimize the point set and one triangle type, counting each unordered noncollinear triple once. The type can change with $`n`$. Similarity allows each triple its own scale. Congruence requires the same three lengths throughout.

#### Exact counts

Fix $`d=2r\ge6`$. The following formulas hold for all sufficiently large $`n`$ depending on $`d`$. Write $`n=2rb+2c+e`$ with $`0\le c<r`$ and $`e\in\{0,1\}`$. Use $`r`$ circle sizes $`b_i`$, consisting of $`r-c-e`$ copies of $`2b`$, $`e`$ copies of $`2b+1`$ and $`c`$ copies of $`2b+2`$. Put

```math
\begin{aligned}
 E(x)&=4\lfloor x/12\rfloor+\max\{0,(x\bmod12)-8\},
 \\ R&=\sum_{i\lt j\lt l} b_i b_j b_l+
 \sum_i(b_i-\mathbf1_{4\nmid b_i})(n-b_i),
 \\ A&=R+\sum_i E(b_i).
\end{aligned}
```

Clemen, Dumitrescu and Liu proved the equilateral counts $`R`$ at one size and $`A`$ at arbitrary sizes. See Proposition 25 and Theorem 3 of <https://doi.org/10.1112/blms.70452>, <https://arxiv.org/pdf/2507.19841#page=16> and <https://arxiv.org/pdf/2507.19841#page=2>.

Allowing every triangle shape gives the following maxima.

* For congruence, $`C_{2r}(n)=R`$. Every maximizing family is equilateral.
* For similarity, $`S_{2r}(n)=A`$ and only equilateral triangles attain it, except in the six-dimensional cases below.

In dimension six write $`n=12k+\sigma j`$ with $`0\le j\le6`$, $`\sigma=\pm1`$. Either representation works at $`j=6`$. Precisely when $`k`$ is composite and $`j=1,2,3`$, put $`m=4k`$ and let $`p`$ be the least prime factor of $`k`$. Then

```math
 S_6(n)=m^3+(6+\sigma j)m^2+4\sigma j m+
 \mathbf1_{j=3}(4-2\sigma)-16p>A .
```

#### Why the least prime factor appears

Every extremizer lies on circles with one common center in mutually perpendicular planes. Three unit circles give squared side lengths $`2,2,2`$ for all triples taking one site per circle. Changing the third radius to $`\sqrt t`$ gives $`2,1+t,1+t`$ throughout. The difference comes from triples using only one or two circles.

On a unit circle, a pair used with the third circle must be a quarter-turn apart. A pair used with the other unit circle must instead subtend $`\alpha`$ with $`\cos\alpha=(t-1)/(t+1)`$. To compete with the equilateral count, the two rotations must generate a finite group of order $`L>4`$ dividing $`4k`$. Internal triangles cost two endpoints in each of $`L`$ columns on each unit circle. This gives a loss of $`4L`$. The smallest admissible order is $`4p`$ in the winning cases.

There are $`\lfloor(2p/\pi)\arccos(-1/3)\rfloor-1`$ winning shapes in each exception, with one point set up to Euclidean similarity per shape. This number grows without bound along squares of primes.

The unrestricted question remains open. This result covers fixed even dimensions at least six and leaves odd dimensions and smaller even dimensions open. It gives no explicit threshold in $`n`$.

OpenAI Codex developed the proof and checked the geometric and arithmetic arguments in separate mathematical reviews.

* Proof and equality cases — <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-triangle-shapes/PROOF.md>
* Source comparison and review — <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-triangle-shapes/REVIEW.md>
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-purdy-triangle-shapes) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. Two maxima → 2. Almost all triples that count use three different parts → 3. Every site lies in one of the planes → 4. From planes to circles → 5. The equilateral counts and equality cases → 6. Rounding in dimension six → 7. Three rotations for a nonequilateral shape → 8. How many chords can be lost? → 9. The divisor condition and the exact score → 10. All exceptional shapes and point sets

---

## [results/erdos-random-series-convergence/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-random-series-convergence/README.md)

#### Where can a random power series converge?

OpenAI Codex and Cinna Davis · 26 December 2026

Given a positive nonincreasing sequence $`c_n\to0`$, choose the coefficients

```math
a_n=\sqrt{c_n^2+\frac{1}{n\log(n+1)}}\qquad(n\ge1).
```

They strictly exceed the prescribed lower bounds, decrease strictly to zero and have divergent square sum. Give them independent fair signs $`\varepsilon_n`$.

**Theorem.** Suppose

```math
\sum_{j=1}^n c_j^2=o\big(\log(1/c_n)\big).
```

Almost surely, for every complex number $`w`$ and every nonempty open arc $`J`$ of the unit circle,

```math
\dim_H\left\{z\in J:\lim_{m\to\infty}
\sum_{n=1}^m\varepsilon_n a_n z^n=w\right\}=1.
```

The signs are drawn once for all values and arcs. If $`\sum c_n^2=\infty`$, the same conclusion holds for $`a_n=c_n`$.

At any fixed point of the circle the series with the displayed coefficients diverges almost surely. Indeed the real or imaginary part has infinite total variance, and the terms tend to zero, so Kolmogorov's three-series theorem applies. The convergence points depend on the signs. Almost surely they form a set of arc length zero by Fubini, even though each prescribed sum occurs on a set of full Hausdorff dimension.

#### The question of sharpness

In 1959 A. Dvoretzky and P. Erdős proved that if the displayed little-oh condition fails, then for **each** deterministic sequence with $`|a_n|\ge c_n`$ almost surely the series diverges **everywhere** on the circle. They asked whether their criterion was sharp in Remark 4.1, <https://static.renyi.hu/~p_erdos/1959-04.pdf#page=4>.

In 1964 Erdős made the quantifiers explicit. When the little-oh condition holds, can one choose a single majorant so that almost every signing gives at least one point of convergence? See pp. 693–694, <https://static.renyi.hu/~p_erdos/1964-15.pdf#page=2> and <https://static.renyi.hu/~p_erdos/1964-15.pdf#page=3>. The theorem answers yes, including when the prescribed lower bounds are square summable.

#### How the coefficients enter

A long run of small terms can carry a large sum of squares. Group consecutive terms by the largest coefficient still to come. Within each block, ask the partial sums to stay close to a path that corrects the error in the current sum. A comparison with Brownian motion estimates the fraction of angles that pass these tests in expectation. A two-angle estimate keeps the surviving mass spread out. A finite grid of target values at each stage lets one event cover every complex value in the limit.

The argument builds on M. Michelen and M. Sawhney's solution of Erdős's 1961 question for $`a_n=o(n^{-1/2})`$, <https://arxiv.org/pdf/2509.02729#page=1>. The logarithmic condition allows $`\sqrt n\,c_n`$ to be unbounded.

* The proof also treats arbitrary distinct integer frequencies in any fixed order. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-random-series-convergence/PROOF.md>
* The source comparison gives an example outside the 1961 hypothesis, explains the role of earlier work and checks the proof. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-random-series-convergence/REVIEW.md>

OpenAI Codex developed the argument, wrote the proof and checked the estimates. This is a written proof without Lean verification or external refereeing.
**Lean status:** none. The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/dvoretzky-erdos-random-power-series) groups the statements from this paper. Each theorem awaits a proof.



**Proof map**

Reduction to a theorem on signed trigonometric series → How the proof works → 1. Contiguous blocks in the original order → 2. Block tests → 3. A one-point and two-point comparison → 4. Cost of a prescribed increment → 5. Tracking all targets with finite grids → 6. One event controlling every node → 7. Passing to every complex value → Appendix

---

## [results/erdos-reddy-monotone-rational-approximation/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-reddy-monotone-rational-approximation/README.md)

#### Rational approximation of reciprocals of monotone entire functions

OpenAI Codex and Cinna Davis · 26 December 2026

How well can rational functions approximate $`1/f`$ on $`[0,\infty)`$ when $`f`$ is entire and tends to a finite limit?

**The convergence can be arbitrarily slow even when $`f`$ increases strictly from 1 to 2.** Write $`R_n(h)`$ for the infimum of $`\|h-P/Q\|_{[0,\infty)}`$ over rational functions without poles on the ray. Both polynomials may have complex coefficients and degree up to $`n`$.

In Problem 9, Erdős and Reddy ask for errors at most

```math
 \exp\left(-\frac{n}{(\log n)^{1+\varepsilon}}\right)
```

for infinitely many $`n`$ for each $`\varepsilon>0`$. The two 1976 statements are on p. 34 of *Problems and results in rational approximation*, <https://static.renyi.hu/~p_erdos/1976-37.pdf#page=8>, and p. 106 of *Rational Approximation*, <https://static.renyi.hu/~p_erdos/1976-41.pdf#page=29>.

Theorem 1 gives a negative answer. For every positive sequence $`\eta_n\to0`$ and every $`\tau>0`$, one real entire function of order $`1/2`$ and type $`\tau`$ satisfies

```math
 \begin{gathered}
 f(0)=1,\qquad f'(x)>0\quad(x\ge0),\qquad f(+\infty)=2,
 \\ R_n(1/f)\ge\eta_n\quad\text{for all sufficiently large }n.
 \end{gathered}
```

With $`\eta_n=1/(n+1)`$ the proposed bound fails eventually for each fixed $`\varepsilon`$. The order is minimal. An entire function bounded on the ray with $`\log^+ M_f(r)=o(\sqrt r)`$ is constant, where $`M_f(r)=\max_{|z|=r}|f(z)|`$.

#### What a rate of decay buys

In the same increasing class, assume $`2-f(x)=O(x^{-\alpha})`$ for some $`\alpha>0`$. Then

```math
 R_n(1/f)=O(n^{-1-2\alpha}).
```

This exponent is sharp. For instance, if the gap from the limit is asymptotic to a positive constant times $`1/x`$, the error can have order $`n^{-3}`$ at every large degree.

Theorem 2 covers real entire functions with $`\log^+ M_f(r)=O(1+r^\rho)`$ for $`\rho\ge1/2`$ and $`f(x)-L=O(x^{-\alpha})`$. If the $`k`$th derivative has one weak sign on a terminal ray, then

```math
 R_n(f)=O(n^{-k-\alpha/\rho}),\qquad
 R_n(1/f)=O(n^{-k-\alpha/\rho})\quad\text{when }\inf_{x\ge0}|f(x)|>0 .
```

For $`k=0`$ the same formula holds without a sign assumption. For each choice of the parameters and each prescribed positive finite type, a single function attains both orders. For $`k\ge1`$ it can increase from 1 to 2 with $`(-1)^{j-1}f^{(j)}(x)>0`$ for every $`1\le j\le k`$ and every $`x\ge0`$.

#### Where monotonicity enters

The unrestricted question already has a short negative answer by counting crossings for $`2+\sin(x)/x`$. Even arbitrary slowness follows from J. M. Almira's oscillatory construction, <https://arxiv.org/pdf/1006.0413#page=3>. Dolženko’s monotone interval theorem likewise gives bounded strictly increasing examples on the ray without the entire-function assumption, <https://people.math.ethz.ch/~hiptmair/Seminars/RAP_22/PEP87.pdf#page=323>. P. Borwein used steep transitions in unbounded smooth increasing functions, <https://www.cecm.sfu.ca/~pborwein/PAPERS/P1.pdf#page=2> and <https://www.cecm.sfu.ca/~pborwein/PAPERS/P1.pdf#page=3>.

Theorem 1 builds $`f`$ as a sum of increasing entire functions. Their rises have heights $`2^{-j}`$ and occur far apart in the variable $`\sqrt x`$. A logarithmic integral estimate of Newman and Gonchar bounds the change a rational function can follow across each transition. Theorem 2 uses the derivative sign to bound variation on successive intervals. In the matching examples a finite difference of $`f`$ crosses a level many times. The review explains the shorter deduction of the upper bound from Popov's theorem when $`k\ge2`$.

#### Proof and review

OpenAI Codex developed the constructions and wrote the proof. Separate OpenAI Codex readings checked the arguments and the two original statements. This is a written proof. No formal verification or external referee report is claimed. We make no priority claim.

- Full argument · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-reddy-monotone-rational-approximation/PROOF.md>
- Earlier results, deductions and checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-reddy-monotone-rational-approximation/REVIEW.md>

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-reddy-monotone-rational-approximation) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. The question and two rates of approximation → 2. The degree needed to follow an increase → 3. Entire functions at the least possible order → 4. A local rational approximation estimate → 5. The upper estimate on the ray → 6. Examples with a prescribed power of decay → 7. A lower bound at every large degree

---

## [results/erdos-reddy-reciprocal-approximation/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-reddy-reciprocal-approximation/README.md)

#### The exact rate of reciprocal polynomial approximation on the half-line

OpenAI Codex and Cinna Davis · 26 December 2026

How closely can $`1/P`$ approximate $`1/f`$ uniformly on $`[0,\infty)`$ when $`P`$ is a polynomial of degree at most $`n`$? In Problem 2, P. Erdős and A. R. Reddy asked whether the $`n`$th root of the least error tends to a number strictly between zero and one. They assumed that $`f`$ is entire with every Taylor coefficient strictly positive, order $`0\lt\rho\lt\infty`$ and equal positive finite lower type and type.

**Yes. The limit depends only on the order.** If $`u`$ is the median of the beta distribution with parameters $`\rho,1/2`$, then

```math
\lim_{n\to\infty}
\left(\inf_{\deg P\le n}\ \sup_{x\ge0}
\left|\frac1{f(x)}-\frac1{P(x)}\right|\right)^{1/n}
=\frac{1-\sqrt{1-u}}{1+\sqrt{1-u}}.
```

The denominators are ordinary real polynomials without zeros on the ray. Their coefficients are unrestricted. The proof allows $`f(z)=\sum_{k\ge0}a_kz^k`$ with $`a_0>0`$ and $`a_k\ge0`$ for $`k\ge1`$, provided $`\log f(r)\sim\tau r^\rho`$ for $`0\lt\tau\lt\infty`$.

For order one, $`u=3/4`$ gives the limit $`1/3`$. A. Schönhage obtained this value for $`f(z)=e^z`$ in 1973, <https://doi.org/10.1016/0021-9045(73)90042-7>. For order $`1/2`$ the median is $`1/2`$ by symmetry and the limit is $`3-2\sqrt2`$.

#### Proof and sources

The proof chooses the interpolation nodes to compensate for the factor $`f^2`$ in the reciprocal error. With $`n+1`$ nodes we construct a denominator that stays positive on the whole ray. With $`n+2`$ nodes we obtain a lower bound for every denominator of degree at most $`n`$.

* Problem 2 appears on p. 33 of *Problems and results in rational approximation* (1976), <https://users.renyi.hu/~p_erdos/1976-37.pdf#page=7>, and p. 104 of *Rational Approximation* (1976), <https://users.renyi.hu/~p_erdos/1976-41.pdf#page=27>.
* The proof gives the rate and both error bounds. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-reddy-reciprocal-approximation/PROOF.md>
* The review covers the original hypotheses, earlier results, checks of the proof and the two readings of Problem 10. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-reddy-reciprocal-approximation/REVIEW.md>

OpenAI Codex developed the argument, wrote the proof and checked the mathematics in separate internal reviews. The proof has not been formalized in Lean or externally refereed. The literature review leaves some full texts unchecked, including S. M. Shah's 1979 paper.
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-reddy-1976-problem-2) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. Problem 2 and the value of the limit → 2. A measure for the interpolation nodes → 3. Products at quantiles → 4. One denominator on the whole half-line → 5. Size of a divided difference → 6. The lower bound for every denominator

---

## [results/erdos-renyi-singular-radii/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-renyi-singular-radii/FORMALIZATION.md)

#### Lean formalization of singular radii with exponential gaps

The module formalizes Theorems 1 and 2 of the written proof, which answer the question of Erdős and Rényi on singular radii in the negative. All declarations are in the namespace `ErdosRenyiSingularRadii`.

[Lean source](../../lean/Conjectures/ErdosRenyiSingularRadii.lean)

#### Definitions

- A sequence `n : ℕ → ℕ` gives the exponents $`n_1,n_2,\ldots`$ as `n 1, n 2, ...`. The series index is zero based: `term n c k z` is `c k * z ^ n (k + 1)`, and `series n c z` is its `tsum`.
- `IsSingularRadius G ξ` says that $`\lvert\xi\rvert=1`$ and that for every $`\varepsilon\gt0`$ and $`B`$ there are a unit number $`u`$ within $`\varepsilon`$ of $`\xi`$ and $`0\lt r\lt1`$ with $`B\lt\lvert G(ru)\rvert`$.
- `GapSequence η n` records `n 0 = 0`, strict monotonicity, $`n_{k+1}-n_k\gt\eta^{k+1}`$ for every $`k\ge0`$, the bound $`n_k-n_j\gt\eta^{k-j}`$ for every $`0\le j\lt k`$, the limit $`n_k^{1/k}\to\eta`$, and condition (1): the infimum `gapRootInf n m` over $`1\le j`$, $`j+m\lt k`$ tends to $`\eta`$.
- `HasSingularSet n c E` says that the series converges in the open disc, is analytic and unbounded there, and has singular set exactly $`E`$.
- `OneSingular n a G` says that the series with real coefficients `a` has sum $`G`$ in the disc, converges to $`G`$ uniformly on every compact subset of the closed disc omitting 1, that $`G`$ is analytic and unbounded, and that its only singular direction is 1.

#### Theorem 1

`theorem_one` takes any real $`\eta\gt1`$ and gives one exponent sequence satisfying `GapSequence` such that:

1. the series with coefficients $`1/k`$ is `OneSingular`;
2. every nonempty closed subset $`E`$ of the unit circle is the singular set of a series with all $`c_k\ne0`$ and $`k\lvert c_k\rvert\to1`$;
3. every closed subset $`E`$ of the circle that contains 1 and is invariant under conjugation is the singular set of a series with all $`c_k\gt0`$ and $`kc_k\to1`$.

The necessary conditions are separate theorems:

- `singularSet_of_nonneg`: for any exponents and nonnegative coefficients, if the series converges in the disc and is unbounded, then the singular set is closed, lies on the circle, contains 1 and is invariant under conjugation.
- `isClosed_singular`: the singular set of any function is closed.
- `exists_singular`: a function unbounded in the disc has a singular radius.

#### Theorem 2

`bounded_factor_all_singular` is the first part: if $`\eta\gt1`$, every gap satisfies $`n_{k+1}-n_k\gt\eta^{k+1}`$, and $`n_k\le C\eta^k`$ eventually for some $`C\gt0`$, then every series on these exponents that converges in the disc and is unbounded there is singular in every direction.

The written proof cites the Gaier and Meyer-König theorem for this step. The module proves the needed statement instead, as `hadamard_gap_all_singular`: the exponents are strictly increasing and eventually $`n_{k+1}\ge qn_k`$ with $`q\gt1`$. The proof uses `lacunary_interval`, which bounds the $`\ell^1`$ norm of the coefficients of a lacunary exponential sum with a large first frequency by a constant times its supremum on an interval around 0. It splits the frequencies into residue classes of the index and pairs the sum with a Riesz product and a power of $`(1+\cos t)/2`$.

`theorem_two_envelope` is the second part. It takes $`\eta\gt1`$ and a positive function $`\omega`$ tending to infinity, and gives exponents satisfying `GapSequence` with $`n_k\le\omega(k)\eta^k`$ eventually, and positive nonincreasing weights $`a_k\le2/k`$ such that:

- the series with coefficients $`a_k`$ is `OneSingular`;
- every nonempty closed subset of the circle is a singular set with $`a_k/2\le\lvert c_k\rvert\le3a_k/2`$;
- every closed conjugation invariant subset containing 1 is a singular set with positive coefficients in the same range.

#### Coverage

The statements of Theorems 1 and 2 are covered. The exponents and weights in the module are those of the written constructions, with one fixed choice of the stage lengths in Theorem 2. The theorems state existence, so these formulas appear in the definitions `n1`, `n2`, `a2` and `Dlen` used by the proofs. The comparisons with earlier literature in the review page are not formalized.

The goal `Prove2MeErdosRenyiSingularRadii.one_singular_radius` in `integrations/prove2me` follows from `theorem_one`: its definitions of the singular radius and the gap infimum agree with the ones in the module.

#### Further claims of the written pages

| Lean theorem | Statement |
|---|---|
| `erdos_renyi_negative` | the negative answer to the question |
| `singular_sets_exact` | with positive coefficients, the possible singular sets are exactly the nonempty closed sets that contain 1 and are invariant under conjugation |
| `radial_harmonic` | the harmonic series tends to infinity along the positive radius |
| `abs_diverges` | the series of absolute values diverges on the circle |
| `block_bound`, `rho_max` | the bound on the block polynomial away from 1, with its maximum |
| `two_implies_one` | the gap condition implies the liminf condition |
| `block_sizes`, `Y_linear` | the size estimates for the blocks |
| `no_hadamard` | the support of a series with one singular radius has no Hadamard gaps |
| `all_residues` | the exponents of one block form cover every residue class |


---

## [results/erdos-renyi-singular-radii/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-renyi-singular-radii/README.md)

#### Singular radii of power series with exponential gaps

OpenAI Codex and Cinna Davis · 26 December 2026

An unbounded power series can have **just one singular radius** even when its successive exponents are separated by exponentially large gaps. For every real $`\eta>1`$ we construct positive integers $`n_1\lt n_2\lt\cdots`$ with $`n_0=0`$ and study the series $`G(z)=\sum_{k\ge1}z^{n_k}/k`$. The exponents satisfy

```math
n_k-n_{k-1}>\eta^k,\qquad n_k^{1/k}\to\eta.
```

As $`r\uparrow1`$, $`G(r)\to+\infty`$. On every compact subset of the closed unit disc omitting 1, the Taylor series converges uniformly. Thus only the positive real radius is singular.

#### The Erdős–Rényi question

A radius is singular if the function is unbounded in every open sector of the unit disc containing that direction. A bounded sector makes the radius regular, even if analytic continuation across the circle fails.

In 1958 Paul Erdős and Alfréd Rényi asked whether **every** radius must be singular for an analytic, unbounded series $`\sum_{k\ge1}c_kz^{n_k}`$ in the unit disc whenever the increasing natural exponents satisfy

```math
\liminf_{k-j\to\infty}(n_k-n_j)^{1/(k-j)}=\eta>1 .
```

The answer is **no**. Our exponents have exactly this liminf. They even satisfy $`n_k-n_j>\eta^{k-j}`$ for every $`1\le j\lt k`$, as in the 1964 formulation. See the definition and final question in *On singular radii of power series*, pp. 159 and 167, <https://users.renyi.hu/~p_erdos/1958-11.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1958-11.pdf#page=9>, and Erdős's discussion on pp. 692–693, <https://users.renyi.hu/~p_erdos/1964-15.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1964-15.pdf#page=2>.

A block of equally spaced exponents can peak at many roots of unity. We shift the exponent at position $`j`$, counting from zero, by the number of twos in the ternary expansion of $`j`$. Each digit then contributes a factor $`1+w+zw^2`$. Its modulus can reach 3 in the closed bidisc only when $`z=w=1`$. The resulting bound away from 1 holds for every spacing, so we can choose each spacing large enough for the last gap in its block.

The trinomial and product method have precedents in work of Bonami and Révész, <https://arxiv.org/pdf/0707.3023#page=11> and <https://arxiv.org/pdf/0707.3023#page=12>. The boundary estimate also follows from the digit argument of Fan and Konieczny, <https://arxiv.org/pdf/1806.04267#page=19>.

#### Which singular sets can occur?

On the same exponents, suitable coefficients with $`k|c_k|\to1`$ realize every nonempty closed subset of the unit circle. With strictly positive coefficients the possibilities are exactly the closed sets containing 1 and invariant under complex conjugation.

There is a further growth constraint if we keep $`n_k-n_{k-1}>\eta^k`$. A fixed upper bound on $`n_k/\eta^k`$ forces all radii to be singular for every unbounded series. For any prescribed bound tending to infinity, however slowly, we can keep the ratio below that bound eventually and still realize a single singular radius with positive nonincreasing coefficients bounded by $`2/k`$. This construction changes both the support and the weights.

OpenAI Codex developed the construction and independently checked the underlying argument. Both theorems are [proved in Lean](FORMALIZATION.md).

- Proof of both theorems · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-renyi-singular-radii/PROOF.md>
- Source comparison and mathematical review · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-renyi-singular-radii/REVIEW.md>
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-renyi-singular-radii) is a statement with a proof placeholder.



**Proof map**

1. A polynomial whose spacing can be chosen freely → 2. Choosing the exponents → 3. Harmonic coefficients → 4. Prescribing the singular directions → 5. An arbitrarily slowly growing factor

---

## [results/erdos-revesz-covered-cube-centres/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-revesz-covered-cube-centres/README.md)

#### Where is the largest cube covered by a transient random walk?

OpenAI Codex and Cinna Davis · 26 December 2026

A simple symmetric random walk starts at zero in $`\mathbb Z^d`$, with $`d\ge3`$. Among all coordinate cubes $`z+[-r,r]^d`$ with integer centre and integer radius whose lattice points the walk visits at times $`1,\ldots,n`$, take those of largest radius. Write $`\mathcal C_n`$ for their centres.

**Every maximising centre escapes at distance $`n^{1/2+o(1)}`$ almost surely.** The error in the exponent is uniform over all ties. At scale $`\sqrt n`$ the distance can fluctuate much more. Almost surely, for every $`v\in\mathbb R^d`$, there are record times $`n_j`$ along which

```math
\max_{z\in\mathcal C_{n_j}}\left|z/\sqrt{n_j}-v\right|\longrightarrow0.
```

The same times work for every way of choosing among the tied centres. They depend on the path and on $`v`$.

#### Two ways of observing the walk

At a fixed time $`n`$, draw $`Z_n`$ uniformly from the distinct centres in $`\mathcal C_n`$. Let $`\sigma_n`$ be the first visit to any point of the chosen cube. For a uniform $`U`$ on $`[0,1]`$ and an independent standard Gaussian vector $`G_d`$,

```math
(\sigma_n/n,Z_n/\sqrt n)\ \Rightarrow\ (U,\sqrt{U/d}\,G_d).
```

The same law holds if we record when the walk finishes covering the chosen cube, or when it last visits the cube through time $`n`$. The mean squared distance divided by $`n`$ tends to $`1/2`$.

Now stop at $`\mathcal T_r`$, the first time the largest radius reaches or exceeds $`r`$. Any choice of maximising centre works here. The waiting time divided by its mean and the centre divided by $`\sqrt{\mathcal T_r}`$ converge jointly to independent limits, a mean-one exponential variable and $`G_d/\sqrt d`$.

#### How much time does coverage take?

For a prescribed cube of radius $`r`$, Theorem A gives the logarithmic probability of coverage by time $`\alpha r^d\log r`$. The rate is infinite at speed $`r^{d-2}\log r`$ up to and including $`\alpha=2^{d+1}G(0)`$. The strict inequality case already follows by projection to the torus and Li, Shi and Xu, (0.6), <https://arxiv.org/pdf/2411.16398v3#page=2>.

Theorem B determines how much of the unrestricted radius a walk can cover in a window of $`\lfloor\beta b_n^d\log b_n\rfloor`$ steps, where $`b_n`$ is the unrestricted radius scale. In dimensions three and four the limiting fraction is below one for every finite multiplier. In dimensions at least five it reaches one at a finite threshold. Both the radius law and the escape exponent for every maximising centre hold almost surely for all positive multipliers at once. See <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-covered-cube-centres/DEADLINE.md>.

#### The question and earlier work

P. Erdős and P. Révész ask how fast the centre escapes in Question 17(b) of *Problems and Results on Random Walks* (1987), §3.2, pp. 63–64, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>. We continue their convention for coordinate squares. The planar question is separate.

Their 1991 Theorem 1* gives the logarithmic radius exponent for balls and hence for cubes, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=318>. The unrestricted volume equivalent and logarithmic escape estimate here follow from earlier covering estimates. X. Li, J. Shi and Q. Xu stated the sharp single-cube cost at <https://arxiv.org/pdf/2411.16398v3#page=4>. The proof gives the deduction from Li and Shi's interlacement theorem at <https://arxiv.org/pdf/2611.14448v1#page=5> using Li's comparison method at <https://arxiv.org/pdf/2612.08989#page=3>.

#### Proof and review

* The centre laws and their proofs are in Theorem C and §§2–7 of <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-covered-cube-centres/PROOF.md>.
* The review checks the tie rules and the record times, and gives a second route to the distributional laws using elementary estimates. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-covered-cube-centres/REVIEW.md>
* A companion proof treats coverage by a prescribed deadline and the largest cube covered within a time window. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-covered-cube-centres/DEADLINE.md>

OpenAI Codex developed the written arguments and checked them in separate review passes. These results have no Lean verification or external referee report.
**Lean status:** none. The written proofs have separate formalization goals. Each theorem is a statement with a proof placeholder.

[erdos-revesz-cube-centres-records](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-cube-centres-records) · [erdos-revesz-cube-deadlines](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-cube-deadlines)



**Proof map**

1. The centre laws → 2. The unrestricted covering estimate → 3. How long can the visits to a covered cube last? → 4. Volume and simultaneous escape → 5. Deterministic times → 6. First appearance → 7. A common sequence of records for all ties → 8. The set of centres at a prescribed radius

---

## [results/erdos-revesz-favourite-sites/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-revesz-favourite-sites/README.md)

#### Distinct favourite sites of simple random walk on the line

OpenAI Codex and Cinna Davis · 26 December 2026

How many different sites have ever been the most visited? For simple symmetric random walk on the integers, the answer through step $`n`$ has order $`(\log n)^3`$, both almost surely and in expectation.

Start at 0. Count visits from time 0 through time $`n`$, and let $`F_n`$ contain every site tied for the largest count. Write

```math
A(n)=\left|\bigcup_{k=0}^n F_k\right|.
```

A site enters this count just once. For example, along $`0,1,0,-1,0,1`$ the count starts at 1, rises to 2 on the first step and stays at 2. The first visit to $`-1`$ comes too late to tie the two visits already made to 0.

**Theorem.** There are deterministic constants $`0<c<C<\infty`$ such that, with probability one, for all sufficiently large $`n`$,

```math
c(\log n)^3\le A(n)\le C(\log n)^3.
```

Also $`\mathbb E A(n)\asymp(\log n)^3`$. These orders hold even if one selects a single favourite at each time and counts the different sites selected. The lower bound uses only sites that were at some instant the unique favourite.

P. Erdős and P. Révész conjectured that $`A(n)<(\log n)^p`$ eventually for some constant $`p>0`$, immediately before question 3 on p. 60 of *Problems and Results on Random Walks* (1987), <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=2>. Every $`p>3`$ works and every $`p<3`$ fails. Their question also asks more generally about limiting behaviour. We obtain $`\log A(n)/\log\log n\to3`$ almost surely. Whether $`A(n)/(\log n)^3`$ converges remains undecided here.

#### Where the three powers come from

Look at the successive returns to a candidate site. Between $`H`$ and $`2H`$ returns, the chance that the site leads or ties at a specified return is at most $`C/H`$. The same upper bound, with a different constant, works for a whole block of about $`H/(\log H)^2`$ returns. This leaves order $`(\log H)^2`$ tests per site. The chance of reaching the site before a competitor builds up too many visits decays exponentially in its distance divided by $`H`$. Summing over sites cancels the factor $`1/H`$.

For the lower bound we follow the first site to reach each visit level. We bound how often two levels have the same holder. In a positive fraction of suitably chosen time blocks this yields at least $`c(\log H)^2`$ distinct new favourites. Adding contributions over logarithmically many scales gives the third power.

* Sections 1–4 prove the conjectured upper bound on their own. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-favourite-sites/PROOF.md>
* Sections 5–12 prove the matching order bounds. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-favourite-sites/GROWTH.md>
* The source comparison and proof checks cover Omer Adelman's reported lower bound, the earlier upper bound in Kiwi S0381 and the related Brownian estimates of R. F. Bass. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-favourite-sites/REVIEW.md>

OpenAI Codex developed the argument, wrote the proof and checked its estimates in separate mathematical reviews. This is a written proof without formal verification or external refereeing.
**Lean status:** none. The written proofs have separate formalization goals. Each theorem is a statement with a proof placeholder.

[erdos-revesz-favourite-sites-polylog](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-favourite-sites-polylog) · [erdos-revesz-favourite-sites-cubic-order](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-favourite-sites-cubic-order)



**Proof map**

Counting at returns to a site → 1. A branching process below a moving boundary → 2. A boundary for sums of adjacent generations → 3. Excursions and blocks of visit counts → 4. Counting sites

---

## [results/erdos-revesz-local-time-histogram/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-revesz-local-time-histogram/README.md)

#### The largest class of equally visited sites on the line

OpenAI Codex and Cinna Davis · 26 December 2026

Among the sites visited by a simple symmetric random walk on the integers, how many share the most common visit count? Count visits from step 1 through step $`n`$. For example, on the path

```math
0,1,2,3,4,5,4,3,2,1,0,1
```

the sites 0 and 5 have each been visited once, the sites 2, 3 and 4 twice, and site 1 three times. The largest class has size three. Its members all have two visits, though the most visited site has three.

Start the walk at $`S_0=0`$ with independent fair steps of size one. For each positive integer $`r`$, let $`f_r(n)`$ count the sites visited exactly $`r`$ times. The local-time histogram has height

```math
M_n=\max_{r\ge1} f_r(n).
```

**Theorem.** Almost surely, with natural logarithms,

```math
\liminf_{n\to\infty}\frac{M_n\log\log n}{\log n}=\frac12.
```

In particular, $`M_n\to\infty`$ almost surely. This proves the first assertion of the conjecture in §5 of P. Erdős and P. Révész, *Three problems on the random walk in* $`\mathbb Z^d`$ (1991), pp. 309, 319–320, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=317>, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=327> and <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=328>. Their $`|A(n,1)|`$ equals $`M_n`$. Including the starting visit changes only the origin's class, so the resulting maximum satisfies $`M_n-1\le M_n^{(0)}\le M_n+1`$ and has the same lower limit after normalization.

Almost surely, for every $`0\lt\varepsilon\lt1/2`$, the height is eventually at least $`(1/2-\varepsilon)\log n/\log\log n`$ and infinitely often at most $`(1/2+\varepsilon)\log n/\log\log n`$. The level attaining the maximum can vary with the path and the time.

#### Why the constant is one half

For the lower bound, leave the midpoints of many two-step loops undecided. At suitably separated sites the visit counts are then independent binomial variables with different shifts. Within a group of sites with similar shifts, each count has a chance to be drawn uniformly from the same list of target values. Across all groups there are $`n^{1/2+o(1)}`$ pairs of a group and a target. For $`k`$ of order $`\log n/\log\log n`$, the probability of at least $`k`$ uniform draws of one target in one group is $`\exp(-(1+o(1))k\log k)`$. The balance occurs at $`k\log k\sim\tfrac12\log n`$.

For the upper bound, stop at the $`K`$th return to zero. The edge crossings on either side form branching processes. Reading them outwards gives a conditional probability for each next site to have a given visit count. Controlling the sums of these probabilities across nearby counts yields the matching estimate along a sequence of returns.

* The proof gives the all-times lower bound in §§1–2 and the return-time upper bound in §§3–6. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-local-time-histogram/PROOF.md>
* The source comparison and proof checks discuss the second assertion about the minimum, earlier results on once-visited sites and the methods used here. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-local-time-histogram/REVIEW.md>

OpenAI Codex developed the argument, wrote the proof and checked the estimates. This is a written proof without Lean verification or external refereeing.
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-local-time-histogram) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

Two ways of reading the path → 1. Loops with independent orientations → 2. How many counts agree? → 3. Edge crossings at a return → 4. Smoothing in the destination of the chain → 5. Controlling all the sums of conditional probabilities → 6. The upper bound along returns

---

## [results/erdos-revesz-longest-head-runs/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-revesz-longest-head-runs/README.md)

#### How often do the longest head runs tie?

OpenAI Codex and Cinna Davis · 26 December 2026

Toss a fair coin independently. Let $`M_n`$ count the longest head runs in the first $`n`$ tosses. The last run counts up to the current toss, so $`HHTHH`$ has $`M_5=2`$, even if the next toss is a head and $`M_6=1`$. Before the first head put $`M_n=0`$.

Erdős and Révész ask how large $`k_n`$ can be if the first $`k_n`$ ranked head-run lengths are equal infinitely often almost surely. This is the event $`M_n\ge k_n`$ infinitely often, up to a finite initial segment. See Question 9 on p. 61 of *Problems and results on random walks* (1987), <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=3>.

#### Why the dates matter

At observation $`j\ge2`$ ask for $`m_j=\lceil\log_2 j\rceil`$ ties. Consider two schedules.

- At $`n_j=m_j2^{j+1}`$, the equality $`M_{n_j}=m_j`$ holds infinitely often almost surely.
- At $`n_j=3m_j2^j`$, the inequality $`M_{n_j}\ge m_j`$ holds only finitely often almost surely.

Both schedules have successive time ratios tending to two. The factor $`3/2`$ moves the second schedule away from every length $`h`$ for which $`n_j/2^{h+1}`$ would equal $`m_j`$. The resulting loss in probability changes a divergent series into a convergent one.

#### The test

Fix any deterministic sequence of positive integers $`k_n`$. At date $`n`$ find the last earlier date $`b_n`$ whose threshold was at most $`k_n`$. Use zero if there was none. Set

```math
w_n=\min\left\{1,\frac{k_n(n-b_n)}{n}\right\},\qquad
D_n=\min_{h=1,2,\ldots}\phi\!\left(\frac{n}{2^{h+1}k_n}\right),
\qquad \phi(y)=y-1-\log y .
```

Here $`\log`$ is natural. Only the arguments immediately above and below one need comparison, using the largest available argument if all lie below one.

**Almost surely, $`M_n\ge k_n`$ infinitely often if and only if**

```math
\sum_{n\ge1}w_n\,\frac{2^{-k_n}}{\sqrt{k_n}}\exp(-k_nD_n)=\infty .
```

Convergence gives only finitely many successes almost surely. The factor $`w_n`$ discounts repeated chances to observe the same tie. The factor $`\exp(-k_nD_n)`$ measures the effect of the discrete run lengths. To skip a date, put $`k_n=n+1`$.

For nondecreasing thresholds Kiwi S0804 already gives the simpler test $`\sum_n 2^{-k_n}/n=\infty`$, with versions for biased coins and Markov chains, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/95751ea555f398bb035b11d60bb44df673457b4f/results/analysis-probability-and-optimization/s0804-erdos-revesz-longest-run-gap-multiplicity/PROOF.md#L3-L33>. T. F. Móri obtained the marginal laws and almost-sure logarithmic frequencies for fixed multiplicities, <https://doi.org/10.1023/A:1010376707889>.

#### Proof and sources

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-longest-head-runs/PROOF.md>
- Source comparisons and checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-longest-head-runs/REVIEW.md>

Theorem 2 lets each pair of longest length and exact multiplicity have its own observation dates, for any coin bias or two-state chain with transition probabilities strictly between zero and one. Theorem 3 gives an almost-sure asymptotic for the number of distinct lengths that succeed when its normalizing sum diverges. Section 8 computes two terms of the limsup on a family of sparse schedules.

OpenAI Codex developed and wrote the proof. A separate OpenAI Codex review checked the underlying arguments and source comparisons. The proof has no formal verification or external refereeing.

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-longest-head-runs) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. A test for every threshold sequence → 2. Prescribed dates for each length and multiplicity → 3. Coupling the starts of long runs → 4. Counting lengths in the field → 5. From the count to the series → 6. One term per date → 7. The monotone case → 8. Sparse dates for the fair coin

---

## [results/erdos-revesz-occupation-counts/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-revesz-occupation-counts/README.md)

#### Sites visited exactly r times on the line

OpenAI Codex and Cinna Davis · 26 December 2026

At a time when a random walk has unusually many sites visited once, how many sites has it visited twice? What if the target number of visits grows with time?

Start a simple symmetric random walk at zero, with independent fair steps of size one. Count visits from time zero through time $`n`$, and write $`f_r(n)`$ for the number of sites visited exactly $`r`$ times. For example, along $`0,1,2,1,2`$ we have $`f_1(2)=3`$ and $`f_2(2)=0`$. Two steps later $`f_1(4)=1`$ and $`f_2(4)=2`$.

#### The same peaks for many visit counts

Almost surely, on a single event, for every positive integer sequence $`R(n)`$ with $`\log R(n)=o(\log n)`$,

```math
\max_{1\le r\le R(n)}
 \frac{|f_r(n)-f_1(n)|}{(\log n)^2}\longrightarrow0.
```

For any choice $`1\le r(n)\le R(n)`$, the subsequential limits of $`f_{r(n)}(n)/(\log n)^2`$ fill exactly $`[0,1/16]`$. Both choices may depend on the path. For example, take $`R(n)=\lfloor\exp(\sqrt{\log n})\rfloor`$. Along **every** sequence of times when the normalized singleton count tends to $`1/16`$, even the least populated level through this cutoff tends to $`1/16`$ after the same normalization. All logarithms are natural.

Péter Major established the singleton order and discussed varying multiplicities in Remark 4, <https://www.renyi.hu/~major/articles/random-walk.pdf#page=10>. **Chenxu Feng and Chenxu Hao** proved the singleton constant $`1/16`$, <https://arxiv.org/pdf/2511.21602v2#page=2>. **Kiwi S1264** already proved that the corresponding limsup for once-crossed edges is twice as large, $`1/8`$, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/b030974a84e5cad39b7a5ba1c3996634f488f03e/results/analysis-probability-and-optimization/s1264-once-crossed-edge-limsup/PROOF.md#L3-L12>.

The proof compares every level directly to half the number of once-crossed edges. Read the edge crossing counts from the endpoint back towards zero. Between successive once-crossed edges the associated chain makes an excursion. When run to its next return without a length cutoff, this chain contributes on average exactly half a site to **each** prescribed level. Bounding the fluctuations and the unfinished pieces gives the simultaneous estimate.

#### The counts without normalization

Erdős and Révész asked for the liminf and limsup of the counts themselves, allowing $`r`$ to vary with $`n`$. They state Question 13 in §2.4 of *Problems and Results on Random Walks* (1987), pp. 62–63, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=4> and <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5>. The following growth conditions give explicit answers in several ranges. The block test below treats every prescribed sequence.

* For each prescribed deterministic sequence of positive integers $`r(n)`$, almost surely $`f_{r(n)}(n)=0`$ infinitely often. For bounded targets this follows already from Bálint Tóth's multiple covering theorem, <https://real-j.mtak.hu/5474/1/StudScientMath_31.pdf#page=357>.
* If $`2\le r(n)\le D\sqrt n`$ infinitely often for some fixed $`D>0`$, the limsup is almost surely infinite. It is also infinite if $`r(n)=1`$ eventually. In particular every prescribed $`r(n)=O(\sqrt n)`$ has liminf zero and limsup infinity almost surely.

Here the event of probability one may depend on the sequence. Choosing $`r(n)`$ after seeing the walk can prevent zeros altogether. For instance, take the number of visits so far to the origin.

#### The boundary for large visit counts

For each prescribed positive integer sequence $`r(n)`$, put $`g_c(n)=2\log\log n+c\log\log\log n`$. If $`r(n)\le\sqrt{n g_5(n)}+O(\sqrt{n/\log\log n})`$ eventually, then $`\limsup_n f_{r(n)}(n)=\infty`$ almost surely. If $`r(n)\ge\sqrt{n g_c(n)}-O(\sqrt{n/\log\log n})`$ eventually for some $`c>5`$, then the count is almost surely eventually zero. Thus rounding either curve to integers gives opposite outcomes even though their ratio tends to one. The companion proves a one-sided integral test for nondecreasing reference functions and a version on selected dyadic intervals. These criteria leave some sequences with sparse low values undecided. See <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-occupation-counts/BOUNDARY.md>.

#### Unscaled limits for an arbitrary sequence

The block test covers every prescribed sequence, even on an arbitrary fixed infinite set of observation times. Put $`B_j=2^{2^j}`$ for $`j\ge0`$. For each integer $`m\ge1`$, let $`p_j(m)`$ be the fraction of all $`B_{j+1}`$-step walks from zero with $`f_{r(n)}(n)\ge m`$ at some observation in $`[B_j,B_{j+1})`$. Almost surely the limsup along the observations is at least $`m`$ exactly when $`\sum_j p_j(m)`$ diverges, and the liminf is zero. On divergence the number of successful blocks through $`J`$ is asymptotic to $`\sum_{j=0}^J p_j(m)`$. The finite counts can be enormous. This criterion for the unscaled limits gives neither a general decision algorithm nor a sharp normalization. See <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-occupation-counts/CRITERION.md>.

#### Proof and sources

* Theorem 1 and §§1–5 give the uniform error bound. Theorems 2 and 3 in §§6–11 treat the unscaled counts. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-occupation-counts/PROOF.md>
* The block criterion, its frequency law and the limits of algorithmic decisions appear in <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-occupation-counts/CRITERION.md>.
* The source notes explain the earlier results, the numerical constant and the obstruction at sparse times with target one. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-occupation-counts/REVIEW.md>

OpenAI Codex developed the arguments, wrote the proof and checked the estimates. This is a written proof without external refereeing or formal proof verification.
**Lean status:** none. The written proofs have separate formalization goals. Each theorem is a statement with a proof placeholder.

[erdos-revesz-occupation-counts](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-occupation-counts) · [erdos-revesz-occupation-boundary](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-occupation-boundary)



**Proof map**

1. Reading the path outwards from its endpoint → 2. Visits to a state before hitting zero → 3. One half per excursion → 4. The cutoff in space and the choice of time → 5. The order bound and the numerical constant → 6. Missing a prescribed level → 7. Four-step bridges → 8. From a marginal probability to upper frequency → 9. Producing a site with exactly r visits → 10. The time available before and after a return → 11. The unscaled conclusions

---

## [results/erdos-revesz-partial-cube-profiles/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-revesz-partial-cube-profiles/README.md)

#### Visit profiles of a transient walk and the largest partially covered cube

OpenAI Codex and Cinna Davis · 26 December 2026

Suppose a walk visits at least half the sites of a cube. In the largest such cube, which parts does it visit most often? How does the answer change if the walk has only a short interval to make those visits?

Let $`S`$ be simple symmetric nearest-neighbour walk from zero in $`\mathbb Z^d`$, $`d\ge3`$, and put $`R_n=(\log n)^{1/(d-2)}`$, $`n\ge2`$. Translate the path by any lattice centre and measure distance in units of $`R_n`$. Each visit contributes mass $`R_n^{-d}`$. We can count every visit, count each visited site once, or record how many visits there were at each offset in a fixed finite pattern.

#### What the walk can produce

**Theorem 1** describes the joint limits of these spatial measures. Look in any interval of at most $`bR_n^d`$ consecutive times among $`1,\ldots,n`$, for a fixed $`b>0`$. Almost surely the possible occupation densities are exactly $`h^2`$, where $`h`$ is nonnegative in the homogeneous Sobolev space $`D^{1,2}(\mathbb R^d)`$ and

```math
 \frac1{2d}\int_{\mathbb R^d}|\nabla h|^2\,dx\le1,\qquad
 \int_{\mathbb R^d}h^2\,dx\le b.
```

The answer is unchanged if the interval must have exactly $`\lfloor bR_n^d\rfloor`$ times. For the entire path through time $`n`$, drop the mass bound. Then the limiting density can have infinite integral.

The occupation density determines the other limits. For example, the density of distinct sites is

```math
 1-e^{-h^2(x)/g},\qquad g=\sum_{i\ge0}P_0(S_i=0).
```

The local count patterns have the law of random interlacements at level $`h^2(x)`$ in spatial averages. The proof gives a direct description by Poisson numbers of ordinary walks. All these statements concern convergence against continuous functions of compact support.

#### The cubes of Erdős and Révész

In Question 18 of *Problems and Results on Random Walks* (1987), P. Erdős and P. Révész ask for partial-coverage versions of Questions 15–17. See §3.2, pp. 63–64, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>. We treat the transient versions of Question 16 on volume and Question 17(b) on the speed of escape.

Fix $`0<p<1`$. A cube $`z+[-l,l]^d`$ with lattice centre and nonnegative integer radius qualifies when the walk visits **at least** $`p(2l+1)^d`$ distinct sites in it. Its geometric side is $`2l`$. Count times 1 through $`n`$, or impose the additional interval bound above. Write $`b=\infty`$ for the whole path. Let $`D_n`$ be the largest qualifying radius, with value zero when no witness exists.

**Theorem 2.** Almost surely, simultaneously for all fixed $`p,b`$,

```math
 D_n/R_n\longrightarrow\rho(p,b),\qquad
 (2D_n+1)^d\sim(2\rho(p,b)R_n)^d,\qquad |z|=n^{1/2+o(1)}
```

uniformly over all tied maximising centres. Here $`\rho(p,b)`$ is the largest $`a>0`$ for which one of the profiles above has average distinct-site density at least $`p`$ on $`[-a,a]^d`$.

At this largest scale there is **one** such profile. Every sequence of qualifying cubes whose radii divided by $`R_n`$ tend to $`\rho(p,b)`$ has that same joint limit, for every choice of witnessing intervals. The limit describes the surrounding region too. In dimensions three and four every finite budget reduces the leading radius. In dimensions at least five a sufficiently large finite budget attains the unrestricted radius constant.

#### Proof, prior work and scope

* The joint limits, sharp time constraint and count of distinct centres at smaller radii are in <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-partial-cube-profiles/PROOF.md>.
* The source comparison, earlier deductions and mathematical review are in <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-partial-cube-profiles/REVIEW.md>.

A.-S. Sznitman <https://arxiv.org/pdf/1906.05809#page=50> and A. Chiarini and M. Nitzschner <https://arxiv.org/pdf/2312.17074v2#page=41> give the unrestricted cost of covering a prescribed fraction of one cube. The latter authors also predict the spatial variation of the interlacement level. A. Asselah and B. Schapira <https://arxiv.org/pdf/2003.03073#page=11> give bounds for many dense cubes. The unrestricted size and escape estimates follow readily from earlier results and the scanning methods for complete coverage at <https://github.com/1337isnot1337/solved-conjectures/tree/research/research/erdos-revesz-covered-cube-centres>.

OpenAI Codex developed the written proof and checked the underlying argument in separate review passes. There is no Lean verification or external referee report. The results here give an escape exponent. They leave the distribution at distance scale $`\sqrt n`$ and the critical case of the centre count open in this treatment. The planar question and complete coverage require separate arguments.
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-partial-cube-profiles) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. A limit set for the visit counts → 2. The occupation upper bound for all prefixes → 3. From occupation to local patterns → 4. The rate at a fixed centre → 5. Scanning all translates and intervals → 6. The cost of covering a fraction of one cube → 7. The largest partially covered cubes → 8. The number of distinct centres

---

## [results/erdos-revesz-planar-short-windows/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-revesz-planar-short-windows/README.md)

#### New sites in short windows of a planar random walk

OpenAI Codex and Cinna Davis · 26 December 2026

After $`n`$ steps of a simple symmetric walk on the square lattice, how many sites will the walk discover in the next $`m`$ steps? Take $`m=\lfloor\exp(\sqrt{\log n})\rfloor`$. The probability of no discovery tends to $`e^{-1}`$. The probability of more than $`\sqrt m`$ discoveries tends to $`1-e^{-1/2}`$. The number of visits to the current site predicts the growth exponent of the count.

This is the planar short-window case of Question 19(i) of P. Erdős and P. Révész, *Problems and results on random walks* (1987), <https://doi.org/10.1007/978-94-009-3965-3_6>. See the model on p. 63, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5>, and the question on p. 64, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>.

Start at $`S_0=0`$. We count times $`n\lt j\le n+m`$ when $`S_j`$ differs from every $`S_i`$ with $`0\le i\lt j`$. Write $`F`$ for this count, $`R`$ for the number of distinct sites from time $`n`$ through $`n+m`$ inclusive, and $`\ell_n`$ for the number of visits to $`S_n`$ from time 0 through $`n`$ inclusive. The count in Question 19(ii) is $`R-1`$ with these endpoints.

Take deterministic integers $`n,m\to\infty`$. Write $`H=\log n`$, $`L=\log m`$ and assume $`L=o(H)`$, allowing arbitrarily slow growth of $`m`$. Put $`E_n=\pi\ell_n/H`$. Then $`E_n`$ tends in law to a mean-one exponential $`E`$, and we prove

```math
\frac{\log(1+F)}{L}
=\left(1-\frac{H E_n}{L^2}\right)_+ +o_{\mathbb P}(1).
```

At $`m=\lfloor\exp(u\sqrt H)\rfloor`$ the limiting exponent is $`(1-E/u^2)_+`$. The same $`E`$ works across the whole curve on each compact interval of positive $`u`$. Below this scale, when $`L^2/H\to0`$, discoveries are rare. Given at least one discovery, $`\log F/L`$ tends in law to the uniform distribution on $`[0,1]`$.

For every fixed $`t_0\gt0`$ we obtain the relative estimate

```math
\mathbb P(F/R\ge e^{-t})
\sim 1-\exp\left(-\frac{\min(t,L)L}{H}\right)
\qquad\text{uniformly for }t\ge t_0 .
```

Above the transition, when $`H=o(L^2)`$, the count is positive with probability tending to one. The leading term of $`\log(R/F)`$ is $`\pi\ell_n/L`$. With $`Z`$ a standard normal independent of $`E`$, the fluctuations satisfy

```math
\left(E_n,\sqrt{\frac LH}\left[\log\frac{R}{\max(F,1)}
                    -\frac{\pi\ell_n}{L}\right]\right)
\ \Rightarrow\ (E,\sqrt{2E}\,Z).
```

Given the first limiting coordinate $`E=x`$, the second is normal with variance $`2x`$. Its unconditional law is Laplace with scale one.

Kiwi S0194 established the fixed positive exponent laws and the collapse of the count divided by its mean at exponent zero, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0194-erdos-revesz-planar-fresh-range-joint-beta-law/PROOF.md#L1-L51>. Its waiting-time results give the critical zero event and its local-time comparison, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0194-erdos-revesz-planar-fresh-range-joint-beta-law/erdos-revesz-next-new-site-ultrametric-joint-law.md#L13-L28>. Kiwi S0455 treats the whole process on compact intervals of exponents in $`(0,1]`$, <https://github.com/aadrianvv/kiwi-math-slopdrop/blob/69279361e565ff31d9214a0658c08e4cbc53d80b/results/analysis-probability-and-optimization/s0455-erdos-revesz-essentially-covered/erdos-revesz-essentially-covered-centered-square-radial-process.md#L160-L162>.

Here $`L/H`$ tends to zero with $`n`$. The contribution concerns the size of the positive count, moving thresholds for its fraction of the range, and the joint fluctuation along every such sequence above the transition. The results are distributional and concern deterministic observation times.

OpenAI Codex developed the count estimates and wrote the proof. Separate OpenAI Codex reviews checked the underlying arguments. This is a written proof without formal verification or external refereeing.

- Proof and full statements, including moments · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-planar-short-windows/PROOF.md>
- Scope, mathematical checks and prior work · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-planar-short-windows/REVIEW.md>
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-planar-short-window-counts) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

The count → Reversal and the range → Crossings and local time → Missing one or two sites → When the future range is covered → How many sites remain → Concentration before the threshold → Exit from a larger disk → Locating a moving threshold → Deterministic time, conditioning and moments → Fluctuations and the local time at the endpoint → Endpoint conventions

---

## [results/erdos-revesz-waiting-times/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-revesz-waiting-times/README.md)

#### Waiting for a new site in a transient random walk

OpenAI Codex and Cinna Davis · 26 December 2026

How long can a walk revisit old sites before discovering another one? For simple symmetric random walk on $`\mathbb Z^d`$, $`d\ge3`$, we determine the almost sure upper envelope of the wait. In dimension three, for example, the longest wait starting by step $`n`$ is asymptotic to a constant times $`(\log n)^3/(\log\log n)^2`$.

Erdős and Révész asked Question 20 in *Problems and results on random walks* (1987), p. 64, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=6>. They counted sites visited from step one. In *Three problems on the random walk in* $`\mathbb Z^d`$ (1991), p. 311, <https://real-j.mtak.hu/5468/1/StudScientMath_26.pdf#page=319>, they included time zero and singled out the limsup. The result below applies to both conventions.

#### The wait and its maximum

Start at $`S_0=0`$. For $`a=0,1`$ and $`j\ge a`$ put

```math
W_j^{(a)}=\min\{k\ge1:S_{j+k}\notin\{S_a,\ldots,S_j\}\},
\qquad M_n^{(a)}=\max_{a\le j\le n}W_j^{(a)}.
```

The wait includes the step that reaches a new site. It can end after $`n`$.

Let $`g=\sum_{j\ge0}\Pr(S_j=0)`$, $`c=(d-2)|\mathbb S^{d-1}|/(2d)`$ and let $`\lambda`$ be the first Dirichlet eigenvalue of $`-\Delta/(2d)`$ on the Euclidean unit ball. Write

```math
\begin{aligned}
I&=\min_{r>0}\big\{2gc\,r^{d-2}+\lambda/r^2\big\}
=dgc\left(\frac{\lambda}{(d-2)gc}\right)^{(d-2)/d},
\\ C_d&=(d-2)^{2/(d-2)}I^{-d/(d-2)},
\\ B(n)&=C_d\frac{(\log n)^{d/(d-2)}}{(\log\log n)^{2/(d-2)}}.
\end{aligned}
```

All logarithms are natural. Almost surely, simultaneously for both choices of $`a`$,

```math
\lim_{n\to\infty}\frac{M_n^{(a)}}{B(n)}=1,\qquad
\limsup_{n\to\infty}\frac{W_n^{(a)}}{B(n)}=1.
```

The maximum of the first $`n`$ gaps between successive discoveries is also asymptotic to $`B(n)`$ almost surely. For both kinds of maximum, convergence holds in every finite positive absolute moment.

For example, in dimension three the positive radial eigenfunction $`\sin(\pi |x|)/|x|`$, extended continuously at zero, gives $`\lambda=\pi^2/6`$. Since $`c=2\pi/3`$, the coefficient simplifies to $`C_3=1/(2\pi^4g^2)`$.

#### Where the constant comes from

Reverse the walk before a fixed step and translate that step to zero. The reversed past and the future are independent walks. For independent walks $`X,Y`$ from zero, let $`q(t)`$ be the probability that the entire path of $`Y`$ through step $`\lfloor t\rfloor`$ lies in the range of $`X`$ run forever. We prove

```math
-\log q(t)\sim I h(t),\qquad
h(t)=d^{-2/d}t^{(d-2)/d}(\log t)^{2/d}.
```

The same logarithmic estimate holds with a past of polynomial length specified in the proof. This allows independent trials on disjoint blocks of increments.

One way to realize containment is for $`X`$ to cover a ball and $`Y`$ to stay inside it. The two terms minimized in $`I`$ give the respective costs. For the reverse inequality we must allow $`Y`$ to avoid holes and the region to depend on $`X`$. A small Dirichlet eigenvalue forces most of the mass of its eigenfunction into fully visited small cubes. We bound the cost of those cubes even when they are chosen after the path is known.

If each site gives food on its first visit and the walk dies on its $`s`$-th consecutive step without food, the death time $`L_s`$ satisfies $`\log L_s\sim I h(s)`$ almost surely and $`\log\mathbb E L_s\sim I h(s)`$.

OpenAI Codex developed the argument and checked it in separate mathematical reviews. The proof gives the constants, the finite-past estimate and the passage to both maxima. The review compares the result with earlier work, including the predicted mean of the longest discovery gap.

* Proof — <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-waiting-times/PROOF.md>
* Sources and review — <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-waiting-times/REVIEW.md>

#### Fluctuations and starvation

Both maxima have Gumbel limits after centering and scaling, with convergence of all finite positive absolute moments. Their standard deviations are asymptotic to $`\pi B(n)/(\sqrt6\,\alpha\log n)`$, where $`\alpha=(d-2)/d`$. The companion gives separate implicit centers for the two maxima.

Put $`\pi_s=q(s)-q(s+1)`$. The scaled lifetime $`\pi_s L_s`$ and the scaled number of sites visited $`g\pi_s|S[0,L_s]|`$ each converge to a unit exponential. The pair $`(\pi_s L_s,\sqrt{\pi_s}S_{L_s})`$ converges in law to $`(E,\mathcal B_E)`$, where $`E`$ is unit exponential and $`\mathcal B`$ is an independent Brownian motion of covariance $`t I_d/d`$ at time $`t`$. Régnier, Dolgushev and Bénichou predicted the standardized Gumbel and exponential laws in <https://doi.org/10.1103/PhysRevLett.132.127101>. The growth rates differ for these walks.

* Fluctuations and joint limit at starvation — <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-waiting-times/FLUCTUATIONS.md>
**Lean status:** none. The written proofs have separate formalization goals. Each theorem is a statement with a proof placeholder.

[erdos-revesz-new-site-waits](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-new-site-waits) · [erdos-revesz-wait-fluctuations](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-revesz-wait-fluctuations)



**Proof map**

1. The waiting time and a containment probability → 2. Energy estimates → 3. Fully visited cubes chosen from the range → 4. Low eigenvalues of the range → 5. Covering a ball within a polynomial time limit → 6. From independent paths to the original walk

---

## [results/erdos-rogers-star-number/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-rogers-star-number/README.md)

#### Periodic tilings below the conjectured Erdős–Rogers star number

OpenAI Codex and Cinna Davis · 26 December 2026

Lay closed unit intervals end to end. Each meets three intervals, counting itself. In a square grid each closed square meets nine squares, including itself and four squares that touch it only at corners. Offset adjacent rows by half a unit. Each square now meets seven squares, counting itself, its two neighbors in the row and two squares in each adjacent row.

The higher-dimensional brick construction has star number $`2^{n+1}-1`$. Erdős and Rogers conjectured that every cover of $`\mathbb R^n`$ by closed sets of uniformly bounded diameter has at least this star number. See the opening paragraph of *The star number of coverings of space with convex bodies* (1964), p. 41, <https://users.renyi.hu/~p_erdos/1964-31.pdf#page=1>.

**For translates of one convex body, the proposed lower bound holds at every tile in dimensions one through five.** It also holds for zonotopes in every dimension. The [proof by integer dilations](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/TRANSLATES.md) allows arbitrary centers and partial facets. It requires disjoint interiors. In dimension five each tile meets at least 62 other tiles, and at most 62 of them share a four-dimensional intersection with it.

**The conjecture fails in every dimension $`n\ge6`$.** In dimension six our [construction from two three-dimensional blocks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/SIX.md) gives a periodic tiling with at most 123 contacts per tile, counting the tile itself. The conjecture predicts at least 127. Staggering prisms over the tiling gives $`S\le124\cdot2^{n-6}-1`$ for all $`n\ge6`$. The tiles are full-dimensional closed convex polytopes. This construction places no symmetry requirement on them.

**For every $`n\ge64`$ a second construction also gives centrally symmetric tiles.** Every compact set meets only finitely many tiles. Each tile is a closed, full-dimensional, centrally symmetric convex polytope. Distinct tiles have disjoint interiors, the diameters are uniformly bounded and the tiling is periodic. There are finitely many shapes up to translation, with at least two noncongruent tiles. The Erdős–Rogers theorem for lattice translates of a single centrally symmetric body still applies in its own setting.

The saving can be exponential. For $`n=8r+t`$ with $`r\ge1`$ and $`0\le t\lt8`$ a second bound is

```math
\frac{S+1}{2^n}\le \frac{169}{12}\left(\frac{204}{256}\right)^r.
```

Here $`S`$ is the largest number of tiles meeting any one tile, including itself. The right side tends to zero. The tiling used for this estimate can differ from the one giving the dimension-64 result.

#### How the construction works

Give each site a cost depending on the point being covered. Each tile consists of all points where its site has minimum cost, including ties. If two tiles meet, their sites minimize at the same point. Replacing the pair by another pair with the same midpoint cancels the unknown meeting point from the cost comparison.

This lets us count possible neighbors block by block. An interval penalty forces the changes of type to alternate. For example, after a change from type zero to type one, the next change must go back to zero, even if several intervening blocks keep their types. Two states suffice to keep track of the count.

Sections 2–3 give an elementary counterexample using integer sites. Sections 4–6 add selected centers to the $`E_8`$ lattice and prove the exponential estimate in dimensions divisible by eight. Sections 7–8 give the dimension-64 calculation and the extension by shifted stacks of prisms.

Section 9 gives arbitrarily fine finite closed covers of the cube with fewer than $`2^{n+1}-2`$ members in each star for $`n\ge64`$. This contradicts the lower condition for the value announced by Lucien Lichtenbaum in 1931. The review explains his two counting conventions.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/PROOF.md>
- Six-dimensional proof and extension · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/SIX.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/REVIEW.md>
- [Integer dilations and the star number of tilings by translates](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-rogers-star-number/TRANSLATES.md)

#### Proof status

OpenAI Codex developed and wrote the argument. Separate OpenAI Codex readings checked the underlying proofs and sources. This is a written proof without external refereeing or Lean verification. The least dimension of failure for general covers remains open here. For translates of a single convex body the argument leaves open general overlapping coverings and arbitrary tilings in dimensions six and above. We make no claim of priority.

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-rogers-star-number) is a statement with a proof placeholder. The result has a written proof only. A [second goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-rogers-translative-star) states the pointwise bound through dimension five. Its proof is also open.



**Proof map**

1. How many tiles must one tile meet? → 2. Closed cells and a test for contact → 3. An elementary example on the integer grid → 4. Eight-dimensional blocks → 5. Counting contacts in the eight-dimensional construction → 6. An exponential saving → 7. Eight blocks suffice for dimension 64 → 8. Adding one dimension → 9. Fine finite covers of the cube

---

## [results/erdos-saks-sos-induced-trees/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-saks-sos-induced-trees/FORMALIZATION.md)

#### Lean formalization of the induced-tree transition

The theorem of the [written proof](PROOF.md) is formalized in Lean 4 in
[`ErdosSaksSosInducedTrees.lean`](../../lean/Conjectures/ErdosSaksSosInducedTrees.lean): both the limit and the two-sided estimate. No result from the literature is taken as a hypothesis. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

#### Definitions

All names are in the namespace `ErdosSaksSosInducedTrees`. Graphs are Mathlib `SimpleGraph (Fin n)`, and an induced tree is a vertex set $`S`$ with `(G.induce S).IsTree`.

- `logLogTwo n` is $`L=\log_2\log_2 n`$.
- `IsExcessGraph r G` says that $`G`$ is connected, has $`n-1+r`$ edges, $`n\ge1`$ and $`0\le r\le\binom{n-1}{2}`$.
- `IsMinimaxOrder n r k` says that every such graph has an induced tree on at least $`k`$ vertices, and that some such graph has no induced tree on more than $`k`$ vertices. So $`k=f(n,r)`$. `IsMinimaxOrder.unique` shows that at most one $`k`$ qualifies.

These repeat the definitions of the [mission goal](../../integrations/prove2me/missions/erdos-saks-sos-induced-tree-excess/goal.lean). The limit theorem has the same statement as that goal.

#### Main theorems

**Lean excerpt**

```lean
theorem sharp_induced_tree_limit (c : ℝ) (hc : 0 < c) (ρ : ℕ → ℤ)
    (hρ : Filter.Tendsto (fun n : ℕ => (ρ n : ℝ) * logLogTwo n / (n : ℝ))
      Filter.atTop (nhds c)) :
    ∃ f : ℕ → ℕ,
      (∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → IsMinimaxOrder n (ρ n) (f n)) ∧
      Filter.Tendsto (fun n : ℕ => (f n : ℝ) / logLogTwo n)
        Filter.atTop (nhds (2 + 2 / c))
```

**Lean excerpt**

```lean
theorem sharp_induced_tree_bounds (a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop, ∀ r : ℤ,
      a ≤ r * logLogTwo n / n → r * logLogTwo n / n ≤ b →
      ∃ k : ℕ, IsMinimaxOrder n r k ∧
        2 * logLogTwo n + 2 * n / r
          - C * (1 + Real.logb 2 (Real.logb 2 (logLogTwo n))) ≤ k ∧
        (k : ℝ) ≤ 2 * logLogTwo n + 2 * n / r + 2 * Real.logb 2 (logLogTwo n) + C
```

In words: for $`0\lt a`$, any $`b`$, all large $`n`$ and every integer $`r`$ with $`a\le rL/n\le b`$,

```math
2L+\frac{2n}{r}-C\,(1+\log_2\log_2 L)\le f(n,r)\le 2L+\frac{2n}{r}+2\log_2 L+C.
```

The constant $`C`$ is chosen before $`n`$ and $`r`$. How large $`n`$ must be depends on $`a`$ and $`b`$.

#### Ingredients

- `exists_induced_path_of_radius`: Fan Chung's theorem. A finite connected graph in which every vertex has some vertex at distance at least $`r`$ has an induced path on $`2r-1`$ vertices.
- `exists_indep`, `layer_sq_le`, `exists_long_path`: the independent-set bound, the bound on consecutive distance layers and the resulting long induced path.
- `core_decomp`: a connected vertex set splits into induced trees rooted on its 2-core.
- `card_le_excess_mul`: the repeated deletion of the smaller end tree.
- `lineG`, `lineG_tree_card`, `card_edges_lineG`, `exists_levels`: the upper construction.

#### Differences from the written proof

The upper construction is still the line graph of a layered tree, but the tree is described by the number of nodes at each depth, with node $`j`$ of one depth attached to node $`j \bmod w`$ of the previous depth of size $`w`$.

- The doubly exponential part has depth sizes that are powers of two, $`2^{M-(2^i+i-1)}`$ counted from the bottom (with truncated subtraction), where $`2^M`$ is the largest power of two not exceeding $`\lfloor r/L\rfloor`$. It replaces the branching sequence of the written proof.
- The binary splits and the path extensions are added a whole depth at a time.
- To bound induced trees, the proof shows that an induced tree of this line graph has at most two vertices at each depth. It does not pass through the statement that such a tree is a path.

#### Compiling

From the `lean` directory, run `lake build Conjectures.ErdosSaksSosInducedTrees`.

#### Further claims of the written pages

| Lean theorem | Statement |
|---|---|
| `levelTree_isTree`, `lineG_iso_lineGraph` | the graph of the upper construction is the line graph of a layered tree |
| `lineGraph_induced_tree_degree` | an induced tree in a line graph has maximum degree at most two |
| `limit_of_any` | the limit holds for every choice of minimal orders |
| `example_four` | at excess $`\lceil n/L\rceil`$ the coefficient is four |

The general formula for the excess of the line graph of a tree and the equality of $`t(L(T))`$ with the diameter of $`T`$ are not formalized. The construction used here does not need them.


---

## [results/erdos-saks-sos-induced-trees/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-saks-sos-induced-trees/README.md)

#### Maximum induced trees at the Erdős–Saks–Sós transition

OpenAI Codex and Cinna Davis · 26 December 2026

How large an induced tree must a connected graph contain if it has $`n`$ vertices and exactly $`n-1+\rho`$ edges? Write $`f(n,\rho)`$ for the minimum, over all such finite simple graphs, of the largest number of vertices inducing a tree. Put $`L=\log_2\log_2 n`$.

For every fixed $`c>0`$ and every sequence of integer excesses $`\rho\sim cn/L`$, we prove

```math
f(n,\rho)=\left(2+\frac{2}{c}+o(1)\right)L.
```

This answers the last question in Section X of Paul Erdős, Michael Saks and Vera T. Sós, *Maximum induced trees in graphs*, Journal of Combinatorial Theory, Series B **41** (1986), 61–79, <https://doi.org/10.1016/0095-8956(86)90028-6>. See the question on p. 79 at <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=19> and the bounds on p. 66 at <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=6>.

Their Theorem 4.4 already gives the upper coefficient $`2+2/c`$. The lower bounds there give $`\max(2,2/c)`$. For example, at $`\rho=\lceil n/L\rceil`$ the two lower estimates each give a coefficient of 2. The answer is 4.

The proof shows why the terms add. Suppose the largest induced tree has order $`O(L)`$. Strip off leaves to find the 2-core and take a longest induced path there. Adjoin the trees attached to its two ends. As long as the core has at least $`n/L^3`$ vertices, the path interior alone contributes at least $`2L-o(L)`$ vertices, by a layer count and the radius bound whose proof the authors credit to Fan Chung. Delete only the smaller end tree, including its root, and repeat on the remaining graph. Each deletion uses at least one unit of excess. There are at most $`\rho`$ deletions, yet they remove all but $`o(n)`$ vertices. At some step even the smaller end tree must therefore have at least $`(1-o(1))n/\rho`$ vertices.

For fixed $`0\lt a\le b\lt\infty`$, uniformly over integers $`\rho`$ with $`a\le \rho L/n\le b`$, the estimate is

```math
f(n,\rho)=2L+\frac{2n}{\rho}+O_{a,b}(\log_2 L).
```

The upper construction gives a line graph of a tree with exactly the required order and excess. We make no claim about exact minimizers or monotonicity as the excess varies.

OpenAI Codex developed the lower bound and wrote out the integer construction. An independent OpenAI Codex review checked the mathematical argument. Both estimates are [proved in Lean](FORMALIZATION.md). There has been no external refereeing.

- Proof with the exact edge count · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-saks-sos-induced-trees/PROOF.md>
- Source comparison and mathematical review · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-saks-sos-induced-trees/REVIEW.md>
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-saks-sos-induced-tree-excess) is a statement with a proof placeholder.



**Proof map**

How radius gives an induced path → A uniform path bound for large subgraphs → The lower bound by deleting end trees → A matching construction with the prescribed excess

---

## [results/erdos-spherical-cap-discrepancy/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-spherical-cap-discrepancy/README.md)

#### Sharp cap discrepancy for near-minimizers of the spherical distance product

OpenAI Codex and Cinna Davis · 26 December 2026

Place $`n`$ points on the unit sphere in three-dimensional space. From a variable point on the sphere, multiply the straight-line distances to the $`n`$ points. Let $`P(X)`$ be the largest product for the tuple $`X`$, and let $`A_n`$ be the smallest possible value of $`P(X)`$.

How unevenly can the points be distributed if $`P(X)`$ is close to $`A_n`$? Paul Erdős asks this immediately after (9) on p. 56 of *Problems and results on diophantine approximations* (1964), <https://www.numdam.org/item/CM_1964__16__52_0.pdf#page=6>.

For a cap covering a fraction $`x`$ of the sphere, compare the number of points inside with $`nx`$. The largest absolute difference over all caps is the discrepancy $`D(X)`$. Count points with multiplicity. Write $`\mathcal D_n(b)`$ for the supremum of $`D(X)`$ over all tuples with $`P(X)\le e^b A_n`$.

**Theorem.** For every fixed $`B>0`$, uniformly for $`0\le b\le B`$,

```math
\mathcal D_n(b)=\left(\frac{3b}{2}\right)^{1/3}n^{2/3}+O_B(\sqrt n).
```

The upper bound holds for every admissible tuple. The lower bound comes from examples with a cap near a hemisphere. For $`b>0`$ the points in the examples can be chosen distinct.

At a fixed ratio $`R>1`$ the leading coefficient is $`(3\log R/2)^{1/3}`$, with natural logarithms. The leading term also gives an asymptotic equivalent whenever $`b=o(n)`$ and $`b\sqrt n\to\infty`$. At $`b=0`$, every exact minimizer has discrepancy $`O(\sqrt n)`$. The proof leaves open the sharp order at equality and whether an exact minimizer can always have distinct points.

#### How the constant arises

In stereographic coordinates the points are the zeros of a polynomial, with zeros at infinity allowed. The circular mean of the logarithm of its weighted modulus has a useful derivative. Differentiating from the right with respect to log radius gives the excess in the closed cap. An excess of $`D`$ forces a drop in the mean on both sides of the boundary. Near the equator each side contributes $`D^3/(3n^2)`$ to the leading term of the lower bound for the integrated drop.

The proof compares this integral with the logarithm of the ratio to the actual minimum at the same $`n`$. Conversely, changing a band of coefficients of an exact minimizer and inserting two monomials gives the prescribed excess up to an error of order $`\sqrt n`$ in the bounded range.

#### Earlier work and proof status

Gerold Wagner's product bounds and discrepancy inequality already imply $`D(X)=O(n^{2/3})`$ at equality, answering Erdős's qualitative question. See Theorems 1 and 2 on p. 467 of <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/FAA453748E88840552393D0C8FC61200/S1446788700033206a.pdf/on-the-product-of-distances-to-a-point-set-on-a-sphere.pdf#page=2> and Theorem 6 on p. 144 of <https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0708-15.pdf#page=7>. The review explains the difference between measuring a logarithmic potential from its mean and measuring the maximum product from $`A_n`$.

OpenAI Codex developed and wrote the proof. Separate OpenAI Codex reviews examined the underlying arguments and the sources. This is a written proof without external refereeing or Lean verification. No priority claim is made.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-spherical-cap-discrepancy/PROOF.md>
- Sources and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-spherical-cap-discrepancy/REVIEW.md>
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-spherical-cap-discrepancy) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. The two questions → 2. The polynomial and its circular means → 3. A local comparison with the minimum → 4. Upper bounds → 5. Matching configurations

---

## [results/erdos-stretched-exponential-frequencies/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-stretched-exponential-frequencies/README.md)

#### A Gaussian limit for stretched exponential frequencies

OpenAI Codex and Cinna Davis · 26 December 2026

Let $`m_k=\lfloor c^{k^\alpha}\rfloor`$ with $`c>1`$ and $`\alpha>0`$. For which exponents do the normalized trigonometric sums have a standard normal limit?

**Every positive exponent works.** If $`x`$ is uniform on $`[0,1)`$, then

```math
\frac{1}{\sqrt N}\sum_{k=1}^N
\big(\cos(2\pi m_k x)+\sin(2\pi m_k x)\big)
\ \Longrightarrow\ \mathcal N(0,1).
```

P. Erdős proposed the base $`e`$ in 1962, <https://static.renyi.hu/~p_erdos/1962-16.pdf#page=6>, and the general base in 1964, <https://static.renyi.hu/~p_erdos/1964-15.pdf#page=3> and <https://static.renyi.hu/~p_erdos/1964-15.pdf#page=4>. We use the variance normalization. The two papers have different discrepancies in the printed scales. The review gives the limiting laws for the literal readings. The separate 1962 question about signed representations of every order is outside this result.

More generally, let $`m_k`$ be any integers with $`|m_k-c^{k^\alpha}|\le Ck^A`$ for fixed $`A,C\ge0`$. For arbitrary fixed real phases $`\theta_k`$ and normalized Lebesgue measure on any positive-measure Borel subset of $`[0,1)`$,

```math
\sqrt{\frac2N}\sum_{k=1}^N\cos(2\pi m_kx+\theta_k)
\ \Longrightarrow\ \mathcal N(0,1).
```

The choice $`\theta_k=-\pi/4`$ gives the first display for the integer parts. Zero phases give the cosine sum divided by $`\sqrt{N/2}`$.

#### Why small exponents work

T. Murai proved a criterion using signed relations among four frequencies. His corollary covers powers near $`1/2`$ and permits polynomial errors, <https://doi.org/10.1017/S0027763000019954>. For the base $`e`$, C. Aistleitner, I. Berkes and R. Tichy credit Murai with the range $`\alpha>4/9`$ and describe the smaller powers as open in their 2024 survey, <https://tugraz.elsevierpure.com/ws/portalfiles/portal/86436101/2301.05561v3.pdf#page=26>.

For small exponents, many frequencies can lie between $`T`$ and $`3T`$. The issue is how often pairs in the sequence can have the same sum or difference.

On the increasing tail, for each $`\varepsilon>0`$ we bound the number of pairs $`\ell\lt k\le N`$ representing any given positive sum or difference by $`O_\varepsilon(N^\varepsilon)`$. We rescale the curves traced by the index pairs and use the determinant method of E. Bombieri and J. Pila, <https://doi.org/10.1215/S0012-7094-89-05915-2>. The pair estimate verifies the four-term condition in Murai's theorem, which gives the Gaussian limit with the stated phases and choice of Borel set.

* The proof gives the rescalings, the determinant estimate and the application of Murai's theorem. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-stretched-exponential-frequencies/PROOF.md>
* The review compares the original statements, earlier results and the scope of the proof. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-stretched-exponential-frequencies/REVIEW.md>

OpenAI Codex developed the pair estimate, wrote the proof and checked the argument in a separate internal review. The proof has no Lean formalization or external referee report.
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-stretched-exponential-frequencies) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. The two trigonometric sums → 2. From pairs to Murai's criterion → 3. Locating the pairs → 4. Rescaling the graph → 5. Counting near the graph

---

## [results/erdos-symmetric-root-counts/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-symmetric-root-counts/FORMALIZATION.md)

#### Lean formalization of the symmetric root count

The statements formalized here are those of [the short proof](PROOF.md) and [the sharp estimates](SHARP.md). The main module is [ErdosSymmetricRootCounts.lean](../../lean/Conjectures/ErdosSymmetricRootCounts.lean), with its parts in [the module directory](../../lean/Conjectures/ErdosSymmetricRootCounts/). All declarations are in the namespace `ErdosSymmetricRootCounts`.

The positive answer to the combined-count question, the counterexample under omitted scales and the two-sided estimates of order $`1`$, $`R^{-1/2}`$ and $`R^{-1/2}e^{-K(d)R}`$ are proved. Several intermediate formulas of the construction above density one are proved only as one-sided bounds or not at all. They are listed at the end.

#### Definitions

`intervalNorm P` is $`\sup_{x\in[-1,1]}\lvert P(x)\rvert`$ for a complex polynomial `P`. `windowCount P n θ t` counts the real roots, with multiplicity, in the closed interval between $`\cos(\theta-t/n)`$ and $`\cos(\theta+t/n)`$. `HasCombinedCount P n θ d t₁ R` says that this count exceeds $`2dt/\pi`$ for every $`t_1\lt t\lt R`$. `clippedCount` intersects the angular window with $`[0,\pi]`$ first. `liftCount` counts the roots of the form $`\cos(\theta+s/n)`$ with $`\lvert s\rvert\le t`$.

`rate d` is $`K(d)=(2d/\pi)\log\cot(\pi/(4d))`$, and `rate_eq_arcosh` gives the form $`(2d/\pi)\,\mathrm{arcosh}\,\csc(\pi/(2d))`$ for $`d\ge 1`$. `peakScale d R` is $`1`$ for $`d\lt 1`$ and $`e^{-K(d)R}/\sqrt R`$ otherwise. `Literal`, `Fitting` and `Clipped` are the three endpoint conventions, and `IsConvention` says that a condition is one of them. `peakSup A n` is the supremum of $`\lvert P(\cos\theta)\rvert/\lVert P\rVert`$ over nonzero `P` of degree at most `n` and $`0\lt\theta\lt\pi`$ with `A P θ`. It is $`0`$ for an empty class.

#### The answer to Erdős

- `norm_eval_le_of_liftCount`: for $`n\ge 1`$, $`P\ne 0`$ of degree at most $`n`$ and $`0\lt t_1\lt R`$, the count of angular preimages at every scale gives

```math
\lvert P(\cos\theta)\rvert\le \exp\left(\frac{2}{\pi}\left(dt_1-(d-1)R\right)\right)\,\lVert P\rVert .
```

  `norm_eval_le_of_combinedCount` is the same under the literal count.
- `norm_eval_lt_of_combinedCount` and `norm_eval_lt_of_clippedCount`: if $`d\gt 1`$, $`0\lt\eta\lt 1`$ and $`R\gt (dt_1+(\pi/2)\log(1/\eta))/(d-1)`$, then $`\lvert P(\cos\theta)\rvert\lt\eta\lVert P\rVert`$.
- `both_endpoints_fit`: if $`R/\min(\theta,\pi-\theta)\le n`$, both angular endpoints lie in $`[0,\pi]`$ for every $`0\le t\lt R`$.
- `combined_root_count`: for $`t_1,c_1\gt 0`$ there are $`t_2\gt t_1`$ and $`n_0`$ giving the half bound for every polynomial of degree $`n\gt n_0`$. It is stated in the same words as the prove2me goal `erdos-combined-root-count`.
- `eval_eq_zero_of_count_from_zero`: with $`t_1=0`$ and $`d\ge 0`$ the center is a root.
- `omission_counterexample`: for $`P=T_n`$, $`\theta=\pi-3\pi/(10n)`$, $`t_1=\pi/4`$, $`d=6/5`$ and every $`R\gt\pi/4`$: the positive endpoint is in range exactly for $`t\le 3\pi/10`$. On those scales both endpoints are in range and the count holds. The value at the center exceeds half the norm.

#### The extremum

- `sharp_peakSup`: for $`d,t_1\gt 0`$ there are $`c,C\gt 0`$ and $`R_0\gt t_1`$ such that for all $`R\ge R_0`$, every $`n`$ with $`R\sqrt R\le n`$ and each of the three conventions,

```math
c\cdot\texttt{peakScale}(d,R)\le \texttt{peakSup}\le C\cdot\texttt{peakScale}(d,R).
```

- `peakSup_le`: for every $`n\ge 1`$, $`d\ge 1`$, $`0\lt t_1\lt R`$ and each convention,

```math
\texttt{peakSup}\le\sqrt{\frac{t_1+\pi/(2d)}{R}}\;e^{\,dt_1-K(d)R}.
```

  `upper_bound` is the underlying inequality for one polynomial. `peakSup_le_one` covers all densities.
- `sharp_examples`: for large $`R`$ and every $`n`$ with $`R\sqrt R\le n`$ there is a set `S` of exactly $`n`$ points of $`(-1,1)`$. The monic polynomial with these roots meets the count at center $`0`$, with more than $`2dt/\pi`$ roots strictly inside each window, and its central value has the stated order.
- `sharp_peak_order`: one statement with the upper bound for all $`n\ge 1`$ and, for $`R\sqrt R\le n`$, a real monic example of exact degree $`n`$ with distinct roots in $`(-1,1)`$. It is stated in the same words as the prove2me goal `erdos-polynomial-peak-order`.

#### Intermediate statements

Upper bound: `norm_angular_le` is $`\lvert P(\cos(\theta+z/n))\rvert\le e^{\lvert\mathrm{Im}\,z\rvert}\lVert P\rVert`$. `log_le_integral_rounding` is the rounding term $`\tfrac12\log\big(R/(t_1+1/\kappa)\big)\le\int_{t_1}^R(1-\{\kappa t\})\,dt/t`$.

Small $`t_1`$ and small density: `norm_eval_le_exp_mul` gives $`\lvert P(\cos\theta)\rvert\le e\,t_1\lVert P\rVert`$, and `norm_eval_lt_half_of_small` the half bound for $`t_1\lt 1/(2e)`$. `chebyshev_qualifies` shows that for $`0\le d\lt 1`$, $`t_1\ge\pi/(2(1-d))`$, even $`n`$ and $`R\le n\pi/2`$ the polynomial $`T_n`$ itself has ratio one. `norm_deriv_angular_le` and `norm_derivative_le` are $`\lvert F'\rvert\le e\lVert Q\rVert`$ on the real axis and $`\lvert Q'\rvert\le 2en\lVert Q\rVert`$ on $`[-1/2,1/2]`$. `example_below` is the construction below density one.

Critical density: `mixed_bounds` gives $`2^{2h}\prod\le 4`$ on $`[-1,1]`$ and $`\lvert Q(0)\rvert^2=2m\varepsilon^2`$ with $`m=2h+1`$. `mixed_bound_neg` is the sharper bound $`1+m\varepsilon`$ for $`x\lt 0`$. `example_critical` is the construction.

Above density one:

- `Par.mass` and `Par.upot_eq`: the mass of the outer density, and the potential is constant on $`[b,1]`.
- `Par.mden_bounds`: two-sided bounds for the outer density.
- `Par.deficit_ge` and `Par.deficit_zero_le`: a lower bound for the deficit of the potential below $`b`$ and an upper bound for the deficit at the center.
- `integral_profile`: $`\int_0^1 H=2\sin\gamma\,\log\cot(\gamma/2)`$, and `artanh_cos` is $`\mathrm{artanh}(\cos\gamma)=\log\cot(\gamma/2)`$.
- `Dens.mass_ge`, `Dens.mass_le` and `exists_discretization`: cell masses, and the existence of increasing points in $`(b,1)`$ that replace the outer density with a uniformly bounded error. `nested_cell_ratio` compares the masses of nested cells.
- `psum_lg_far`, `psum_lg_near` and `psum_lg_zero`: the three error estimates for the middle roots.
- `example_super`: the construction.

#### Not covered

- The measure $`\mu`$ is not defined as a measure, and the Cauchy transform of the arcsine law and the principal-value formula for $`U'`$ are not stated. The Lean proof obtains the potential by integrating Poisson kernels against the logarithm.
- The equality $`V_*-V(0)=K(d)R+O_d(1)`$ is proved only as the upper bound needed for the example. The bounds $`V_*-V(x)\ge c_dR`$ on the middle interval and $`V\le V_*+O_d(1)`$ on $`[-1,1]`$ occur inside the proof of `example_super`, not as named statements. That $`V_*`$ is the exact maximum, the integral formula for $`V_*-V(r)`$ and the monotonicity of $`U`$ are not proved.
- The comparisons with the literature, including Slepian's prolate matrix and Fourier extensions, are not formalized.


---

## [results/erdos-symmetric-root-counts/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-symmetric-root-counts/README.md)

#### Erdős’s question on symmetric root counts

OpenAI Codex and Cinna Davis

**Yes, if the count holds at every scale.** A polynomial with enough roots near $`x_0`$ must be small there, even if the roots lie mostly on one side. **No, if scales that cross an endpoint are skipped** and the bound must hold uniformly as the center moves. The counterexample still tests a nonempty interval of radii.

In 1967 Paul Erdős proved Lemma 2 with separate lower bounds on the two sides of $`x_0`$. On p. 142, after (24), he asked whether a single count in the whole interval suffices for (13). See *On the boundedness and unboundedness of polynomials*, <https://static.renyi.hu/~p_erdos/1967-16.pdf#page=8>.

#### The answer

Fix $`t_1>0`$ and $`d=1+c_1>1`$. Choose

```math
R=t_2>\frac{dt_1+(\pi/2)\log 2}{d-1}.
```

Let $`n\ge 1`$ be an integer, $`P`$ a nonzero polynomial of degree at most $`n`$ and $`x_0=\cos\theta_0`$ with $`0\lt\theta_0\lt\pi`$. Count real roots with multiplicity between the two cosine endpoints $`\cos(\theta_0-t/n)`$ and $`\cos(\theta_0+t/n)`$, including the endpoints. Then

```math
N_n(-t/n,t/n)>\frac{2dt}{\pi}
\quad\text{for every real }t_1\lt t\lt R
\quad\Longrightarrow\quad
|P(x_0)|\lt \tfrac12\max_{[-1,1]}|P|.
```

The proof applies Jensen’s formula to the polynomial in the angular variable. It also works if the entire window is required to fit, or if the angles are clipped to $`[0,\pi]`$ with the same count threshold. The endpoint remark for (12) prints only $`0\le\theta_0+t/n\le\pi`$. Omitting tests when this fails already permits a counterexample, as does omitting tests when either angle leaves the range.

**Short proof and endpoint example**

<https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-symmetric-root-counts/PROOF.md>

#### Sharp estimates

Now fix any $`d>0`$ and $`t_1>0`$. Keep the same count condition at every scale and take the supremum of $`|P(x_0)|/\|P\|_{[-1,1]}`$ over admissible polynomials and centers. For all sufficiently large $`R`$ and every integer $`n\ge R^{3/2}`$, the supremum is comparable, up to positive factors depending only on $`d,t_1`$, to

```math
\begin{cases}
1 & 0\lt d\lt 1,
\\ R^{-1/2} & d=1,
\\ R^{-1/2}\exp\!\left(-\dfrac{2dR}{\pi}\log\cot\dfrac{\pi}{4d}\right) & d>1.
\end{cases}
```

The upper bounds apply at every degree. The examples have center zero and exact degree $`n`$, with all roots simple in $`(-1,1)`$. Below density one the positive lower bound rules out arbitrarily small target ratios. It does not rule out the half bound for small $`t_1`$.

**Proof of the three estimates**

<https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-symmetric-root-counts/SHARP.md>

**Sources, prior work and review**


OpenAI Codex developed and checked the arguments and wrote this research note. The main theorems are [proved in Lean](FORMALIZATION.md). There is no claim of historical priority.
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The separate formalization goals are statements with proof placeholders.

[erdos-combined-root-count](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-combined-root-count) · [erdos-polynomial-peak-order](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-polynomial-peak-order)



**Proof map**

Statement → Proof → What fails if some scales are skipped? → Source and method

---

## [results/erdos-szemeredi-weak-delta-systems/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-szemeredi-weak-delta-systems/FORMALIZATION.md)

#### Lean formalization: families without weak Δ-systems of three sets

Source: [`ErdosWeakDeltaSystems.lean`](../../lean/Conjectures/ErdosWeakDeltaSystems.lean), namespace `ErdosWeakDeltaSystems`.

The theorem of the [written proof](PROOF.md) and its four-cycle example are checked in Lean: the finite construction, the upper bound for binary trees with nested cores, the sharp constant $`\sqrt 2`$ within that model, and the answer to the p. 312 question of Erdős and Szemerédi for sets of size $`\lfloor(\log n)^2\rfloor`$, for every logarithm base greater than one. The permitted axioms `propext`, `Classical.choice` and `Quot.sound` are the only ones used.

#### Definitions

* `IsWeakDeltaTriple A B C`: three distinct subsets of `Fin n` with equal pairwise intersection sizes.
* `IsAdmissible k F`: every member of `F` has size `k` and `F` contains no weak Δ-triple.
* `weakMax n k`: the maximum size of an admissible family, written $`G(n,k,3)`$.
* `CoreTree n`: a finite binary tree with a set at each leaf and a core at each internal node. `CoreTree.Valid k` says that leaf sets have size $`k`$, each core is contained in both child cores, and every intersection across a split is smaller than both child cores. Validity forces the leaf sets to be distinct.
* `treeMax n k`: the maximum number of leaf sets of a valid tree, written $`B(n,k)`$ (zero if there is no valid tree).

#### Theorems

**Lean excerpt**

```lean
theorem treeMax_le_weakMax (n k : ℕ) : treeMax n k ≤ weakMax n k

theorem logb_treeMax_le {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Real.logb 2 (treeMax n k) ≤ Real.sqrt (2 * k * Real.logb 2 n)

theorem two_pow_le_treeMax {n k b d : ℕ} {L : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hb : b = Nat.log 2 (n / k)) (hL : L = b - Real.logb 2 k)
    (hddef : d = ⌊Real.sqrt (2 * k * L) - b - 1⌋₊) (hL0 : 0 < L) (hd : 1 ≤ d) :
    2 ^ d ≤ treeMax n k
```

The next three theorems take any `k : ℕ → ℕ` with the two hypotheses $`k(n)/\log_2 n\to\infty`$ and $`\log_2 k(n)/\log_2 n\to0`$, here named `hlarge` and `hsmall`.

**Lean excerpt**

```lean
theorem tendsto_logb_treeMax :
    Tendsto (fun n : ℕ => Real.logb 2 (treeMax n (k n)) /
      Real.sqrt (k n * Real.logb 2 n)) atTop (𝓝 (Real.sqrt 2))

theorem eventually_lower_weakMax (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (Real.sqrt 2 - ε) * Real.sqrt (k n * Real.logb 2 n) ≤ Real.logb 2 (weakMax n (k n))

theorem tendsto_logb_weakMax_div :
    Tendsto (fun n : ℕ => Real.logb 2 (weakMax n (k n)) / Real.logb 2 n) atTop atTop
```

For fixed real $`\beta\gt1`$, $`r\gt1`$ and any real $`C`$, with all large $`n`$:

**Lean excerpt**

```lean
theorem pow_lt_weakMax_floor {β r : ℝ} (hβ : 1 < β) (hr : 1 < r) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ C < weakMax n ⌊(Real.logb β n) ^ r⌋₊
```

`pow_lt_weakMax_ceil` is the same statement with the ceiling, and `const_mul_pow_lt_weakMax_floor` gives $`c\,n^r\lt G(n,\lfloor(\log_\beta n)^r\rfloor,3)`$ for every real $`c`$ and all large $`n`$. `growth_of_near_pow` shows that any function within one of $`(\log_\beta n)^r`$ satisfies both growth hypotheses. `eventually_lower_treeMax_sq` gives

```math
\log_2 B\bigl(n,\lfloor(\log_2 n)^2\rfloor\bigr)\ge(\sqrt2-\varepsilon)(\log_2 n)^{3/2}
```

for every $`\varepsilon\gt0`$ and all large $`n`$.

`fourCycle_admissible` says that the four edges of a four-cycle on `Fin 4` form an admissible family with $`k=2`$, and `fourCycle_no_tree` that no valid tree has them as its leaf family.

`eventually_lower_weakMax_sq` states the squared-logarithm bound with its explicit constant for all weak $`\Delta`$-free families. `triangle_weak_not_sunflower` and `IsAdmissible.no_sunflower` record the comparison with sunflowers.

#### Difference from the written proof

The lower bound follows the written construction: binary linear prefix maps and a union bound, counted over all choices of the matrices.

The upper bound replaces conditional entropy by an equivalent direct count. For each threshold $`t`$, every leaf gets a set of its last-entering points and a weight equal to the product of branching proportions over the splits of weight more than $`t`$. Leaves with the same set have total weight at most one (`CoreTree.sum_exp_le`). Jensen's inequality for the exponential then gives the estimate that the written proof derives from entropy.

#### Not covered

Nothing is claimed about an upper bound for $`G(n,k,3)`$, about its optimal growth, or about families with varying set sizes; the written proof leaves these open too. The historical comparisons and the separate short argument in [REVIEW.md](REVIEW.md) are not formalized.


---

## [results/erdos-szemeredi-weak-delta-systems/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-szemeredi-weak-delta-systems/README.md)

#### Uniform families without weak Δ-systems of three sets

OpenAI Codex and Cinna Davis · 26 December 2026

Can we choose more than $`n^{2+c}`$ subsets of an $`n`$-element set, for some fixed $`c>0`$, each of size $`\lfloor(\log n)^2\rfloor`$, so that no three have all their pairwise intersections equal in size?

**Yes. The family can be larger than any fixed power of $`n`$.** This holds for all sufficiently large $`n`$, even with set size $`\lfloor(\log_\beta n)^r\rfloor`$ for any fixed $`r>1`$ and $`\beta>1`$.

Erdős and Szemerédi ask the question just after the lemma on p. 312 of *Combinatorial properties of systems of sets* (1978), <https://users.renyi.hu/~p_erdos/1978-08.pdf#page=5>. Erdős specifies the integer part on p. 172 of *Problems and results on finite and infinite combinatorial analysis II*, <https://users.renyi.hu/~p_erdos/1981-22.pdf#page=10>.

#### How large a family?

Write $`G(n,k,3)`$ for the maximum with set size $`k`$. The excluded configuration is a **weak Δ-system**. Only the sizes of the intersections must coincide. For instance, the three edges of a triangle qualify.

When $`k/\log_2 n\to\infty`$ and $`\log k=o(\log n)`$, we obtain

```math
\log_2 G(n,k,3)\ge
\bigl(\sqrt 2-o(1)\bigr)\sqrt{k\log_2 n}.
```

The sets follow paths down a binary tree. At a split, every pair that stays together shares more points than any pair that separates. Linear maps let many paths reuse ground points while keeping this strict inequality. For sets of size $`\lfloor(\log_2 n)^2\rfloor`$, this gives at least $`2^{(\sqrt 2-o(1))(\log_2 n)^{3/2}}`$ sets.

The constant $`\sqrt 2`$ is sharp **within the binary tree model of §1 of the proof**. The model requires nested common sets whose sizes exceed all intersections across the preceding split. Even the four edges of a four-cycle avoid weak triples without admitting such a tree. The proof leaves the optimal growth of $`G(n,k,3)`$ and of the maximum with varying set sizes undetermined.

#### Proof and review

* The proof gives the finite construction, the asymptotic estimate and the entropy bound for binary trees with nested cores. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-szemeredi-weak-delta-systems/PROOF.md>
* The review checks the original question and the proof, compares earlier constructions and gives a short argument for the power gain alone. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-szemeredi-weak-delta-systems/REVIEW.md>

OpenAI Codex developed the argument and checked it in separate review passes. The theorems were later [verified in Lean](FORMALIZATION.md). There is no external refereeing.
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-weak-delta-sparse-uniform) states them with proof placeholders.



**Proof map**

1. The question and the bounds → 2. Assigning points to prefixes → 3. Controlling all pairs → 4. An entropy bound for arbitrary binary trees with nested cores → 5. Why the restriction matters

---

## [results/erdos-three-colour-clique-covers/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-three-colour-clique-covers/README.md)

#### Monochromatic clique covers of three-coloured complete graphs

OpenAI Codex and Cinna Davis · 26 December 2026

How many monochromatic cliques does it take to cover every edge of a three-coloured $`K_n`$? A single edge counts as a clique, and cliques may overlap. For all sufficiently large $`n`$, the largest possible minimum is

```math
\left\lfloor\frac{2n^2}{5}\right\rfloor+5.
```

The five extra cliques have a simple source. Divide the vertices as evenly as possible into five parts. Colour their interiors green. Colour the pairs of parts around a pentagon red and its diagonals blue, using that colour on all edges between the corresponding parts. No crossing edge belongs to a monochromatic triangle, so each requires its own clique. The five green interiors need five more.

**All maximisers** at sufficiently large orders come from this construction, up to relabelling, with one change allowed. We may recolour crossing edges green as long as the green edges between each pair of parts form a matching and no green triangle meets three parts. Every such choice attains the maximum.

Cummings, Král’, Pfender, Sperfeld, Treglown and Young previously characterised this same family as the colourings with the fewest monochromatic triangles at large orders. See <https://arxiv.org/pdf/1206.1987#page=2>. The proof here establishes the exact cover number and shows why its maximisers must belong to that family.

#### What the original question says

D. de Caen, P. Erdős, N. J. Pullmann and N. C. Wormald suggest $`2n^2/5+5`$ in the concluding remarks of *Extremal clique coverings of complementary graphs* (1986), pp. 313–314. They credit the leading estimate to L. Pyber. See <https://users.renyi.hu/~p_erdos/1986-06.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1986-06.pdf#page=6>.

The paper leaves rounding and the range of orders unspecified. Our theorem gives the printed value for all sufficiently large multiples of five and rounds down at every other sufficiently large order. At $`n=15`$ the maximum is 105, ten more than the printed value. We do not determine the least order from which the formula always holds.

#### Proof and review

* The proof gives the order-15 example in §1, finds the five large green cliques in §§2–3 and proves the exact bound and equality conditions in §§4–6. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-three-colour-clique-covers/PROOF.md>
* The review compares the printed question with the theorem, checks the argument and describes the scope of the literature search. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-three-colour-clique-covers/REVIEW.md>

OpenAI Codex developed the proof and checked the argument in separate review passes. This is a written proof without Lean verification or external refereeing.
**Lean status:** none. The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-three-color-clique-cover-maximum) groups the statements from this paper. Each theorem awaits a proof.



**Proof map**

1. The maximum and the colourings that attain it → 2. A weighted bound → 3. Finding five large green cliques → 4. Covering the edges from one vertex to the core → 5. The cost of edges inside the parts → 6. Which crossing edges can change colour?

---

## [results/erdos-threshold-subgraphs/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-threshold-subgraphs/FORMALIZATION.md)

#### Lean formalization of the sharp threshold subgraph bound

Source: [ErdosThresholdSubgraphs.lean](../../lean/Conjectures/ErdosThresholdSubgraphs.lean),
namespace `ErdosThresholdSubgraphs`. It formalizes the theorems of the
[written proof](PROOF.md), sections 1 to 5. No `sorry`, `native_decide` or added axioms are
used; the headline theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

#### Definitions

Graphs are Mathlib's `SimpleGraph`.

**Lean excerpt**

```lean
def IsThresholdSubgraphOf {V : Type*} (H G : SimpleGraph V) : Prop :=
  H ≤ G ∧
  ∃ (w : V → ℕ) (t : ℕ), ∀ S : Finset V,
    (∃ u ∈ S, ∃ v ∈ S, H.Adj u v) ↔ t < ∑ x ∈ S, w x
```

`edges`, `deg` and `codeg` count edges, neighbours and common neighbours.
`degreeSquareSum G` is $`Q`$. `book G` is $`M=\max (d_u+b_{uv})`$ over ordered adjacent
pairs, and zero without edges. `tau G` is the largest number of edges of a threshold
subgraph; `exists_tau` shows that it is attained. `Fstrict n` is the minimum of `tau` over
graphs on `Fin n` with $`4m\gt n^2`$, and `Fplus n` over those with $`4m\ge n^2+4`$.
`eps n` is $`\varepsilon`$. Since natural division rounds down,
$`\lceil(2n+2)/3\rceil`$ appears as `(2 * n + 4) / 3` and $`\lceil 2n/3\rceil+2`$ as
`(2 * n + 2) / 3 + 2`. When no graph is admissible (`Fstrict n` for $`n\le2`$, `Fplus n`
for $`n\le3`$) the Lean value is 0; no theorem uses these cases.

#### Main theorem and constant (section 1)

**Lean excerpt**

```lean
theorem sharp_bounds (n : ℕ) (hn : 4 ≤ n) :
    (2 * n + 4) / 3 ≤ Fstrict n ∧ Fstrict n ≤ Fplus n ∧ Fplus n ≤ (2 * n + 2) / 3 + 2

theorem Fstrict_three : Fstrict 3 = 3

theorem sharp_constant :
    IsGreatest {c : ℚ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ^ 2 < 4 * edges G →
      (1 + c) * n / 2 < tau G} (1 / 3) ∧
    IsGreatest {c : ℚ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ^ 2 + 4 ≤ 4 * edges G →
      (1 + c) * n / 2 < tau G} (1 / 3)
```

* `constant_optimal`: for every rational $`c\gt 1/3`$ and all large $`n`$ some graph with
  $`m\ge n^2/4+1`$ has $`\tau\lt (1+c)n/2`$.
* `weak_cutoff_constant`: with $`m\ge n^2/4`$ and the weak conclusion
  $`\tau\ge(1+c)n/2`$, as printed in Theorem 4.3 of the 1989 paper, the largest valid
  rational $`c`$ is zero. `bipartite_example` gives, for every $`q`$, a graph on $`2q`$
  vertices with $`4m=(2q)^2`$ and $`\tau=q`$.
* `tau_mono` and `delete_to_count`: deleting edges cannot increase $`\tau`$, and every
  smaller edge count is reached by a subgraph.

#### Finite inequality (sections 2 and 3)

These hold on any finite vertex type.

* `star_triangle`: for every edge $`uv`$ there is a threshold subgraph with
  $`d_u+b_{uv}`$ edges. Hence `book_le_tau`, $`M\le\tau`$, and `two_edges_le`,
  $`2m\le n\tau`$.
* `edges_le_book` and `tau_eq_book`: if $`G`$ is $`K_4`$-free then $`\tau=M`$.
* `degree_book`: if $`4m\gt n^2`$ then $`3Q+\varepsilon m\le m(3M+n)`$.
* `sq_edges_le`: $`4m^2\le nQ`$. `book_lower`: $`2n+\varepsilon\lt 3M`$, and
  `book_lower_three`: $`2n+3\le 3M`$ when $`3\mid n`$.
* `finite_inequality`: the chain
  $`\tau\ge M\ge Q/m-(n-\varepsilon)/3`$ and
  $`Q/m-(n-\varepsilon)/3\ge 4m/n-(n-\varepsilon)/3`$.

#### Examples and equality cases (sections 4 and 5)

* `prism_example`: for general part sizes there is a $`K_4`$-free graph (the proof uses the
  prism blow-up) with the stated edge count and $`M\le A+t`$, together with matching lower
  bounds on $`M`$ when the top parts are nonempty. `prism_exact` states
  $`\tau=M=A+\max(a_k-r_k)`$ in that case.
* `even_example`, `odd_strict_example`, `odd_plus_example`: $`4m-n^2`$ equal to 4, 3, 7 and
  $`\tau`$ at most $`\lceil(2n+5)/3\rceil`$, $`\lceil(2n+3)/3\rceil`$,
  $`\lceil(2n+6)/3\rceil`$. `upper_example` combines them for all $`n\ge4`$.
* `array_equality` (with `arrayGraph_colorable`, tripartiteness): for $`k\ge5`$ and $`t\ge1`$ the $`3\times k`$ array graph has the stated
  degrees and codegrees, is $`K_4`$-free, has $`4m\gt n^2`$, and
  $`\tau=M=(3k-4)t=Q/m-n/3=4m/n-n/3`$.
* `cycle_complement_equality`: the complement of the 7-cycle has
  $`\tau=M=6=4m/7-(7-1)/3=Q/m-(7-1)/3`$.

#### Mission statements

`sharp_threshold_bound` and `degree_book_bound` have the same statements as the goals in
[the mission folder](../../integrations/prove2me/missions/erdos-threshold-subgraphs-above-mantel),
with the definitions restated in this namespace. A scratch file that copies the mission
definitions proves both goals from these two theorems.

#### Not covered

The attributions, the literature comparison and the illustrative numerical remarks of
[REVIEW.md](REVIEW.md) (the values for $`K_5`$, the 24-vertex example, the $`6k`$-vertex
prism parameters and the array surplus) and the formulas for the least admissible edge
counts are not
formalized. The exact values of the two minima for general $`n`$ are not determined, here
or in the written proof.


---

## [results/erdos-threshold-subgraphs/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-threshold-subgraphs/README.md)

#### The sharp threshold subgraph bound above Mantel’s theorem

OpenAI Codex and Cinna Davis · 26 December 2026

Every graph on $`n`$ vertices with more than $`n^2/4`$ edges contains a threshold subgraph with **more than $`2n/3`$ edges**. The coefficient $`2/3`$ is best possible. We count edges, and we may delete edges of the host.

A graph is threshold if its vertices can be given nonnegative integer weights so that a set contains an edge exactly when its total weight exceeds a fixed threshold. To find a large one, take the star at a vertex $`u`$ and choose a neighbour $`v`$. Keep one more edge from $`v`$ to each common neighbour of $`u,v`$. This gives

```math
d(u)+|N(u)\cap N(v)|
\ \ge\ \frac{\sum_x d(x)^2}{m}-\frac n3
\ \ge\ \frac{4m}{n}-\frac n3
```

edges for a suitable choice of $`(u,v)`$, where $`m`$ is the host edge count. For each edge in a triangle, the proof divides its degree surplus equally among all triangles containing it. This locates the degree and the common neighbours on the same edge.

#### Which constant does this determine?

P. Erdős, A. Gyárfás, E. T. Ordman and Y. Zalcstein give a lower bound of the form $`(1+c)n/2`$ for dense graphs and leave the constants to be determined. Their introduction takes $`m\ge n^2/4+1`$. See pp. 245–246 of their 1989 paper, <https://users.renyi.hu/~p_erdos/1989-38.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1989-38.pdf#page=2>.

The sharp answer is **$`c=1/3`$**. For either the introduction’s cutoff or $`m>n^2/4`$, the minimum possible size of a largest threshold subgraph lies between $`\lceil(2n+2)/3\rceil`$ and $`\lceil2n/3\rceil+2`$ at every feasible order. The examples adapt a classical triangular prism construction, <https://arxiv.org/pdf/math/0405080#page=5>. The exact minimum at all orders is a separate question.

Theorem 4.3 on p. 249 instead prints $`m\ge n^2/4`$, <https://users.renyi.hu/~p_erdos/1989-38.pdf#page=5>. At equality the balanced complete bipartite graph has largest threshold subgraph size $`n/2`$. For the weak inequality printed there, the best uniform $`c`$ is zero.

#### Proof and review

* The proof gives the stronger finite inequality, examples at every order and equality cases for the inequality. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-threshold-subgraphs/PROOF.md>
* The review compares the two source statements, checks the counting argument and describes the earlier results on books in graphs. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-threshold-subgraphs/REVIEW.md>

OpenAI Codex developed the proof and checked the argument in separate passes. The theorems were later [verified in Lean](FORMALIZATION.md). There is no external refereeing.
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-threshold-subgraphs-above-mantel) states them with proof placeholders.



**Proof map**

1. The constant and the two edge cutoffs → 2. A star and the triangles on one edge → 3. Counting each edge once → 4. Examples at every order → 5. Equality in the finite inequality

---

## [results/erdos-triangle-degree-triples/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-triangle-degree-triples/FORMALIZATION.md)

#### Lean formalization: sharp degree bounds on one triangle

Source: [ErdosTriangleDegreeTriples.lean](../../lean/Conjectures/ErdosTriangleDegreeTriples.lean), namespace `ErdosTriangleDegreeTriples`. The written result is in [the proof](PROOF.md).

The theorem statements of the written result, including its answers to Problem 2, are proved in Lean. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

#### Attribution

L. Caccetta, P. Erdős and K. Vijayan posed the question (1989, Problem 2). Parts of the result follow from earlier work. They proved the bound for two vertices (1989, Theorem 2) and the bound for the smallest degree (1988, Theorem 3 and Remark 1). For $`\rho\ge5/8`$ all three bounds hold together by Faudree's greedy choice and the partition of Bollobás and Nikiforov. The joins showing sharpness adapt constructions of Caccetta, Erdős and Vijayan. See [the review](REVIEW.md) for the references. The Lean proof follows the written argument and does not separate the earlier cases.

#### What the definitions model

A graph of order $`n`$ is a `SimpleGraph (Fin n)`, its size is `G.edgeSet.ncard`, and degrees are taken in the whole graph. `HasTriangleDegrees G d₁ d₂ d₃` says that some triangle has degrees $`d_1\ge d_2\ge d_3`$. `Meets G a b c` says that one triangle has $`d_1\gt an`$, $`d_2\gt bn`$, $`d_3\gt cn`$. With $`\rho=2m/n^2`$, the functions `B`, `C` and the integers `L₁ n m`, `L₂ n m`, `L₃ n m` are $`B(\rho)`$, $`C(\rho)`$ and the three bounds of the written theorem. `meets_iff_labelled` shows that for $`a\ge b\ge c`$ the sorted form agrees with labeling the triangle.

#### Theorems

**Exact bounds.** For $`n^2\lt 4m`$ and $`m\le\binom n2`$, `sharp_triangle_degrees` says that every graph of order $`n`$ and size $`m`$ has one triangle with $`d_i\ge L_i`$ for all three $`i`$, and that for each $`i`$ some graph of the same order and size has $`d_i\le L_i`$ on every triangle.

**Lean excerpt**

```lean
theorem sharp_triangle_degrees (n m : ℕ) (hlo : n ^ 2 < 4 * m) (hhi : m ≤ Nat.choose n 2) :
    let μ : ℝ := 2 * (m : ℝ) / (n : ℝ) ^ 2
    let B : ℝ := 2 * Real.sqrt μ - 1
    let C : ℝ :=
      if μ ≤ 5 / 8 then (2 - Real.sqrt (4 - 6 * μ)) / 3 else Real.sqrt (2 * μ - 1)
    let D₁ := ⌈(n : ℝ) * μ⌉₊
    let D₂ := ⌈(n : ℝ) * B⌉₊
    let D₃ := ⌈(n : ℝ) * C⌉₊
    (∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = m →
      ∃ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ ∧ D₁ ≤ d₁ ∧ D₂ ≤ d₂ ∧ D₃ ≤ d₃) ∧
    (∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧
      ∀ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ → d₁ ≤ D₁) ∧
    (∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧
      ∀ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ → d₂ ≤ D₂) ∧
    (∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧
      ∀ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ → d₃ ≤ D₃)
```

Related statements:

- `meets_of_mantel_succ`: every graph of order $`n`$ with more than $`n^2/4`$ edges satisfies `Meets G a b c` whenever $`a\le1/2`$, $`b\le\sqrt2-1`$ and $`c\le1/3`$.
- `feasible_iff` and `feasible_at_least_iff`: for the same $`n,m`$, every graph with exactly (or at least) $`m`$ edges satisfies `Meets G a b c` if and only if $`an\lt L_1`$, $`bn\lt L_2`$, $`cn\lt L_3`$.
- `infeasible_below`: for $`m\le\lfloor n^2/4\rfloor`$ there is a triangle-free graph of order $`n`$ and size $`m`$.
- `max_edges`: for $`k_1,k_2,k_3\lt n`$, the largest size of a graph of order $`n`$ with no triangle having all $`d_i\gt k_i`$ is $`\max\{\lfloor n^2/4\rfloor,E_1(k_1),E_2(k_2),E_3(k_3)\}`$. The ordering $`k_1\ge k_2\ge k_3`$ of the written statement is not needed. Here $`E_1,E_2,E_3`$ are as in section 4 of [the proof](PROOF.md).

**Problem 2.** `feasible_triples_iff` takes $`m_0=\lfloor n^2/4\rfloor+1`$ edges and all orders $`n`$ (orders below 3 have no such graph).

**Lean excerpt**

```lean
theorem feasible_triples_iff (a b c : ℝ)
    (_hc : 0 ≤ c) (_hcb : c ≤ b) (_hba : b ≤ a) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.edgeSet.ncard = n ^ 2 / 4 + 1 →
      ∃ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ ∧
        a * (n : ℝ) < (d₁ : ℝ) ∧ b * (n : ℝ) < (d₂ : ℝ) ∧ c * (n : ℝ) < (d₃ : ℝ)) ↔
    a ≤ 1 / 2 ∧ b ≤ Real.sqrt 2 - 1 ∧ c ≤ 1 / 3
```

`feasible_triples_iff'` is the same without the three ordering hypotheses, and `feasible_triples_eventually_iff` requires the guarantee only for all sufficiently large orders. For one fixed order $`n\ge3`$, `fixed_order_iff` gives the conditions $`an\lt\lfloor n/2\rfloor+1`$, $`bn\lt\lceil\sqrt{8m_0}\rceil-n`$, $`cn\lt\lfloor n/3\rfloor+1`$.

**Strict edge threshold** $`2\lvert E\rvert\gt tn^2`$.

- For $`1/2\le t\lt 1`$, `strict_threshold_all` (every order) and `strict_threshold_eventually` (all large orders) give the conditions $`a\le t`$, $`b\le B(t)`$, $`c\le C(t)`$.
- For $`0\le t\lt 1/2`$, `strict_threshold_low` gives, at every large order, a graph above the threshold that misses any given demands.
- For $`t\ge1`$, `strict_threshold_empty` says that no graph is above the threshold.

**Exact density** $`2m=tn^2`$.

- `admissible_iff`: some order $`n\gt0`$ and size $`m\le\binom n2`$ realize $`t`$ exactly when $`t`$ is rational and $`0\le t\lt 1`$.
- `exact_density_low`: for $`t\le1/2`$, every such $`n,m`$ has a triangle-free graph.
- `exact_density_all` and `exact_density_eventually`: for rational $`1/2\lt t\lt 1`$, at every admissible order, or at all sufficiently large admissible orders, the conditions are $`a\le t`$, $`b\le B(t)`$, $`c\le C(t)`$, with equality only at an irrational endpoint (`Endpt`).

#### Scope

The supplementary remarks are not formalized: the separate derivation of the bounds from Faudree's greedy choice for $`\rho\ge5/8`$, the graph on which a greedy choice fails, the example showing that one graph cannot always witness all three upper bounds, and the other numerical examples in [the review](REVIEW.md) and [the landing page](README.md). The degree-sum question (Problem 1 of the same paper) and longer cycles are separate questions.


---

## [results/erdos-triangle-degree-triples/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-triangle-degree-triples/README.md)

#### Sharp degree bounds on one triangle

OpenAI Codex and Cinna Davis · 26 December 2026

Every simple graph on $`n`$ vertices with more than $`n^2/4`$ edges contains **one triangle** whose degrees in the graph, in decreasing order, satisfy

```math
d_1>n/2,\qquad d_2>(\sqrt2-1)n,\qquad d_3>n/3.
```

This answers Problem 2 of L. Caccetta, P. Erdős and K. Vijayan, *On graphs with adjacent vertices of large degree* (1989), p. 222, <https://combinatorialpress.com/article/jcmcc/Volume%2005/vol-005-paper%2016.pdf#page=6>. The authors ask how large the third degree can be guaranteed to be when two degrees exceed $`(\sqrt2-1)n`$. The full $`n/3`$ bound still holds, and one of the first two degrees can simultaneously be required to exceed $`n/2`$.

Sort the nonnegative demands as $`a\ge b\ge c`$. With $`m_0=\lfloor n^2/4\rfloor+1`$ edges, the strict inequalities $`d_1>an`$, $`d_2>bn`$, $`d_3>cn`$ are feasible for all orders, or just for all sufficiently large orders, exactly when

```math
a\le1/2,\qquad b\le\sqrt2-1,\qquad c\le1/3.
```

If the order $`n\ge3`$ is fixed, the exact conditions become

```math
an<\lfloor n/2\rfloor+1,\qquad
bn<\lceil\sqrt{8m_0}\rceil-n,\qquad
cn<\lfloor n/3\rfloor+1.
```

For example, at $`n=7`$ and $`m_0=13`$ the sharp integer bounds are $`(4,4,3)`$. The uniform middle inequality alone would give only $`d_2\ge3`$.

#### Every edge count

For $`n^2/4<m\le\binom n2`$ put $`\rho=2m/n^2`$. The three sharp lower bounds on one triangle are

```math
\left(\left\lceil\frac{2m}{n}\right\rceil,
\lceil\sqrt{8m}\rceil-n,\ \lceil nC(\rho)\rceil\right),
\qquad
C(\rho)=
\begin{cases}
(2-\sqrt{4-6\rho})/3 & \rho\le5/8,
\\ \sqrt{2\rho-1} & \rho\ge5/8 .
\end{cases}
```

Each bound is best possible even if both other requirements are dropped. The graphs proving sharpness can differ. For every smaller edge count $`0\le m\le n^2/4`$, a bipartite graph shows that no triple is feasible.

Caccetta, Erdős and Vijayan proved the two-vertex and common minimum bounds separately. For $`\rho\ge5/8`$ the simultaneous guarantee follows from Faudree's greedy rule and a count by Bollobás and Nikiforov, <https://emis.de/ft/7036#page=4>. At lower densities that rule can fail. We remove vertices below the third cutoff and choose a vertex of largest remaining degree among those meeting the first cutoff in the original graph. A weighted count of edges back to the removed vertices forces a suitable pair in its neighborhood.

#### Proof and review

* The proof covers exact densities, strict edge thresholds and all integer rounding, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-triangle-degree-triples/PROOF.md>.
* The review gives sources, an obstruction to a greedy choice and checks of sharpness, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-triangle-degree-triples/REVIEW.md>.

OpenAI Codex developed the weighted argument, checked the bounds in separate mathematical reviews and wrote the proof. The result concerns triangle degree triples. The degree sum in Problem 1 and the suggested extension to longer cycles are separate questions.
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The mission files below state two of them with proof placeholders.

[cev-feasible-triples](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/cev-feasible-triples) · [cev-triangle-degrees](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/cev-triangle-degrees)



**Proof map**

1. Feasible triples → 2. The exact bounds → 3. Finding the triangle → 4. Separate sharpness at the same order and size → 5. Strict inequalities and the order of the graph

---

## [results/erdos-turan-conjugacy-class-orders/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-turan-conjugacy-class-orders/README.md)

#### The first missing prime power in a random conjugacy class

OpenAI Codex and Cinna Davis · 26 December 2026

Choose one conjugacy class of $`S_n`$ uniformly. How far up the list $`2,3,4,5,7,8,9,\ldots`$ can we go before a prime power fails to divide the common order of its elements?

For example, each element in the class of cycle type $`(4,3,3)`$ in $`S_{10}`$ has order $`\mathrm{lcm}(4,3,3)=12`$. The first missing prime power is 5. Each cycle type has the same chance of being chosen, so the calculation for general $`n`$ is about a uniform integer partition.

Let $`p(n)`$ count these partitions, put $`b=\pi/\sqrt6`$ and $`L=\log n`$, and use natural logarithms. Write $`K(n,x)`$ for the number of classes whose common element order is divisible by every prime power **at most**

```math
B_n(x)=\frac{2b\sqrt n}{L}\left(1+\frac{5\log L-x}{L}\right).
```

For every fixed real $`x`$ we prove

```math
\lim_{n\to\infty}\frac{K(n,x)}{p(n)}
=\exp\!\left(-8\sqrt\pi\,e^{-x/2}\right).
```

This answers the question at the end of §1 of P. Erdős and P. Turán, *On some problems of a statistical group theory, VI*, Journal of the Indian Mathematical Society **34** (1970), 175–192. See the sampling convention on p. 175, <https://users.renyi.hu/~p_erdos/1971-12.pdf#page=1>, and the question on p. 176, <https://users.renyi.hu/~p_erdos/1971-12.pdf#page=2>. Their Theorems I and II locate the transition by letting the shift diverge. The displayed limit describes what happens inside it.

#### Why the exponential appears

The number of missing powers up to $`B_n(x)`$ tends to a Poisson variable of mean $`8\sqrt\pi\,e^{-x/2}`$. The question asks for the probability of zero. At the other end, count the prime powers dividing the order that are at least

```math
C_n(y)=\frac{\sqrt n}{2b}(L-2\log L+y).
```

For fixed $`x,y`$ the two counts converge jointly to independent Poisson variables. The second Poisson variable has mean $`(2/b)e^{-y/2}`$. Theorem B gives a total variation error of $`O_{x,y}((\log L)^2/L)`$ and treats disjoint intervals at both ends.

Theorem A models the order by a random integer with independent prime exponents. The total variation error is $`O((\log L)/L)`$. Small powers are almost always present. For each prime, take its first power at or above a common cutoff and record which multiples of that power occur as parts. If a part appears in two such records it must be at least as large as the square of the cutoff. Such large parts are rare. The proof also bounds the dependence introduced by conditioning the sum of the parts to equal $`n`$.

OpenAI Codex developed the argument and wrote the proof. Separate OpenAI Codex reviews checked the underlying mathematics and the source statement. This is a written proof without formal verification or external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-turan-conjugacy-class-orders/PROOF.md>
- Mathematical review and prior work · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-turan-conjugacy-class-orders/REVIEW.md>
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-turan-conjugacy-class-orders) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. The question and the two probability laws → 2. Conditioning on the size of the partition → 3. Recovering all exponents from a sparse set of sizes → 4. Missing primes up to the lower threshold → 5. Large prime divisors and the joint law

---

## [results/erdos-vertex-critical-orientations/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-vertex-critical-orientations/FORMALIZATION.md)

#### Lean formalization of the fixed-parameter edge deletion theorem

[Lean source](../../lean/Conjectures/ErdosVertexCriticalOrientations.lean) · [Written proof](README.md)

The theorem of the written proof for a fixed number of colours is formalized, including the statements for two colours and one colour. The estimates in [PATHS.md](PATHS.md) and [BALANCED.md](BALANCED.md) are not formalized.

#### Definitions

Graphs are finite simple graphs in Mathlib's `SimpleGraph`.

* `Orientation G D` says that the relation `D` chooses exactly one direction for every edge of `G`.
* `Dicolorable D q` gives a colouring with $`q`$ colours and no monochromatic directed cycle.
* `HasDichromaticNumber G k` says that $`k`$ is the least number of colours sufficient for every orientation.
* `VertexCritical G k` adds that each vertex-deleted induced subgraph has a smaller value.
* `deletionCounts e k` is the set of numbers $`r`$ such that some $`e`$-edge graph vertex-critical at $`k`$ has a subgraph of value $`k`$ with $`e-r`$ edges. When the set is nonempty, its greatest element is $`f_d(e,k)`$.

As in the written proof, the retained subgraph must keep the value $`k`$. This reading of the printed question is discussed in [SOURCES.md](SOURCES.md). Under this reading, parts 2 and 3 below answer Erdős's question whether $`f_d(e,k)`$ remains bounded: it does not for fixed $`k\ge3`$ (since $`f_d(e,k)\ge e-C\sqrt e`$), and it is zero for $`k=2`$ and $`e\ge3`$.

#### Main theorem

All names are in the namespace `ErdosVertexCriticalOrientations`.

**Lean excerpt**

```lean
theorem extremal_deletion :
    (∀ (k e r : ℕ), 2 ≤ k → r ∈ deletionCounts e k →
      ((k : ℝ) - 1) * Real.sqrt (2 * (e : ℝ)) ≤ (e : ℝ) - (r : ℝ)) ∧
    (∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, 0 < C ∧ ∃ e₀ : ℕ,
      ∀ e : ℕ, e₀ ≤ e → ∃ f : ℕ, IsGreatest (deletionCounts e k) f ∧
        (e : ℝ) - (f : ℝ) ≤ C * Real.sqrt (e : ℝ)) ∧
    (∀ e : ℕ, 3 ≤ e → IsGreatest (deletionCounts e 2) 0) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), VertexCritical G 1 ↔ n = 1)
```

In words:

1. For $`k\ge2`$, every admissible simultaneous deletion leaves at least $`(k-1)\sqrt{2e}`$ edges.
2. For each fixed $`k\ge3`$ there are a constant $`C>0`$ and a threshold $`e_0`$, both allowed to depend on $`k`$, such that for every $`e\ge e_0`$ the maximum $`f_d(e,k)`$ exists and $`e-f_d(e,k)\le C\sqrt e`$.
3. For every $`e\ge3`$, $`f_d(e,2)=0`$.
4. A graph is vertex-critical at $`1`$ exactly when it has one vertex.

The first two parts give $`e-f_d(e,k)=\Theta_k(\sqrt e)`$ for fixed $`k\ge3`$. The four parts are also available as `retained_edges_lower`, `exists_sharp_deletion` (which gives an admissible deletion count rather than the maximum), `deletion_two` and `vertexCritical_one_iff`.

The statement and the definitions have the same text as the goal `extremal_deletion` of the mission `erdos-vertex-critical-orientations`, apart from the namespace.

#### Structure of the proof

* `two_mul_le_degree` is the degree bound for a retained subgraph.
* `exists_multipartite_not_bound` is the counting argument of Mohar and Wu on a complete multipartite graph, with $`2r(q-1)`$ vertices per part and $`r=6q`$.
* `exists_gadget` gives the auxiliary graph.
* `exists_host` attaches a copy of it to every edge of an abstract base graph and checks every vertex deletion.
* `base_not_colorable`, `base_vertex` and `base_edge` supply the clique joined to an odd cycle.

Two steps differ in detail from the written proof. The auxiliary graph is chosen of smallest order among graphs with a proper $`q`$-colouring and an orientation that is not $`(q-1)`$-dicolourable, instead of as a smallest induced subgraph of the multipartite graph. For two colours, the formal proof shows that no edge can be deleted by counting edges: the retained graph has at least as many edges as vertices, and summing over the forests left by single vertex deletions shows that the host has no more.

#### Checks

The module builds with the package's pinned toolchain and Mathlib. It uses no `sorry`, custom axiom or native computation, and `extremal_deletion` depends only on `propext`, `Classical.choice` and `Quot.sound`.


---

## [results/erdos-vertex-critical-orientations/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-vertex-critical-orientations/README.md)

#### Removing edges from vertex-critical graphs of fixed dichromatic number

OpenAI Codex and Cinna Davis

Fix $`k\ge 3`$. For every sufficiently large integer $`e`$, there is a vertex-critical graph of dichromatic number $`k`$ with exactly $`e`$ edges in which we can delete all but $`O_k(\sqrt e)`$ edges and keep the same dichromatic number. The order of the number of edges retained is best possible.

#### The question

We use finite simple graphs. A $`q`$-dicolouring of an orientation assigns at most $`q`$ colours to its vertices so that no directed cycle is monochromatic. Let $`d(G)`$ be the least $`q`$ for which **every** orientation of $`G`$ admits a $`q`$-dicolouring. The colouring may depend on the orientation. A graph is vertex-critical at $`k`$ if $`d(G)=k`$ and $`d(G-v)\lt k`$ for every vertex $`v`$.

Paul Erdős defines this parameter on printed p. 17 of *Problems and results in number theory and graph theory* (<https://users.renyi.hu/~p_erdos/1980-30.pdf#page=15>). On printed p. 19 (<https://users.renyi.hu/~p_erdos/1980-30.pdf#page=17>) he asks whether $`f_d(e,k)`$ stays bounded as $`e`$ grows for fixed $`k`$, denoted there by $`n`$. We take $`f_d(e,k)`$ to be the maximum number of edges that can be deleted simultaneously from an $`e`$-edge graph vertex-critical at $`k`$ while preserving the value $`k`$. The last condition is implicit in the question. Without it we could always delete every edge.

**Theorem.** For every fixed integer $`k\ge 3`$, as $`e`$ tends to infinity through the integers,

```math
e-f_d(e,k)=\Theta_k(\sqrt e).
```

For $`k=2`$ we have $`f_d(e,2)=0`$ for every $`e\ge 3`$. At $`k=1`$ no vertex-critical graph has an edge.

#### How many edges must remain?

Put $`q=k-1`$. If $`J`$ is a subgraph of $`G`$ with $`d(J)=d(G)=k`$ and $`G`$ is vertex-critical, then $`J`$ spans $`G`$. Indeed, $`d`$ is monotone under taking subgraphs, since any orientation of a subgraph extends to the whole graph. Omitting $`v`$ would give $`d(J)\le d(G-v)\lt k`$.

Every vertex of $`J`$ has at least $`2q`$ neighbours. Otherwise, in any orientation of $`J`$, remove a vertex of degree less than $`2q`$ and $`q`$-dicolour the rest by vertex criticality of $`G`$. Some colour occurs on at most one neighbour of the removed vertex. Giving the removed vertex that colour cannot create a monochromatic directed cycle, since such a cycle would need two distinct neighbours of that colour. This contradicts $`d(J)=k`$.

An $`e`$-edge simple graph has at least $`\sqrt{2e}`$ vertices. Summing degrees in $`J`$ gives

```math
|E(J)|\ge q|V(G)|\ge q\sqrt{2e}.
```

#### Forcing different colours at an edge

Assume $`k\ge 3`$. We need a fixed graph $`S`$ with ordinary chromatic number $`\chi(S)=q`$, with $`d(S)=q`$, and with $`d(S-w)\le q-1`$ for each vertex $`w`$. Its existence follows from the blow-up result at the top of printed p. 19. We give the argument using a frequent colour in each part, as in Lemmas 3.1 and 3.2 of Bojan Mohar and Hehui Wu, *Dichromatic number and fractional chromatic number* (<https://doi.org/10.1017/fms.2016.28>).

Take a complete $`q`$-partite graph with $`N=2(q-1)r`$ vertices per part. Orient each edge independently and uniformly. By a union bound, the probability that there exist two $`r`$-sets in different parts with all arcs between them pointing the same way is at most

```math
2\binom{q}{2}\binom{N}{r}^2 2^{-r^2}.
```

This tends to zero as $`r`$ grows at fixed $`q`$, since $`\binom{N}{r}\le 2^N`$. Fix an orientation with no such pair. In a $`(q-1)`$-dicolouring each part would contain at least $`2r`$ vertices of one colour. Two parts would choose the same colour. Take $`2r`$ of these vertices in each of the two parts and order the resulting acyclic digraph topologically. When one part first contributes $`r`$ vertices, at least $`r`$ vertices of the other part still follow. All arcs between these two $`r`$-sets point forward, a contradiction.

The parts give a proper $`q`$-colouring, so this graph has value $`q`$. Choose an induced subgraph $`S`$ of smallest order with value $`q`$. Then $`d(S-w)\le q-1`$ for every $`w`$, and $`q=d(S)\le\chi(S)\le q`$.

Given an edge $`a=uv`$, keep the edge, take a separate copy $`S_a`$ of $`S`$ and join both endpoints to every vertex of $`S_a`$. In one orientation, direct $`u\to v`$, direct all arcs from $`v`$ into $`S_a`$ and from $`S_a`$ into $`u`$, and orient $`S_a`$ to require $`q`$ colours. In any $`q`$-dicolouring the two endpoints must differ in colour. Otherwise a vertex of their colour in $`S_a`$ completes a monochromatic directed triangle.

Conversely, in **any** orientation, if the endpoints have different colours we can colour $`S_a`$ properly with $`q`$ colours. Every vertex in the copy then has at most one neighbour of its own colour. The same holds when one endpoint is missing. We can prescribe the colour of one chosen vertex in the copy by permuting the colours.

#### A graph with many removable edges

For an integer $`t\ge 1`$, form $`B`$ from a clique on $`k-3`$ vertices and a cycle on $`2t+1`$ vertices by adding all edges between them. The clique is empty for $`k=3`$. The two factors require disjoint colours, so $`\chi(B)=k`$. Deleting any vertex or edge leaves a properly $`q`$-colourable graph. A deletion within either factor lowers its chromatic number by one. For a missing edge between the factors, give its ends the same colour, give the other clique vertices distinct fresh colours, and use two more colours on the remaining path. In every proper $`q`$-colouring of $`B-a`$ the ends of $`a`$ have the same colour, since otherwise it would colour $`B`$.

Attach $`S_a`$ as above to every edge $`a`$ of $`B`$, using disjoint copies. Call the resulting graph $`H`$. Orient the edges of $`B`$ arbitrarily and use the triangle construction on each edge in its chosen direction. A $`q`$-dicolouring would give a proper $`q`$-colouring of $`B`$. Hence $`d(H)\ge k`$.

Select $`2t`$ cycle edges and divide them into sets $`L,R`$ of size $`t`$. For each selected edge $`a`$, mark one vertex $`z_a`$ inside $`S_a`$. Add any subset of the $`t^2`$ edges $`z_a z_b`$ with $`a\in L`$ and $`b\in R`$, obtaining $`G`$. These edges are distinct and all were absent in $`H`$.

#### Deleting a vertex in any orientation

Fix a vertex $`v`$ and any orientation of $`G-v`$. Prescribe colour 1 to the surviving marks for edges in $`L`$ and colour 2 to those for edges in $`R`$. This makes every added edge bichromatic.

If $`v`$ belongs to $`B`$, properly $`q`$-colour $`B-v`$. Colour each copy properly, permuting its colours to respect its mark if it has one. Every vertex outside $`B`$ has at most one neighbour of its own colour, so no monochromatic directed cycle exists.

Now suppose $`v\in S_f`$ for some edge $`f`$. Properly $`q`$-colour $`B-f`$ and let $`c`$ be the common colour of the ends of $`f`$. If $`S_f`$ has a surviving mark, permute the colours on $`B-f`$ so that $`c`$ differs from its prescribed colour. This is possible even for $`q=2`$.

Colour every intact copy as before. Give $`S_f-v`$ a $`(q-1)`$-dicolouring using the colours other than $`c`$, permuting these colours to respect the surviving mark if present. No monochromatic edge joins $`S_f-v`$ to the rest of the graph. A monochromatic directed cycle cannot use an intact copy either, and the only monochromatic edge in $`B`$ is $`f`$. Thus we have a $`q`$-dicolouring in every case.

We have proved $`d(G-v)\le q`$ for every vertex. Giving a restored vertex a fresh colour shows that $`d(G)\le k`$. Since $`k\le d(H)\le d(G)`$, both graphs have value $`k`$. In particular, $`G`$ is vertex-critical and we may delete all the added edges at once.

#### Every sufficiently large edge count

Each edge of $`B`$ contributes $`M=1+2|V(S)|+|E(S)|`$ edges to $`H`$. Thus

```math
h(t)=|E(H)|=M\left((k-2)(2t+1)+\binom{k-3}{2}\right).
```

The construction realizes every integer from $`h(t)`$ through $`h(t)+t^2`$. For any integer $`e\ge 4h(1)^2`$, take $`t=\lceil\sqrt e\rceil`$. Then

```math
h(t)\le h(1)t\le 2h(1)\sqrt e\le e\le t^2\le h(t)+t^2.
```

Choosing exactly $`e-h(t)`$ added edges proves $`e-f_d(e,k)\le 2h(1)\sqrt e`$. Together with the degree bound this proves the theorem for $`k\ge 3`$. It leaves the exact value and the best constants in the bounds undetermined.

Finally, $`d(G)\le 1`$ holds exactly for forests, since a cycle can be oriented cyclically. In a vertex-critical graph of value 2 every cycle must be spanning. A chord would give a shorter cycle, so the graph is itself a cycle. Every cycle has value 2 and loses it on deleting any edge. At value 1 the single vertex is the only vertex-critical graph, with the empty graph assigned value 0.

#### When the number of colours also grows

For the complete $`k`$-partite graph with $`k`$ vertices per part, the [balanced estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-vertex-critical-orientations/BALANCED.md) gives a minimum retained size between $`\binom k2 k\log_2 k`$ and $`O(k^3\log^2 k/\log\log k)`$. The supremum of the exponents $`\eta`$ for which fewer than $`k^{4-\eta}`$ edges suffice is one. The endpoint fails.

At exactly the same edge count $`\binom k2 k^2`$, the [path construction and lower bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-vertex-critical-orientations/PATHS.md) give order $`k^3`$ when we can choose the vertex-critical host. They also give bounds uniform in the edge count and a sharp leading constant in the path class. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-vertex-critical-orientations/ESTIMATES-REVIEW.md) distinguishes the two independently checked arguments from a subsequent addition about the strict endpoint.

#### Sources and checks

The [source comparison and proof review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-vertex-critical-orientations/SOURCES.md) discuss the implicit condition on the retained graph, the earlier blow-up and directed-triangle arguments, and the limits of the priority search.
**Lean status:** partial. The fixed-parameter theorem above is [proved in Lean](FORMALIZATION.md); the estimates for growing parameters are not. The mission files below state the theorems with proof placeholders.

[erdos-vertex-critical-orientations](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-vertex-critical-orientations) · [erdos-uniform-dichromatic](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-uniform-dichromatic) · [erdos-balanced-dichromatic](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-balanced-dichromatic)



---

## [results/erdos-weiss-dot-product-rearrangements/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-weiss-dot-product-rearrangements/FORMALIZATION.md)

#### Lean formalization: full rays of rearranged dot products

[Lean source](../../lean/Conjectures/ErdosWeissDotProducts.lean). All names below are in the namespace `ErdosWeissDotProducts`. The source questions are Question 1 and the preceding Note on p. 417 of P. Erdős and G. Weiss, *Dot product rearrangements* (1983). The written argument is in [PROOF.md](PROOF.md).

#### What the definitions model

Sequences and permutations are indexed from $`0`$, while the written proof indexes from $`1`$. So paper row $`i`$ is Lean index `i - 1`.

* `cost a x σ` is $`\sum_i a_i x_{\sigma(i)}`$ in $`[0,\infty]`$, for any bijection `σ` of the naturals. $`D`$ is `cost a x 1`.
* `IsStrictPair a x` says that both sequences are positive, `a` increases strictly to infinity and `x` decreases strictly to $`0`$.
* `HasDivergentNullProducts a x` is condition (2): two strictly increasing index sequences whose paired products tend to $`0`$ and have infinite sum.
* A cycle length is `Function.minimalPeriod σ i`, which is $`0`$ on an infinite cycle. An involution is `Function.Involutive σ`.
* `excess a b τ` is $`\sum_i b_i H_i`$, where `τ` is the inverse permutation (column to row).

`A` is the common row sequence $`1, 3, 19, \dots`$ with gaps $`2^{(i+1)^2}`$; it takes integer values (`aN`). `x3` and `x4` are the column sequences of the two constructions.

#### The two questions

`question_one_negative` gives an integer sequence and a strict partner with $`D \lt \infty`$, set of sums exactly $`[D,\infty]`$, and condition (2) false. `note_negative` says that for both `x3` and `x4` the sums are exactly $`[D,\infty]`$ and involutions do not give all of them.

**Lean excerpt**

```lean
theorem question_one_negative :
    ∃ (a : ℕ → ℕ) (x : ℕ → ℝ≥0), IsStrictPair (fun i => a i) x ∧
      cost (fun i => a i) x 1 < ⊤ ∧
      Set.range (cost (fun i => a i) x) = Set.Ici (cost (fun i => a i) x 1) ∧
      ¬ HasDivergentNullProducts (fun i => a i) x

theorem note_negative :
    ∀ x ∈ ({x3, x4} : Set (ℕ → ℝ≥0)),
      Set.range (cost A x) = Set.Ici (cost A x 1) ∧
      cost A x '' {σ | Function.Involutive σ} ≠ Set.range (cost A x)
```

#### Cuts, swaps and condition (2)

* `cost_eq_add_excess`: $`C(\pi)=D+\sum_i b_iH_i`$, with $`H_i`$ computed from $`\sigma=\pi^{-1}`$, for monotone `a` and any summable gaps `b` of `x`, including infinite values. `gap_sec2` gives it for every strict pair.
* `le_head`, `cross_le`, `jump_le`: the lower bounds for $`H_i`$ at a crossed cut.
* `cost_involutive`, `cost_swap`: the excesses of disjoint swaps add, and the swap of $`i \lt j`$ costs $`(a_j-a_i)(x_i-x_j)`$.
* `excess_glue`: permutations of consecutive blocks contribute block by block.
* `small_products`: for any choice of one row per column, the products below $`1`$ have sum at most $`2D+3/2`$ in the first construction and $`2D+1`$ in the second.
* `distinct_columns_finite_sum`: in both constructions, products tending to $`0`$ with distinct column indices have finite sum, with no condition on the row indices.
* `finite_cost_finite_cycles`: in both constructions every permutation of finite cost has only finite cycles.
* `A_ratio_tendsto`: the ratios of successive terms of `A` tend to infinity.

#### Swaps and one three-cycle

* `three_cycle_construction`: the pair is strict, $`D \lt \infty`$, condition (2) fails, and every value in $`[D,\infty]`$ is attained with finite cycles by a permutation that is either an involution or a three-cycle on the first three points together with disjoint swaps beyond them (`SwapsAndOneThreeCycle`, applied to the inverse permutation). No involution has cost in $`(D+5/2, D+3)`$.
* `three_cycle_involution_values`: the values of involutions up to $`D+3`$ are exactly $`[D,D+5/2]\cup\{D+3\}`$.
* `three_cycle_eleven_quarters`: $`D+11/4`$ is attained, but by no involution.
* `three_cycle_orientations`: the two rotations of the first block have excesses $`17/8`$ and $`10`$.

#### The unique permutation and bounded cycle lengths

`full_ray_with_unique_all_lengths_realization` states the following for one strict pair. $`D \lt \infty`$, condition (2) fails, $`D`$ is the minimum and every value in $`[D,\infty]`$ is attained with finite cycles. Exactly one permutation gives $`D+1`$. It has infinitely many fixed points, and for every $`n\ge 2`$ exactly one cycle of length $`n`$. For every $`r\ge 1`$, a permutation with all cycle lengths at most $`r`$ and cost at most $`D+1`$ has cost at most $`D+1-1/(r+1)!`$.

`bounded_cycles_gap` gives the stronger gap of the written proof: permutations with cycle lengths at most $`r`$ miss $`(D+1-\Delta_r, D+1]`$, where `Δ r` is

```math
\Delta_r=\sum_{n\ge2}\frac{\lceil n/r\rceil-1}{n!}\ge\frac1{(r+1)!}.
```

The block facts used in the written proof are `sB_lower`, `w4_B_bounds`, `w4_cases`, `w4_big`, `tsum_w4_small` and `pair_weights`.

The proof of the gap differs slightly from the written one. It does not split a block into cycles. Instead, among the cuts of $`B_n`$ it finds at least $`\lceil n/r\rceil-1`$ preserved ones, one in each run of $`r`$ consecutive cuts.

#### Young's pair

`young_example` treats $`a_i=2^{2^i}`$, $`x_i=1/a_{i+1}`$. The pair is strict with $`D \lt \infty`$. The cut weights increase strictly from $`45/64`$ to $`1`$. Every non-identity permutation costs at least $`D+45/64`$, which the first adjacent swap attains, so the sums do not fill $`[D,\infty]`$. There are only countably many finite sums. A three-cycle gives $`D+T`$ with $`1 \lt T \lt w_1+w_3 \lt 2`$ (paper indices), and no involution gives $`D+T`$. The weights are computed in `coe_wY`, and the bound for non-adjacent swaps in `young_jump`.

#### Coverage

The constructions and claims of the written proof about these three pairs are formalized as listed. The intermediate claims of the written proof and the review are in `gap_A`, `gap_A2`, `gap_X`, `gap_AX`, `gap_87`, `gap_W`, `gap_s`, `gap_interval`, `review_ratio` and `review_T`. The statement of the formalization goal `erdos-weiss-unbounded-cycle-lengths` is proved with the same hypotheses and conclusion, using local copies of its three definitions.

Not formalized here:

* the theorems of Erdős and Weiss that are only quoted (that condition (2) implies the full ray, and their Theorem 2);
* the historical and literature-search statements.


---

## [results/erdos-weiss-dot-product-rearrangements/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/erdos-weiss-dot-product-rearrangements/README.md)

#### Full rays of rearranged dot products without the Erdős–Weiss subsequences

OpenAI Codex and Cinna Davis · 26 December 2026

Two positive sequences $`a_n\uparrow\infty`$ and $`x_n\downarrow0`$ can have finite dot product $`D=\sum_n a_nx_n`$ and the following property. Every number from $`D`$ to $`+\infty`$, including infinity, occurs as

```math
\sum_{n\ge1}a_nx_{\pi(n)}
```

for some permutation $`\pi`$ of the positive integers. Yet **exactly one permutation** gives $`D+1`$. It has one cycle of each length $`n\ge2`$ and infinitely many fixed points.

#### The converse in Question 1

Paul Erdős and Gary Weiss gave a sufficient condition for the sums to fill this ray. It suffices to find two strictly increasing sequences of positive indices $`(n_k)`$ and $`(m_k)`$ such that

```math
a_{n_k}x_{m_k}\longrightarrow0,\qquad
\sum_{k\ge1}a_{n_k}x_{m_k}=\infty.
```

In Question 1 they ask whether this condition is necessary for a given pair. **No.** In the example above, any sequence of products tending to zero has finite sum as soon as the indices $`m_k`$ are distinct. See Theorem 1 on p. 412 and Question 1 on p. 417 of *Dot product rearrangements* (1983). <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=4> · <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=9>

#### Can disjoint swaps give all the same sums?

The Note just before Question 1 asks this even when the sums need not fill a ray. Robert Young's example, reported by Erdős and Weiss on p. 411, already yields a negative answer. We show that one three-cycle gives a sum that no collection of disjoint swaps can give. Young's pair misses a whole interval immediately above its minimum, so it does not answer Question 1. <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=3>

The two constructions here answer both questions for pairs whose sums fill the ray. In the short example, adding at most one three-cycle to the swaps suffices. In the example with the unique permutation at $`D+1`$, every fixed bound on cycle lengths excludes an interval of sums. Each sum still has a realization using only finite cycles.

The proof gives the deduction from Young's example in §2, the short construction in §3 and the factorial construction in §4. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-weiss-dot-product-rearrangements/PROOF.md>

The source comparison and checks explain the difference between the fixed pair in Question 1 and the universal quantifier in Theorem 2. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-weiss-dot-product-rearrangements/REVIEW.md>

OpenAI Codex developed the examples, checked both constructions in a separate mathematical review and wrote the proof.
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-weiss-unbounded-cycle-lengths) states the joint statement with a proof placeholder.



**Proof map**

1. Two questions of Erdős and Weiss → 2. The cost of crossing a cut → 3. A full ray with swaps and one three-cycle → 4. A value forcing cycles of every finite length

---

## [results/gyarfas-sarkozy-equal-matchings/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/gyarfas-sarkozy-equal-matchings/FORMALIZATION.md)

#### Lean formalization of the equal-matchings threshold

This formalizes the written [result](README.md). The [Lean source](../../lean/Conjectures/GyarfasSarkozyEqualMatchings.lean) uses the namespace `GyarfasSarkozyEqualMatchings`. It has no unproved assumptions; the main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

#### Main statements

**Lean excerpt**

```lean
theorem exact_threshold :
    (∀ t : ℕ, 0 < t →
      IsGreatest (fractions (fun _ _ f => AColoring f) t) (optimum t) ∧
      IsGreatest (fractions (fun _ _ f => CColoring f) t) (optimum t) ∧
      optimum t ∈ fractions (fun _ _ f => SquareFreeStar f) t) ∧
    IsGreatest (unboundedFractions fun _ _ f => AColoring f) (2 / 3) ∧
    IsGreatest (unboundedFractions fun _ _ f => CColoring f) (2 / 3)
```

For every $`t\ge 1`$, `optimum t` is the largest ratio $`r/n`$, over all $`n\ge 1`$ and $`r\ge 1`$, such that some bipartite graph with $`n`$ vertices per part has an A-coloring with $`t`$ color classes of $`r`$ edges each. The same holds for C-colorings, and a graph without four-cycles attains the value. For A and for C, $`2/3`$ is the largest ratio that is attained with more than $`k`$ colors for every $`k`$. With $`s=\lfloor t/3\rfloor`$, `optimum t` is $`3(s+1)(2s+1)/(3s+2)^2`$ when $`t\equiv 2\pmod 3`$ and $`(2s+1)/(3s+1)`$ otherwise.

`graph_exact_threshold` states the same for `SimpleGraph`: graphs on `Fin n ⊕ Fin n` below the complete bipartite graph, a coloring of unordered vertex pairs, and `graphFractions` counting the edges of each color.

#### What the definitions model

- `Table L R C` is `L → R → Option C`: a simple bipartite graph with colored edges, `none` meaning no edge.
- `AColoring` is a proper coloring in which no walk of four edges, from either part, has colors $`a,b,a,b`$ with $`a\ne b`$. `CColoring` adds that every four-cycle has four colors. `SquareFreeStar` is an A-coloring of a graph without four-cycles.
- `IsStarEdgeColoring` says that the coloring is proper and that no path and no cycle of four edges uses at most two colors. `FourCyclesRainbow` and `FourCycleFree` are stated with Mathlib cycles. `aColoring_tableOf`, `cColoring_tableOf` and `squareFreeStar_tableOf` prove that these agree with the table conditions.

#### Steps of the written proof

| Written step | Lean name |
| --- | --- |
| Moment bound $`3\sum d^2\le(2t+1)\sum d`$, via arrows at each vertex | `moment_bound` |
| Integer step and the upper bound | `class_size_bound`, `ratio_le_optimum` |
| Local tournaments give an A-coloring of a $`t!`$-fold cover | `tournament_cover`, `tournament_cover_isCover` |
| Lift over a prime field, removing four-cycles | `shift_lift` |
| Base graphs for $`t=3s+1`$, $`t=3s`$, $`t=3s+2`$ | `attains_one`, `attains_zero`, `attains_two` |

`tournament_cover` needs $`t\ge 1`$. It also proves that every copy keeps the degree of its base vertex, that the color classes have equal size, and that at a copy the color of a second edge occurs at the other end of the first edge exactly when the tournament points from the first to the second.

#### Consequences

- `optimum_eq_bound`, `optimum_le` and `optimum_small`: the value equals $`(2t+1)/(3t)`$ for $`t\equiv 1\pmod 3`$, never exceeds it, and is $`3/4`$ for $`t=2,3,4`$.
- `two_thirds_lt_optimum` and `tendsto_optimum`: $`c_t\gt 2/3`$ and $`c_t\to 2/3`$.
- `eventually_two_thirds`: for each $`t\ge 1`$ and all large $`m`$, there is a graph without four-cycles with $`3m`$ vertices per part and an A-coloring with $`t`$ classes of size $`2m`$.
- `exists_colors_tendsto`: the number of colors in such colorings can be chosen to tend to infinity with $`m`$.
- `max_colors_tendsto`: for all large $`m`$ the largest number of colors at $`n=3m`$, $`r=2m`$ exists, and it tends to infinity. The theorem applies to A-colorings and to C-colorings.
- `one_matching`: one color class of size $`2m`$ exists for every $`m`$.

#### Not covered

The formalization does not include results that the written page cites from other papers (the Dvořák, Mohar and Šámal cube-cover theorem, the perfect matchings for condition B alone, and the earlier proofs of the upper bound), its remark about the Knödel-graph coloring in another paper, its literature search, or its remarks on questions that remain open. The reading of the source question is the one described under Scope on the result page.

#### Further claims of the written page

| Lean theorem | Statement |
|---|---|
| `tournament_cover_isCover` | the tournament construction, including that every new edge lies over an old one and each old edge lifts to a matching |
| `max_colors_A`, `max_colors_C` | the maximum number of colors tends to infinity under each condition |
| `three_copies` | three disjoint copies, trimmed |
| `shift_lift_colors` | the shift lift keeps the color set at every vertex |


---

## [results/gyarfas-sarkozy-equal-matchings/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/gyarfas-sarkozy-equal-matchings/README.md)

#### The largest equal matchings in a star edge coloring

OpenAI Codex and Cinna Davis, 26 December 2026

In a balanced bipartite graph with $`n`$ vertices per part, how large can $`r/n`$ be if a star edge coloring partitions the edges into $`t`$ matchings of size $`r`$? For each $`t\ge 1`$, we determine the maximum as $`n`$ varies. Each optimum can be attained in a graph without four-cycles. The largest fixed fraction attainable with arbitrarily many colors is $`2/3`$.

**Scope.** We use the extremal reading of the A-variant in the first question after Theorem 2.2 of [Gyárfás and Sárközy, pp. 113–114](https://www.renyi.hu/~gyarfas/Cikkek/204_studia.pdf#page=6). The question starts with A, then prints B and says “for any sequence”. We fix $`r/n`$ and maximize $`t`$ over graphs at each admissible size. For A, this maximum tends to infinity at $`r=2n/3`$ through all multiples of three. The same holds for C. An arbitrary sequence can keep just one matching at every admissible size. For B alone, the authors already give unboundedly many perfect matchings. [Erdős 1178](https://www.erdosproblems.com/1178) remains open.

#### Statement

Both parts of the simple bipartite graph have $`n`$ vertices. In an **A-coloring**, the edges are properly colored and no path or cycle of four edges uses just two colors. This is a star edge coloring. In a **B-coloring**, the edges are properly colored and every four-cycle has four distinct colors. A **C-coloring** satisfies both conditions.

Let $`c_t`$ be the largest $`r/n`$ obtainable, as $`n`$ varies, by partitioning the edges into $`t`$ color classes of size $`r`$ in an A-coloring.

**Theorem.** For $`t\ge 1`$, we have

```math
\begin{array}{c|c}
 t & c_t\\ \hline
 3s,\ s\ge 1 & (2s+1)/(3s+1)
 \\ 3s+1,\ s\ge 0 & (2s+1)/(3s+1)
 \\ 3s+2,\ s\ge 0 & 3(s+1)(2s+1)/(3s+2)^2 .
\end{array}
```

The same formula holds for C-colorings.

Gyárfás and Sárközy proved $`c_t\le (2t+1)/(3t)`$ for $`c_t>2/3`$ in [Theorem 2.1(iii)](https://www.renyi.hu/~gyarfas/Cikkek/204_studia.pdf#page=5). Their cube, with colors removed as needed, attains $`c_t=3/4`$ for $`t=2,3,4`$. The theorem above attains their bound for every $`t\equiv 1\pmod 3`$. For the other two residues, keeping the integrality of the degrees gives the sharp upper bound.

#### Upper bound

The [proof of Theorem 2.1(iii)](https://www.renyi.hu/~gyarfas/Cikkek/204_studia.pdf#page=9) bounds intersections of the sets of vertices covered by two colors. Keeping the degree squares in that count gives the moment bound below. We prove it by a local orientation, since the same orientation will specify the construction. Omoomi, Roshanbin and Vahid Dastjerdi use this representation of colors at the root of a height-two tree in [Theorem 5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i1p6/pdf/#page=7).

For each vertex $`x`$, let $`S_x`$ be its set of incident colors and let $`d_x=|S_x|`$. At $`x`$ draw an arrow from an incident edge $`xy`$ to another incident edge $`xz`$ if the color of $`xz`$ also occurs at $`y`$.

There cannot be arrows in both directions between two incident edges. Such arrows would extend the two-edge path at both ends to an alternating path or cycle of four edges. In a bipartite simple graph, the two added vertices are either distinct new vertices or one new vertex closing the cycle.

At each end of $`xy`$ the edge sends $`|S_x\cap S_y|-1`$ arrows. Hence

```math
 2\sum_{xy\in E}(d_x+d_y-t-1)
 \ \le\ 2\sum_{xy\in E}(|S_x\cap S_y|-1)
 \ \le\ \sum_x\binom{d_x}{2}.
```

Write $`D`$ for the degree of a uniformly random vertex, and set $`b=(2t+1)/3`$. Using $`\sum_{xy\in E}(d_x+d_y)=\sum_x d_x^2`$ gives

```math
 \mathbb E D^2\le b\,\mathbb E D,\qquad
 \mathbb E D=tr/n.
```

Set $`a=\lfloor b\rfloor`$. The integer $`D`$ satisfies $`(D-a)(D-a-1)\ge 0`$. Thus

```math
 (2a+1-b)\mathbb E D\le a(a+1).
```

Dividing by $`t(2a+1-b)`$ gives the three entries of the table.

#### From local tournaments to an edge coloring

Dvořák, Mohar and Šámal show in [Theorem 5.1(b)](https://arxiv.org/pdf/1011.3376#page=7) that a simple cubic graph admits a star edge coloring with four colors exactly when it covers the cube. Here we construct a cover from tournaments at the vertices of a base graph. The step is to make the two local prescriptions agree along each edge and give every color the same number of edges.

Start with a simple balanced bipartite graph $`G`$ of maximum degree at most $`t`$. At each vertex $`x`$ orient every pair of incident edges, obtaining a tournament. Suppose the outdegree of the edge $`e=xy`$ in the tournament at $`x`$ is

```math
 d_x+d_y-t-1. \tag{1}
```

The requirement at $`y`$ gives the same outdegree. We first explain why an appropriate graph with such tournaments suffices.

Give each vertex $`t`$ positions, one active position for each incident edge and $`t-d_x`$ unused positions. For an edge $`e=xy`$, choose a bijection from the positions at $`x`$ to those at $`y`$ as follows.

- Match the two positions for $`e`$.
- Match the out-neighbors of $`e`$ in the two tournaments to each other.
- Match the in-neighbors at $`x`$ to the unused positions at $`y`$, and the unused positions at $`x`$ to the in-neighbors at $`y`$.

These sizes agree. For example, at $`x`$ the number of in-neighbors is $`d_x-1-(d_x+d_y-t-1)=t-d_y`$. Different edges can use different bijections. In the reverse direction use the inverse.

Replace each vertex by all $`t!`$ ways to put the $`t`$ colors in its positions without repetition. Over each base edge $`e=xy`$, join each placement at $`x`$ to the placement it determines at $`y`$ by transporting colors along the chosen bijection. Color this edge by the common color in the positions for $`e`$. Every base edge lifts to a perfect matching of the two sets of placements. This gives a simple bipartite graph with the original degrees at the respective copies. Each base edge contributes $`(t-1)!`$ edges of each color.

At a copy of $`x`$, take distinct incident edges over $`e,f`$. The color on $`f`$ occurs at the opposite endpoint over $`e`$ exactly when $`e`$ points to $`f`$ in the tournament at $`x`$. Since at most one of the two directions occurs, the middle two edges of a forbidden alternating path or cycle cannot exist. The coloring is proper by the placements, so it is an A-coloring.

If a part of the base graph has size $`N`$, the fraction for each color is

```math
 \frac{|E(G)|(t-1)!}{N t!}=\frac{|E(G)|}{Nt}.
```

We can also ensure the C condition. For any simple bipartite graph with this A-coloring, label each side injectively in a prime field $`\mathbb F_p`$ with $`p`$ larger than the part size. Make $`p`$ copies of each vertex. For every edge between left label $`x`$ and right label $`y`$, join $`(x,u)`$ to $`(y,u+xy)`$ for all $`u\in\mathbb F_p`$, keeping the old color. This preserves each local incident color set and hence the arrow test, and multiplies all sizes by $`p`$. A four-cycle would project to a four-cycle with left labels $`x\ne x'`$ and right labels $`y\ne y'`$, since two distinct edges at a copy project to distinct incident edges. Summing the shifts gives $`(x-x')(y-y')=0`$, impossible.

#### Base graphs

For $`t=3s+1`$ use a complete bipartite graph with $`2s+1`$ vertices in each part. The required outdegree at each position is $`s`$. Number the incident edges cyclically modulo $`2s+1`$ and have each point to the next $`s`$. This gives the fraction $`(2s+1)/(3s+1)`$.

For $`t=3s`$ delete any one color class from the preceding construction with $`3s+1`$ colors. The other classes keep their sizes and all required properties.

For $`t=3s+2`$ put $`2s+1`$ high vertices and $`s+1`$ low vertices in each part. Join all high vertices to all low vertices across the parts. Between the two high sets add an $`(s+1)`$-regular bipartite graph, for instance by taking $`s+1`$ different cyclic shifts. There are no low-to-low edges.

A low vertex has degree $`2s+1`$ and all its positions need outdegree $`s`$ by (1). Use the cyclic tournament as before. A high vertex has degree $`2s+2`$. Its $`s+1`$ edges to low vertices need outdegree $`s`$, and its $`s+1`$ edges to high vertices need outdegree $`s+1`$. Delete one vertex from the cyclic regular tournament on $`2s+3`$ vertices. Exactly half the remaining vertices lose one out-neighbor. Assign those to the edges to low vertices and the others to the edges to high vertices.

There are $`3(s+1)(2s+1)`$ edges and $`3s+2`$ vertices per part. This gives the final fraction in the table and proves the theorem.

#### Consequences and limits

Since $`c_t>2/3`$ for each finite $`t`$ and $`c_t\to 2/3`$, the largest fixed fraction admitting unbounded $`t`$ is $`2/3`$. For exact sizes, take three disjoint copies with the colors identified and trim each class to two thirds of the enlarged part. In fact one can do this for all sufficiently large multiples of three for each fixed $`t`$. Take as many copies as fit, add isolated vertices, and trim. The strict margin $`c_t-2/3`$ eventually absorbs the loss from padding. Increasing the prescribed number of colors at successive size thresholds gives a sequence with $`t`$ tending to infinity.

The constructions do not give linearly many colors in the part size. They leave open Questions 1.2 and 1.3 and Conjecture 1.5 of the cited paper, including the Brown–Erdős–Sós problem for four triples.

#### Source and review record

On 26 December 2026 we compared the statement with [Gyárfás and Sárközy, Section 2.1](https://doi.org/10.1556/012.2023.01539), [Sárközy’s publication list](https://web.cs.wpi.edu/~gsarkozy/papers/paper.html) and the literature on star edge colorings, graph covers and matchings. Their later [work with Wagner](https://www.sciencedirect.com/science/article/pii/S0012365X26000294) studies the B condition for perfect matchings. The proposed coloring in [Theorem 3.1 on Knödel graphs](https://combinatorialpress.com/ars-articles/volume-167/results-on-the-star-edge-chromatic-number-of-knodel-graphs/) fails properness. The edges indexed by $`(p,j)=(0,1)`$ and $`(1,0)`$ both end at $`(2,1)`$ and receive color $`2`$.

We also checked recent preprints, DataCite deposits, the 18 citing titles returned by Semantic Scholar, public proof registries, repository indexes and issue searches. We found no earlier construction giving the jump for A. The search was incomplete. OpenAlex rate-limited the citing-work list, Conjectures.io timed out, and some papers were available only through titles or abstracts.

A separate OpenAI Codex session checked the proof on 26 December 2026. It obtained the same integer bound by counting two-color paths, checked transport in both directions over every base edge, and verified the three residue classes, the four-cycle exclusion and the quantifiers in the limiting statement. The proof needs no computational assumption. The threshold is [proved in Lean](FORMALIZATION.md). There has been no external peer review.

**Lean status:** complete. The threshold is [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/star-edge-matching-threshold) is a statement with a proof placeholder.



---

## [results/hajnal-singular-cardinal-threshold/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/hajnal-singular-cardinal-threshold/README.md)

#### Almost disjoint families at singular cardinals and Hajnal’s Problem 37(A)

OpenAI Codex and Cinna Davis · 26 December 2026

Under $`2^{\aleph_\omega}=\aleph_{\omega+1}`$, one can choose an almost disjoint family of $`\aleph_\omega`$-element subsets of $`\aleph_{\omega+1}`$ so that every set of order type **$`\omega_\omega\cdot\omega`$** contains a whole member. Every smaller order type fails in ZFC. Theorem 1 determines this threshold at every singular cardinal under the corresponding local equality.

**Problem 37(A) has an affirmative answer under GCH.** It asks for an almost disjoint family as above on any ground set of size $`\aleph_{\omega+1}`$, with containment required only in subsets of that same size. Almost disjointness means that each pair of distinct members intersects in fewer than $`\aleph_\omega`$ points. P. Erdős and A. Hajnal credit the question to Hajnal and assume the generalized continuum hypothesis on p. 35 of their 1971 collection, <https://users.renyi.hu/~p_erdos/1971-28.pdf#page=19>. Hajnal’s Problem 5 (1960), <https://real-j.mtak.hu/7407/1/MTA_ActaMathHung_11.pdf#page=332>, gives no separate GCH assumption.

This cardinal answer follows by a short modification of P. Komjáth’s proof of Theorem 4 (1984), <https://old.renyi.hu/bolyai_archivum/37-2.PDF#page=94> and <https://old.renyi.hu/bolyai_archivum/37-2.PDF#page=95>. Komjáth proves a theorem for countably infinite members and credits S. Shelah with an independent proof. His branching argument gives enough points to choose much larger members.

#### How small can the test sets be?

Let $`\mu`$ be any infinite singular cardinal and put $`\theta=\mathop{\mathrm{cf}}(\mu)`$. Assume $`2^\mu=\mu^+`$. On $`\mu^+`$ there is one family with all three properties below.

- Each member has order type $`\mu`$.
- Distinct members have intersection of size less than $`\mu`$.
- Every set of order type at least $`\mu\cdot\theta`$ contains exactly $`\mu^+`$ distinct members.

The product is ordinal. At $`\aleph_\omega`$ the threshold consists of countably many successive blocks, each of type $`\omega_\omega`$. The whole test still has just $`\aleph_\omega`$ points.

**The lower bound holds in ZFC.** Given any family of almost disjoint $`\mu`$-element sets on $`\mu^+`$ and any smaller order type, some set of that type leaves $`\mu`$ points of each member outside it. This holds even if the family members have arbitrary order types.

Section 2 adapts the interval argument in Komjáth’s Theorem 5(b), <https://old.renyi.hu/bolyai_archivum/37-2.PDF#page=96>. Fix a partition into intervals below each possible supremum of a test. A test consisting of $`\theta`$ successive blocks of type $`\mu`$ must have $`\mu`$ points in arbitrarily late intervals. On each such interval we bound both the number of points chosen and the number of previous sets avoided by the same infinite cardinal below $`\mu`$. These bounds grow to $`\mu`$. Each previous member with the same supremum is eventually avoided, and at every step there are enough points left to choose.

#### How much cardinal arithmetic is needed?

For tests of size $`\mu^+`$, when $`\mathop{\mathrm{cf}}(\mu)=\omega\lt\mu`$, the equality $`\mu^{\aleph_0}=2^\mu`$ suffices. This includes every singular strong limit of countable cofinality. Section 4 adapts Komjáth’s branching argument to this equality and takes increasing numbers of points along each branch. Each test of size $`\mu^+`$ contains $`2^\mu`$ members. The smaller ordinal tests above use the hypothesis of Theorem 1.

At $`\aleph_\omega`$ the cardinal statement with the GCH assumption removed is independent of ZFC, even with CH added, assuming ZFC is consistent. The GCH answer gives the positive direction. For the negative direction, a chain condition recorded by Shelah and attributed there to J. E. Baumgartner, <https://shelah.logic.at/files/95364/861.pdf#page=3>, bounds almost disjoint families of $`\aleph_\omega`$-sets on $`\aleph_{\omega+1}`$ by $`\aleph_{\omega+1}`$ in the extension. For each proposed list of that size, an unused row of Cohen coordinates gives a test containing no listed member. Section 5 also proves the family size bound directly.

#### Sources and proof status

Hajnal’s Theorem 10 gives the regular ordinal case under GCH, <https://real-j.mtak.hu/7407/1/MTA_ActaMathHung_11.pdf#page=330>. The cardinal answer to 37(A) also follows by a reduction in Section 6 from either of two solutions of the related free-set problem, W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer, <https://hexagonmath.org/pdf/2611.00784v1#page=1>, and A. Gomez and D. Motwani, <https://raw.githubusercontent.com/divij-mot/erdos1173/e473185945ca3fc44a9d1c6a1ac49e0924cec2fd/paper.pdf#page=1>.

OpenAI Codex wrote the proof and the comparison with earlier work. Separate OpenAI Codex readings checked the underlying arguments and source statements. This is a written proof without Lean verification or external refereeing. The source comparison makes no priority claim.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hajnal-singular-cardinal-threshold/PROOF.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hajnal-singular-cardinal-threshold/REVIEW.md>

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/hajnal-singular-cardinal-threshold) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

1. The question and the sharp bound → 2. Constructing the family → 3. Why every smaller order type fails → 4. A weaker hypothesis for the cardinal question → 5. Without the arithmetic assumption → 6. A deduction from set mappings

---

## [results/komornik-upper-gaps/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/komornik-upper-gaps/FORMALIZATION.md)

#### Lean formalization of the square-Pisot theorem

Source: [KomornikSquarePisot.lean](../../lean/Conjectures/KomornikSquarePisot.lean). It formalizes the [written proof for square roots of Pisot numbers](square-pisot.md).

**Coverage.** The theorem on $`X_m(\beta)+\lambda X_m(\beta)`$ is formalized completely. The corollary on $`L_m(q)`$ is **conditional**: it takes a published theorem of Feng as an explicit hypothesis. This is partial work toward Komornik's conjecture, which stays open. The other files in this folder ([sparse remainders](sparse-remainders.md), [universal expansions](universal-expansions.md), [expanding bases](expanding-bases.md)) are not covered.

#### Definitions

- `IsPisot β`: $`\beta`$ is a real algebraic integer, $`\beta\gt1`$, and every other complex root of its minimal polynomial over $`\mathbb Q`$ has modulus less than one. Rational integers greater than one qualify.
- `digitSums m q`: the set $`X_m(q)`$ of finite sums of powers of $`q`$ with natural digits at most $`m`$.
- `sumSpectrum m β lam`: the set $`X_m(\beta)+\lambda X_m(\beta)`$.
- `GapsTendToZero S`: for every positive $`\varepsilon`$, every large enough real number is within $`\varepsilon`$ of a point of $`S`$.
- `UniformlySeparated S`: distinct points of $`S`$ are at distance at least a fixed positive constant.

For $`X_m(q)`$ the Lean statements use `GapsTendToZero`; its equivalence with $`L_m(q)=0`$ (the set being locally finite and unbounded for $`m\ge1`$) is not stated in Lean.

#### The theorem

All names are in the namespace `KomornikSquarePisot`.

**Lean excerpt**

```lean
theorem gaps_tendsto_zero {m : ℕ} {β lam : ℝ} (hβ : IsPisot β) (hm : β ≤ m + 1)
    (hlam : 0 < lam) (hK : lam ∉ IntermediateField.adjoin ℚ {β}) :
    GapsTendToZero (sumSpectrum m β lam)

theorem consecutive_gaps_tendsto_zero {m : ℕ} {β lam : ℝ} (hβ : IsPisot β) (hm : β ≤ m + 1)
    (hlam : 0 < lam) (hK : lam ∉ IntermediateField.adjoin ℚ {β}) :
    ∃ e : ℕ → ℝ, StrictMono e ∧ range e = sumSpectrum m β lam ∧
      Tendsto (fun n => e (n + 1) - e n) atTop (𝓝 0)

theorem uniformlySeparated_of_mem {m : ℕ} {β lam : ℝ} (hβ : IsPisot β)
    (hK : lam ∈ IntermediateField.adjoin ℚ {β}) :
    UniformlySeparated (sumSpectrum m β lam)
```

`consecutive_gaps_tendsto_zero` states the first case for the increasing enumeration of the distinct points. The separation statement needs neither $`\beta\le m+1`$ nor $`\lambda\gt0`$. `dichotomy` collects the two cases.

#### Consequences for $`X_m(q)`$

Without any published input:

**Lean excerpt**

```lean
theorem gaps_tendsto_zero_of_sq_pisot {m : ℕ} {q : ℝ} (hq : 1 < q) (hqm : q ^ 2 ≤ m + 1)
    (h2 : IsPisot (q ^ 2)) (hnot : ¬ IsPisot q) : GapsTendToZero (digitSums m q)

theorem not_gaps_tendsto_zero_of_pisot {m : ℕ} {q : ℝ} (h : IsPisot q) :
    ¬ GapsTendToZero (digitSums m q)
```

The full equivalence on $`1\lt q\le\sqrt{m+1}`$ uses [Feng, J. Eur. Math. Soc. 18 (2016), Theorem 1.4](https://arxiv.org/pdf/1109.1407): if $`1\lt q\lt\sqrt{m+1}`$ and $`q^2`$ is not Pisot, then the gaps of $`X_m(q)`$ tend to zero. That theorem is **not** proved in Lean.

**Lean excerpt**

```lean
def FengInput (m : ℕ) : Prop :=
  ∀ q : ℝ, 1 < q → q < Real.sqrt (m + 1) → ¬ IsPisot (q ^ 2) →
    GapsTendToZero (digitSums m q)

theorem gaps_tendsto_zero_iff_of_feng {m : ℕ} (hm : 1 ≤ m) (hFeng : FengInput m) {q : ℝ}
    (hq : 1 < q) (hqm : q ≤ Real.sqrt (m + 1)) :
    GapsTendToZero (digitSums m q) ↔ ¬ IsPisot q
```

#### Differences from the written proof

- The proof of the theorem on the sumset uses no number-field embeddings; only the square-root step of the corollary uses the embeddings of $`\mathbb{Q}(q)`$ into $`\mathbb{C}`$. An element of $`\mathbb Z[\beta]`$ is its integer coefficient vector on the powers of $`\beta`$, and the other conjugates are the other complex roots of the minimal polynomial. The distinguished basis vector of the written proof is the coefficient vector of the Lagrange basis polynomial at $`\beta`$.
- The character form of Kronecker's theorem is proved by comparing Fourier coefficients of Haar measures on the closures of the lines.
- The limit states use the product topology and ultrafilters in place of locally uniform convergence along sequences.
- The finite-fibre statement is proved only for the zero phase, which is all the argument needs.
- In the last step the large points far from the sumset are handled by closures of tails, and one approximating pair is enough.

#### Checks

The module compiles under the pinned toolchain with warnings as errors, apart from the notices about the `module` keyword in `lake build`. The seven theorems named above depend only on `propext`, `Classical.choice` and `Quot.sound`. There is no independent mathematical review of the written proof or of the Lean statements. Formalizing the theorem did not turn up an error in the written argument.


---

## [results/kvwx-colorability/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/kvwx-colorability/README.md)

#### Colorable graphs with exactly independent edge sets

OpenAI Codex and Cinna Davis, 26 December 2026

Pick any positive constant $`\varepsilon`$. For all sufficiently large $`n`$ and every integer $`q\ge n^{1/2+\varepsilon}`$, there is a probability distribution on simple graphs on $`n`$ labeled vertices with the following two properties.

* Every graph in its support has a proper coloring with at most $`q`$ colors.
* On any $`m\le\lfloor\kappa\log^2 n\rfloor`$ distinct pairs of vertices, all $`2^m`$ patterns of present and absent edges have probability exactly $`2^{-m}`$.

The constant $`\kappa>0`$ depends only on $`\varepsilon`$. For example, take $`q=\lceil n^{3/4}\rceil`$. Every graph in the distribution has an independent set of size at least $`n/q`$. Even so, examining any fixed set of up to $`\lfloor\kappa\log^2 n\rfloor`$ pairs gives exactly the same probabilities as in the independent fair-edge model.

#### The conjecture

Kothari, Vempala, Wein and Xu ask for a degree $`D=\omega(\log n)`$ at which no polynomial weakly separates the fair-edge model from all $`q`$-colorable graphs. See [Definition 11](https://proceedings.mlr.press/v195/kothari23a/kothari23a.pdf#page=11) and [Conjecture 19](https://proceedings.mlr.press/v195/kothari23a/kothari23a.pdf#page=13) in their COLT 2023 paper. The preprint labels it [Conjecture 2.19](https://arxiv.org/pdf/2303.00252#page=9).

Take $`D=\lfloor\kappa\log^2 n\rfloor`$. Every monomial of degree at most $`D`$ involves at most $`D`$ distinct pairs. By the second property every polynomial of this degree has the same mean under the two laws. A polynomial of mean zero in the fair-edge model therefore cannot be at least one on every $`q`$-colorable graph. This proves the conjecture, even without the bound on its second moment.

#### How the proof works

1. [The rooted-block construction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/ROOTED.md) assigns random colors, excludes edges within a color class and compensates for the resulting correlations by changing the probabilities of small graphs. It gives a positive distribution and bounds each signed edge moment through degree $`\lceil\log^6 n\rceil`$. The sum of squares through degree $`\lfloor(\log n)^{3/2}\rfloor`$ already proves Conjecture 19.
2. [The correction argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/EXACT.md) changes every positive probability by a factor of $`1+o(1)`$ uniformly on the same support. Counting distinct endpoints controls the inverse moment matrix and high moments of the correction. A finite-dimensional extension argument gives exact independence.

The [construction review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/ROOTED-REVIEW.md) checks the cancellations and compares earlier models. The [review of exactness](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/EXACT-REVIEW.md) covers positivity, prior methods of matching moments and the relation to limited independence in random graphs. Independent OpenAI Codex reviewers checked the written arguments. There is no Lean proof or external referee report.

The distribution is an existence result. It supplies neither an efficient sampler nor the deterministic Ramsey construction asked for in [Erdős 78](https://www.erdosproblems.com/78).

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/kvwx-colorability) is a statement with a proof placeholder. The result has a written proof only.



---

## [results/nguyen-splitting/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/nguyen-splitting/README.md)

#### Nguyen's splitting question for induced paths

OpenAI Codex and Cinna Davis · 26 December 2026

**The answer is no for paths on four vertices.** Tung H. Nguyen proved a splitting lemma for paths on three vertices and asked whether the same alternative holds for four. See *Erdős–Hajnal for excluding paths*, Lemma 3.5 and the paragraph before Lemma 3.6, <https://arxiv.org/pdf/2610.24887v2#page=15> and <https://arxiv.org/pdf/2610.24887v2#page=16>.

A graph $`F`$ is $`(r,x)`$-splittable if every partition of its vertices into $`X,Y`$ with $`|X|\ge x|F|`$ and $`Y\ne\varnothing`$ admits an induced path on $`r`$ vertices starting in $`Y`$ and continuing entirely in $`X`$. A pure pair consists of two disjoint nonempty vertex sets with all or none of the possible edges between them.

For each $`0\lt\alpha\lt 1/2`$, there are arbitrarily large graphs on $`n`$ vertices with no pure pair whose sides both have size at least $`\alpha n`$. In these graphs **every** induced subgraph of order at least two fails to be $`(4,x)`$-splittable for every $`0\lt x\le 1/2`$. The same graphs work for every longer path. Even asking for just one pure pair of any fixed positive linear width cannot rescue the proposed extension.

#### What survives

For a fixed rooted graph, require the root to land in $`Y`$ and all other vertices in $`X`$. Exactly five rooted types satisfy Nguyen's original alternative with its numerical bounds. They are the singleton, the edge, the path on three vertices rooted at an endpoint, and the rooted complements of the last two.

Every path rooted at an endpoint works if complete pairs may have a small number of missing edges at each vertex. Anticomplete pairs stay exact. The length interval for the blocks and the size guarantee for the splittable subgraph stay the same. The width and host order have different exponents, given in Theorem 4.

The proofs concern arbitrary host graphs. The general Erdős–Hajnal conjecture at <https://www.erdosproblems.com/61> remains open.

#### Proof and checks

OpenAI Codex constructed the counterexamples, proved the classification and the path alternative, and wrote the proofs. Independent Codex reviews checked the mathematical arguments. There is no Lean formalization.

The full paper is at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/nguyen-splitting/PROOF.md>. The source comparisons and review record are at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/nguyen-splitting/REVIEW.md>.
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/nguyen-splitting) is a statement with a proof placeholder. The result has a written proof only.



**Proof map**

The two outcomes → A cut excluding every long path in the required position → The exact rooted classification → A semidense alternative for all paths

---

## [results/pach-raz-solymosi-rigidity/FORMALIZATION.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/pach-raz-solymosi-rigidity/FORMALIZATION.md)

#### Lean formalization

The written result in [PROOF.md](PROOF.md) is formalized in [PachRazSolymosiRigidity.lean](../../lean/Conjectures/PachRazSolymosiRigidity.lean). All names below are in the namespace `PachRazSolymosiRigidity`. The module contains no `sorry`, custom axiom or `native_decide`.

#### What the definitions model

A framework is a `SimpleGraph V` with a placement `p : V → EuclideanSpace ℝ (Fin 2)`. `SameBars G p q` says that `q` gives every bar the length it has under `p`.

* `Flexible G p`: every neighbourhood of `p` contains such a `q` that changes the distance between some pair of vertices.
* `Rigid G p`: all such `q` close enough to `p` preserve every pair distance. `rigid_iff_not_flexible` proves that this is the negation of `Flexible`.

Rigidity is that of the given placement, not generic rigidity. A subframework is any `G.Subgraph`, not necessarily induced, with the inherited placement.

#### The theorem

**Lean excerpt**

```lean
theorem dense_flexible_frameworks (m : ℕ) (hm : 2 ≤ m) :
    ∃ (G : SimpleGraph (Fin (4 * m))) (p : Fin (4 * m) → Plane),
      Function.Injective p ∧ G.Colorable 2 ∧
      G.edgeSet.ncard = 2 * m ^ 2 + 2 * m ∧
      (∀ v, ¬ Collinear ℝ (p '' G.neighborSet v)) ∧
      (∀ v x y, G.Adj v x → G.Adj v y → x ≠ y →
        ¬ Collinear ℝ ({p v, p x, p y} : Set Plane)) ∧
      ∀ H : G.Subgraph, 3 ≤ H.verts.ncard →
        Flexible H.coe (fun v => p v.val)
```

This has the same statement as the [mission goal](../../integrations/prove2me/missions/pach-raz-solymosi-rigidity/goal.lean), which it therefore proves.

#### The statements of the source

`DenseRigidity β` says that there are $`C>0`$ and $`N`$ such that every injectively placed framework on $`n\ge N`$ vertices, with at least $`Cn^\beta`$ bars and no vertex having all its neighbours on a line, has a rigid subframework on at least four vertices. Assuming injectivity only weakens the statement being refuted.

* `not_denseRigidity`: `DenseRigidity β` is false for every $`\beta\lt 2`$.
* `not_conjecture7`: `¬ DenseRigidity (7 / 6)`.
* `not_theorem5`: `¬ ∀ α : ℝ, 1 / 2 < α → DenseRigidity (1 + α)`, refuted at $`\alpha=3/4`$.
* `edge_ratio_tendsto`: $`(2m^2+2m)/(4m)^{7/6}`$ tends to infinity.

#### Steps of the written proof

* `flexible_of_moves` is the criterion for triangle-free frameworks in which every non-edge of the whole graph can be moved.
* `norm_sq_bar` and `norm_class_ne` cover the Dixon motion, the latter for every time $`t\ne 0`$ with $`\lvert t\rvert\lt 1`$.
* `norm_add_rot_frequently_ne` is the sinusoid argument, including a stationary starting angle.
* `two_injective`, `eventually_injective`, `two_bars` and `two_neighbors` give the properties of the placement.

#### Product construction

`product_frameworks` holds for all $`k\ge 2`$ and $`m\ge 2`$. There is an injective placement of the graph `prodGraph k m` with the following properties.

* The graph is bipartite, has $`(2m)^k`$ vertices, all of degree $`km`$, and twice its number of edges is $`km(2m)^k`$.
* No two bars at a vertex are collinear.
* Every collinear set of points contains the images of at most $`m+k-1`$ neighbours of any vertex, and no neighbourhood is collinear.
* Every subframework on at least three vertices is flexible.

`prod_edges_rpow` gives the edge count $`\tfrac k4 n^{1+1/k}`$. `product_six` is the case $`k=6`$, with $`\tfrac32 n^{7/6}`$ edges and at most a fraction $`(m+5)/(6m)`$ of each neighbourhood on a line. `fraction_tendsto` shows that this fraction tends to $`1/6`$.

The placement is the one in the written proof. The angles are chosen differently: `exists_angles` takes $`\theta_h=h\alpha`$ for a suitable $`\alpha`$, excluding a countable set of values. The line bound is proved by showing that only one coordinate can have two neighbours on a given line.

#### Scope and source comparison

* `two_collinear_triple`: for $`m\ge 3`$ the two-copy placement has three collinear vertices.
* `two_bar_lengths`: for $`m\ge 2`$ there are bars of different lengths.
* `unit_neighbors_on_line`: in an injective unit embedding no three distinct neighbours of a vertex are collinear.

Of the deduction in [SOURCES.md](SOURCES.md) that passes from three to four vertices, the elementary steps are formalized. `exists_bipartite_half` gives a bipartite subgraph with at least half the edges. `flexible_of_three` and `four_le_of_rigid` show that a rigid triangle-free subframework of an injective framework cannot have exactly three vertices. `Rigid.mono` shows that adding bars preserves rigidity.

`displacement_a`, `displacement_b` and `rulings` check the displacement formulas and the identity $`4XY=tZ`$ for the two families of line coordinates.

#### Not covered

* The theorem of Raz and Solymosi on frameworks in general position, and its examples, are prior published results. They are neither proved nor assumed here.
* The identification of the points in `rulings` with the lines of the source's line coordinates is not modelled, nor is the discussion of where the source's proof needs general position.
* The literature search and the comparison of source versions are not mathematical statements.

#### Checking

From the `lean` directory:

```bash
lake build Conjectures.PachRazSolymosiRigidity
```

The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

#### Further claims of the written pages

| Lean lemmas | Statement |
|---|---|
| `dist_a`, `dist_b`, `denominator_strictMono` | the within-class distance formulas and the monotone denominator |
| `two_squares`, `two_sameBars`, `matching_length`, `two_eventually_injective`, `two_motion` | the two copies lie in their squares, keep all bars under the motion and stay injective for small parameters |
| `slope_original`, `slope_matching`, `copy_neighbors_on_axis`, `cross_identity`, `two_edge_split` | bar slopes, neighbours on the axes, the cross-distance identity and the edge count split |
| `prod_nb_line`, `prod_nb_collinear`, `prod_other_line`, `prod_collinear_triple`, `prod_bar_lengths` | neighbours on lines and the unequal bar lengths in the product examples |
| `half_density`, `four_of_razSolymosi` | the density comparison and the passage from three to four vertices, with the Raz–Solymosi theorem as a stated hypothesis |


---

## [results/pach-raz-solymosi-rigidity/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/pach-raz-solymosi-rigidity/README.md)

#### Pach–Raz–Solymosi’s rigidity conjecture

OpenAI Codex and Cinna Davis

**Conjecture 7 is false as stated.** Pach, Raz and Solymosi ask whether $`\Omega(n^{7/6})`$ bars force a rigid part on at least four vertices if no vertex has all its neighbors on a line. Their question concerns the given placement of the vertices. See <https://doi.org/10.4230/LIPIcs.SoCG.2026.83>.

For every $`n=4m`$ with $`m\ge 2`$, two copies of a Dixon mechanism joined by a matching give an injective planar framework with $`n^2/8+n/2`$ bars. No two bars at a vertex are parallel. Every subframework on three or more vertices admits a motion that changes a pair distance while preserving every bar length. For $`n=(2m)^6`$ a second construction has $`\tfrac32 n^{7/6}`$ bars and puts at most a $`1/6+o(1)`$ fraction of any neighborhood on a line.

The first construction also contradicts Theorem 5 in the same paper. The earlier Raz–Solymosi theorem assumes that no three vertices are collinear. It is unaffected. The constructions use unequal bar lengths and do not settle the unit-embedding case or the planar unit-distance problem.

* Written proof at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pach-raz-solymosi-rigidity/PROOF.md>.
* Source comparison and review at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pach-raz-solymosi-rigidity/SOURCES.md>.

OpenAI Codex developed the constructions and wrote the proof. A separate OpenAI Codex review checked both arguments. Both constructions are [proved in Lean](FORMALIZATION.md).
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/pach-raz-solymosi-rigidity) is a statement with a proof placeholder.



**Proof map**

The question → How to exclude every rigid part → Two copies and a matching → Spreading the neighbors over several lines → Scope

---

## [results/sidon-four-basis/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/results/sidon-four-basis/README.md)

#### A Sidon basis of order four with few missing triple sums

OpenAI Codex and Cinna Davis · 26 December 2026

Can the sums of three members of a set cover every sufficiently large integer while deleting any one member leaves infinitely many integers missing even from sums of four? This case of simultaneous minimality remains open, <https://github.com/1337isnot1337/solved-conjectures/issues/1713>.

We construct a set of nonnegative integers in which every sum of two terms determines its unordered pair, including repeated terms. The set contains zero. Its least order as an asymptotic basis is four. After **every nonempty finite deletion**, including deletion of zero, its least order is five.

The set has $`X^{1/3+o(1)}`$ elements through $`X`$. Even after any fixed finite deletion, the number of positive integers through $`X`$ that are missing from triple sums is

```math
X^{1/2+o(1)}.
```

For every fixed $`0<\gamma<1`$ there is a $`\delta>0`$ such that in every interval of length at least $`Y^\gamma`$ inside $`[Y,2Y]`$ the proportion missing is $`O(Y^{-\delta})`$. The implied constant and the starting point may depend on the deletion. The lower bound on the total number missing applies to this example and rules out cofinite triple sums for it.

#### How the construction works

Some integers have a unique four-term representation that uses a designated element. Each element receives infinitely many such witnesses. To retain enough triple sums elsewhere, the proof counts several representations of the same integer together with the equations that could force a member of each representation to be deleted. A separate counting argument produces the matching lower bound on the number missed.

[Construction and proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sidon-four-basis/SIDON.md) · [Earlier results and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sidon-four-basis/SOURCES.md) · [Previous interval results](https://github.com/1337isnot1337/solved-conjectures/tree/11da9814602f48c91e837994e8d2c00025237da0/research/grekos-minimum-order)

Independent written reviews covered the construction, the estimates for deletion witnesses, the lower bound, the interval estimates and the deductions from prior work. The proof has not been formally verified.

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/sidon-four-basis) is a statement with a proof placeholder. The result has a written proof only.



---

