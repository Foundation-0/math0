# Comparator: Eight mathematical proofs

All eight declarations in the six selected metadata files have affirmative answers. The finite input for 35 is in the supplied source. The 21-move result uses the separate, included numeric certificate. The proofs below include the implication from finite data to a single globally legal policy. For the trees and the matrix lemma the arguments are symbolic. 

The rational and integer experiments check their steps on concrete cases.

| Source under `refs/ComparatorChallenges/` | Result | Decisive check |
|---|---|---|
| `SnakyCertificate.lean` | All conjuncts | 616 rows including bases |
| `SnakyConditional.lean` | 35 claims from empty | One additional fork, including reversed order |
| `SnakyTwentyOne.lean` | 21 claims from empty | Card 727 has empty required set |
| `ThreeStateTreeClauses.lean` | Both limits positive | Second moment bound and multiset degradation |
| `ThreeStateSupercritical.lean` | Both limits positive | Same proof with the other posterior convention |
| `HadamardCubeFiber.lean` | Exact cancellation | Two row moments and a linear filter |

All Lean 4 blueprints have status `uncompiled_source`. No kernel or compilation result is claimed. The verbatim blocks below end at the respective `:= by`. Each next source line is the challenge placeholder. The checker pins the six source files, reads all six JSON theorem lists and compares the quotes to the indicated lines.

## 1. Snaky declarations

`SnakyCertificate.lean:1387-1393`

```lean
theorem certificate_correct:
 TableValid ∧ placementCount = 1837 ∧
 Output 557 (-1, 0) 118 19 {p | p.1 ≤ -3 ∧ p.2 ≤ -2} ∧
 Output 595 (-1, 0) 222 27 {p | p.1 = -2 ∧ p.2 ≤ -2} ∧
 Output 603 (-1, 0) 275 27 {p | p.1 ≤ -3 ∧ p.2 = 0} ∧
 Output 615 (1, 0) 686 34 {(1, -1)} ∧
 AllRows:= by
```

`SnakyConditional.lean:44-53`

```lean
theorem snaky_winning_strategy_with_legal_states:
 ∃ σ: Policy Cell,
 (∀ r M B, σ r M B ∉ M ∧ σ r M B ∉ B) ∧
 ∀ β: ℕ → Cell, LegalRepliesBeforeFinal σ 35 β ∅ ∅ →
 HasSnaky (playState σ 35 β ∅ ∅ 35).1 ∧
 (playState σ 35 β ∅ ∅ 35).1.card = 35 ∧
 Disjoint (playState σ 35 β ∅ ∅ 35).1 (playState σ 35 β ∅ ∅ 34).2 ∧
 ∀ k, k < 35 →
 Disjoint (playState σ 35 β ∅ ∅ k).1 (playState σ 35 β ∅ ∅ k).2 ∧
 (playState σ 35 β ∅ ∅ k).2.card = k:= by
```

`SnakyTwentyOne.lean:45-54`

```lean
theorem snaky_winning_strategy_21_with_legal_states:
 ∃ σ: Policy Cell,
 (∀ r M B, σ r M B ∉ M ∧ σ r M B ∉ B) ∧
 ∀ β: ℕ → Cell, LegalRepliesBeforeFinal σ 21 β ∅ ∅ →
 HasSnaky (playState σ 21 β ∅ ∅ 21).1 ∧
 (playState σ 21 β ∅ ∅ 21).1.card = 21 ∧
 Disjoint (playState σ 21 β ∅ ∅ 21).1 (playState σ 21 β ∅ ∅ 20).2 ∧
 ∀ k, k < 21 →
 Disjoint (playState σ 21 β ∅ ∅ k).1 (playState σ 21 β ∅ ∅ k).2 ∧
 (playState σ 21 β ∅ ∅ k).2.card = k:= by
```

The second declaration really starts from two empty sets. The predicates in the two game namespaces agree on all relevant operations by direct substitution (`SnakyConditional.lean:5-39` and `SnakyTwentyOne.lean:7-39`). The section variable `[Infinite α]` on line 24 of the 21-move file is unused by the displayed recursion. The integer plane is infinite in any case.

### 1.1 A local certificate rule and its full game semantics

Use \(S=((0,0),(1,0),(2,0),(3,0),(3,1),(4,1))\), viewed as a set when taking images. The eight allowed linear parts in **Lean order** are

\[
(x,y),(y,x),(x,-y),(-y,x),(-x,y),(y,-x),(-x,-y),(-y,-x).
\]

They are exactly the signed coordinate permutations. Each is bijective and composition stays in the list by multiplying the signs and composing the permutations. Thus affine placements \(g(z)=Rz+t\) are closed under composition, map copies of \(S\) to allowed copies, and preserve unions, nonempty intersections and set difference under image.

A card records a required set \(A\), envelope \(H\), height \(h\), and designated claim \(p\in H\setminus A\). It applies on Maker's turn when \(A\subseteq M\) and \(B\cap H=\varnothing\). All cards satisfy \(A\subseteq H\). A base chooses one point of a placed copy as \(p\), takes that copy as \(H\), and uses \(A=H\setminus\{p\}, h=1\). Thus if the copy is unfinished, the free point \(p\) finishes it.

For a nonempty list of placed child cards and a pivot \(p\), form

\[
 H=\{p\}\cup\bigcup_i H_i,\qquad
 A=\left(\bigcup_i A_i\ \cup\ \bigcap_i H_i\right)\setminus\{p\},
 \qquad h=1+\max_i h_i. \tag{1}
\]

All invariants follow directly, using nonemptiness to put the intersection inside the union. After claiming \(p\), or any fresh point if \(p\) was already owned, Maker has \(A\cup\{p\}\). This contains **every** \(A_i\) and the entire common intersection. A legal reply therefore misses at least one \(H_i\). Old Breaker points miss that envelope since it is contained in \(H\). 

That child applies at the next turn and has height at most \(h-1\). This argument works verbatim after any placement.

For explicit finite replay the local reply partition has a singleton for every cell in \(H\setminus(A\cup\{p\})\) and one class for the whole exterior. Every exterior reply misses every child. Extra Maker stones or already used Breaker stones can only remove legal possibilities from this partition. The checker evaluates this partition at every fork, including inline forks. 

Each local partition has exactly \(|H|-|A|\) classes.

A second valid operation replaces the pivot \(p\) by \(q\in A\) and replaces \(A\) by \((A\setminus\{q\})\cup\{p\}\), leaving \(H,h\) and children unchanged. For an internal card the proof used only \(A\cup\{p\}\) after the claim, which is unchanged. We use this operation once.

**A single function of the state.** Fix a finite deck of bases and forks containing every constituent card before placement, including any inline and extra cards. For any remaining count \(r\) and arbitrary finite \(M,B\), use the first free point \((n,0)\), \(n\ge0\), as a fallback. It exists among \(0\le n\le |M\cup B|\). On a won state use the fallback. 

Otherwise scan a fixed ordering of the deck for a placed card that applies and has \(h\le r\). Use its pivot if fresh and the fallback otherwise. Use the fallback also if no such card exists. This defines a legal `Policy Cell` even at \(r=0\) and even for inconsistent input sets.

The scan can be made finite. For nonempty \(A\), fix its lexicographically least point, try all eight orientations and map that point onto each element of \(M\) in order. This lists every possible placement satisfying the prerequisite. For empty \(A\), identity orientation and shifts \((j,0)\) for \(0\le j\le |B||H|\) suffice. A pair of an envelope point and a blocker forbids at most one such shift. 

Thus a usable card is found whenever any exists. The policy need not remember which child justified the previous move.

Fix any legal reply sequence as in the statement. At \(k<N\) with \(r=N-k\), maintain that Maker has won or a card of height at most \(r\) applies. A root with \(A=\varnothing,h\le N\) starts the induction. A win persists under insertion. A chosen base wins immediately. For a chosen fork \(r\ge2\), hence \(k+1<N\), so the reply is constrained and the preceding argument supplies the invariant at \(k+1\). 

At \(r=1\) only a base can still be needed. Thus after \(N\) Maker claims `HasSnaky` holds.

Independently, induction from the empty sets gives disjointness and both cardinalities \(k\) at each \(k<N\). Maker inserts a fresh point, then for \(k+1<N\) Breaker inserts a fresh point outside the enlarged Maker set. At \(k=N-1\) the fresh Maker insertion alone gives size \(N\) and disjointness from \(B_{N-1}\). The last simultaneous Breaker insertion has no effect on \(M_N\). 

Legal sequences exist by choosing fresh replies recursively and extending arbitrarily. In particular \(\beta(N-1)\) can equal the final Maker claim, refuting the stronger disjointness with \(B_N\). The checker plays both horizons with this collision. No claim of minimality is needed.

### 1.2 The exact 35-move table

Use `SnakyCertificate.lean:11-51` for geometry, `:53-1271` for the entries, `:1273-1337` for chunks and lookup, and `:1339-1385` for validity, counts and recurrence. For base \(i<6\) shift \(S\) by \(-S_i\), erase the origin from the required set only, and set height one.

The following is a finite proof by exhaustive evaluation. The accompanying `parse35`, `run35` and `check35` implement these loops. The data are the given Lean literals. All intervals here include both ends.

1. Read each declaration at line \(53+2(i-6)\) for \(6\le i\le615\), retaining the declared index and every four-tuple in list order. Expand each of the 31 chunk literals by its references. Flatten the concatenation at line 1335 from left to right. Associativity justifies discarding its parentheses. This gives 30 chunks of 20 entries and a final 10.
2. 

For each flat position \(k=0,\ldots,609\) check index \(i=k+6\), positive term count, \(0\le j<i\), \(0\le r<8\), \(0\le u,v<10\) for each term \((j,r,u,v)\). Increment the count by list length, retaining repeated references. Each term sends both sets of row \(j\) through \(z\mapsto R_r z+(u-4,v-4)\), preserving height. Apply (1) with \(p=(0,0)\) to the list of results.
3. 

Check the four `AllRows` tests on indices 0 through 615. Check equality of each output required set, the size of its envelope, the height, and that the number of envelope points satisfying the stated omitted predicate is zero.

Step 2 has no bad indices, empty lists, forward references or out-of-range digits. A count by list length gives

| Arity | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Entries | 1 | 338 | 96 | 92 | 44 | 19 | 9 | 4 | 2 | 2 | 0 | 2 | 1 |

The row sum is 610, the arity-weighted sum 1837. Strong induction gives equality with `rowAt` because at each internal call the index test succeeds, lookup at \(i-6\) returns that entry, and each recursive child equals the stored earlier result. Neither default branch contributes. A fold over the nonempty family in `commonH` is exactly the intersection used in (1), including the singleton case. 

For example row 6 contains the single shift \((-4,-1)\) of base 0. Its height is 2 and its required points are the four cells \((x,-1)\), \(-4\le x\le-1\), and \((-1,0)\). Dropping the intersection loses \((-4,-1)\). Rotating this term by code 1 changes the result, a self-reference fails descent, and the checker rejects raw rotation 8 as noncanonical. Lean numerals at type `Fin 8` can reduce modulo 8. 

All actual inputs are already in range.

The total \((\sum |A|,\sum |H|,\sum h)\) including bases is \((2869,29578,6438)\). All 616 rows pass the subset and origin tests and the maximum height is 34. There are \(29578-2869-6=26703\) local reply classes on the nonbase rows.

| Row | Sole required cell | Envelope size | \(h\) | Forbidden hits | Cells actually in \(H\) on strengthening the exclusion |
|---|---|---:|---:|---:|---|
| 557 | \((-1,0)\) | 118 | 19 | 0 | \((-2,-2),(-3,-1)\) |
| 595 | \((-1,0)\) | 222 | 27 | 0 | \((-2,-1)\) |
| 603 | \((-1,0)\) | 275 | 27 | 0 | \((-2,0)\) |
| 615 | \((1,0)\) | 686 | 34 | 0 | \((0,-1)\) |

Testing each finite envelope suffices even for infinite omitted sets. These calculations discharge every conjunct of `certificate_correct`. All four templates have legal instantiations with \(M=A,B=\varnothing\).

**Opening for 35.** Adjoin a fork at the origin. For each of the four rows and every orientation use the placement sending the unique prerequisite to the origin. The common envelopes of the first 8, 16, 24 and 32 placements have sizes \(57,25,9,5\) respectively. The last intersection is exactly
\(\{(0,0)\}\cup\{(\pm1,\pm1)\}\) with independent signs. 

Thus using just these placements leaves four genuine first-reply obstructions. To see containment directly, put the first blocker, by symmetry, at \((-u,-v)\) with \(u\ge v\ge0,u>0\). For \(u,v\ge2\), row 557 shifted right one omits it. For \(u\ge2,v=1\), interchange the coordinates to use 595 shifted right one. For \(u\ge2,v=0\), use 603 shifted right one. 

At distance one along an axis, use 615 shifted left one and rotate its missing point \((0,-1)\) appropriately.

Add the eight unshifted orientations of row 615 with prerequisite and pivot interchanged. Each now requires only the origin, and their missing points include every diagonal neighbor since the unshifted row misses \((1,-1)\). The intersection of all 40 envelopes is exactly the origin. Formula (1) now has empty required set and height 35. This proves the 35-move theorem independently of the shorter construction.

### 1.3 The independent 21-move data

`snaky21.txt` is the unchanged numeric file [openai/math, route21 certificate](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Snaky-in-21-Maker-moves-September-25-2026/verification/supporting/route21/certificate.txt). The upstream license is included as `LICENSE.openai-math`. Its input SHA-256 is `3fa12d36a6d4dbb185e3f2808c8dfde13d85ee309afbca030d6ad17ae9fe3d04`. 

Only the numeric data and their [encoding](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Snaky-in-21-Maker-moves-September-25-2026/build/certificate-proof.tex) are needed. The verification below does not invoke an upstream verifier or assume a published strategy theorem.

Use unshifted bases \(H_i=S,\ A_i=S\setminus\{S_i\},\ p_i=S_i\). Evaluate the file by this terminating algorithm, implemented in `run21` and `check21`.

1. On each line read the next decimal index starting at 6 and a two-character pivot. Coordinates are separate digits in `0123456789ABCDEFG` with values 0 through 16. Begin a stack with the pivot and an empty list.
2. A decimal reference \(j\) must be strictly smaller than the line index. Append card \(j\) to the current list, placed as specified by the optional suffix `:sUV`, otherwise unchanged. 

Translate by the point `UV` **after** the linear part with Lean code \((0,1,4,5,2,3,6,7)_s\), indexed from zero. Equivalently negate input coordinates for bits 2 and 4 respectively, then swap for bit 1. No subtraction of 4 occurs.
3. An opening parenthesis and pivot push a new frame. A closing parenthesis completes the top frame by (1) and appends it to the preceding list in the same coordinates. 

At end of line require exactly one frame, complete it by (1), and store the card at this line's index. Require nonempty lists at every completion. All placed sets and heights use exact signed integers.

Induction on line number and then on expression structure proves validity of every reconstructed card by Section 1.1. All 722 lines parse and pass strict descent. The 898 nested forks give 1620 forks in all, with 4987 child edges including edges to inline nodes. Checking the local rule gives 37042 reply classes. The 728 numbered cards including bases have totals \((3256,20921,5050)\) in the same order as above. 

Card 6 requires the five cells \((0,y)\), \(0\le y\le4\), has the three additional envelope cells \((1,y)\), \(3\le y\le5\), and height 2. Card 727 has pivot \((8,8)\), **empty** required set, 251 envelope cells all in \([0,16]^2\), and height 21. Therefore Section 1.1 applies with \(N=21\).

For negative controls, deleting `648:043` from line 727 leaves required cells \((5,11),(6,10)\), and changing its pivot to `87` leaves \((8,8)\). Applying the Lean codes without the permutation gives 8274 required points. The parser also rejects a self-reference on line 6, rotation 8 and an unmatched parenthesis. These are semantic and syntax checks run on mutated data after reading the original. 

The hashes alone play no role in the implication from the cards to the strategy.

For reproducibility each verifier serializes numbered rows including bases in order, one LF-terminated line containing decimal index, height, lexicographically sorted required list and sorted envelope list, separated by single spaces, using ordinary Python tuple/list display. The SHA-256 digests are

| Table | Digest |
|---|---|
| 35 | `a3fbd4d4ac58b69a377ea458d579f0b79fd157d5dd06806ee7042fea6169a8a2` |
| 21 | `1d7a93f8cc222b5b8d3a5200cd13563c4f2d1bb4762486c5669a67f22bbeed94` |

### Lean 4 blueprint: `uncompiled_source`

For `certificate_correct` generate literal `RowData` constants for a cache. Prove a lookup equation per table entry by reducing the actual chunk concatenations. Prove each local equality to a fork of placed cache literals using finite-list membership computations and extensionality, splitting the equalities into small kernel reductions. 

Then `Nat.strong_induction_on` with `rowAt.eq_def` and the child inequalities identifies all cache rows with the recursive function, avoiding exponential unfolding. Prove table validity and row invariants on bounded indices by blocks of finite cases and add the checked arities. Use `Set.disjoint_left`, finset membership and integer comparisons for the exclusions.

For the two games represent a validated fork by its pivot and a nonempty list of earlier placed cards. Flatten the second table's inline forks in postorder, checking each local equation as above. Prove commutation of image with (1) by injectivity and membership. Establish a predicate on \(r,M,B\) expressing a made copy or an applicable placed card of height at most \(r\). 

Obtain a legal step preserving the predicate under every fresh reply when \(r>1\), and completing when \(r=1\). Use `Classical.choose` on the step property at each state with a fresh fallback, or the explicit scan. Prove the invariant by induction on `playState` with `Nat.sub_succ` and the strict final-reply guard. A separate insertion induction uses `Finset.card_insert_of_notMem` and `Finset.disjoint_left`. 

Instantiate the two definitions in their respective namespaces.

## 2. Three-state reconstruction

`ThreeStateTreeClauses.lean:92-93`

```lean
theorem regular_reconstructs_above_KS (b: ℕ) (lam: ℝ) (hlam: Admissible lam)
 (hKS: 1 < (b:ℝ)*lam^2): Reconstructs lam hlam (PMF.pure b):= by
```

`ThreeStateTreeClauses.lean:96-97`

```lean
theorem poisson_reconstructs_above_KS (d: ℝ≥0) (lam: ℝ) (hlam: Admissible lam)
 (hKS: 1 < (d:ℝ)*lam^2): Reconstructs lam hlam (poissonPMF d):= by
```

`ThreeStateSupercritical.lean:98-99`

```lean
theorem regular_supercritical (b: ℕ) (hb: 2 ≤ b) (lam: ℝ) (h: Admissible lam)
 (hcrit: 1 < (b: ℝ) * lam ^ 2): Reconstructs (regularAdvantage b lam h):= by
```

`ThreeStateSupercritical.lean:102-103`

```lean
theorem poisson_supercritical (d: ℝ) (hd: 1 < d) (lam: ℝ) (h: Admissible lam)
 (hcrit: 1 < d * lam ^ 2): Reconstructs (poissonAdvantage d hd lam h):= by
```

### 2.1 The two exact observation laws

We prove a common result for any offspring PMF with positive finite mean \(\mu\), finite second factorial moment \(\nu\), and \(s=\mu\lambda^2>1\). Write \(u=(1/3,1/3,1/3)\), and let \(P_i^n\) denote the real masses given root \(i\) at depth \(n\). In both files the channel is

\[
 C_{ij}=\lambda\,\mathbf 1_{i=j}+(1-\lambda)/3.
\]

The specified interval is exactly where both types of entries are nonnegative. Its rows sum to one. At zero depth the conditional law is the point mass at \(i\). At the next depth, given the offspring count \(K=k\), take \(k\) independent draws from \(\sum_j C_{ij}P_j^n\) and push their list to its multiset. 

This is precisely the recursion in `ThreeStateTreeClauses.lean:32-45` and `ThreeStateSupercritical.lean:18-20,40-51`. Inducting on `iidList` gives ordered-list mass equal to the product, including the empty product for zero children. Every ordered preimage contributes to its multiset. No plane ordering or hidden spin at an internal node is observed.

These spaces are countable inductively, since finite lists over a countable space are countable and map onto finite multisets. All individual masses are finite and nonnegative. The real versions of the PMF formulas follow by taking `toReal` on the nonnegative sums of total mass at most one, including the sums over preimages of a point. Equivalently take increasing finite partial sums before passing to the limit. 

Write

\[
 J_i^n(o)=P_i^n(o)/3,\qquad m_n(o)=\sum_i J_i^n(o).
\]

These are exactly the joint and marginal weights, including for `uniformSpin.bind`. At positive mass the two posterior formulas give \(\pi_i=J_i^n/m_n\). At zero mass all \(J_i^n\) vanish. The first file's extended nonnegative ratio has \(0/0=0\), while the second file returns \(1/3\). Both weighted contributions vanish. Hence in either file

\[
 a_n=\frac12\sum_o\sum_i |J_i^n(o)-m_n(o)/3|. \tag{2}
\]

This converges absolutely, since summing the corresponding sums instead of differences gives 2 before division by 2. These observations justify (2) for the literal real `tsum`, even with infinite support.

### 2.2 A decreasing sequence with a limit

Construct a kernel \(D_n\) from depth \(n\) to depth \(n+1\). At \(n=0\) send spin \(i\) to \(P_i^1\). Given \(D_n\), expand a multiset \([x_1,\ldots,x_k]\) by drawing \(y_t\) independently from \(D_n(x_t,\cdot)\) and returning \([y_1,\ldots,y_k]\). This is \(D_{n+1}\). 

Simultaneously permuting the list of inputs and output variables preserves the product weight and the output multiset, giving a bijection between summands even when inputs repeat. Thus it descends to a kernel on the quotient. Empty multisets go to empty multisets.

For every root,

\[
 P_i^nD_n=P_i^{n+1}.
\]

At depth zero this is the definition. For the induction condition on \(k\) and keep the sampled ordered list temporarily. Independent expansion of its entries changes the common law from \(\sum_j C_{ij}P_j^n\) to \(\sum_j C_{ij}P_j^nD_n=\sum_j C_{ij}P_j^{n+1}\), preserving independence. 

Explicitly, the sum over the old tuple of a product of one-coordinate weights factors as the product of their sums by nonnegativity. Forgetting order and mixing with the same offspring weights gives the identity at the next depth. The proof also covers \(k=0\).

Both \(J_i\) and \(m\) therefore evolve by the same kernel. For each signed difference \(v=J_i^n-m_n/3\), the triangle inequality and unit row sums give

\[
 \sum_y\left|\sum_x v(x)D_n(x,y)\right|
 \le\sum_x |v(x)|\sum_y D_n(x,y)=\sum_x|v(x)|.
\]

The bound gives absolute summability of the double series. Equation (2) gives \(a_{n+1}\le a_n\). Since \(a_n\ge0\), its infimum is its limit. In detail, for every positive \(\epsilon\) some term lies below the infimum plus \(\epsilon\), and so do all later terms.

### 2.3 A uniform positive bound from a visible statistic

Let \(f(i)=e_i-u\in\mathbb R^3\). Then \(\sum_i f(i)=0\), \(\|f(i)\|^2=c=2/3\), and \(\sum_j C_{ij}f(j)=\lambda f(i)\). Define a function on the exact observed type by

\[
 Z_0(i)=f(i),\qquad
 Z_{n+1}([x_1,\ldots,x_k])=(\mu\lambda)^{-1}\sum_{t=1}^k Z_n(x_t).
\]

It is permutation invariant and uses the zero vector on empty input. The assumption \(s>1\) ensures a nonzero denominator. Keeping the sign of \(\lambda\) is essential to the following conditional means.

For each \(i\), the conditional first and second moments are

\[
 E_i Z_n=f(i),\qquad E_i\|Z_n\|^2=cR_n,\qquad
 R_0=1,\quad R_{n+1}=R_n/s+\nu/\mu^2. \tag{3}
\]

The base is immediate. For fixed root and \(k\), the independent child vectors have common mean \(\lambda f(i)\) and second moment \(cR_n\) by the induction hypothesis. The unnormalized sum has mean \(k\lambda f(i)\). In the squared norm sum the \(k\) diagonal terms have total expectation \(kcR_n\), and each of the \(k(k-1)\) ordered off-diagonal terms has expectation \(\lambda^2 c\) by independence. 

Integrating over \(k\) and dividing by the respective normalization proves (3). All terms are integrable. For example the squared norm of the unnormalized sum is at most \(k\sum_t\|Z_n(x_t)\|^2\) with expectation at most \(cR_n E K^2=cR_n(\nu+\mu)\). First moments follow by Cauchy-Schwarz, and \(2|v\cdot w|\le\|v\|^2+\|w\|^2\) handles the cross terms.

Put \(L=\max(1,(\nu/\mu^2)s/(s-1))\). Then \(L/s+\nu/\mu^2\le L\), so (3) gives \(R_n\le L\) for all \(n\). On the uniform-root joint law let \(\delta(o)=\pi(o)-u\) on the support and zero elsewhere. Because \(\sum_i J_i^n(o)f(i)=m_n(o)\delta(o)\), we have the exact correlation

\[
 E[\delta\cdot Z_n]=\frac13\sum_i f(i)\cdot E_i Z_n=c.
\]

The posterior vector is bounded and the preceding moment bounds justify the sums. Cauchy-Schwarz gives \(c^2\le E\|\delta\|^2\,cR_n\). On the support,

\[
 \|\delta\|^2=\delta\cdot\pi\le\max_i\delta_i
 \le\sum_i(\delta_i)_+=\tfrac12\sum_i|\delta_i|.
\]

Here \(\delta\cdot u=0\) and \(\pi\) is a probability vector. It follows that

\[
 a_n\ \ge\ E\|\delta\|^2\ \ge\ c/R_n\ \ge\ 2/(3L)>0. \tag{4}
\]

Together with Section 2.2 this gives exactly the positive `Tendsto` limit required in both definitions of `Reconstructs`.

### 2.4 Substitutions, non-vacuity and boundaries

* For `PMF.pure b`, \(\mu=b\), \(\nu=b(b-1)\) over the reals. In particular \(b\ge2\) follows already from \(s>1\) and \(|\lambda|\le1\). The explicit `hb` in the second file is consistent. The constant in (3) is \(1-1/b\).
* Write \(p_k=e^{-d}d^k/k!\) for either Poisson definition (`ThreeStateTreeClauses.lean:68-83` and `ThreeStateSupercritical.lean:76-92`). The exponential series gives \(\sum p_k=1\). 

For \(k\ge1\), \(kp_k=d p_{k-1}\), and for \(k\ge2\), \(k(k-1)p_k=d^2p_{k-2}\). Summing these nonnegative series after the indicated shifts gives \(\mu=d,\ \nu=d^2\), so the constant is 1. Here \(s>1\) implies \(d>1\), consistent with both the nonnegative parameter and the second file's `hd`. Formula (4) gives \(2(s-1)/(3s)\) for the uniform lower bound.

Both \(b=d=2,\lambda=3/4\) and \(b=d=5,\lambda=-1/2\) work as examples in their respective families. At the negative endpoint the diagonal channel entries vanish, which is allowed. The exact regular advantages at depth 1 for \(\lambda=-1/2\) and \(b=4,5\) are \(5/8,31/48\). For \(b=2,\lambda=3/4\) at depth 2 the value is \(3025/6144\). 

The script checks the recursive multiset laws against independent leaf expansion, including multiplicities. Two different children of masses \(1/3,2/3\) have unordered mixed mass \(4/9\), twice the mass of one ordering. The Poisson tests compare shifted prefixes after cancelling the common exponential factor. The series proof supplies the passage to infinity.

The channel interval is sharp for nonnegativity of all entries. Below \(-1/2\) the diagonal becomes negative and above 1 the off-diagonal does. At \(\lambda=0\) the laws are independent of root after one step, and \(b=0\) also erases all information immediately. At \(b=4,\lambda=-1/2\), equality \(s=1\) gives \(R_n=1+3n/4\), so the uniform upper bound argument fails. 

At \(b=1,\lambda=1\) equality instead allows perfect recovery. For every \(b\ge2,\lambda=1\) the regular observation determines the root, giving advantage \(2/3\) and equality in (4). This shows why strict supercriticality is sufficient without asserting necessity.

### Lean 4 blueprint: `uncompiled_source`

Prove generic lemmas for a family of three PMFs indexed by `Fin 3`. Convert weighted posterior contributions to (2) by cases on zero mass, using finiteness of PMF values and `ENNReal.toReal_div` on positive mass. Use `Summable` via domination by the joint and marginal masses. Define the expansion on lists recursively by `PMF.bind`, then descend to multisets by permutation induction. 

For an adjacent swap interchange the two independent binds by exchanging nonnegative sums and identify the two multiset insertions. Prove the expansion identity first by list-length induction and then by depth induction. Apply the absolute-sum contraction to get `Antitone`.

For the statistic use three real coordinates, with the dot product written as a finite sum, and `Multiset.map` and `Multiset.sum` for the recursion. Prove the two moment identities for an iid list of length \(k\) by cons induction, establishing second-moment summability before exchanging signed sums. Sum the two shifted Poisson series with the zero initial terms removed. 

Apply Cauchy-Schwarz to finite partial sums weighted by the marginal and pass to the limit with the proved summability bounds. Use the infimum of the range as witness and the antitone bounded convergence lemma. Apply these results separately to each namespace's recursion and posterior at zero.

## 3. Cancellation on a cubic fibre

`HadamardCubeFiber.lean:28-32`

```lean
lemma rowRatio_cubeFiber_sum_zero {H: Matrix6} (hH: IsComplexHadamard H)
 (hs: IsComplexHadamard (entrywiseSquare H)) {i j: Index} (hij: i ≠ j)
 (a b: ℂ) (hne: a ≠ b)
 (hab: ∀ k, rowRatio H i j k ^ 3 = a ∨ rowRatio H i j k ^ 3 = b):
 ∑ k ∈ cubeFiber (rowRatio H i j) a, H i k * star (H j k) = 0:= by
```

### 3.1 Column hypotheses to the selected row sum

By `HadamardCubeFiber.lean:11-26`, each of \(X=H\) and \(X=(H_{ij}^2)_{ij}\) satisfies \(X^*X=6I\). Thus \(X^*/6\) is a left inverse. Its existence makes the map \(X\) injective, hence surjective since the domain and codomain both have dimension six. For \(y=Xv\) we have \(X(X^*/6)y=Xv=y\). Hence \(XX^*=6I\). This direction matters because the target compares rows.

Set \(z_k=H_{ik}\overline{H_{jk}}\). Unimodularity gives \(z_k\overline{z_k}=1\). Taking the off-diagonal \(ij\) entry of the two row Gram matrices gives
\(\sum_k z_k=0\) and \(\sum_k z_k^2=0\), since conjugation commutes with squaring. In particular

\[
 0=\sum_k z_k-b\overline{\sum_k z_k^2}
 =\sum_k(z_k^3-b)\overline{z_k}^{\,2}
 =(a-b)\sum_{k:z_k^3=a}\overline{z_k}^{\,2}.
\]

The middle equality uses \(z^3\bar z^2=z\). The last uses the exhaustive disjunction in `hab` and the exact finite filter in `cubeFiber`. Cancel \(a-b\ne0\) and multiply the remaining zero sum by \(a\). On the selected indices \(a\bar z_k^2=z_k\), proving the displayed Lean goal. This never divides by a fibre value or supposes a fibre is inhabited.

In fact there is redundancy in dimension six. With \(e_j\) the elementary symmetric functions of the six ratios, \(e_1=0\) and \(2e_2=e_1^2-\sum z_k^2=0\). Complementing subsets gives \(e_{6-j}=e_6\overline{e_j}\) for unit ratios. Thus \(\prod_k(X-z_k)=X^6-e_3X^3+e_6\), so there are at most two cube values. 

Even without a supplied disjunction one may select the other value when needed, or use the empty or full sum directly. If \(a=b\) in the original disjunction the first moment alone suffices. The direct proof above works in every finite size with the analogous two moments and the stated hypotheses.

### 3.2 Exact witnesses and counterchecks

Let \(\omega\) be a primitive cube root of unity, so \(1+\omega+\omega^2=0\). Use the following six rows of exponents of \(\omega\) for the Tao matrix.

```text
000000
001122
010221
012012
022101
021210
```

Subtracting any two distinct columns modulo three gives each residue twice. This is a check of 15 unordered pairs of length six, also performed in `design` for both Gram matrices. Doubling permutes the residues \(1,2\), so both matrices have orthogonal columns of squared norm six and all entries are units. Rows 0 and 1 with \(a=1,b=-1\) give a full fibre. Exchanging the values gives an empty one. 

At the scalar level \((1,\omega,\omega^2,-1,-\omega,-\omega^2)\) has two occupied fibres and both moments zero. No extension of that particular pair to a full matrix is assumed.

Three controls isolate real failure mechanisms.

* Keeping the Tao matrix but using equal rows makes the \(a=1\) sum 6.
* Put \(\zeta=e^{\pi i/3}\) and take \(H_{jk}=\zeta^{jk}\) with indices starting at zero. Distinct columns are orthogonal by the geometric sum, but squaring identifies columns 0 and 3. Rows 0 and 3 have ratios \((-1)^k\), so \(a=1,b=-1\) meets the disjunction and the sum is 3.
* Flip just the sign of entry \((0,0)\) of the Tao matrix. 

The entrywise square is unchanged. Columns 0 and 1 lose orthogonality since their original inner product changes by \(-2\). For rows 0 and 1 take \(a=-1,b=1\). Only the first term has cube \(-1\) and its contribution is \(-1\).

The checker uses integer pairs in the basis \(1,\zeta\), where \(\zeta^2=\zeta-1\). It examines all \(6^6=46656\) scalar words in sixth roots. Of these, 900 have both moments zero, including 720 with both cubes present. These counts also follow from the polynomial above. 

Either all six lie in one fibre with each of its three values twice, giving \(2\cdot6!/(2!)^3=180\), or the two cubic factors each give their three distinct roots, giving \(6!=720\). The unrestricted complex argument is Section 3.1.

### Lean 4 blueprint: `uncompiled_source`

Use a square matrix left-inverse/right-inverse lemma with `(6: ℂ)⁻¹ • X.conjTranspose`, or finite-dimensional injectivity and surjectivity of multiplication on vectors. Apply `congrArg (fun M => M i j)` and simplify `Matrix.mul_apply`, `Matrix.conjTranspose_apply` and `Matrix.one_apply` with `hij`. Obtain the conjugated second moment by mapping star across the finite sum. 

Prove the summand identity by factoring \(z^3\bar z^2=z(z\bar z)^2\) and using unit norm. Rewrite the filtered sum as an if-sum via `Finset.sum_filter`, split with `hab`, factor out \(a-b\) by `Finset.mul_sum`, use `sub_ne_zero.mpr hne` and finish by multiplying by \(a\).

## Scope boundary

`NO_FORCED_LINK` applies to optimal Snaky move counts, more restrictive board policies, reconstruction thresholds outside the strict hypotheses, classification of Hadamard matrices, or any claim of Lean compilation. None of these is used to fill a premise in the eight arguments. In particular, the fixed box observation concerns the 21-move certificate envelope. 

The scan and its fresh fallback are policies on the infinite plane.
