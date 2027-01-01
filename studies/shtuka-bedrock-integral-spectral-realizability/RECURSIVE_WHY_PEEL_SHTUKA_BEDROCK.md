# Recursive why-peel for finite modifications and integral measurements

The four tests follow a standard convention. Each pass starts with a concrete example, changes representation, tries to break the inference while keeping its premises, and stops at the last justified arrow. Section numbers refer to [the proofs](SHTUKA_BEDROCK_INTEGRAL_SPECTRAL_THEORY.md). Check names refer to [the finite verifier](verify_shtuka_bedrock.py).

## 1. Why does a degree vanish, and why can a zero degree fail?

The two differences count a quotient. Its two marginals inventory the heights. Adjacent inventories agree at a shared chamber. Compact support supplies zero inventory at either end in positive heights. This explains both cancellation and the stronger constraint that each height must be payable when the step is made.

- **T1: Prototype.** Take cuts $1,2,4$ and give two basis vectors successive heights $(0,0),(1,0),(0,1),(0,0)$. The jumps are $(0,1),(-1,1),(-1,0)$ in sorted order. Every sufficiently small permitted dilation takes precisely these jumps on $(a,ta]$. The middle jump costs zero total degree and two units of squared displacement.
- **T2: Representation change.** Replace subspace intersections by the integer rectangle table, then by labels matched at equal heights. The nonnegative-prefix polynomial counts label arrays, while sorted tuples decide existence without counting. Taking exterior powers gives independent subset-sum inequalities. Actual chains of subspaces over the two-element field test both descriptions at cap two, including rank two with four steps and rank three with three steps (`bounded_words`, `subset_blocks`, `symmetric`).
- **T3: False-bedrock traps.** Interchanging the open and closed cut ends fails at the cuts themselves (`dilation`). The rank-one reversal $(-1),(1)$ has the right total but fails at entry. The pair $(2,2,0,0),(0,-1,-1,-2)$ survives the extreme-entry test and fails at the second exterior power. Even with nonnegative prefix totals, $(0,2),(-1,1),(-2,0)$ has no zero column by parity. Changing only the last row to $(-1,-1)$ repairs it. Three different lines in a plane refute a common basis for every given chain.
- **T4: Stopping criterion.** The sorted recurrence is necessary and sufficient for the prescribed adjacent types (§1). It does not reconstruct all nonadjacent intersections of a given realization. **NO_FORCED_LINK** from degree conservation or inequalities alone to existence, or from one exceptional-point orbit rule to the dense small-dilation condition.

## 2. Why is a full depth profile needed?

A jump is signed because either lattice can be larger in one direction. Shifting gives an inclusion, whose cokernel records invisible digits. Truncation measures how many remain invisible at a specified depth. A determinant sums the loss only after saturation.

- **T1: Prototype.** In a simultaneous basis a component going from height $i$ to $j$ contributes $z^{j-i}$ in the chosen orientation. A shift by $u$ contributes exponent $e=u+j-i$. A functional on the cyclic quotient is a choice of a value killed by $\pi^e$.
- **T2: Representation change.** In separate adapted bases the minimum valuations of minors recover successive Smith sums. The verifier computes them from ordinary field minors and the row and column weights (`Laurent_minors`). Independently, on sheared integral matrices it enumerates image vectors, annihilating row functionals and the worst congruence ambiguity (`Smith_Hom`, `sharp_precision`). The increments of the length profile recover the parts (§2).
- **T3: False-bedrock traps.** The determinant-matched pairs $(0,2k),(k,k)$ agree at $2k$ and differ at $k$. On $O_e$ with $e>0$ a nonzero map to $O_s$ cannot lift $e$ more levels, while zero can. Holding the same trace problem modulus $25$ and changing the inverse-phase parameter from $1$ to $25$ changes the clearing denominator from $5$ to $1$. The verifier checks the integer minimum, taking the trace interpretation as supplied.
- **T4: Stopping criterion.** The finite module supplies the exact profile, exponent and lifting test. Part XI prints the normalized loss $I_b/b$. The worst-case precision bound has its own proof. **NO_FORCED_LINK** from finite saturation to arbitrary unbounded profinite modules, or from an unmarked list of exponents to the particular class of a trace functional.

## 3. Why does uniqueness sometimes propagate?

Every short candidate must contain the forward hull of the lower bound and lie in the invariant part of the upper bound. If these match, there is one candidate. Applying uniqueness to any new object first requires proving it is a candidate.

- **T1: Prototype.** Over $\mathbb Z_{(2)}$ the swap of $1,w$ with bounds $\langle1,2w\rangle,\langle1/2,w\rangle$ selects $\langle1,w\rangle$. The identity with the same bounds leaves all five possibilities. Allowing displacement one lets both bounds pass.
- **T2: Representation change.** In the ambient half-lattice modulo $2^a$, $a\ge2$, enumerate every intermediate submodule and take annihilators in the ambient dual (`unique_box`, `flag_annihilator`). The product and regular trace are tested separately on the selected lattice. In a direct-summand chart, graph stability becomes $DX=XA$. At $3$ the scalar pair $1,4$ admits $X=3^{a-1}$ for $a\ge2$, although only zero works rationally. The pair $1,2$ retains uniqueness at every level.
- **T3: False-bedrock traps.** The four quadratic algebras of §3.4 have identical selector data and yield four distinct truth pairs (`four_outcomes`). Even a trace-preserving algebra involution can select a perfect lattice containing the unit with $w^2=w-1/2$ outside it. At $3$, conjugation with $w^2=3$ selects a closed algebra whose trace misses a digit. Replace $3$ by $1$ to retain closure and recover perfection (`automorphism`, `trace_isometry`).
- **T4: Stopping criterion.** The enlarged product hull must stay bounded. The dual must meet the bounds and satisfy shortness, equivalently the adjoint test of §3.3. These criteria are necessary and sufficient in this model. **NO_FORCED_LINK** from unique selection alone to either extra property or to the predicates at all arithmetic places.

## 4. Why can complete measurements on an image miss the target?

An element can be lost before measurement, after restriction of the tests, or by being outside the image altogether. These three questions are about three different maps. Likewise a marked vector can reveal only the span of its iterates.

- **T1: Prototype.** The ordinary trace tests scalar endomorphisms perfectly in dimension two over $\mathbb Q$. A skew operator with a positive pairing gives a Gram matrix of iterates from moments.
- **T2: Representation change.** Factor through the image and compare it with the specified target. Over a DVR a full-rank restricted duality map has two distinguished quotient layers (§4). Over a positive rational space the moment Gram reconstructs precisely the marked invariant span up to isometry (`marked_embedding`, `moments`, `cyclic`).
- **T3: False-bedrock traps.** The same restricted scalar tests allow missing dimension zero or one. The same rank-one restricted multiplication by $p^2$ allows left colengths $0,1,2$. With fixed speeds and total length the two axes of §4 give stationary mass $0$ or $9/25$. An unseen orthogonal block changes even the ambient spectrum without changing any marked moments. An indefinite form can hide a nonzero vector completely.
- **T4: Stopping criterion.** The image, tests, ambient target and marked directions must remain separately specified. **NO_FORCED_LINK** to generating all admissible correspondences, agreement across all prices, global analytic zeros, or a weak equivalence of globular models. Section 5 records the exact source lines for these distinctions. The comparator's theorem statement includes an unfinished proof.

## Replay boundary

The proofs establish the quantified finite statements. The two implementations exercise finite samples with different constructions. The primary verifier also compares the fenced quotations against the supplied byte ranges. The receipt gives the replay commands and output digests. No external theorem prover is required.
