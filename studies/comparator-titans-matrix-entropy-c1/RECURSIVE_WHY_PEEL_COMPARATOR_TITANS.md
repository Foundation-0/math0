# Why the three implications hold

Read this alongside [the constructions and proofs](COMPARATOR_TITANS_SOLVES.md). The four tests below distinguish the actual mathematical dependence of each result from convenient features of a particular example. A failed control disproves the indicated shortcut only. **NO_FORCED_LINK** applies to every inference from a finite run to an unrestricted theorem, from a working parameter choice to its necessity, or from a proof sketch to a checked formalization.

## T1 · Recover the exact claim and remove vacuity

|Goal|What could make a shortcut look valid|Check against the statement|
|---|---|---|
|Matrix removal, lines 63-71|A small set meeting every original copy might certify distance. Counting rectangles without the separate orders also changes the problem.|The minimum ranges over all final binary matrices, and a legal copy matches zeros as well as ones. An explicit repair exists, so the sentinel cannot win. Positive depth gives positive size and distance strictly below one. Both real parameters precede the depth choice.|
|Metric entropy, lines 45-53|An empty set of cover sizes has a misleading natural infimum. Scaling the polar in the other direction makes the task easier.|The primal grid and dual code fibers give actual finite covers. Both covered sets contain zero, so both minima are positive. The bound concerns the smaller body obtained by multiplying the polar by the reciprocal of the proposed scale. The body contains an open ball and the dimension is positive.|
|Entropy counterexample, lines 65-67|A continuous map on an abstract space, almost-everywhere convergence, or just a lower bound on an unbounded real supremum would leave obligations open.|The witness has one clock and three two-spheres, with a local ambient extension at every point. Every orbit is covered by the dichotomy. The radius set is nonempty and bounded with maximum two. A reset collision proves failure of bijectivity.|

## T2 · Follow each implication back to its inputs

### A. Why is the minimum over edited matrices accessible?

1. Every unchanged set of protected positions forces a corner somewhere on the chosen path. Why? Two successive forbidden patterns transmit opposite root bits, and the two signs name the same leaf.
2. Why do arbitrary edits leave enough paths? Even the selected leaf has a uniform marginal. Each cell whose integrity is needed has an opposite position chosen independently. A union bound therefore loses at most $e/m^2$. Independence of the two leaf coordinates would be false and is never used.
3. Why does this give a count? Each single copy accounts for at most $1/(2m^{130})$ of the sample space. This bound uses both anchor axes, one dummy position, the child prefix and three offsets. Counting only the existence of one surviving path would lose the slope in (A1).
4. Why is the bound sharp? Clearing row prefixes on the dummy-by-leaf rectangle preserves the suffix restriction and creates at most three dummy row types. The bit submatrix and dense prefixes force all anchor roles. Exactly two parent offsets remain for each surviving dummy and leaf pair.
5. Why does the finite identity answer all positive real exponents? The normalized ratio is a power of an affine function times $4^{-h}$. Bounding the power by a fixed integer power makes the successive ratio eventually at most one half.

### B. Why can many separated rows coexist with few dual centers?

1. A different admissible set of indices can separate each pair of rows. A short path would yield a single evaluation constant along it, by putting its successive edge labels in successive slots.
2. Why can the separating set be chosen? A maximal disjoint family of zero tuples has fewer than $D$ members. Otherwise its determinant witnesses a basis annihilating a nonzero array. The product of all required determinants is a nonzero polynomial before the common specialization. Deleting the used indices hits every zero tuple.
3. Why can the compression ignore the huge row set? For each coefficient vector separately, averaging absolute mass chooses one common index. A bounded number of pivots per level suffices and their labels replace the pivots. The radii obey $3R_j+2=R_{j+1}$, so the costs of enlarging a fixed column's balls telescope even if the assigned slot changes.
4. Why do signed weights work? Group only after enlargement. Floor rounding on the signed interval costs at most one mesh width per group. Omission, residual mass, enlargement and rounding each cost at most $1/s$. Two points of a code fiber therefore differ by at most $8/s$ in row evaluations.
5. Why are the centers legitimate? Choose an actual coefficient vector from each nonempty fiber. The hull of the union tests the maximum of two support bounds. Choosing the prime last absorbs the code overhead, and the remaining label exponent consumes exactly half the primal exponent after taking the integer power $B$.

### C. Why does a degree-two action fail to force entropy here?

1. The maps on homology come from a homotopy that turns off the three perturbations. The product classes diagonalize the resulting map. Every radius in the stated real pair definition must occur as the absolute value of a diagonal entry.
2. Why can the perturbations still affect every orbit? The clock either stalls and traps the main coordinate or completes a reset, preparation and read cycle. Unit steps in the read region give each register at most one read. An earlier correction cannot change a later predicted clock there.
3. Why does a delayed signal survive? A contribution of size $R^{1-m}/4$ at full strength has exactly $m-1$ amplifications. At most three injections stay within the linear disk. Their phases agree with the outgoing power by induction, including at simultaneous reads. One full-strength contribution suffices for escape.
4. Why is this compatible with continuous differentiability? The clock derivative grows at most as $8^m$ and the phase derivative at most as a constant times $2^{m+1}$. The geometric weights dominate both, uniformly including near infinite delays. Radial normalization then gives the ambient extension.
5. Why does pointwise attraction control a supremum over orbit covers? For fixed block length and exception tolerance every point has a good finite prefix stable on a neighborhood. A finite subcover bounds the lengths needed to concatenate such prefixes. First let the orbit length diverge, then the exception tolerance vanish, then the block length diverge. No uniform time to escape is assumed.

## T3 · Break a proposed foundation while retaining its context

|Matched change|What fails|What survives|
|---|---|---|
|Give the leaf two positions|The opposite bits can persist. The only avoiding quadruple is $(1,0,1,0)$.|Both local transmission rules.|
|Flip just the original diagonal hits|The minus copies vanish but plus copies appear.|Anchor incidences and all off-diagonal cells.|
|Allow overlapping supports in the determinant test|Four distinct tuples with first index fixed span at most two dimensions in the two-slot model.|The slot labels and array dimensions.|
|Use the same vector in both slots|Diagonal evaluations miss the alternating direction.|The diagonal tuples can still have pairwise disjoint supports.|
|Set radii to $2^j-1$|Distance two is added at both of the first two enlargements.|Ordered nested balls.|
|Replace the hull by a Minkowski sum|The displayed support certificate gives $26/24>1$ at $a=1,s=24$.|Each of the two separate bounds. This only defeats that estimate.|
|Scale the rows by two|A closed unit cube centered at the midpoint can contain two rows.|Their unscaled distance is still one.|
|Shift the signal decay by one power|A full injection contributes only $1/(4R)$ at readout.|Timing and phase alignment.|
|Shift the phase exponent by one step|A phase of one seventh of a turn gives distinct directions.|The modulus estimates.|
|Use a read plateau of length one including both endpoints|Two consecutive unit steps can read the same register.|The clock still reaches a plateau.|
|Take $R=8$ in the derivative majorant|The geometric ratio becomes one.|The calculation alone gives no differentiability conclusion.|

## T4 · Reproduce the checks and delimit the inference

The primary verifier tests the literal bits and roles, all 344 budgets through depth four, local propagation and sample weights. It tests all 315 unordered disjoint lists in one two-slot example up to row order, 2,916 two-edge paths, and 16 signed codes. The timing tests use 1,536 choices of degree, clock phases and delay, with a full-strength annulus for the simulated injections. They also check block counts and all 16 product classes. The independent verifier uses its own finite cases. Neither script needs the other, a proof file, or a reference tree for ordinary execution.

* **NO_FORCED_LINK** from the enumerated budgets to all edited hosts. The sampling argument and rigidity proof supply that step.
* **NO_FORCED_LINK** from small fields or example codes to all scales. The determinant product, code count and final choice of prime supply that step.
* **NO_FORCED_LINK** from timing grids to regularity, arbitrary orbits, entropy or singular homology. Those statements use the analytic and topological proofs.
* **NO_FORCED_LINK** from the mathematical arguments to kernel acceptance, novelty, invertible dynamics, or a general removal law for other patterns. Lean fragments have status `uncompiled_source`.

For either script, compare stdout from the three invocations below, require exit status zero and empty stderr, and check for generated caches. The optional reference mode of the primary script additionally needs the proof file and the supplied source snapshot.
```sh
python3 -I -B "$script"
python3 -I -O -B "$script"
python3 -I -B -W error "$script"
```
