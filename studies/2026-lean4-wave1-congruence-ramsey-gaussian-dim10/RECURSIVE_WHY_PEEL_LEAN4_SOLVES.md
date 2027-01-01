# T1-T4 proof audit

Status for every module is `uncompiled_source`. T1 checks the exact claim and a legal input. T2 reduces each essential inference to its premises. T3 tests a perturbation that would falsify an overstatement. T4 accounts for scope and remaining obligations.

## Graph criterion

**T1.** Both existential statements require positive carrier size. A singleton with no basic operations and constant bottom color realizes the one-element lattice.

**T2.** Why does a color detect congruence membership? Intersecting all compatible relations containing the pair gives a least such relation. Order reflection transports inclusion to the color inequality. Why is the marked closure compatible? A coordinate translation preserves every cut by compatibility and reflexivity on the fixed coordinates. Composition preserves marked paths. Removing one disagreement at a time proves compatibility for the entire operation. Conversely, every allowed placement occurs in the unary list. Consequently all the marks of a congruence stay in that congruence, and the last graph clause forces the whole cut at their join into it.

**T3.** Color disjoint edges 01 and 23 by distinct Boolean atoms and all crossing edges by top. The cuts still separate levels and satisfy the triangle bound. The two atom seeds have join top but no image can cross the partition. The verifier rejects this coloring and accepts the three-vertex Boolean path with top endpoint color.

**T4.** Empty disagreement lists, nullary operations and diagonal seeds are covered. The proposed equivalence preserves the carrier size. It supplies no unconditional representation for an arbitrary lattice. The exact declaration awaits compilation.

## Circle configuration

**T1.** Algebraic independence permits distinct parameters and arbitrary tangent prescriptions. Independent tuples exist by successive avoidance of the countable algebraic closure of finitely many generators. The rational test nodes exercise identities only.

**T2.** Why is the coefficient copy-independent? The squared distance matrix gives the Gram matrix of anchored vectors. Inverse Vandermonde moments recover two complex directions with bilinear relations `P · P = 0` and `2 P · Q = 1`. The derivative of the first relation gives `2 P · DP = 0`. With `Dz = i z³`, the shifted square has vanishing eighth coefficient and sixth coefficient one. The inverse row extracts exactly one, while its moment at degree two vanishes on a common point.

**T3.** Replacing the bilinear square by a Hermitian one fails already at `P = (1, -i)/2`. The former square is zero and the latter is one half. Using only fourteen bins with the weak rounding bound would give a distance of seven, leaving no strict contradiction. Thirty-two bins give sixteen.

**T4.** The same finite color set works in every dimension, including dimensions where there are no congruent copies. A nine-point copy would restrict to a seven-point one. Injectivity and unit radius remain separate conclusions. All these proof terms await kernel replay.

## Conditional entropy

**T1.** The proposition concerns regularization inside a cell. The uniform law on the cell stops immediately. The experiment-wide information inequality has different quantifiers.

**T2.** Why should an unbounded run terminate? By the two finite estimates, positivity of the depth coefficient bounds expected height, which bounds expected length. Monotone convergence makes the limiting length finite almost everywhere. Every nonterminating path has length equal to its fuel at every stage. The stopped divergence then stabilizes, and the terminal fiber agrees almost everywhere with its folded event. How does the finite induction close? Within a branch of mass t and relative volume v the normalized density is multiplied by v/t. Its logarithm supplies the correction used in the scalar drift calculation. Nonnegative heavy gains are summable by comparison with the integrated log likelihood. A heavy branch advances by at least one level. Only a retry keeps a live allowance at unchanged depth, and it has mass below half.

**T3.** At dimension two take six levels with first probability 33/64, residual 31/64 and last split 3/5. The exact logarithm bounds violate the proposed budget. Reusing 33/64 as the last split lets an overlooked descendant exceed 1/8.

**T4.** The candidate supplies the two bounds through `Tree.fuel_bounds` before applying the limit argument. Exact grid checks cover a zero residual, an exact half-mass stop, a retry and a first-heavy grandchild. The source declaration and its witness 3 await elaboration. The separate dimension-two example is outside the target.

## Dimension ten

**T1.** The pair is prescribed by equality. A nonzero Choi entry witnesses nonvacuity. Changing the maps to normalize traces would change this obligation.

**T2.** Why do nineteen tests suffice? A nonzero vector can annihilate at most nine test vectors under the independent-ten condition. A product annihilated by every test would require two such zero sets to cover nineteen indices. Why does that rule out separability? A positive separable decomposition yields a Gram factor with product columns in the matrix range. If every such column vanishes, the matrix is zero.

**T3.** Eighteen tests can be split into two groups of nine, each admitting a nonzero orthogonal vector in ten dimensions. The resulting product passes those linear tests. This is a limitation of the test count alone.

**T4.** The fixed maps, transpose symmetry and nonzero Choi witness are in the support module. The ordered product entry is 648 after scaling 1296. The smaller integer witness has a right inverse for its first ten coefficient rows modulo 13. Its determinant is 4 there. The proposed proof checks 1,296 ordered products at base 10¹⁰⁰, with difference coefficient bounds 10⁸³ + 10⁹² strictly below the base. Without a strict bound, the polynomial T − 10¹⁰⁰ would defeat the single evaluation. The verifier independently checks the 241 distinct polynomial quotients by division. The group argument reduces ordered ten-root transport to the two Frobenius permutations. The root construction, lift of the modular actions and unconditional theorem remain open in Lean. The finite reductions also await kernel replay.
