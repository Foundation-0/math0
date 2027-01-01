# Why the three implications hold

The source quotations, full arguments and Lean 4 implementation plans are in [the proof file](COMPARATOR_WAVE3_FULL_SOLVES.md). The four tests below check the exact question, the first tempting shortcut, the universal argument underneath it, and a perturbation that would invalidate a weaker argument. A finite experiment alone cannot discharge a universal implication. Such an inference is marked `NO_FORCED_LINK`.

## FormulaHitting · universal_hitting

**T1: Recover the exact goal.** Lines 57-62 quantify over an arbitrary characteristic-zero field and every formula of size at most the budget. The matrices are fixed by lines 46-53, including the special one-dimensional branch. Nonzero means a nonzero word coefficient. A scalar one witnesses satisfiability for all admissible budgets. A variable tests the exceptional branch.

**T2: Challenge the shortcut.** Why does a nonzero word coefficient survive evaluation? Different words can cancel at their first possible degree. The commutator cancels through degree two. Distinct infinite formal integrals alone would still leave a finite truncation problem. Also, one nonzero determinant minor in an enlarged system could miss the output column entirely.

**T3: Peel to exact identities.**

1. The cons rule separates the empty prefix, hence enumerates all cuts. It implies the left-residual product rule with its constant-term correction. In particular \(D_i(1\cdot X_i)=1\), which omitting the correction would lose. Stability under letters bounds the residual dimension by size plus one.

2. The integration rule follows by coefficient extraction. A minimal rational dependence would differentiate to one with fewer top terms after normalization. Vanishing of every differentiated coefficient first makes the top coefficients constant and then forces a rational derivative to have a simple pole. Distinct poles and characteristic zero rule this out.

3. The residual rows span **by definition**. Consequently no nontrivial constant combination of the columns of \(bY\) can vanish. Completing the nonzero empty-word evaluation column to a basis keeps the desired scalar as the first entry. Distinct leading degrees yield the falling-factorial Vandermonde, so the full Wronskian is nonzero even if its value at zero vanishes.

4. The denominator-cleared derivative rows have degree at most \(j(n-1)\). The other determinant factors are units at zero. Differentiating the first column costs at most \(r-1\) orders. For \(1\le r\le s+1\), twice the slack in the order bound equals
\[
2\left(ns^2-(n-1)\binom r2-r+1\right)
=(n+1)s(s-1)+(s+1-r)((n-1)(s+r)+2)\ge0 .
\]

This proves the required strict cutoff. The size-one special branch uses the separate leaf calculation.

**T4: Try to break it.** Merging the two poles kills the commutator. A dimension-two truncation misses \(X-2Y\), and a dimension-three truncation misses \(XY-YX\). The next entries are respectively \(-1/4\) and \(-1/24\). For the commutator in basis \((XY-YX,X,Y,1)\), the cleared determinant in F4 is \(-(t+1)^2(t+2)^2\).

A change of sign in the term \(-jP'V_j\) can add lower rows without changing this determinant. To detect it, put \(a=t+1\), \(b=t+2\). In this basis the three rows after the initial row are
\[
(0,-a,b,0),\quad (0,a^2,-b^2,0),\quad (0,-2a^3,2b^3,-ab).
\]

Indeed \(U\) has first row \((0,-a,b,0)\), next two rows supported only on the last coordinate with values \(b,a\), and last row zero. Substitution in F4 gives the displayed rows, with \(a^2b-b^2a=-ab\) in the last position. The primary verifier checks both the polynomial entries and their action on the series.

The linear family in the proof attains the bound for residual dimension two. **The theorem is proved.** The blueprint is `uncompiled_source`. Optimality of the source dimension does not follow, `NO_FORCED_LINK`.

## ProjectionVolume · product_counterexample

**T1: Recover the exact goal.** Lines 45-55 include compactness, convexity, interior, two equalities and two strict inequalities. The projection in lines 17-25 has codomain the normal subspace with its own Euclidean volume. The original body's volume is positive. The coordinate blocks are orthogonal and exhaust all twenty coordinates.

**T2: Challenge the shortcut.** Why should brightness give a particular product? Projecting a Cartesian product along a mixed direction couples the blocks. Multiplying two projected volumes would have the wrong dimension. Summing absolute projected areas of all facets counts both ends of a typical fiber. At direction zero the hyperplane even changes dimension.

**T3: Peel to exact identities.**

1. Compact fibers have last points. A last point needs a tight positive-slope constraint because the list of inequalities is finite. Two such facets overlap after projection only on the image of their intersection, a null set. Zero direction is handled by the prefactor.

2. Append the unit direction to the chart columns and remove their components in that direction. The determinant is unchanged. In orthonormal coordinates the last column now leaves exactly the Jacobian in the target subspace. For coordinate and oblique facets the remaining linear forms are signed coordinates and block sums.

The other full simplex contributes the factor \(1/d!\).
3. Axis and difference tests recover the common shift \(t=\max(0,\max_i y_i)\) in each block, proving both inclusions in the body identity. The cube and the \(d\) cells of a positive maximum have unit volume and pairwise null overlaps.

4. Dilation in dimension \(2d\) and division by original volume to power \(2d-1\) yield the binomial ratio. All denominators cleared in the last inequality are strictly positive.

**T4: Try to break it.** For the all-ones direction using both ends doubles the correct answer. Dropping one cell from each block multiplies the ratio by \((10/11)^2\), losing strictness. The neighboring product with \(d=9\) gives \(4862000/4980736<1\). For \(d=10\) the exact numerator exceeds the denominator by 335380.

**The theorem is proved.** The blueprint is `uncompiled_source`. Global maximality of this witness is outside the calculation, `NO_FORCED_LINK`.

## EuclideanRamseySpherical · ramsey_cospherical

**T1: Recover the exact goal.** Lines 14-21 require a single finite color count before the Ramsey dimension is chosen. The range may be empty. An empty range and a singleton each have a sphere, and the singleton satisfies the Ramsey hypothesis in dimension one. The proof never requires affine spanning or injectivity.

**T2: Challenge the shortcut.** Why would an origin-dependent coloring detect copies in higher dimension? Raw norms change under translation. One cannot merely multiply congruences modulo one by arbitrary real weights. Colors must provide all the needed weighted estimates at once.

**T3: Peel to exact identities.**

1. Constant squared distances are equivalent for a nonempty tuple to membership of the squared norm vector in the affine evaluation subspace. One direction expands the squares. In the other direction take the radius from an actual point. Basis extension normalizes the separating functional to value one on that vector.

2. Weighted squared distances to every anchor equal one. Taking a second weighted sum forces the weighted sum of the new points to vanish by positive definiteness. This recovers the same norm sum in **every** congruent copy.

3. Multiply by the weights before taking fractional parts. Encode all \(s\) bins in a tuple, using \((2s+1)^s\) colors. Comparing coordinate \(i\) to that of one common anchor gives an integer within \(s/(2s+1)<1/2\) of \(1/2\), an impossibility. Negative inputs use floor, including for the integer part.

**T4: Try to break it.** Integer collinear points \(0,1,2\) evade unweighted norm residues. Translating by \(1/2\) defeats the same weighted construction without the factor \(1/2\). One bin is always monochromatic. Seven bins in each of the three properly scaled coordinates prevent the tested copies from being monochromatic.

**The theorem is proved.** The blueprint is `uncompiled_source`. The reverse implication from cosphericity to Ramsey is `NO_FORCED_LINK`.

## Verification boundary

The primary replay checks verbatim source ranges and exact finite certificates. The independent replay reconstructs residual coordinates from formulas, computes product-body minors, and derives affine stresses from points. The proofs above and in the proof file supply the quantified reasoning. Neither replay certifies Lean elaboration. No selected target is partial.
