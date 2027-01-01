# Independent adversarial audit

## Lock and scope

The files match the Git objects at openai/math revision
`a2bbc6fd79ca59f967fa6599169d1e688ca75185`. All paths below start at
`lean/ComparatorChallenges/`. Ranges include the proof introducer and exclude the placeholder.

| Source | Declaration in OAI | Principal risk |
| --- | --- | --- |
| `TriangleFace.lean:169-184` | `TriangleFace198.triangle_expansion_face` | Ambient minimal face, even for boundary points |
| `MidpointLenses.lean:328-336` | `SegmentLenses.midpoint_lens_main` | Two independent suprema and completion |
| `TruffetCounterexample.lean:118-128` | `TruffetV4Counterexample.finite_execution_not_optimal` | Strict inequalities and the exact pivot policy |

All three stems are distinct and outside the 40 distinct excluded stems. Each source imports only Mathlib.
The matching namespace in TriangleFace does overlap an excluded name. Its graph definitions are local to this file.
The independent script checks both whole-file and exact line-slice SHA-256 digests.
With no `refs` directory it skips those comparisons only. A present but incomplete checkout fails.

## Triangle expansion

The degree hypothesis counts incident edge **identities**. Choose a bijection from that subtype to `Fin 3` and use a default label elsewhere. The unique witnesses of LocalLabels therefore coincide with localEdge, including for parallel edges and reversed orientations. No endpoint pair identifies an edge.

The cut consists exactly of the three relabeled old incidences by looplessness. If their matching bits are \(a_i\) and the internal bits are \(b_i\), the three equations are \(a_i+\sum_j b_j-b_i=1\). Thus either all three old edges occur, or exactly one occurs and the opposite edge has the same index. Old matching equations away from the expanded vertex do not change.

Consequently the tight indicators are exactly the lifted indicators.

Cut mass is linear and at least one on the hull. In a convex combination of mass one, every positive
term is tight. This gives the image equality, convexity and extremality, with both endpoints forced
by strictly positive weights. Restriction is a left inverse on the entire ambient space, a right inverse
on the tight face only. Constants are copied coordinatewise without assuming that the constant is feasible.

For each ambient face through the lifted point pull it back **inside** the original polytope. Linearity and the left inverse preserve the open-segment test. Conversely push each original face forward, first using extremality of the tight face to put the two endpoints in that face, then restricting them. The two constructions give opposite inclusions after intersection.

For the reverse inclusion the point in the ambient intersection already belongs to the tight face, so its single restriction works for every original face. This avoids interchanging arbitrary images with intersections. The star with three leaves has no original perfect matching and one loose expanded matching. It checks the stronger empty case.

The theorem itself retains the nonemptiness binder.

## Midpoint lenses

Head and complement meet an interval in an initial and a final interval, respectively, either possibly empty. Removing empty pieces preserves disjointness and nonempty pieces from different segments cannot become equal. Hence both projections are contractive.

On finitely supported vectors the seminorm supremum is pointwise because the tests are bounded by the sum of the absolute coefficients. That bound follows by summing columns of norm at most one. Singleton tests separate coordinates. For any finite supports one can adjoin all ancestors and the head, a finite ancestral set in either model. All test values survive clipping to it.

In the forest each path stays in one height component.

### A separate proof of the stated factor

Let \(u\) be a finite head test and \(v\) a finite complementary test. Group the outside vertices by their first outside ancestor \(r\). Write \(d\) for the largest absolute prefix sum of \(v\) starting at that root, allowing the empty prefix. For each head suffix ending immediately above \(r\), let \(a\) be its sum of \(u\), and \(B\) its largest absolute subinterval sum.

Include the empty suffix. Choose a single correction \(z_r\) from all intervals with center \(-a\) and radius \(\max(B,2d)-d\). For nested suffixes the difference of their sums is a subinterval sum of the longer. The longer radius is at least \(B-d\), the shorter at least \(d\), so they intersect.

Finitely many pairwise intersecting closed intervals have common intersection by comparing extreme endpoints. The empty suffix forces \(|z_r|\le d\), so only finitely many corrections are nonzero.

On a segment through \(r\), let \(t\) be its signed tail sum. In either test \(u+z\pm v\),
the square is bounded by

\[
 (|a+z_r|+|t|)^2\le B^2+3d^2+t^2 .
\]

Indeed subtract \(t^2\), maximize at \(|t|=d\), and use \(\max(B,2d)^2\le B^2+4d^2\). This also handles segments starting at \(r\). The winning head subintervals pack together with all head-only segments. Actual tail pieces pack together with the remaining tail-only segments. Separately, a maximizing prefix per used root packs across distinct roots.

No two segments of one family contain the same root. Thus **each** squared norm is at most \(\|u\|^2+4\|v\|^2\), allowing different maximizing families.

Pair the two tests with \(x+y,x-y\) and average. Since \(x\) vanishes off the head and the shift is common, the result is \(x(u)+y(v)\le R\sqrt{\|u\|^2+4\|v\|^2}\). Finite unit tests in the two ranges norm \(x\) and the dual tail respectively by density, contractivity and the coordinate formula for the adjoint head. This uses no norm attainment.

Scale those tests by \(A=\|x\|\) and \(D/4\) for \(D=\|\mathrm{tail}\ H\ y\|\). Taking suprema gives \(A^2+D^2/4\le R\sqrt{A^2+D^2/4}\). Handle zero separately before squaring and cancelling. This also proves the radicand is nonnegative. The full-dual argument applies to both types.

On the infinite subtype the embedding preserves norms and addition, and the conclusion concerns the ambient tail of the underlying functional.

### Additional pressure tests

The pooled signs must have total weight one half each. At a gate the pooled coefficient has mean zero because its coordinate in the center vanishes. For nested head suffix sums of opposite signs, the longer can be replaced by their difference segment. Its extra square is at least twice the product of the magnitudes.

Charge every opposite pair to the longer one, weighted by both probabilities. The sum of shorter probabilities for each fixed longer suffix is at most one. This pays at least \(2pn\), where \(p,n\) are the positive and negative first moments of the head sums. Equal suffixes with opposite nonzero signs are impossible.

For positive and negative prefix extrema on two paths, keep the full path whose sign agrees with
the common initial sum, and remove that common part from the other. Its absolute sum cannot decrease.
If one extremum is zero, keep only the other. This proves that the sum of their squares fits in the
packing norm squared. When \(h\) is the larger magnitude and \(l\) the other, the scalar remainder

\[
 \tfrac{10}{3}(h^2+l^2)-(h^2+l^2)-2h^2-(h+l)^2/4
 = (h-3l)^2/12+4l^2/3
\]

is nonnegative. It does not establish an optimal numerical constant.

On a root and its child take \(x=(1,0), y=(s^2,2s), 0<s\le1\). The positive endpoint divides by \(1+s^2\) to a convex combination of the root and path tests. The negative endpoint is bounded by the two singletons with squared weights summing to \((1+s^2)^2\). Testing single coordinates gives head norm one and tail norm \(2s\).

The squared ratio is \(4/(2+s^2)\), ruling out constant one and any larger exponent on the squared-radius gap as \(s\) decreases to zero.

## Tropical execution

For the parameter family with \(a,b>0\) the two initial inequalities are \(z\le\max(x,y)\) and \(\max(y+a,z-b)\le x\). Since \(x>y\), feasibility is equivalent to \(x\ge\max(z,y+a)\). At \(z=0\) the optimum is zero exactly when \(x=0,y\le-a\). Without normalization simultaneous translation changes the cost.

For either ordered pair of rows, \(w=(0,0,b+1-\alpha)\) makes the left side zero and the shifted right side at least one. This witnesses every real shift, including negative shifts.

Both variables have lower rows initially, only column one has an upper. Its sole lower row is zero. After substituting \(y=z\), the first row cleans to bottom and the other reads \(x\ge z+a\). The constant wins since \(a>-b\). Now no variable dominates, so the lone lower pivot remains eligible. Substitution \(x=z+a\) cleans the other row and leaves cost \(z+a\).

Both prestates are bounded, have a lower, have a remaining variable and fail the constant stop test. Hence neither switch nor failure is possible. Deleted columns stay bottom on both sides and in cost. The final state has no variables and stops. Back substitution yields \((a,0,0)\), of cost \(a>0\), versus feasible \((0,-a,0)\).

Specializing to \((a,b)=(1,2)\) gives the supplied forms, points, and both exact cost comparisons.

## Stronger lens bound and source review

The centering argument has a separate check. Use the notation of the proof. Expanding \(\eta+\theta\) cancels the head squares. The mean pairing is \(x(q)=r^2\), so the remaining budget is the actual expected energy minus \(r^2\). For two independent samples the gain from splitting opposite crossings is charged to distinct segments within each sample.

This gives \(\sum_g(\mathbb E|b_g|)^2\le M^2+2\theta\), with the factor two from the two samples. Padding missing gate slots by zeros preserves all squared lengths and products. The mean gate error is \(-\mu\), so the centered product must add \(\mu\cdot c\) to the original error pairing. Taking absolute values costs at most \(MC\).

Subtracting the means costs exactly \(M^2,C^2\) from the squared lengths. Nongate terms keep their original weights.

In the first Cauchy-Schwarz step the squared second vector length is \((M^2+2\theta)+M^2\). In the second it is \((M^2+\theta)+(\eta-M^2)\). This yields \((1+2h^2+C^2)(\eta+\theta)\). For \(t=\sqrt{17}\), multiplying the scalar residual at \(\kappa=(9+t)/4\) by \(4(t+4)\) gives \((h-(t+4)l)^2\). The equality ratio \(l/h=t-4\) is allowed.

This certifies the scalar optimization only. The dual argument uses compactness solely on finite restrictions, whose endpoint norms cannot increase. The displayed three-atom example gives the means \(x=(2,-1,0), y=(-1,2,1)\), energies \(1,13,25\), expected energy ten, errors of mean square three and mean slack two. The squared center norm is five.

The example does not need the individual atoms to be optimal for the endpoint norms.

Both occurrences of every declaration, including all instance and subtype binders, match the pinned ranges byte for byte. The three `uncompiled_source` blocks were reviewed as source, without a package build or a comparator run. In the triangle block the two zero-weight branches in `sliceMap` avoid strictness at an endpoint.

The mass lower bound in the loose branch needs only two distinct cut edges. The matching existence argument is unused. The tropical block expands both finite quantifier domains and preserves the real shift before reducing the finite conjunction.

The nine upstream dependencies of the separate lens block match the pinned Git objects. Their import chain ends at Mathlib and contains no target theorem or proof hole. The challenge definitions occur in `Basic` with additional lemmas and section context. The finite theorem takes the reversed head equalities, as supplied by symmetry and idempotence.

Restricting to the ancestors of the union of the test support and head preserves both filters in the tail pairing. The two subtype coercions in the last application preserve the inherited norm. That block requires the full upstream dependencies, which can be absent from a sparse checkout.

## Operational sieve and reproducibility

The four operational stages and their checks are covered below.

| Stage | Evidence and failure condition |
| --- | --- |
| T1 | Checked exclusions, exact line slices, appendix binders and dependencies. A one-byte change to each of the three files separately caused each verifier to fail. |
| T2 | Checked all 64 local patterns and 18 graph labelings. Tested the opposite edge, loose slice, overlap of atom segments, forced pivots, live cost and column deletion. The inflated crossing payment fails since \(6\cdot18>5\cdot20\). |
| T3 | Checked all simplex supports, the loose half mixture, both orders of the tropical restriction and the normalized epigraph. The independent program covers 27 parameter pairs, 38,022 ancestral splits and 4,725 signed pools. The proof handles the universal quantifiers. |
| T4 | Verified the scalar residual, including failure at \(13/4\) for \((h,l)=(8,1)\). The two-coordinate witness at \(s=1/32\) defeats the proposed squared multiplier \(199/100\). Checked the runtimes and the file inventory separately. |

The programs have no shared implementation or calls between them. The independent program pivots on uncovered vertices, checks affine rank, optimizes complementary path packings by recursion, and pushes sparse monomials through the tropical substitution. The primary program enumerates edge subsets and whole segment families and uses dense forms.

Both use only standard library imports. Syntax inspection found no assertions or floating-point literals. Additional isolated temporary copies were edited under optimization. All nine changes to the independent checks and five to the primary checks failed with the intended diagnostics.

These covered graph counts and lifts, pivots, signs, feasibility, pooled means, the lens coefficient and the exponent witness.

The modes were `-I -B`, `-I -O -B` and `-I -B -W error`. All exited zero with 0 B stderr
and `PYCACHE=0`. Stdout was byte-identical across modes within each row. Detached runs used a
directory with only the script. Only the source comparison changes on detachment.

| Program | Checkout | Stdout bytes | Stdout SHA-256 |
| --- | --- | ---: | --- |
| Primary | present | 306 | `aa20c61a46568a46533f7fea36a1fd5406f86f1ad6a08476e2613320db1b613a` |
| Primary | absent | 294 | `20cd30db60a0dc4a97a5ccfd9e5198e33b5293fa3b77b31ea0c48afd71311186` |
| Independent | present | 355 | `23943581ddd828a51ebdd4896839971ce88f25aa68ab73d47c06cbd249c22f07` |
| Independent | absent | 367 | `ce3ffa77b761769def0a17655359a560833ddd15be021759a4c88ee160ae3c25` |

The release check is `sha256sum -c SHA256SUMS.txt` on the README, proof, sieve, receipt, this audit and both
programs. The manifest excludes itself. Any edit invalidates the corresponding digest and requires
a fresh check.
