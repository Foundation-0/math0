# Adversarial source audit

Status is `uncompiled_source`. All five requested theorems have active upstream headers and proof
bodies. The audit covers 8,016 lines across the five source files. No compiler, kernel or proof
dependency checker was run. A matched source header gives no assurance of successful elaboration.

The independent checker uses only the five candidate sources, optionally the upstream files, and the
Python standard library. Its finite calculations use integers and rational numbers.

## Scope

The reference is the upstream ComparatorChallenges directory at revision
`a2bbc6fd79ca59f967fa6599169d1e688ca75185`. I read the complete upstream files. The checker pins
each original file, its declaration prefix including imports, its literal theorem header through the
proof introducer, and its namespace and section stack.

The Mathlib source checks use revision `d13f23b723b8a846827a245b89c10fc7d3f11612` from the upstream
package declaration. The three Euclidean sources each declare the same common names. Audit them in
separate environments.

## Independent finite checks

- All 256 binary colorings of three-bit words have the two-active-place construction. Parity rules
  out one active place. The permutation test enumerates all 24 permutations on four symbols, checks
  stabilizer fibers and rejects reversed multiplication. A repeated-letter split tests the unordered
  halves.

  Sign cubes include the zero-dimensional case and the rank-seven eight-point example.

- Every nonempty subset of six explicit translated circle points has ordered quadratic rank equal to
  the smaller of its size and five. Separating affine products isolate each of up to five rows. Six
  independent rows and a repeated point both fail. The simplex tests full affine span separately.

- A product ring with a singular second projection tests the adjugate identity without inverting the
  lifted determinant. A signed lattice example checks both evaluation fibers, the first three moment
  orders, a nonzero third-order error, the three-term convolution identity and the two boundary
  faces.

  Seven nonempty masks exercise the cut formula for squared distances 20 and 2. These examples do
  not supply a general lift or a smoothing estimate.

- A square law has two signed copies of a normalized moment minus one translated copy. Its negative
  gradient cost starts at two. Averaging with a translate by each of 1, 2, 4, 8, 16 and 32 halves
  that cost at every step. I checked the total, all four labeled marginals, every entry of the
  moment matrix and the rescaled integer law at each step.

  A zero shift fails the cost check. Empty labels require a separate mass correction, and a repeated
  label is also tested.

- A fourth mixed difference uses one direction in each of the four evaluation kernels. It has zero
  moment and zero marginals. Omitting the first intercept correction breaks a marginal. Adding a
  rational multiple of this difference to the square law tests the trace identity against a
  nondiagonal quadratic form.

  A positive form fails domination and a bounded truncation fails dilation. Finite translates with
  offsets 1, 1 and -2 verify the telescoping boundary at three lengths. Deduplicating the sums
  breaks that identity.

- The matrix checker reconstructs all 4,356 entries independently by rows and by index arithmetic.
  It checks the 32 bit words, the corner, both signatures and all 16 local propagation states.
  Removing any propagation mode admits a bad state.

  At depths one through four it enumerates ordered block roles, offsets by multiplicity, the
  protected coordinate bijections and all repair budgets for the original tree. It separately
  enumerates both axis orders and all three tree offsets for the chain variant. These restricted
  counts do not prove that every copy has the required roles.

- The entropy checks test disjoint array rows over a prime field, including repeated indices within
  a tuple, and a separate projective line over five elements. For the natural-number construction,
  all 120 pairs of binary two-by-two arrays are tested for projection collisions, deletion budgets
  and every binary intermediate array for a two-step walk.

  The signed example tests reachability, pivot selection, ball inclusions, signed weights, negative
  rounding and telescoping.

- A separate cover example uses dimension 12, `a = 101/100`, `b = 3/2` and the cube of radius
  `21/20`. The coordinate intervals covered by centers at signs give a primal cover. Its 4,096
  corners are pairwise separated by more than two. For a point of the polar of the unit cube let `t`
  be its largest absolute coordinate.

  Subtracting the matching signed unit vector divided by 12 leaves absolute mass at most `min(12t,1)
  - t + |t - 1/12|`. Testing the three endpoints of the two affine segments proves the required
  bound for all such vectors. The 24 dual centers give `24^2 < 4096`. Missing a center fails at an
  axis. This witness covers one parameter pair.

## Source controls and limits

The scanner blanks line comments and nested block comments before counting active declarations. It
rejects forbidden proof tokens, unsupported syntax, unbalanced delimiters, extra imports, changed
prefixes, scope drift, missing or duplicated headers, a reference to the target inside its proof and
unreviewed bytes.

Source fingerprints bind the audit to the reviewed versions. They cannot establish that an arbitrary
proof is valid. Ordinary and strict runs both require all five literal targets to be active.

The negative controls include a restored conditional theorem under a commented original header, a
false premise, an included section assumption, a broken contraction call and a missing use of the
completed lift. The checker inspects named dependencies within the lift proofs and binds all other
edits to a fresh manual review through the five fingerprints.

Without the reference directory only live comparison is skipped. A partial or altered reference tree
fails closed.

## Declaration findings

| Original file and lines | Active declaration in the proof file | Result |
| --- | --- | --- |
| EuclideanRamseyTransitive 19-25 | `subset_of_finite_transitive_ramsey` | Exact header |
| EuclideanRamseyQuadratic 31-38 | `spherical_quadraticIndependent_ramsey_all` | Exact header |
| EuclideanRamseyCircle 21-24 | `at_most_five_circle_points_ramsey` | Exact header |
| MatrixRemoval 63-71 | `no_polynomial_removal_bound` | Exact header |
| MetricEntropyDuality 45-53 | `exists_entropy_duality_counterexample_with_covers` | Exact header |

The Quadratic and Circle targets both apply `spherical_real_rows_ramsey_of_lift` with the proved source term `AffineLift.tensorToScales`. The conditional helper remains internal to the argument. Neither upstream theorem takes an extra hypothesis. The source scan found zero active `sorry`, `admit` or `axiom` tokens.

### Review of the contraction

1. `finiteLift` uses a quotient by the rational span of affine atoms. Differences isolate an
   evaluation, dilation removes degrees above two and polarization gives a rational bilinear form
   for the tensor relation. Grouping repeated points by their images avoids an injectivity
   assumption here. This supplies the moment and zero evaluation marginals.

   The signed cost needs a separate argument.

2. `qSeparate` assumes a positive lower bound on this cost. For a rational law and scalar, the
   linear map takes their moment and marginal data minus the scalar times the target. On its kernel,
   a positive scalar can be divided out and a nonpositive scalar gives the bound directly.

   `qExtendStep` takes a value between the lower and upper constraints, using both signs of the new
   direction. `qExtend` takes a maximal dominated extension by directed suprema. Factoring the
   difference through the map gives a functional taking the positive lower bound on the target.

   Testing the two signs of a single atom bounds its value between minus its gradient energy and
   zero.

3. `InterceptMean` composes finite translations to suppress bounded differences while preserving
   earlier uniform bounds. The real sublinear extension is applied to the supremum on the space of
   bounded functions. The arbitrary algebraic extension outside that space is used only for linear
   identities.

   Bounds and translation invariance in `qMean` apply to bounded inputs. `qEliminate` averages the
   complete atom functional, since individual marginal terms may be unbounded. Correcting each
   increment by its intercept kills one marginal per step. `qTranslate` checks the target for each
   translate before taking the mean.

4. `qGrowthDiff` applies a scalar growth contradiction to iterated differences. At each degree above
   two the dilation multiplier exceeds four. Halving the input in `qDouble` removes the linear term
   using the quadratic bound at zero. In `qExpand` the polarized additive map is bounded on an
   energy neighborhood, giving continuity and real linearity.

   Scaling the intercept axis forces its coefficient to vanish. `qMoment` polarizes the supplied
   moment on the coordinate axes, and `qDescent` contracts it with the diagonal to give a
   nonpositive trace. This contradicts the positive separator via `qNoGap`.

5. `qNormalize` puts the remaining mass at the zero row, with zero added cost. This handles empty
   label sets and also covers the branch where the initial loss is zero. In both `qSeparate` and
   `qNormalize`, explicitly rewriting the singleton loss first avoids a conflict with the
   simplification of a negative singleton. `halving` now feeds `smoothing_of_halving`.

   Iteration gives a strict cost bound for every positive tolerance, and `clearLaw` converts it to
   integer multiplicities. No target assertion is used to establish the lift.

## Review of proof terms

I reviewed the files through their final scope closures, including the duplicated source sections.
Both copies of the real-row section were identical, as were all three copies of the orbit section.
The checks below describe source-level reasoning.

Remaining elaboration risks include instance inference on local finite types, reduction through
local abbreviations, simplification of dependent cases and tactic resource limits.

- In `OrbitWords`, fixed activity precedes the palette. The slot lemma needs a finite slot type
  because its first palette includes functions on every slot. The added `[Finite L]` supplies this.
  The empty case uses the empty position type.

  Composition multiplies activity and the split counts every first-half position plus exactly one
  occurrence in the second half. The stabilizer acts by left multiplication and reads the inverse
  image of the distinguished index. Both fixed-point rewrites now restore the right side of the
  equivalence. The recursive measure is the cardinality of a strict subtype.

  The final word embedding uses the reciprocal square root of the positive activity, an extra
  coordinate for dimension zero and a single ambient dimension before the coloring. Range inclusion
  supplies indices and positivity supplies the label for the common color. Neither injectivity
  premise needs to be used.

- In the real-row section, `Matrix.vecMul_injective_iff`, the left inverse of the row action and
  reversed composition in `Matrix.toLinearMapRight'_mul` give a right matrix inverse. Mapping this
  inverse into the reals preserves independence. The adjugate correction uses the determinant's
  image one. It never divides in the tensor algebra.

  The pure tensor calculation now reduces by definition, avoiding an extra explicit base field
  argument to `lmul'_apply_tmul`. The line step uses the nonempty variable support in the finite
  Hales-Jewett theorem. Label-dependent coordinate permutations leave each word in its orbit. The
  cut weights are fixed in advance.

  The alternating-product identity gives the common correction energy, while equal evaluation fibers
  give the required permutations. The square example in the checker tests these identities and
  deliberately fails an overly strong trace bound.

- Circle uses a noncollinearity determinant, handles repeated endpoints with a single linear
  separator and pads empty groups by the constant one. The at most four other indices split into two
  groups of size at most two. Testing against the product of the two lines uses ordered coordinate
  pairs. This route avoids assuming full affine span for one or two points.

- Matrix uses a chain of width `(516*h+2)*2^h`. Two signed paths meet at the leaf. The lexicographic
  comparison uses the corrected order lemma. The leading inequality submatrix, layer constraints,
  unit signatures and parity force coincidence of the two positions at index 64 before transport.
  Omitting that row yields the upper bound `n^131`.

  The protected selections use two offsets and their modular sum. A protected edited cell determines
  the selection, while propagation from the first root contradicts the last root for every safe
  selection. The sentinel in the minimum is above the lower bound.

  The depth estimate uses `2*ceil(C)`, then monotonicity of real powers for a base in the open unit
  interval gives the strict comparison. The exact checks include fractional exponents by integer
  domination.

- Entropy keeps the four original imports and universe declaration. The draft replaces the field
  determinants with iterated integer projections and uses a compact net for weights. The stacked
  labels preserve projected walks. Deleting colliding projections and the union of all inherited bad
  indices meets the deletion budget.

  Surviving labels make the step relation reflexive. The replacement radius grows by the recurrence
  `r' = 3*r+2`. The error telescopes, and equal codes give a bound of eight before rescaling by
  `3/s`. The code count has a strict exponent gap. The body is the intersection of the radius-three
  closed ball with the collision constraints.

  The small ball gives interior, compactness yields a primal net and a representative in each used
  fiber supplies the dual centers. A witnessed natural minimum and zero membership rule out the
  empty dual cover before taking logarithms.

For the new contraction I checked Mathlib's `LinearAlgebra/LinearPMap.lean` 242-245, 586-602 and
676-698, `Order/ConditionallyCompleteLattice/Basic.lean` 276-278,
`Analysis/Convex/Cone/Extension.lean` (real dominated extension),
`LinearAlgebra/Basis/VectorSpace.lean` 289-292, `Analysis/Normed/Module/Basic.lean` 774-778,

`Topology/Instances/RealVectorSpace.lean` 26-37, `Algebra/Group/Finsupp.lean` 484-486,
`Data/Finsupp/SMul.lean` 181-187 and `Algebra/Order/GroupWithZero/Basic.lean` 882-883. The rational
extension in the source is separate from the real one.

The source comparisons included Mathlib's `LinearAlgebra/Matrix/ToLin.lean` 185-252,
`RingTheory/TensorProduct/Maps.lean` 767-774, `Data/Matrix/Mul.lean` 812-889 and 1283-1285,
`Combinatorics/HalesJewett.lean` 175-192 and 448-451, `Analysis/InnerProductSpace/PiL2.lean`
156-167, `Data/Fin/SuccPred.lean` 661-663, `Analysis/SpecificLimits/Normed.lean` 184-186,

`Analysis/SpecialFunctions/Pow/Real.lean` 643-645 and `Topology/MetricSpace/Pseudo/Basic.lean`
263-268.

## Reproduction

Both checkers were run in normal mode and at optimization levels one and two with bytecode disabled,
using different hash seeds. A fourth run used isolated mode with site initialization disabled. For
each checker I repeated the runs in a fresh directory containing just that script and the five
sources.

All ordinary and strict runs returned zero with zero bytes on standard error and no bytecode cache.
The outputs were byte-identical across modes and across presence or absence of the reference
directory for each checker.

| Script | Output bytes | SHA256 of standard output |
| --- | ---: | --- |
| `verify_lean4_wave4_independent.py` | 692 | `16d4b966bd442a8517f237634de21773e0fbd3cf7c9748bdbf61466372d96f4c` |
| `verify_lean4_wave4_static.py` | 433 | `de1ce061cffb6ae4db0485b1b703b2558fb35f9acbea98011db657504a40fe55` |

Each checker had 16 successful runs across both flag settings, four modes and two reference layouts.
A partial tree and an altered upstream file were separately rejected by the independent checker.
Elaboration and kernel acceptance remain unverified. Both syntax trees had zero assertion statements
and zero floating-point or complex literals.

Manifest verification is reported separately because this document is itself covered by the
manifest.