# Proof obligations and rejection tests

Status is `uncompiled_source`. The reference is the upstream ComparatorChallenges directory at revision `a2bbc6fd79ca59f967fa6599169d1e688ca75185`.

## T1. Recover each mathematical contract

Check the imports and context, then remove comments before counting declarations. Require the same
namespace stack and theorem text through the start of the proof. A header in a comment fails this
test. In particular a reduction with an extra argument does not establish an unconditional
implication.

Run both verifiers with the strict flag to enforce this distinction. Use separate compilation
contexts for the three declarations of the Euclidean types.

Inspect quantifier order. A Euclidean dimension must work before the coloring
is seen. A matrix witness must exist for each positive real pair. Each entropy
cover must exist at its stated scale before interpreting its natural infimum.
Mutate a binder, the top namespace and the active proof context. Reject the
mutated source even if the original text remains visible elsewhere.

## T2. Remove a necessary step

| Chain | Operation | Failure to look for |
| --- | --- | --- |
| Orbit words | Replace variable count by raw length or the inverse orbit index by the forward image | Distances change or a stabilizer orbit splits |
| Quadratic rows | Remove a negative atom or normalize a law by the wrong convolution mass | A fiber or the signed second moment changes |
| Circle | Reuse the first separator twice | At least one undesired point survives |
| Matrix | Drop the common child parity | An ordered horizontal corner survives away from the shared leaf |
| Entropy | Use a zero polar center or replace a strict power comparison by equality | A polar axis escapes or the log comparison loses strictness |

Run the mutation suites after every change to an affected proof. They identify
necessary checks, without proving that every construction meeting them works.

## T3. Reconstruct the dependencies

1. Profile all other slots. The slot count is independent of the palette. Split a letter by two
   shorter words, then use the smaller stabilizer. Both the action and template inductions have
   decreasing parameters. Reindex orthogonal blocks and divide by the square root of activity.

2. Use an actual right inverse before changing fields. Lift by the adjugate and project to a
   quotient by affine atoms. Mixed differences eliminate the other labels. Dilation extracts the
   quadratic part and tensor cancellation gives a rational finite law. Test the loss bound
   separately.

   Integer multiplicities, fiber bijections and the alternating-product identity supply two scales.
   A cut chosen from the line's active count restores unit scale without recoloring.

3. In the plane, distinct points on the common circle give a nonzero determinant for each triple. A
   singleton needs one linear separator. Separate the other labels in two groups and contract a
   dependence against the ordered product. The spanning premise is unnecessary here.

4. For the matrix, test both directions separately. An edit affects at most one protected selection.
   A clean selection forces propagation between opposite root bits. For the original host, rigid
   signatures and parity recover a deleted position from the corresponding column. The resulting
   count bound and edit bound must hold for the same depth.

5. For entropy, a missed-index bound leaves no short walk for each pair. Charge signed weights
   through the absolute mass, telescope the changes of balls and store labels of pivots. Pairwise
   code collisions define slabs. Verify interior, symmetry and both covers. Compare positive integer
   powers before introducing logarithms.

## T4. Separate reproducibility from acceptance

Compare standard, optimized and isolated reference-free runs per verifier. Require identical output
bytes, empty error streams and no bytecode caches. Check every manifest line against the final
files. A hash covers bytes only. If either strict gate fails, record the missing declaration and
keep the formalization open.

A full release also needs serialized compilation and a fresh kernel check, including dependencies of
all five declarations.

## Operational T1-T4 false-bedrock sieve

Apply these four tests to each boundary before accepting a stronger claim.

- **T1, prototype/bug split.** Reproduce the smallest instance, then break exactly one condition.
  Distinguish an error in the implementation from a failure of the proposed implication.

- **T2, basis swap.** Change the representation while preserving the data. A conclusion that depends
  on enumeration, coordinate names or a chosen witness needs a separate invariance proof.

- **T3, dual/quotient flip.** Reverse the proposed implication or project it to the relevant
  quotient. Identify the information lost and check which direction of transfer is justified.

- **T4, true-bedrock certificate.** Demand the named proof obligation and its rejection control.
  Finite certificates alone do not discharge a universal obligation.

| Boundary | T1, prototype/bug split | T2, basis swap | T3, dual/quotient flip | T4, true-bedrock certificate |
| --- | --- | --- | --- | --- |
| Declaration identity | A commented header survives a text search. Remove comments first. | Restore the upstream scopes in separate files. | Forgetting an extra argument loses a premise. | Compare all five active binders in strict mode. Restore the added lift argument and require rejection. |
| Orbit profiles | A binary parity coloring defeats one active place. | Replace fixed lengths by finite slot types and weighted activity. | Compare the inverse index of a stabilizer orbit with the forward index. | Check slots, splitTemplate and symmetricStep, then fixed activity in orbitImage. |
| Exact distance | A line with two active positions doubles squared distance. | Reindex blocks by a finite equivalence. | Permuting coordinates preserves orbit color but cannot change scale on its own. | Require the cut sum for every possible count. An adjacent cut fails. |
| Field and tensor | A nonzero image need not give a unit upstairs. | Transfer a right inverse through the field embedding. | Apply multiplication to the adjugate correction. Only its projected value is forced. | Check rowLift at a singular complementary projection. |
| Circle rank | Repeated endpoints need a singleton separator. A sixth row can be dependent. | Use ordered products instead of commutative monomials. | Contract a proposed row relation against the two factors. | Require circle_rows and reject reuse of the same pair. |
| Finite law | A scalar moment alone misses a broken fiber. | Replace Laurent coefficients by rational affine atoms. | Pass to the span quotient. Mixed differences and polarization must kill the target. | Check finiteLift, including duplicate labels, and the degree-trimming control. |
| Loss contraction | An exact law can have positive negative-part cost. | Change from a law to a pair consisting of a law and a rational scale. | A dominated functional on the atom span yields a nonpositive quadratic trace. | Require halving via qSeparate and qNoGap. Check zero loss and the empty marginal family. |
| Dominated extension | A candidate value outside the admissible interval fails even for scalar cost. | Split a new vector into an old component and one rational multiple. Treat its two signs separately. | Factor the difference of the extensions through the kernel quotient. | Require qExtend and qFactor, including a chain upper bound. Reject the wrong sign in the interval test. |
| Invariant mean | An individual summand can be unbounded even when the sum is bounded. | Use consecutive translates of the whole expression and compose averages. | Kill bounded translation differences by extending zero under the supremum functional. | Require tinyDiff, upperSmall and qMean. Check both signs and zero step in the telescoping identity. |
| Mixed differences | An arbitrary gradient shift need not kill a label. | Add the opposite evaluation in the intercept coordinate. | Translation invariance keeps the averaged difference while removing one marginal. | Require qShift, qBoundStep and qEliminate for each smaller label set. |
| Real descent | A cubic can have order four differences zero. A linear part survives order three. | Dilate all arguments at once and then halve near zero. | Recover real linearity from local boundedness before using a real basis. | Require qGrowthDiff, qDouble and qExpand. Reject linear and quartic perturbations. |
| Trace and normalization | A signed law with a missing moment breaks the trace. Empty marginal families allow free mass. | Expand in gradient axes and correct mass at the zero row. | Polarize the first coordinate and coarsen all marginal values to zero. | Require qMoment, qDescent and qNormalize. Reject zero trace on a nonzero rank-one test form. |
| Multiplicities | Unnormalized convolution changes the moment. | Clear denominators and enumerate support copies. | Project to individual evaluation fibers and recover bijections by equal counts. | Check clearLaw and the trace correction. Reject a missing atom. |
| Matrix count | Without parity, a horizontal corner can occur away from the shared leaf. | Transport both recursive orders by their own rank maps. | Decode the omitted row from the corresponding column. | Require coincidence and count_bound on the unedited host. |
| Matrix distance | Flipping original copies can create new ones. | Reindex protected cells by the two offsets and their modular sum. | A protected edit determines a seed, a clean seed forces a copy. | Check unique_seed, the two root bits, distance_bound and strict_bound for the same depth. |
| Entropy separation | A projection can collide on one nonzero difference. | Stack integer forms and record the lower-level labels. | Project the tail of a proposed walk after excluding bad indices. | Check the collision count and deletion budget at every recursive level. |
| Entropy coding | A signed cancellation can hide large absolute mass. | Store pivot labels and use a finite net of signed weights. | Equal codes bound the difference against every row, giving the polar slabs. | Require the replacement sandwich, telescoping and the common-code estimate. |
| Entropy infima | An empty family of cover sizes gives no positive logarithm argument. | Enumerate the coordinate product and the code space separately. | Test primal separation against an arbitrary translate and dual containment against the whole body. | Check both covers, positivity and strict integer powers. Equality is rejected. |
| Kernel acceptance | A script can accept a source with an elaboration error. | Compare all modes with and without references. | Hash equality detects byte drift only. | Require serialized compilation and fresh proof checking before claiming acceptance. |
