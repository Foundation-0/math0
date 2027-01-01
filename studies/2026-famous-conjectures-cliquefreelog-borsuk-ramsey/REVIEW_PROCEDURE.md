# Operational T1-T4 sieve

Use these four tests in order. On a failure, retain the smallest counterexample or the exact missing implication, correct the argument, and rerun from the earliest affected test. Acceptance of a numerical identity alone never advances a missing proof.

## T1. Match the proposition

Read the declarations and definitions together. The primary checker pins three full source digests and extracts the exact spans from the upstream challenge repository when the reference tree is present. Its list of 43 excluded stems must have 43 distinct entries and empty intersection with the selection. With no references, skip only that comparison. The independent checker also checks the six unselected files.

| ComparatorChallenges file and lines | Decisive obligation or reason to stop |
| --- | --- |
| BorsukNine.lean 7-29 | Keep arbitrary subsets of the projector set, all ten indices and strict real diameters. |
| BallPacking.lean 20-38 | Sufficiency requires smooth symplectic embeddings on neighborhoods and disjoint closed images, for every allowed dimension. |
| BallPackingNecessity.lean 22-40 | Volume misses the strict pair inequality. At dimension three and capacities 1/2, 1/2 in capacity 1, the sum of cubes is 1/4. |
| CycleCliqueRamsey.lean 12-26 | Include the separate value 6 at (3,3). A construction alone cannot establish the least universal threshold. |
| CliqueFreeLog.lean 7-16 | Fix c from r before choosing the finite graph. Include average degree exactly two. |
| EuclideanRamsey.lean 9-45 | Choose dimension before coloring. Test the entire tensor equation before applying multiplication. |
| ErdosReciprocal.lean 7-31 | Divergence must force every finite length with positive step. A bounded-length search cannot do this. |
| HadwigerCounterexample.lean 10-51 | Both conclusions matter. One finite graph cannot supply all minimum orders. |
| ListHadwiger.lean 7-30 | The same natural constant must handle every nonempty finite graph and arbitrary color type. |

Three targets were selected for full mathematical treatment. The other six carry no proof claim.

## T2. Remove the first unsupported implication

* For Borsuk, pairwise nonorthogonality in a color class alone does not give open neighborhoods. Start with the uniform strict diameter bound. Check the radial extension for singular matrices, then the local replacement at each facet. A count on one sign region without an odd global map fails this test.
* For the graph theorem, a local stationary point does not justify the perturbation in (2). Use a global maximizer. Check overlap of the two sets in (3), use the degrees before cutting and the floor 1/x in (7), and charge an edge only when its first group is removed. Recheck that the projected edges remain injective before reusing (3).
* For Ramsey, the tensor obstruction uses rational linear maps. Replacing the field tensor square by the field loses information. Verify descent, simultaneous lifting modulo the cube of the augmentation ideal, exact preservation of coset sums, and identical endpoints at every scale. Check that the use of compactness yields one finite dimension for all colorings.

For the extra formal steps, check that positive and negative ranges contribute disjoint supports even at singular operators. A proof of pair realization from the two-positive sign condition still needs a topological proof of that sign condition. For the Euclidean construction, prescribe coincident points at scale zero, track the normal closures under translations, and bound the combined squared scales of the two paths representing each correction. An inverse used in the group must be realized through common factors or by exchanging the two paths in a fraction. In the completion step keep the actual negative trace distinct from its strict upper bound.

## T3. Test boundaries and inject errors

Run both programs from a directory containing the source files and reports. The primary checker flips the projector distance coefficient, changes the triangle term in the deletion cost, changes one affine row, and injects an undetectable-after-multiplication tensor error. It additionally injects disallowed imports and placeholder text in memory. Each mutation must fail for the expected reason. The partner search includes repetitions. Exercise both sides of the degree cutoff, the formal perturbation expansion and its reversed quadratic sign, and the limiting radii of the open labels. In the projection test change the coefficient three to two, and in the line test repeat an input or reverse one coefficient. Each should be rejected. The graph sweep includes isolated vertices. Check all lifted ordered edges and the factor three in the loss inequality. The weighted diamond must fail with factor two. Test the rate identity with a symbolic ceiling specialized to rational values. The full graph theorem must fail the independent source check when average degree two is excluded. The Euclidean scale sweep includes both endpoint values of the variable-position count. Reject any reading of these samples as universal quantification.

In the diagonal spectral test flip the negative sign, and in the ordered minor test remove the division by two. Test all sign vectors in the twelve box examples and check that the signed gradient difference and both completed forms have the prescribed scales. For the six group translates, mutate the terminal inverse, check that the resulting word differs after free reduction and verify the cost of the displayed expression even when further cancellations are possible.

## T4. Verify the deliverable

For each program run the following modes with standard output and error captured separately. Require exit zero in all modes, identical output bytes within each group, empty error streams and no bytecode cache. Repeat in a temporary copy of the package without the reference tree. Compare the manifest against every other file in the package.

    python3 -I -B verify_famous_conjectures.py
    python3 -I -O -B verify_famous_conjectures.py
    python3 -I -B -W error verify_famous_conjectures.py
    sha256sum -c SHA256SUMS.txt

Repeat the three interpreter invocations for verify_famous_conjectures_independent.py. Inspect Lean declarations against the exact signatures, independently of the source scans. All 32 files passed direct Lean 4.34.1 checks with `autoImplicit=false` and Mathlib at d13f23b723b8a846827a245b89c10fc7d3f11612. For replay, put the pinned Mathlib environment and a temporary directory on the module search path. Run Lean directly with the output file in that directory for each module. Files in each row can be checked independently after the previous rows.

1. BorsukProjectors, BorsukIncidence, CliqueFreeCuts, CliqueFreeReduction, CliqueWeights, EuclideanPairs, RamseyWords, RamseyCorrection
2. BorsukPartners, CliqueFreeStationary, CliqueGroups, CliqueGrowth, CliqueSplit, LineColor, RamseyGeometry, TensorProjection, RamseyCompact, RamseyEndpoints, RamseyAverage
3. BorsukLabeling, CliquePerturb, CliqueDyadic, RamseyNecessity, RamseyScales, RamseyBudget
4. BorsukRigidity, CliqueFreeLog, BorsukExtension, RamseyFit
5. RamseyCompletion, RamseyFractions
6. RamseyPermutations

Use the original graph theorem header as an example and supply `exact logarithmic_independence_bound r hr`. This passed. Inspect theorem dependencies including `logarithmic_independence_bound`, `borsuk_of_rigidity`, `ramsey_implies_field`, `classification_line`, `spectralLabels_pair`, `ramsey_of_scales` and `ramsey_of_balanced_rows`. Only propositional extensionality, classical choice and quotient soundness are allowed. Check the premises of each theorem as well as its dependencies. Two formal gaps remain, namely `LabelRigidity` and the construction of `BalancedRows` from the tensor condition. Require all three exact declarations, the project build and a fresh kernel audit before issuing a theorem seal.
