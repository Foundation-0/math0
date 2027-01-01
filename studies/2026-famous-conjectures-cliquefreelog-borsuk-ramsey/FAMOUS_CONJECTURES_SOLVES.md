# Three mathematical arguments and their formal scope

**One of the three upstream declarations is proved in Lean.** [CliqueFreeLog.lean:16-21](CliqueFreeLog.lean) proves `OAI.CliqueFreeLog.logarithmic_independence_bound` with its exact hypotheses. BorsukNine and EuclideanRamsey have written arguments and partial Lean proofs. The two unproved formal steps are the topological labeling theorem and the construction of balanced lists of affine rows from the tensor criterion.

All 32 modules passed direct Lean 4.34.1 checks with automatic implicit variables disabled and Mathlib revision d13f23b723b8a846827a245b89c10fc7d3f11612. There were no diagnostics. The release status remains `uncompiled_source` pending the separate project build and fresh kernel audit. A clean replay into a temporary directory checked all 111 public theorem declarations. Two additional probes checked the named normality instances. Their dependencies were confined to propositional extensionality, classical choice and quotient soundness.

The statement source is the upstream challenge repository at revision a2bbc6fd79ca59f967fa6599169d1e688ca75185. This is N0, with prior upstream source exposure disclosed. Parts of earlier arguments and formalizations were consulted before the independence instruction arrived. The chapters identify this influence. The Lean modules contain original proofs with challenge definitions as needed. No upstream solution module is imported or distributed. No independent discovery is claimed.

## Exact targets

Paths below are relative to lean/ComparatorChallenges. Quoted headers end at the proof delimiter. Definitions and quantifiers are fixed by the source digests in the primary checker.

### [BorsukNine.lean:25-29](BORSUK_NINE_PROOF.md)

```lean
theorem main_theorem :
    IsCompact projectorSet ∧
    projectorSet ⊆ traceOneSymmetric ∧
    Metric.diam projectorSet = Real.sqrt 2 ∧
    ¬ HasTenSmallCover := by
```

### [CliqueFreeLog.lean:11-16](CLIQUE_FREE_LOG_PROOF.md)

```lean
theorem logarithmic_independence_bound (r : ℕ) (hr : 4 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        G.CliqueFree r → 2 ≤ averageDegree G →
        c * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
          (G.indepNum : ℝ) := by
```

### [EuclideanRamsey.lean:42-45](EUCLIDEAN_RAMSEY_PROOF.md)

```lean
theorem classification {s d : ℕ} (a : Fin s → Space d)
    (hs : 2 ≤ s) (hd : 1 ≤ d) (ha : Function.Injective a)
    (hspan : affineSpan ℝ (Set.range a) = ⊤) :
    Ramsey a ↔ FieldCriterion a := by
```

## Proof guide and remaining formal obligations

### BorsukNine

[Projector geometry](BorsukProjectors.lean) proves compactness, symmetry and trace, the exact diameter and a uniform inner product gap. [Open weights](BorsukLabeling.lean) constructs continuous nonnegative even functions from arbitrary cover pieces, including empty ones. Each unit vector has a positive label and orthogonal vectors have disjoint supports.

[Spectral extension](BorsukExtension.lean) proves continuity, oddness and nonvanishing away from zero for the signed weights of the positive and negative spectral ranges. It also proves recovery on rank one projectors, the kernel obstruction, and realization of a pair of labels given a sign pattern with exactly those two positives. The map uses the maximum of the homogeneous weights over a sphere. The written proof normalizes the two parts separately for its trace calculation. The existence of the required sign patterns and the parity count still need formal proofs.

The intermediate proposition `FacetExistence` in BorsukLabeling.lean asks for a nonempty family of realized four-element sets. Each face of size three must have two distinct extensions. Outside each facet, every pair must occur in two different outside triangles. [The written argument](BORSUK_NINE_PROOF.md) uses spectral splitting, parity on triangulated prisms, and a slice at a maximal support to obtain these conclusions. [BorsukRigidity](BorsukRigidity.lean) now proves this proposition assuming `LabelRigidity` for the full sphere and for the perpendicular sphere at a unit vector. The two uses are linked by restricting a refinement, obtaining the six remaining labels and lifting the two distinct triangles back to the original family. The construction of a refinement with pure facets, pair coverage and even codimension-one incidences remains to be formalized. This is a substantive gap. As the [audit](CONJECTURES_ADVERSARIAL_AUDIT.md) explains, the no-cover conclusion itself implies that no global input labeling can exist, so the conditional theorem leaves an equivalent assertion open.

[Partners](BorsukPartners.lean) proves that realized facets cannot cover ten labels in triples. It deduces pairwise intersection, sharpens lower pair counts to equalities and constructs the four partners. [Incidence](BorsukIncidence.lean) gives the contradiction of ten required occurrences against eight available. Theorem `borsuk_of_facets` at BorsukLabeling.lean:92 combines all these results conditional on `FacetExistence`.

### CliqueFreeLog

[The graph reduction](CliqueFreeReduction.lean) constructs a maximizer on the unit cube. It proves the constant trial weight bound, the drop of the independence number under deletion, induction at a fixed degree bound and the passage to average degree. [Stationarity](CliqueFreeStationary.lean) proves that the maximizer is global, derives the exact variational identity and deletion cost, and bounds the weighted edge mass. Theorem `average_of_triangles` at line 354 proves the target conclusion for any nonnegative constant B satisfying `TriangleEstimate r B`. Its definition counts directed edges and ordered triangles, so the inequality is exactly `6 T ≤ 3 B (2 M)`.

The proof of that estimate is complete. [Perturbation](CliquePerturb.lean) proves a uniform bound on weighted edges between two possibly overlapping sets at every global maximum. [Weighted neighborhoods](CliqueWeights.lean) defines the conditions reused after a split. [Growth](CliqueGrowth.lean) bounds exceptional incidences, including those with very small neighborhood mass. [Groups](CliqueGroups.lean) uses [the volume growth contradiction](CliqueFreeCuts.lean) to partition each neighborhood. Using the maximum of common-neighbor mass and 1/x in the volume lets the construction retain every edge.

[Splitting](CliqueSplit.lean) verifies the projection and bounds the ordered triangles lost by three times the local loss. [Dyadic induction](CliqueDyadic.lean) bounds ordered triangle mass by a constant times ordered edge mass. [CliqueFreeLog](CliqueFreeLog.lean) applies these results to the maximizing weights and discharges the last hypothesis of `average_of_triangles`. The constant is fixed before the graph. [The full written proof](CLIQUE_FREE_LOG_PROOF.md) gives the constants and details. The full declaration passed a separate type check using the original header.

### EuclideanRamsey

[The necessity proof](RamseyNecessity.lean) at line 108 establishes `Ramsey a → FieldCriterion a` for any s at least two with the given affine span. It does not require injectivity or a positive source dimension. [Affine coordinates](RamseyGeometry.lean) transfers inner products on the span of paired differences. [Tensor projection](TensorProjection.lean) gives a bilinear map into the actual tensor ring of the coordinate field. A rational linear functional on a quotient then supplies the forbidden coloring.

[Pairs](EuclideanPairs.lean) proves the equivalence for two points in any dimension. [Coloring and the line case](LineColor.lean) proves the general sum obstruction, the sphere consequence of the field condition and `classification_line` at line 252 for every injective configuration on a line with at least two points.

In the reverse direction [RamseyScales](RamseyScales.lean) proves `ramsey_of_scales`. Given two paths to one free group endpoint with an arbitrarily small ratio of weights, it synchronizes all reciprocal weights. [Words](RamseyWords.lean) gives the definitions, [Endpoints](RamseyEndpoints.lean) uses a compact left ideal and a monochromatic line, and [Compactness](RamseyCompact.lean) transfers the conclusion to a positive finite dimension chosen before the coloring. The formal sufficiency result now starts earlier.

[Completion](RamseyCompletion.lean) defines `BalancedRows`, asking for two lists of affine rows with equal evaluation multiplicities at each configuration point, signed gradient Gram matrix equal to the identity, and arbitrarily small trace on the negative list. Appending common rows from the ordered two by two minors gives two configurations at different scales related by pointwise coordinate permutations. [Pair fitting](RamseyFit.lean) lets the correction paths hit any two prescribed points by scaling and reflection. [Corrections](RamseyCorrection.lean) isolates a coordinate at a finite depth of the derived series. [Fractions](RamseyFractions.lean) pays for these operations by the sum of the two paths' squared scales.

[Averaging](RamseyAverage.lean) reaches the required depth by multiplying all translates of a row. [Budget reduction](RamseyBudget.lean) bounds the cost divided by degree by an arbitrarily small positive number. [Permutations](RamseyPermutations.lean) proves `scales_of_permutations` and then `ramsey_of_balanced_rows` at line 84, giving the full Ramsey conclusion for injective configurations satisfying `BalancedRows`. The missing implication is `FieldCriterion a → BalancedRows a`. [Sections 2 and 3](EUCLIDEAN_RAMSEY_PROOF.md) treat the required lattice lift, smoothing, and discretization in writing. The group argument alone cannot supply this arithmetic input.

## Reproducible finite evidence

The primary script enumerates all 1024 selections of one of each pair of complementary triples. The 12 systems with double pair coverage yield 15552 ordered maps, including repeated partners. Exactly 6912 have minimum load zero and 8640 have minimum load one. The real diameter computation is tested with normalized integral projectors including antipodal and orthogonal inputs.

For graphs the check expands weighted closed-neighborhood deletion on all labeled graphs of orders one to five with a rational weight vector at each order. The diamond missing edge 23 has weights 1,2,3,4 and edge and triangle masses 23 and 14. Splitting vertex 0 into groups {1,2} and {3} reduces ordered triangle mass from 84 to 36 at local cost 16, proving that the factor three in the loss estimate is sharp. Replacing it by two fails. All 1099 graphs are also split using the residue of (u+1)v modulo three for the group of v at u. Each ordered edge must occur exactly once after projection. The rate identity is tested at three rational values of the ceiling parameter, eight choices of r and three choices of x. The four-cycle attains the degree threshold. The split test uses the strict lower bound 8/3 on the exponential base from the first four series terms.

For the quadratic field example, evaluate at plus and minus the square root of two. Take the constant entry to be minus the tensor square of that root, both mixed entries zero and the spatial entry one. Perturb the constant by the difference between the two copies of the root. Multiplication kills the perturbation yet the tensor equation detects it. For the rational pair plus and minus one, the two lists of rows have gradient square sums 50 and 18 and equal evaluation multisets. Normalizing both by the square root of 50 gives squared scale ratio 9/25. For three consecutive points the second difference of a monic quadratic is two, so no such quadratic vanishes on the triple. The tests and injected errors are diagnostics. The chapters carry the universal reasoning.

The cover test also checks the limiting open radius at 32 normalized diameters. For every graph in the sweep the perturbation test substitutes rational values for the formal logarithmic increments. This checks algebra only. Degree tests include stars with one extra edge and complete balanced bipartite graphs with isolates.

The projection test works over the quadratic field generated by the square root of two, extended by the square root of three. It checks 4096 instances of scaling the two arguments separately. For the 990 ordered triples of distinct thirds with numerators from minus five to five, the verifier translates a rational isometric image and evaluates the coloring on all three points.

The spectral test takes $f_i(u)=\max(2u_i^2-1,0)$ for four coordinate directions on the unit sphere. These are test functions and do not cover the sphere. For a diagonal block $A$, the homogeneous extension at $Ax$ is at most $|(Ax)_i|$, since $2t^2-1\le t$ on $[0,1]$. At the basis input $e_i$ it equals $|A_{ii}|$. The checker evaluates the squared expressions on all normalized nonzero ternary directions and recovers signed squares from both blocks for 81 diagonal matrices. Changing subtraction to addition must fail.

The ordered minor identity is checked on 7380 vector pairs of dimensions one through four over the alphabet $-1,0,1$. Dropping the factor $1/2$ fails on two orthogonal unit inputs. In dimension $d$ take the sign vectors and, for each coordinate $j$, high evaluations $\pm n x_j,\pm x_j$ and low evaluations $\pm n,\pm x_j$. The squared normalization divisor is $2n^2$. The signed gradient matrix after normalization is the identity, and the low trace is $d/n^2$. The checker tests all sign vectors, then the completed forms on ternary displacements at $n=1,2,10000$ and $1\le d\le4$.

The group test starts with six distinct letters indexed by the permutations of three symbols. Four rounds of the product over all left translates check every right translate by free reduction. In each product, locating the identity index and conjugating the remaining suffix gives a cost certificate of $5^k$ for degree $6^k$ at round $k$. These are costs of the chosen expressions. Replacing the final inverse by its positive letter must fail.

See the [sieve](REVIEW_PROCEDURE.md) and [independent audit](CONJECTURES_ADVERSARIAL_AUDIT.md) for acceptance conditions and outstanding work.
