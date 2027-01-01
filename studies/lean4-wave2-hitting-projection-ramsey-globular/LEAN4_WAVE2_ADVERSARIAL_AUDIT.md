# Adversarial audit of four uncompiled sources

Status is `uncompiled_source`. This is a line review, a check of the import graph and a suite of exact finite regressions. No elaborator, compiler or kernel ran. Resolution of implicit arguments, tactic success and resource limits still require a serialized build and a fresh kernel check. A pass below concerns the static audit only.

## Scope and provenance

I read the four complete statements in `openai/math` at `a2bbc6fd79ca59f967fa6599169d1e688ca75185`. The paths in the first column are relative to `lean/ComparatorChallenges/`. The project pins version 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` and disabled automatic implicit parameters. I inspected source at the pinned revision. Each upstream proof hole is outside the statement being compared.

| Reference and complete extent | Target lines including hole | Local theorem | Public name under OAI |
|---|---:|---|---|
| FormulaHitting.lean 1-66 | 57-62 | FormulaHittingProof.lean 132-136 | NCHitting.universal_hitting |
| ProjectionVolume.lean 1-61 | 45-55 | ProjectionVolumeProof.lean 40-49 | Paper092.product_counterexample |
| EuclideanRamseySpherical.lean 1-28 | 19-22 | EuclideanRamseySphericalProof.lean 179-181 | EuclideanRamsey.ramsey_cospherical |
| GrothendieckElementaryExpansion.lean 1-476 | 465-472 | GrothendieckElementaryExpansionProof.lean 100-106 | Grothendieck.elementary_expansion |

The first, second and fourth modules extend the original import lists with lower-level support from the same upstream repository. The Ramsey file retains the statement's definitions.

The other three use the corresponding imported `Model.lean`. Importing the challenge placeholders into the same environment would duplicate names. The original comparison modules and these candidate solutions belong in separate environments.

I compared each of the 106 local support files to its upstream Git blob. Each has an added status comment and the original source following it. This is substantial reuse of the published formalization.

The four local targets have no dependency on a supplied proof of the same named theorem. The independent verifier checks the entire local dependency graph, forbids target references in that graph and pins the reviewed files. External library implementations are outside this graph.

## Formula hitting

I reviewed `FormulaHittingProof.lean` lines 1-160. The two original imports, `universe u_2`, explicit `F : Type u_2`, field and characteristic-zero instances, matrix scalar map and rational cast in the conclusion are intact. The support model agrees through the generator definition. The helper section ends before the public declaration, so its field variables do not enter the target.

- Lines 23-48 use exactly the one-state and two-state reductions used by `Representation.lean` 296-300 and 319 onward. The binary state types are sums for both operations. The count with one extra unit per scalar leaf gives the needed bound without treating a zero scalar as a missing leaf.

- Lines 51-65 use `Nat.choose_le_choose` with the lower index first. Mathlib `Data/Nat/Choose/Basic.lean` 110 and 351 give the product in the order needed by the rewrites. The nonlinear comparisons are supplied before linear arithmetic. The strict bound permits subtracting one from the integer upper bound.

- Lines 73-111 have the contract identity in the right direction. `Multiplicity.lean` 57 onward takes the denominator, numerator, two vectors and fundamental matrix before the degree, nonvanishing, unit, system and output conditions. Faithfulness handles nonzero output, which is also needed before converting the extended natural order.

- Lines 113-156 handle the exceptional matrix by its only entry. For other positive inputs, the dimension rewrite requires the proved product bound. `JetMatrix.lean` 28 and 116 reduce matrix nonvanishing to a strict jet bound. The existential coefficient witness is used to refute equality of functions to zero.

The independent recurrence solves `(t+a)y' = x` coefficient by coefficient. It checks entries against the triangular formula, enumerates 1,055 ordered formulas through size five on five leaves, and computes exact residual ranks for the 798 nonzero expansions.

It checks leading determinants, nine sharp linear examples and a delayed first-column hit of degree five. Reversing the letters changes that hit to degree three. A second column already survives at width five. An ordinary triangular matrix at dimension one loses the variable.

## Projection volume

I reviewed `ProjectionVolumeProof.lean` lines 1-77. The original measure, pointwise and real inner product scopes are present. The imported model retains the hyperplane subtype measure and both real-volume conversions. No inference from positive real volume to finiteness is needed locally.

- Lines 22-30 use `ProjectionReconstruction.lean` 8-13 with compactness, nonemptiness and convexity in that order. The real brightness in `ProductBrightness.lean` 65 and support in `ProductZonotope.lean` 69 have matching denominators and block sums.

  The support equality is reversed before transitivity. The volume is already a real identity at line 92 of that file. The use of these results leaves no local integration or measurability premise.

- Lines 32-38 use the real volume of the product, the square of the reciprocal factorial. Lines 50-61 use the factorial identity with the explicit inequality argument required by `Data/Nat/Choose/Basic.lean` 171. The real gap is 335380. The nested convex body result from `SimplexGeometry.lean` 67 includes interior nonemptiness.

- Lines 62-71 remove two strictly positive divisors in order. Natural subtraction in dimension 20 reduces to 19. The final product has the orientation required by the last conjunct.

The finite tests compare support maxima with signed facet determinants on four direction grids including zero, check cell coverage at ties and sum the absolute maximal minors of each block.

Exact rational normalization agrees with the binomial expression for dimensions 2 through 12 per block. The ratio at 10 is 22355476/22020096. Dropping the diagonal, using exponent 18 or using dimension 9 changes the answer. These finite tests do not establish measure identities.

## Euclidean Ramsey

I reviewed `EuclideanRamseySphericalProof.lean` lines 1-216. The `TensorProduct` scope and implicit natural parameters are unchanged. The additional real inner product scope is active for the helpers. The empty case is disposed of before choosing a base index. Injectivity is unused, as allowed by the stronger argument.

- Lines 24-92 use the real linear map with a free constant term. The quotient reduction follows `LinearAlgebra/Quotient/Defs.lean` 98 and 233. `Module.Projective.exists_dual_eq_one` in `LinearAlgebra/Dual/Lemmas.lean` 213 takes the semifield explicitly and the nonzero vector implicitly.

  Applying it to the quotient class yields real weights. The center and radius are in the order specified by `Geometry/Euclidean/Sphere/Basic.lean` 149. The square comparison uses nonnegative distances.

- Lines 95-127 transport via two separate applications of `inner_sum_smul_sum_smul_of_sum_eq_zero` at `Analysis/InnerProductSpace/Basic.lean` 633. Each application uses vectors from a single space. The resulting real norm differences can be compared across dimensions. The weighted-distance expansion uses the real left scalar rule, avoiding conjugation.

- Lines 130-177 keep signed integer floors for the offsets. The natural floor is confined to the nonnegative bin argument. Mathlib `Algebra/Order/Floor/Semiring.lean` 41, 47 and 63 give the required inequalities. The weak error bound suffices because twice the number of points is strictly smaller than the bin count. Both possible integer sides of the half-integer gap are checked.

- Lines 179-210 specify the number of colors before invoking Ramsey. `le_self_pow₀` takes the lower bound and the nonzero exponent in this order. `Fintype.card_fun` raises the codomain cardinality to the domain cardinality. Injectivity of the encoding supplies equality of each bin, including the coordinate indexed by the point itself.

Exact rational copies of 15 nonuniform or uniform triples under isometries and translations give 1,575 tests. The verifier checks the three weight identities, pairwise distances, 343 encoded triples of bins and separation. One bin and removal of the factor one half both fail on a translated triple. The general argument allows arbitrary real weights.

## Globular elementary expansion

I reviewed `GrothendieckElementaryExpansionProof.lean` lines 1-132. The imported `Model.lean` adds auxiliary lemmas and places the final model definitions under a reopened `GlobularTheory.Model` namespace. Comparing the definitions after qualifying those names gives the same types and bodies.

In particular components are a quotient by joining, the parameter `k` represents loops in degree `k+1`, and weak equivalence quantifies over every basepoint and every natural index. The universe list is `u v w`, with the theory at `v`. The public theorem retains cellularity of X, both disk arrows, the inclusion and the pushout square.

- Lines 22-69 prove an auxiliary statement for arbitrary X. The retraction from `Cutoff.lean` 239-245 satisfies `i ≫ r = 𝟙 X`. The inverse on representatives fixes the base cell using `Model.lean` 461-467 and carries joins via line 39. Mathlib `Data/Quot.lean` 83-84 supplies two implicit representatives followed by the relation proof.

  The inverse equations reduce on quotient representatives to subtype extensionality and the corresponding equation of cells. The order of functions in `RightInverse` reverses that of `LeftInverse`. The right inverse on cells uses `Colimits.lean` 72-78, which requires a strict bound below the attachment dimension.

- Lines 75-96 transfer a boundary witness across the comparison square. The domain comparison is bijective through degree d. `Fillers.lean` 57 needs only lower indices for the boundary. The codomain comparison must be surjective at d+1 to lift a joining cell and injective at d to recover its faces.

- Lines 100-128 discharge the actual all-degree requirement via `Cutoff.lean` 26-65. For each d the choice `q = max n (d+1)` supplies both bounds. The unit square comes from naturality of the adjunction in `Colimits.lean` 336. The low bijections at line 293 apply up to and including q.

  The essential use of cellularity occurs in `CutoffExpansion.lean` 83-87, with explicit arguments in the order coherator proof, cutoff, attachment dimension, inequality, cellularity, three arrows and square. This lower result concerns the reflected map. The lift back to the original map is essential.

The supplied paper argument leaves higher surjectivity unresolved. The candidate addresses that gap for the cellular target using the separate cutoff development. For arbitrary X, the auxiliary result here gives split injectivity at all degrees and bijectivity strictly below n. It does not formalize the paper's additional claims in degrees n and n+1. Those stronger noncellular claims are outside the public theorem.

The verifier constructs twelve pointed finite truncations. A second cell in degree n+2 with identity higher faces defeats surjectivity while keeping a retraction and every lower bijection. Adding a joining cell restores the missing quotient identification.

This tests a logical implication on globular sets and makes no claim of a counterexample to the pushout theorem. A second test removes the upper lift while keeping the lower square. The cutoff inequalities are tested on 775 pairs including zero.

## Verification boundaries

`verify_lean4_wave2_independent.py` uses only the standard library. It imports no other verifier. It reads its own Python AST, checks active source tokens after nested comment removal, balances delimiters and named or anonymous scopes, and checks theorem names, universes, exact declaration tokens through the proof opener and the original imports.

Each live reference is checked against its pinned file hash. Without the reference directory the embedded headers remain active. A partial or changed reference installation fails closed.

Each target undergoes four separate source mutations before the whole-file fingerprint check. They change a hypothesis, constant or binder, hide the declaration in a comment, introduce a proof hole and introduce self-reference. Separate controls cover nesting, unsafe tokens and delimiters.

The scanner is specific to this source fragment. It does not implement arbitrary syntax extensions, tactic elaboration or a kernel axiom audit. Fingerprints bind the result to the reviewed bytes. Mathematical examples are independent regression checks, with no implication from finite coverage to a universal theorem.

## Reproduction and results

I ran each verifier under `-I -B`, `-I -O -B` and `-I -B -W error`, first in the supplied tree and then in a copy without `refs`. All twelve runs returned zero. Within each row, stdout was byte-identical across the three modes with 0 B stderr and `PYCACHE=0`.

Each script reported the reference mode, so live and detached results have distinct digests. Both Python ASTs had zero bare assertions and zero floating-point literals.

| Verifier | References | Stdout bytes | SHA-256 of stdout |
|---|---|---:|---|
| verify_lean4_wave2_independent.py | live | 877 | `a323b741c6a440c16740784da2010084af53efae05f9193999cc937a88cbf166` |
| verify_lean4_wave2_independent.py | absent | 898 | `ebe59f7bf4ed7d1df0d5c879d47adc89059acfbb86bba98edbf63c1a6d454003` |
| verify_lean4_wave2_static.py | live | 925 | `3ec8890e4e9d1730675980fa46714cd802ecbfedd28b8e9ebdf6575c3588687a` |
| verify_lean4_wave2_static.py | absent | 937 | `1271d183f4ff659027a05c151d87d3892fd9f6c188244fce6aa5277099f9772c` |

In an isolated copy I also altered the body and target name in each of the four files and injected a dependency cycle, an absent dependency and a challenge import. The independent checks rejected all eleven file mutations. No shared verification code or numerical output files are required.

The package manifest covers this report. Run `sha256sum -c SHA256SUMS.txt` from the package root to check the frozen files. Its verification result is recorded separately to avoid modifying a hashed file after the freeze.

### Packaging addendum

After the independent review, the static verifier gained proof file pins and additional split-map controls. The package maintainer repeated the full three-mode check with and without the reference tree. The two static output rows below supersede the original static rows. The independent program and proof roots are unchanged.

| Verifier | References | Stdout bytes | SHA-256 of stdout |
|---|---|---:|---|
| verify_lean4_wave2_static.py | live | 926 | `ad51e50d90a6dd8016abdbd1c4359ae866b61fe6377993826e397d23f8daa2b2` |
| verify_lean4_wave2_static.py | absent | 938 | `80d20fc007c6ef8fd856ab8dc099d0e59b4bc05e22d0ffc355fce7593e081d14` |
