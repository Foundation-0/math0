# Four comparator proofs and a sharpness implication

**Status is `uncompiled_source`.** The four standalone modules contain the 23 requested primary proof bodies and the separate sharpness implication. The static checks passed on the sources. No elaboration, build or fresh kernel check was performed. The Crouzeix result for general matrices in this package is conditional on a supplied bound.

## Provenance and integration

The source is [openai/math at a2bbc6fd](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean). Its Apache-2.0 licence is included in `LICENSE`. The comparator files came from the working tree. The corresponding Lean proofs were available through the same repository's Git tree outside the sparse checkout.

This package adapts those proofs with attribution. It also supplies a new two-moment cancellation argument and an explicit sign argument for sharpness.

The intended environment is Lean 4.34.1 with Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. This comes from `lean/lean-toolchain:1` and `lean/lakefile.lean:99-100`. Each module imports only `Mathlib`.

Use these as replacements for the corresponding challenges. Loading a challenge or its original solution alongside its replacement would redeclare the same constants.

The source comparison covers 630 top-level declarations in the four files. Of these, 109 belong to the selected comparator interfaces, including 85 definitions, abbreviations, structures and instances.

The primary verifier compares complete definition text and proof headers after comment removal and whitespace normalisation. It records namespace, universes, section variables, inclusion and omission commands. It also checks the import, required opens, source byte digests and every delivered proof file's byte digest.

The second verifier independently extracts the interfaces. Neither verifier treats the existence of a tactic script as evidence that the kernel accepts it.

## Statement index

All upstream paths in the tables are relative to `lean/ComparatorChallenges/`. A local range includes the proof body. For trace results the last column identifies the declaration's start line.

| Upstream file and lines | Namespace under `OAI` and statement | Local file and lines |
| --- | --- | --- |
| `HadamardCubeFiber.lean:28-33` | `HadamardSix.rowRatio_cubeFiber_sum_zero` | `HadamardCubeFiberProof.lean:91-97` |
| `PartialPermutation.lean:93-111` | `PartialPermutation.complementaryCosets_finite` | `PartialPermutationProof.lean:5745-5785` |
| `HilbertCrouzeix.lean:115-118` | `HilbertCrouzeix.numericalClosure_geometry` | `HilbertCrouzeixProof.lean:370-373` |
| `HilbertCrouzeix.lean:120-129` | `HilbertCrouzeix.exists_finite_compression` | `HilbertCrouzeixProof.lean:444-464` |
| `HilbertCrouzeix.lean:131-134` | `HilbertCrouzeix.rational_denominator_isUnit` | `HilbertCrouzeixProof.lean:468-474` |
| `HilbertCrouzeix.lean:136-137` | `HilbertCrouzeix.zeroConclusion` | `HilbertCrouzeixProof.lean:501-516` |
| `DirectCrouzeix.lean:37-38` | `DirectCrouzeix.uniform_sharpness` | `HilbertCrouzeixProof.lean:653-666` |

The following names are relative to `OAI.TraceConeClassification`. The source file is `TraceIdealTransportSupport.lean` and the local file is `TraceIdealTransportSupportProof.lean`.

| Upstream lines | Statement | Local line |
| --- | --- | ---: |
| 61-66 | `closed_ideal_weight_exists` | 388 |
| 71 | `ExtendedTrace.zero_mem_finiteSquareSet` | 453 |
| 72-73 | `ExtendedTrace.star_mem_finiteSquareSet` | 457 |
| 74-75 | `ExtendedTrace.smul_mem_finiteSquareSet` | 466 |
| 76-78 | `ExtendedTrace.add_mem_finiteSquareSet` | 481 |
| 79-80 | `ExtendedTrace.mul_mem_finiteSquareSet_left` | 497 |
| 91 | `ExtendedTrace.isClosed_finiteIdeal` | 519 |
| 92-93 | `ExtendedTrace.mul_mem_finiteIdeal_left` | 522 |
| 94-95 | `ExtendedTrace.mul_mem_finiteIdeal_right` | 529 |
| 134-135 | `ExtendedTrace.lowerSemicontinuous_supportWeight` | 711 |
| 157 | `ClosedIdeal.weight_idempotent` | 759 |
| 158 | `ClosedIdeal.finiteIdeal_weight` | 765 |
| 159-160 | `ClosedIdeal.le_iff_add_weight` | 783 |
| 164-165 | `ExtendedTrace.idempotent_eq_weight` | 818 |
| 193-195 | `closedIdealEquivOfAdditive_weight` | 872 |
| 225-227 | `TraceConeEquiv.idealOrderIso_finIdeal` | 986 |
| 229-231 | `TraceConeEquiv.idealOrderIso_zeroIdeal` | 995 |

## Proof and source audit

### Hadamard ratios

The hypotheses in `HadamardCubeFiber.lean:11-26` specify a column Gram matrix. Lines 36-50 of the replacement reverse a scaled one-sided inverse, then evaluate its row Gram identity. Lines 53-63 give unit norm and the two vanishing moments.

These helpers come from `OAI/LinearAlgebra/Hadamard/Basic.lean:51-53,69-77,85-89` and `CubeFibers.lean:99-109`.

The new helper at lines 67-89 uses a two-moment cancellation argument. For a unit ratio z, the identity z³ star(z) = z² gives:

    (a - b) star(sum over the a fibre of z) = sum of z² - b sum of star(z).

The filter splits on the actual predicate. In the complementary case the disjunction gives the value b. The proof cancels only the nonzero difference and conjugates the resulting zero. An alternative uses the conjugated second moment. Neither argument divides by a fibre value.

Mathlib source checks include `Data/Matrix/Mul.lean:325-333,1247` for the two scalar placements and the square matrix instance. They also include `Algebra/Group/Monoid.lean:54` for `mul_eq_one_comm`, `Algebra/Star/BigOperators.lean:27` for `star_sum`, and `Algebra/Star/Basic.lean:195` for `star_pow`.

The additive versions of the finite filter and quotient identities come from `Algebra/BigOperators/Group/Finset/Basic.lean:333` and `Defs.lean:679`. The two calls to `Finset.mul_sum` expand different products.

### Complementary cosets

The exact statement includes both squared norms, a real supremum over all positive symmetric group orders, and the left coset convention in `PartialPermutation.lean:67-108`.

In `PartialPermutationProof.lean`, 59 annotated ranges from `OAI/RepresentationTheory/PartialPermutation/` retain 5,528 lines of original source bodies. Each body was compared byte for byte with its marked source range. Anonymous sections bound the local scope of each former module. The final proof uses the dependencies of the omitted auxiliary results on total variation and the special case of a numbered ground set.

- Lines 144-955 establish orthogonality, the correspondence between simple types and the regular model, and the finite Fourier identities. Lines 956-1118 turn the trace into column energy and apply Bessel to conjugated matrix coefficients.

- Lines 1119-1920 track the side of the cosets. The proof uses inversion and the adjoint to obtain the estimate for right multiplication by the small-type projection. The Frobenius norm scope is local to the matrix calculations.

- Lines 1922-3071 use commuting matrix actions, degree divisibility, a covering estimate, positive finrank, and real powers. The block subgroups commute on disjoint supports. The factor of B occurs once, and the mass factor is retained through the transfer.

- Lines 3073-4387 control the number of presentations and the reciprocal tableau sum. For deficit k, the implemented estimate uses at least 2 raised to the natural quotient of k by 8. A short code bounds the partition count by (k+1) raised to twice the integer square root of k. A summable majorant gives boundedness.

- Lines 4389-5653 build the Specht modules, prove a triangular independence result and count distinct types by class characters. Lines 5663-5684 use the bijection and the boundedness theorem before `le_csSup`. Lines 5706-5785 transfer the operator norm estimate and apply the mass bound. No finite truncation replaces the supremum.

The source audit checked qualified identifiers against the pinned library, including generated additive names and aliases. Inlining preserves the local classical instances. Global instances and simplification rules can interact differently after formerly separate modules are combined. Elaboration remains the decisive test.

### Hilbert space and sharpness

The comparator definitions at `HilbertCrouzeix.lean:14-113` include uncompleted input tensors and completed output spaces. The adapted sources are `OAI/Analysis/HilbertCrouzeix/NumericalRange.lean:16-40,51-52,93-231`, `Spectrum.lean:16-93`, `Compression.lean:16-17,28-57,70-119` and `Calculus.lean:51-99`.

The geometry proof uses a phase and the intermediate value theorem. The chosen phase makes the cross term real and the real overlap nonnegative. The interpolating vector stays nonzero. A positive lower bound holds for the shifted operator and its adjoint, giving closed range and trivial orthogonal complement.

Compression at lines 377-464 spans the finite list of pure tensor factors and their powers through d. It assumes no ambient completeness. The argument only needs a finite-dimensional span, so it makes no optimal dimension claim. Spectral mapping excludes zero for the evaluated denominator. Completion induction disposes of the subsingleton case.

Mathlib checks include `Analysis/InnerProductSpace/Adjoint.lean:127,201` for argument order and the range complement, and `Analysis/Normed/Operator/Banach.lean:460` for the unit criterion. They also include `LinearAlgebra/TensorProduct/Finiteness.lean:182` for the finite sum and `Topology/Algebra/LinearMapCompletion.lean:62` for evaluation on embedded inputs.

`Analysis/Normed/Algebra/GelfandFormula.lean:175` supplies polynomial spectral mapping.

The separate namespace at lines 526-672 uses `DirectCrouzeix.lean:3-32,37-44` and excerpts from `OAI/Analysis/DirectCrouzeix/NumericalRange.lean:11-29,41-54` and `Sharpness.lean:17-89`.

For twice a matrix unit and the linear singleton polynomial, the numerical maximum is at most one and the tensor norm is at least two. Compactness gives attainment, hence nonnegativity of the maximum. A negative candidate constant contradicts the lower estimate, so multiplication by the candidate preserves order. The helper universe is confined to lines 592-609.

Checks include `Data/Matrix/Mul.lean:846`, `Analysis/Normed/Lp/PiLp.lean:713`, `Analysis/CStarAlgebra/Matrix.lean:132,242` and `Analysis/InnerProductSpace/PiL2.lean:216`. The result is solely a lower bound on any admissible constant. The upper-bound obligation at `DirectCrouzeix.lean:34-35` is excluded.

### Trace ideals

The source hypotheses at `TraceIdealTransportSupport.lean:9-58,100-133,177-223` allow nonunital algebras and infinite trace values. The replacement assembles the indicated ranges from `OAI/Analysis/TraceCone/Basic.lean`, `FiniteIdeal.lean` and `IdealTransport.lean`. It retains the comparator's order for the support and weight definitions.

All 96 declarations matched source or comparator after whitespace, selected attributes and direct proof wrappers were normalised.

Lines 306-447 use a contractive approximate unit and a sandwich in the unitization to prove heredity. In `Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Order.lean:109,452`, the inclusion reflects order and norm monotonicity takes the order comparison before the nonnegativity proof.

Lines 449-650 construct and close the finite square ideal. Finite positive approximants, positive cuts and lower semicontinuity control the closure. The square set itself need not be closed. Lines 660-885 classify idempotent weights and recover the direction of inclusion from their addition.

For transport, lines 887-1002 take canonical limits of positive scalar multiples at zero and infinity. The first limit selects the finite ideal weight, the second the zero ideal weight. The equivalence preserves the relevant convergence and commutes with scaling, including zero via its zero field. Uniqueness of limits and weight injectivity conclude the two equalities.

The finite verifier also tests two absorption identities under additivity alone.

## Reproduction and limits

Run each script in the three modes below from the package directory, substituting the independent filename for the second pass.

```sh
python3 -I -B verify_lean4_wave3_static.py
python3 -I -O -B verify_lean4_wave3_static.py
python3 -I -B -W error verify_lean4_wave3_static.py
sha256sum -c SHA256SUMS.txt
```

The independent program is `verify_lean4_wave3_independent.py`. Both scripts use the standard library and exact integer or rational arithmetic. Each ran in all three modes both with the five upstream files and in a directory containing only the scripts and proof modules.

Compare stdout within each configuration. The independent program identifies whether it read upstream files. The primary script uses the same output in either case. See the receipt for the recorded digests. Neither script generates compiled proof objects.

The remaining acceptance step is a serialized `lake build` under the pinned project options, followed by `leanchecker --fresh`. Check all 24 declarations and their dependencies against the permitted base of propositional extensionality, classical choice and quotient soundness.

In particular, inspect simplification, inferred instances, heartbeats and tactic termination in the merged modules. This source review cannot certify those properties.
