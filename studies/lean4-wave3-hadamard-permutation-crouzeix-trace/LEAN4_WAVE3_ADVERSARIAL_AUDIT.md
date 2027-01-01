# Adversarial review of four proof modules

**Status** is `uncompiled_source`. The static review found no outstanding source defect in the files pinned by `verify_lean4_wave3_independent.py`. Elaboration, tactic execution, instance resolution, resource limits and kernel acceptance remain untested. No compiler or build ran.

## Source and coverage

I read the five comparator inputs in `openai/math` at revision `a2bbc6fd79ca59f967fa6599169d1e688ca75185`. Paths in the upstream column below are relative to `lean/ComparatorChallenges/`.

The project specifies version `v4.34.1`, `autoImplicit=false` and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. The submitted modules adapt published proofs in the same repository, licensed under Apache-2.0. They are standalone replacements. Loading the original challenge declarations alongside the replacements would duplicate names.

| Upstream file and lines | Replacement file and target start lines | Targets | Other comparator declarations |
| --- | --- | ---: | ---: |
| HadamardCubeFiber.lean 28-33 | HadamardCubeFiberProof.lean 91 | 1 | 7 |
| PartialPermutation.lean 93-111 | PartialPermutationProof.lean 5745 | 1 | 17 |
| HilbertCrouzeix.lean 115-137 | HilbertCrouzeixProof.lean 370, 445, 468, 501 | 4 | 26 |
| DirectCrouzeix.lean 7-32, 37-38 | HilbertCrouzeixProof.lean 653 | 1 | 5 |
| TraceIdealTransportSupport.lean 61-80, 91-95, 134-135, 157-165, 193-195, 225-231 | TraceIdealTransportSupportProof.lean 388, 453, 457, 466, 481, 497, 519, 522, 529, 711, 759, 765, 783, 818, 872, 986, 995 | 17 | 30 |

The audit covers 7,572 lines across the four files. I compared the code line by line with the challenge inputs and the selected proof sources under `lean/OAI/`. I reviewed the changed passages and checked section boundaries and dependencies.

The independent scanner counts 15, 442, 77 and 96 declarations respectively in Hadamard, PartialPermutation, Hilbert including Direct, and Trace. All 24 requested headers and 85 supporting declarations match in tokens, qualified names and section binders. There are no additional target hypotheses.

Each module imports only Mathlib. No active `sorry`, `admit`, `axiom`, explicit `sorryAx`, native decision shortcut, challenge import or `complete_crouzeix` occurs.

## Proof review

### HadamardCubeFiberProof.lean

| Lines | Review |
| --- | --- |
| 1-30 and 91-101 | Preserve `OAI.HadamardSix`, the six-element index, conjugation order, filtered sum, both Gram assumptions and the two-valued disjunction. Lines 31-64 agree with `LinearAlgebra/Hadamard/Basic.lean` 51-53, 69-77, 85-89 and `CubeFibers.lean` 99-109. |
| 36-50 | `Matrix.smul_mul` extracts the left scalar. The square matrix instance allows `mul_eq_one_comm.mp` to reverse the inverse before `Matrix.mul_smul` and rescaling. Evaluating at the two row indices supplies exactly the conjugated row sums. The off-diagonal simplifications use `ite_eq_right hij`. The second moment uses the entrywise square and `star_pow`. |
| 65-89 | The new argument conjugates the first moment. After `star_sum` and `Finset.sum_filter`, two applications of `Finset.mul_sum` distribute the distinct scalars. Reversing `Finset.sum_sub_distrib` leaves equal index sets. Pointwise, `v^3 * star v = v^2` follows from unit norm. Both filter branches give the desired identity, with the negative case using the second disjunct. Cancellation requires `a ≠ b`. Involutivity removes the last star. Neither fibre needs to be nonempty. |

### PartialPermutationProof.lean

The 59 tagged ranges comprise 5,528 original lines, all equal to the cited line slices in `RepresentationTheory/PartialPermutation/`. The additional lines isolate scopes, supply attribution, document the project option and replace imports.

I checked each retained block against its import list. The original Main imports NormBounds and DeficitPlancherel. Their special-case bound and total variation results are unused here. ReciprocalBounds, OperatorNorm and Plancherel occur earlier in the replacement. No step of the final argument needs the omitted TrivialRepresentation instance.

| Lines | Dependency and failure mode checked |
| --- | --- |
| 1-143 | `Type*` for the permutation domain and `Type` for the representation space are preserved. The named proposition retains positivity, cover, caps, both squared bounds, the actual real supremum and negative real powers. |
| 144-955 | Schur averaging, matrix coefficients, components and regular representation fix the meaning of a chosen simple copy. The degree counts one representative per type. |
| 956-1921 | Trace, Hilbert-Schmidt energy, Fourier Bessel, coset caps and projection kernels preserve multiplication on the right in `g * h`. The coset is a left coset. |
| 1922-3072 | Commuting matrix units and simultaneous restrictions provide the degree cutoff. Block commutation uses disjoint support. Positive degree and positive block count justify the real-power comparisons. |
| 3073-4388 | Ranked fillings, diagonal counts, interleavings and transpose bounds yield the integer exponent `deficit / 8`. Shape counts and subexponential growth give a summable majorant for positive exponent parameter. |
| 4389-5654 | Alternating tabloids, independent standard vectors, shape separation and the class count lead to the indexing equivalence. The lower dimension bound is used in the decreasing direction for a negative exponent. |
| 5655-5791 | Boundedness precedes `le_csSup` at 5682-5684. Nonempty blocks give positive cardinality. The identity coset proves the cap constant nonnegative even for zero mass. The mass bound can then be used with a nonnegative multiplier. The second conjunct follows from the operator estimate at 5720. |

The enclosing sections end local instance attributes and included hypotheses. In particular, none of the auxiliary `include` commands changes Main. The final statement does not assume boundedness of the degree sums as a premise.

### HilbertCrouzeixProof.lean

| Lines | Review |
| --- | --- |
| 1-121 | Preserve the completion of the algebraic tensor product and the original definitions of both evaluations and compression. |
| 122-291 | Follow `Analysis/HilbertCrouzeix/NumericalRange.lean`. A unit phase makes the mixed term real and the real overlap nonnegative. This prevents the interpolated vector from vanishing. The argument treats equal endpoints separately and divides only by a nonzero difference. |
| 293-374 | Follow Spectrum. Applying the norm estimate to the adjoint gives trivial orthogonal complement. Closed range and density give surjectivity. Completeness is in scope for this argument. The application lemmas `smul_apply`, `sub_apply`, `one_apply_eq_self` and `sum_apply` are available as generic lemmas. The geometry theorem packages three previously proved claims. |
| 375-465 | Preserve the explicit `omit [CompleteSpace H] in` at 444. The finite span contains every needed power through degree d, so the projection fixes each next vector. No invariance or ambient completeness is required. The tensor sum comes from `TensorProduct.exists_sum_tmul_eq`. Embedding, completed maps and the finite sum commute by `completion_apply_coe`, `mapL_tmul` and the explicit additive map `Completion.toCompl`. The signature scanner retains the internal `letI` assignment at 448. |
| 466-522 | Follow Calculus. Spectral mapping and `spectrum.zero_notMem_iff` reduce the denominator claim to the entrywise pole-free assumption on the closure. The subsingleton case uses the empty range and density on completion. It covers all three operator evaluations without assertions about the chosen contour. |
| 523-672 | Use only the Direct definitions, the numerical-range maximum and the sharpness example. The extra universe at 593 is local to the matrix entry estimate. The L2 operator scope and Kronecker product are explicit. The nilpotent twice a matrix unit at sizes 2, 1, 1 gives a tensor norm at least two and range maximum between zero and one. Lines 653-666 rule out a negative constant before multiplying the upper estimate. The hypothesis `UniversalBound c` is essential. No existence or universal upper bound is claimed. |

### TraceIdealTransportSupportProof.lean

| Lines | Review |
| --- | --- |
| 1-305 | Preserve the positive cone, cut calculus, trace fields and canonical convergence. The explicit algebra parameter on `trace_eq_iSup_positive_cuts` at 127 is needed by the call at 847. The later implicit binder begins at 139. |
| 306-448 | Isolate unitization and C*-algebra names. The positive sandwich controls the residual without assuming a unit in the original algebra. Closedness provides the subalgebra instance for its approximate unit. Convergence uses multiplication in the indicated order, and left absorption puts the approximants in the ideal. Square membership and heredity justify traciality and additivity of the two-valued weight. |
| 449-654 | Use monotonicity, traciality, `map_scale_all` at the squared scalar norm including zero, and the noncommutative difference of squares. The bound at 497-507 uses `star_left_conjugate_le_norm_smul` with the right factor as conjugating element. The closure inherits multiplication on both sides. Finiteness of every positive cut is used for the closed ideal. Ordinary finiteness of the uncut value is not inferred from closure. |
| 656-840 | Distinguish the two universes and the trace and ideal carriers. Finite cancellation at 695 requires a non-top value. The lower semicontinuity proof separates the top threshold. Choice is followed by the defining specification at 755. Weight addition detects inclusion in the stated direction. Extensionality, idempotent values and finite-ideal recovery precede the equivalence using them. |
| 841-1008 | Prove uniqueness for a nonbottom filter via the cut supremum, then transfer through the additive equivalence. Reindexing a filter supplies the required net formulation. Small positive scales select the finite-ideal weight. Large scales select the support weight. The last two proofs use the forward convergence field, all-scale compatibility and injectivity of the ideal weight. They keep the two ideals distinct. |

## Independent test design

The standalone script imports only the standard library and reads no other verifier. It strips nested comments, checks delimiters and scopes, tracks namespace, section, universe, variable and local inclusion state, and compares declarations before checking whole-file hashes.

With upstream files present it checks their byte hashes and compares parsed records directly. Without the reference tree it still requires all pinned interface records, proof bytes, arithmetic tests and mutations. Its grammar is restricted to these sources. A future rewrite requires review and new pins.

All 28 structural mutations are rejected with whole-file checking disabled for the mutation tests. Examples include a hidden assumption, a changed universe, switched coset order, lost completeness omission, altered denominator hypothesis, a substituted ideal, a self-reference, missing scope, nested comment tricks, an imported challenge and a new upper-bound declaration.

| Test family | Exact finite results |
| --- | --- |
| Sixth roots | 462 multiplicity vectors, three meeting both moments, fibre sizes 0, 3 and 6. Fourier and single-sign-flip controls each invalidate one Gram condition. |
| Permutations | 1,596 nonempty diagrams through size 18, corner recursion against hook products and sums of degree squares. 10,935 coset inequalities on the three-element domain, 216 nonzero tight operator cases. Of 24 larger-group tests, 18 distinguish the wrong multiplication side. |
| Hilbert and Direct | 964 rational phase cases and 384 failures with the wrong conjugation. Squared maxima 1 and 4, a two-sided inverse check, 80 compression tests including empty indices and 36 failures on truncated spans. |
| Traces | 6,561 matrix pairs, 3,969 rational norm comparisons including 3,376 noncommuting pairs. 1,728 trace evaluations, 12 strictly separated ideal examples and 38 failures of reversed inclusion. |

The finite checks test algebraic implications and boundary examples. They cannot certify convergence, arbitrary dimension, summability, or a general proof term.

## Reproduction record

I ran both scripts under `-I -B`, `-I -O -B` and `-I -B -W error` in the workspace and in a separate directory containing only the scripts and four proof files. All 12 runs exited zero, with 0 B stderr and `PYCACHE=0`. Output matched byte for byte within each row.

Syntax-tree inspection found zero bare assertions and zero floating or complex literals in either script.

| Verifier | Reference tree | stdout bytes | SHA-256 of stdout |
| --- | --- | ---: | --- |
| Independent | present | 720 | `5adf7ba5be29a52465cac5d8f149655358590ba8bccddd0f3cfccc0495a7a69c` |
| Independent | absent | 742 | `2fb6026d7e158108846b45779f7f04a614cb5b8e509c70d7c09d04d0036e6865` |
| Static | present or absent | 490 | `1f480186f1983b3a067d34a169c64511b92fd03da830f5e3378d66f8d8800bd5` |

The independent script changes one status line when the upstream files are absent. The release integrity check is `sha256sum -c SHA256SUMS.txt` in the delivered directory. The manifest covers this review, so its final check is recorded separately after the review is frozen.
