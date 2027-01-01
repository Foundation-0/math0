# An exact certificate library over Lean Init

**Lean 4.37.1 • 29 December 2026**

[CoreCertKernel.lean](CoreCertKernel.lean) passed strict compilation and fresh kernel replay. Its 664 lines contain 64 theorems, 25 definitions and five structures. It imports only `Init`. The ten applications at the end take two to seven lines each, including their statements.

**The 13 supplied files have mixed verification status.** Six passed unchanged, six produced diagnostics, and one large decision was stopped to stay within the memory budget. All seven local revisions passed with the same compiler settings. The input files were left intact. All 528 original theorem headers match their counterparts after masking comments and normalizing whitespace. The extra private case eliminator is excluded from this comparison. The tensor file has **42** theorem declarations. The spherical design, rational interval and Moore files have **58, 53 and 44** respectively.

The strongest reproducible performance observation concerns the 3×3×5 matrix product. Splitting a single decision into 27 proofs of 75 coefficients each let Lean check the same 2,025 equations in 501,652 KiB. The original run was stopped at 928,248 KiB. This experiment supports splitting the reduction work. It supplies no timing ratio against Mathlib.

## Evidence and method

[corpus.json](corpus.json) indexes every theorem by source line, name and visibility. [checks.json](checks.json) ties statuses, diagnostics and resource measurements to SHA-256 digests. [compatibility.py](compatibility.py) gives the exact edits needed to reconstruct each tested revision. [R4.txt](R4.txt) records the separate arithmetic replay.

The census covers **6,812 physical lines**, of which **5,483** contain code after masking comments and strings. There are **528 theorem declarations** including **53 private** and four carrying a same-line simplifier attribute. There are zero `lemma` declarations. Three anonymous `example` declarations in the multiplication file test instances and are excluded. The coding report was read and hashed separately.

[audit_lean_corpus.py](audit_lean_corpus.py) reads the files directly, masks nested block comments, line comments and quoted strings without moving source positions, checks the import list and scans for proof escapes. It counts standalone tactic tokens outside attributes and qualified names. It separates six predicate-valued uses of `decide` from proof uses. Counts describe source syntax. A single `<;>` may run one written tactic on many targets. The scanner is specialized to this corpus and cannot validate typing or arbitrary macro expansions.

### Source census

Lines include blanks and comments. Private is a subset of proofs. Simplification counts combine `simp` and `simpa`. G and B denote `grind` and `grobner`. K counts the `+kernel` subset of decision sites. The full token lists, including `simp_all`, are in the audit.

| Module | Lines | Code | Proofs | Private | rw | Simplification | G | B | omega | induction | decide | K |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| ClockWallObstructions | 273 | 182 | 25 | 0 | 15 | 2 | 38 | 0 | 0 | 1 | 0 | 0 |
| ObserverFlockOperators | 227 | 147 | 25 | 1 | 11 | 0 | 16 | 0 | 6 | 0 | 2 | 0 |
| EquiangularFrames | 616 | 501 | 39 | 0 | 55 | 27 | 13 | 0 | 16 | 12 | 5 | 5 |
| RationalAbsIntSoundness | 517 | 410 | 53 | 11 | 37 | 7 | 0 | 0 | 0 | 5 | 1 | 0 |
| TensorLowerBounds | 549 | 434 | 42 | 0 | 28 | 31 | 10 | 0 | 5 | 16 | 1 | 0 |
| OrthogonalDesigns | 486 | 406 | 38 | 0 | 37 | 38 | 0 | 0 | 46 | 11 | 1 | 0 |
| MooreBounds | 705 | 587 | 44 | 23 | 55 | 8 | 0 | 0 | 26 | 22 | 3 | 0 |
| RadiiPolynomial | 181 | 144 | 12 | 1 | 20 | 5 | 0 | 0 | 0 | 3 | 2 | 0 |
| SubspaceCoveringBounds | 959 | 833 | 61 | 8 | 38 | 23 | 0 | 22 | 164 | 8 | 60 | 16 |
| SphericalDesignsCert | 623 | 506 | 58 | 0 | 42 | 40 | 59 | 0 | 2 | 17 | 0 | 0 |
| FaultTolerantCircuit | 688 | 559 | 53 | 4 | 35 | 77 | 0 | 0 | 10 | 23 | 1 | 0 |
| FastMatMulCert | 499 | 387 | 44 | 2 | 15 | 29 | 0 | 0 | 0 | 13 | 12 | 6 |
| ExplicitZetaPolynomials | 489 | 387 | 34 | 3 | 35 | 22 | 52 | 0 | 7 | 10 | 0 | 0 |
| **Total** | 6812 | 5483 | 528 | 53 | 423 | 309 | 188 | 22 | 282 | 141 | 88 | 27 |

Across theorem blocks, 396 contain a rewrite, unfolding or simplification, 139 use induction, 117 split cases, 140 use polynomial or general automation, 94 use integer arithmetic automation, and 43 include a decision tactic. The categories overlap. Just 24 theorem blocks contain an explicit kernel decision. Finite fold or sum vocabulary appears in 11 files, and only four mention `Rat` directly. The audit also finds 195 `simp only` or `simpa only` sites. Source-level indicators such as a square exponent miss hand-written products. The proof index and named definitions carry more information than any individual count.

### Direct checks

Times in milliseconds cover one guarded invocation, including startup. RSS is the largest reported process high-water mark in KiB. For unchanged successes the first measurement is the final one. A stopped run has no verdict on the proof.

| Module | Original | Original ms | Original KiB | Revised ms | Revised KiB |
|---|---|---:|---:|---:|---:|
| ClockWallObstructions | pass | 6119 | 362768 | n/a | n/a |
| ObserverFlockOperators | pass | 1705 | 343064 | n/a | n/a |
| EquiangularFrames | 13 diagnostics | 4817 | 457724 | 3449 | 453688 |
| RationalAbsIntSoundness | 4 diagnostics | 1361 | 355128 | 1695 | 352332 |
| TensorLowerBounds | 8 diagnostics | 3072 | 384764 | 5740 | 385296 |
| OrthogonalDesigns | 10 diagnostics | 5418 | 388368 | 5865 | 388448 |
| MooreBounds | pass | 2719 | 377684 | n/a | n/a |
| RadiiPolynomial | 3 diagnostics | 1136 | 338872 | 1653 | 344220 |
| SubspaceCoveringBounds | 39 diagnostics | 14244 | 453816 | 8198 | 452264 |
| SphericalDesignsCert | pass | 3302 | 413972 | n/a | n/a |
| FaultTolerantCircuit | pass | 2459 | 373220 | n/a | n/a |
| FastMatMulCert | memory stop | 5367 | 928248 | 22811 | 501652 |
| ExplicitZetaPolynomials | pass | 3720 | 394348 | n/a | n/a |

The 13 successful invocations total 69,435 ms with a median of 3,449 ms. These are single measurements on a shared host. They include the successful revisions in place of failed or interrupted attempts. Changes in load and caching preclude comparing two timings as a speedup. The accompanying reports for the first nine sources describe uncompiled text, while the last four report successful compilations. The subspace source changed during inspection. Its final 959-line revision was rechecked directly, and its reconstructed revision matched the compiled copy byte for byte.

### What broke on 4.37.1

| Location in the supplied source | Observed failure and tested repair |
|---|---|
| Frames, rational intervals, tensors, orthogonal designs | Eight `if_pos` and twelve `if_neg` references generated deprecations. Use `ite_eq_left` and `ite_eq_right`. Frames line 254 also needs `Int.natCast_nonneg` in place of `Int.ofNat_zero_le`. |
| Frames 244, 323–345 | A reflexive equality simplified to True while its conditional survived. Supply `eq_self, ite_true`. Close the remaining integer cancellation explicitly. |
| Rational intervals 38 | A binder used only implicitly raised a linter diagnostic. An anonymous binder suffices. |
| Tensors 40, 43, 67, 92, 122 and orthogonal designs 158 | A function-valued argument such as `plus T U` remains under `CP`. The simplifier's equation for a fully applied function can miss that occurrence. Use `unfold` on the function in the goal and, when needed, in the constructed proof before simplifying the resulting lambda. |
| Tensors 262, orthogonal designs 323–346, radii 58 and 143 | Remove unused simplifier arguments and the redundant local helper. No linter was disabled. |
| Radii 39 | Ordinary decision reduction got stuck comparing the numerator of a rational sum. `grind` proves the scalar equality by normalization. |
| Subspace covering 702–738 | The final tactic in `have h := by omega; omega` was parsed inside the inner proof. Parenthesizing the inner proof resolves the paired “no goals” and unsolved outer goals. The 39 messages are cascading diagnostics. |
| Matrix product 480–484 | Add a private eliminator for three elements and split the first three universal quantifiers. Each remaining decision covers 5 × 3 × 5 choices of the last three indices. All terms, public propositions and the coefficient test are unchanged. |

## Why a small import surface works

1. **Why can the kernel check a result a search took much longer to find?** A generator may optimize over many decompositions. A supplied product scheme requires only a coefficient identity. For the large example the dense cost is 2,025 coefficients times 36 contributions, or 72,900 signed products of triples. The search tree disappears from the proof obligation.
2. **Why do those finite checks say anything universal?** The transport theorem does the mathematical work. Equality of integer coefficients implies an evaluation identity over every target ring through central integer scalars, preserving the order of the two inputs. Likewise an LDLᵀ identity rewrites a form for every vector. A collection of test vectors would establish only those cases.
3. **Why do the transport proofs stay short?** The representation matches the operation. Lists expose the empty and successor equations, Boolean addition exposes cancellation, and a positive denominator permits an integer comparison. The same Fubini proof handles weighted incidence budgets, LP objectives and quadratic forms. Repeated indices retain multiplicity, so counting distinct objects still requires an enumeration proof.
4. **Why does `Init` suffice?** Its arithmetic instances, list recursors, simplifier, ordered algebra and proof-producing tactics already cover these arguments. Explicit type parameters keep the required algebra visible. No import of real analysis or a matrix hierarchy is needed to prove a polynomial identity. The discrete walk and circuit arguments still need their own inductive invariants.
5. **Where does the cost return?** Large definitional reductions can retain substantial intermediate data. Splitting a universally quantified equality limits the size of each conversion. Fresh replay of every imported declaration also costs much more here than compiling the core against existing objects. Smaller dependencies help isolate costs but cannot guarantee an elapsed time.
6. **What would justify a 10–100× claim?** Pair identical statements, witness sizes and checking modes under the same toolchain, distinguish incremental imports from clean builds, and record repeated cold and warm timings with import-only controls. There was no matched Mathlib run in this audit. Neither the proposed multiplier nor subsecond full-file compilation is established.

## Eight reusable arguments

The library is a collection of definitions and theorems in `CoreCert`. Lean's kernel remains the checker. These abstractions isolate common arguments without claiming a formal minimum or a reduction of every original theorem to these eight interfaces.

| Lines | Interface | Checked implication |
|---|---|---|
| 185–276 | `Box` | Endpoint membership, exact intersection, addition, negation, subtraction, four-corner multiplication and reciprocals on either side of zero. Division requires `away`. Reversed endpoints have no members. |
| 11–59, 86–100 | `total`, `scale`, `fubini`, `telescope`, `mono` | Signed ring sums count list occurrences. Two index types may differ. Successive differences sum to the endpoint difference, including at length zero. |
| 60–131 | `ldl`, `sos`, `psd`, `cauchy` | Entrywise factorization gives a sum of weighted squares. Nonnegative pivots include zero. The columns may form a rectangular matrix. Cauchy–Schwarz follows by adding the squared cross differences when adjoining one pair, with no division by a norm. |
| 278–362 | `Poly.horner_spec`, `T_step`, `corr_norm`, `fejer` | Coefficients start at degree zero. Horner evaluation agrees with power sampling at any offset after multiplication by the offset power. Chebyshev correlation equals A² + (1−x²)B² for the two-coordinate phase recurrence. Thus it is nonnegative for x² ≤ 1. This proves the supplied-factor direction of Fejér–Riesz. |
| 132–184 | `weakDuality`, `conicDuality`, `floorBound`, `splitBound` | Linear duality follows by reversing finite sums. The conic proof uses subtractive pairings, adjointness and dual-cone membership for both residuals. A positive modulus m tightens an integer bound b in class r to r + m⌊(b−r)/m⌋. Each class can use its own bound. |
| 364–513 | `margins`, `Metric.newton`, `krawczyk`, `unique`, `banach` | Local image and slope estimates imply contraction. Uniqueness uses separation and q < 1. Existence additionally requires an Archimedean ordered field and completeness on the closed ball. |
| 515–559 | `reindex`, `orbitZero`, `orthogonal` | Invariant enumeration and a translating eigenvalue different from one force the sum to vanish. Two distinct multiplicative characters give a zero sum of their ratio when the denominator never vanishes. For unitary characters the inverse has the usual conjugate interpretation. |
| 561–588 | `VerifiedCertificate`, `reflect`, `gramCheck` | Every accepting Boolean proof yields the advertised proposition. The concrete verifier checks both signs and two exact coefficient identities. Soundness allows rejection of other valid inputs. |

The interval sign argument and the two-coordinate polynomial recurrence adapt the supplied rational interpretation and cosine polynomial sources. The latter represents the formal phase as A + i y B under x² + y² = 1, which still works at y = 0. It requires neither trigonometric functions nor an existence theorem for square roots.

### What an integer constraint buys

Suppose that z has upper bounds 10, 11 and 9 in classes 0, 1 and 2 modulo 3. The greatest attainable endpoints are 9, 10 and 8. Taking their maximum yields 10, one unit better than the largest raw upper bound. The proof uses Euclidean division with positive modulus, so it continues to work for negative endpoints. The replay checks these three branches and exhausts all residues for moduli 1 through 9 with endpoints from −18 to 18.

### Two checks where a missing hypothesis changes the conclusion

**Radii.** Put p(r) = Y + (Z−1)r + Wr². With r positive and Z,W nonnegative, p(r) < 0 gives the strict image budget Y + (Z+Wr)r < r. The slope bound uses q = Z + 2Wr. The second test p(r) + Wr² < Y gives q < 1. For Y = 1/8, Z = 0, W = 3/4 and r = 1, p = −1/8 while q = 3/2. The replay rejects this witness and also rejects equality at either strict threshold.

`Metric.banach` proves that the distance between iterates n+i and n+j is at most qⁿ(2r). If this budget never drops below ε, every step loses at least (1−q)ε, contradicting the Archimedean hypothesis. Completeness supplies a limit inside the ball. The triangle inequality via the next iterate forces this limit to be fixed. Identifying a fixed point with a zero of a preconditioned nonlinear equation still requires an injectivity or equivalence argument.

**Reflection.** For the matrix with diagonal 2,2 and off-diagonal −1, the accepted witness uses lower entry −1/2 and final pivot 3/2. The factorization is

$$2x^2-2xy+2y^2=2(x-y/2)^2+(3/2)y^2.$$

Lean reduces the accepting test and proves the inequality for every rational pair. Changing the pivot to 1/2 breaks the lower-right entry even though the pivots remain positive. A separate guarded Lean check proved that the altered witness reduces to false and reproduced the 15 dependency reports. The general PSD proof also accepts singular factorizations. Strict positivity would need an extra rank or kernel condition.

### Short applications

Each length includes the complete declaration and its proof, excluding surrounding blank lines. Shared definitions are counted once in the library.

| Application | Start | Lines | Recovery |
|---|---:|---:|---|
| `clockCap` | 609 | 5 | Expansion cap from the clock law and a square gap |
| `wiener` | 615 | 3 | Cleared risk lower bound over rationals |
| `traceBound` | 619 | 3 | Integer trace inequality using the constant vector |
| `retain` | 623 | 7 | Newton intersection preserves a root given its divided difference |
| `tensorBudget` | 631 | 6 | Weighted exceptional mass summed by summand |
| `periodicShift` | 638 | 4 | One cyclic shift preserves a periodic sum |
| `pdeTest` | 643 | 4 | Two radii tests with Z split into two errors |
| `oddOrbit` | 648 | 6 | Antipodal cancellation on a symmetric rational list |
| `cosineLower` | 655 | 4 | Nonnegative correlation on the full rational unit interval |
| `certifiedForm` | 660 | 2 | Closed rational factor witness and universal quadratic inequality |

## Where each proof ends

The middle column describes the statements checked in the successful versions. The last column distinguishes the original projects' external work from what can be recovered from their Lean terms. Numerical checks described in those projects are not automatically inherited by this audit.

| Source | Inside the formal argument | Remaining input or external work |
|---|---|---|
| ClockWallObstructions | Gravity and stress implications, the cap at line 96, entropy permutation and edge identities | Differential laws, spacetime interpretation and physical sign choices. Symbolic curvature computations and analytic entropy inequalities need separate justification. |
| ObserverFlockOperators | Integer Wiener square, damping discriminants and the discrete energy balance | A covariance interpretation, positive scaling for division, spectral decomposition and measured comparisons |
| EquiangularFrames | Cleared Welch bound, independence and Gerzon arguments, finite frame examples including Hesse and the octahedron | Normalization into real or complex spaces, external high-dimensional exclusions and real solutions to box systems |
| RationalAbsIntSoundness | Lattice, interval and affine transfer, Newton retention at 281 and shared-noise multiplication at 500 | Input semantics, a source-to-rational enclosure, actual divided differences and existence of a root |
| TensorLowerBounds | Quantification over decompositions, substitution and a 12-row inverse giving rank at least six for order-two multiplication | Larger searched minors, border-rank limit arguments and stronger bounds presented separately |
| OrthogonalDesigns | Conditional Gram closure, Legendre construction, Golay identities and parity bound | Verifying the complete word and matrix catalogues, equivalence classifications and search optimality |
| MooreBounds | Walk and shell counting, diameter and girth bounds. The last classification uses multiplicity and squared trace equations. | Deriving those equations spectrally, loading graph data, checking routes, spectra and bisections |
| RadiiPolynomial | Rational image and derivative margins, conditional Anderson and Knabe expectation inequalities | Norm and derivative bounds for operators, window counts, distant-pair positivity and analytic existence |
| SubspaceCoveringBounds | Incidence implications, arithmetic cuts and three embedded nonnegative weighted combinations | Deriving the incidence constraints from a geometric object and showing the required row feasibility for each interpretation |
| SphericalDesignsCert | Norm bounds, perturbations, contraction uniqueness, symmetry and degree-two through degree-five moment inequalities | Enclosures for each concrete system, correspondence with design equations and completeness in the intended space |
| FaultTolerantCircuit | Phase-free binary propagation, symplectic preservation, CSS order and distance transfer under explicit maps | Wire enumerations, actual schedules, complete event lists, the physical noise model and finite distance searches |
| FastMatMulCert | Coefficient equality, support, ternarity, rank upper bounds and evaluation for three schemes | Comparison against the earlier support of 265, optimized addition circuits, catalogue currency, lower rank bounds and novelty |
| ExplicitZetaPolynomials | Chebyshev and correlation identities, positive sums with supplied identities, weak duality and pivot inequalities | Concrete measures and coefficient data, convergence, logarithmic derivatives and the analytic steps about zeros |

**Coding comparison.** The separate coding report labels its sources uncompiled. It records Python checks for ten constructions and ten upper bounds. Its two counts of 133 and 290 overlap through a copied kernel. They do not enter this census. Translation invariance, moment exchange, integral dual counts and residue cuts explain why the same library is useful there. The report also identifies an outstanding rank-nullity bridge between parity-check width and generator dimension. Reading that report supplies neither a build receipt nor a proof of the bridge.

## Independent exact replay

[run_r4.py](run_r4.py) uses the standard library with integer and `Fraction` witness arithmetic. Source arrays are parsed with restricted integer-list grammars. The replay imports no project verifier, solver, numerical package or generated executable. It rereads all 13 sources and the coding report, regenerates the full audit, checks the proof edits against the build digests and checks the core object. The arithmetic tests operate on data independently of hash comparison.

| Data taken directly from the sources | Independent check |
|---|---|
| 2×2×2, 2×2×3, 3×3×5 multiplication | 64, 144 and 2,025 entries, lengths 7, 11 and 36, supports 36, 52 and 259, with all factors ternary |
| Binary length 27 and quaternary lengths 8 and 10 | Recombine 25, 8 and 11 weighted rows. Every inner coefficient vanishes. The resulting integer lower bounds are 380,750, 2,737 and 35,031 given the row hypotheses. |

For the large product, entry (i,a), (b,j), (s,t) must have coefficient one exactly when a = b, i = s and j = t. The replay checks the zero coefficients too. The 36-term certificate proves an upper bound. A support improvement at fixed length is a different proposition from determining the minimum length.

Additional controls reconstruct the 12 × 12 tensor minor, check all 256 pairs of two-wire phase-free Pauli vectors, and exercise a tetrahedron, a complementary pair, a five-cycle, cyclic symmetry, risk, the clock identity, signed interval division, a rational Gram matrix, residue floors, polynomial recurrences, finite sums and contraction margins. The replay covers these exact instances. The original projects’ full search and replay suites are outside its scope.

**All 39 negative controls were rejected.** Six target source validation, fifteen alter the embedded product or covering data and eighteen target other arithmetic or structural checks. Sign flips retain support and ternarity. Altered covering rows must fail cancellation even with their original weights. The script uses explicit exception checks under optimization. Its syntax audit rejects bare assertions and inexact numerical literals in the four public scripts.

Three isolated runs, ordinary, optimized and warnings-as-errors, produced byte-identical output. The SHA-256 of `R4.txt` is `57516bc54e552aeda9259133bf11e5cbbfc77171a95ccd64164a7deb1e484740`.

## Trust boundary and how to narrow it

**Kernel evidence.** The exact compiler revision is `6be762c4573d467cf3159beda61a8e74cc269a36`. The guarded core compilation used `-j1 -M 1500 -DwarningAsError=true`, took 7,374 ms and reached 407,796 KiB. Fresh replay of `CoreCertKernel` including imported declarations succeeded in 149,768 ms at 629,144 KiB. The fresh checker uses the same Lean kernel implementation. It detects discrepancies in replayable declarations while sharing that implementation's correctness assumptions. Only the new core received this fresh replay here.

No source added an axiom or used a proof placeholder or native decision procedure. Of 15 inspected declarations, `reflect` has no axiom dependencies and the other 14 report only `propext`, `Classical.choice` and `Quot.sound`. The selected output is in [checks.json](checks.json). Tactics construct proof terms. A faulty tactic that emits an ill-typed term is caught by the kernel. A correctly typed proof of a mistranslated claim can still pass. Reviewing the statement, universes, quantifiers, units, equality conventions and hypotheses remains essential.

| Potential gap | What closes it |
|---|---|
| An exact oracle accepts an incorrect certificate | Encode a bounded witness type, define its checker and prove `check w = true → P w`. Apply reflection to the same literal witness. The Gram example does this. Python-only claims still depend on the parser, implementation and runtime. |
| Floating-point discovery or rounding | Export exact numerator and positive denominator pairs, or exact dyadics reconstructed from bits. Reject exceptional values. Re-evaluate the residuals exactly. To certify a rounded computation or measurement, also enclose every input and operation with a proved error budget. An exact decimal alone says nothing about an unknown prior rounding step. |
| The data were mistranscribed | Check dimensions, order, signedness, duplicate policy and encoding. Prove the decoder or emit closed typed data and check a correspondence theorem. Digests detect changes relative to trusted pins but cannot establish provenance or mathematical validity. |
| A finite relaxation omits physical or geometric cases | Prove a map from every intended instance to the formal feasible set, with coverage and cost monotonicity. For example, a lower bound after fault merging needs a lift of every physical failure to the relaxed representation. |
| Analysis is missing | Instantiate the metric theorem in a complete space, supply the Archimedean property, prove the derivative and tail bounds on the full ball, and connect the fixed point to the equation. The rational numbers alone do not supply real completeness. |
| A comparison is described as a record | Pin the previous dataset, cost convention and admissible transformations. Prove or replay that comparison separately. A witness theorem by itself cannot establish priority. |
| Implementation or archive trust | Rebuild from reviewed sources, compare theorem statements and dependency lists, and use an independent proof checker where assurance requires implementation diversity. |

## Reproduction

The new Lean source stands alone with its specified toolchain. The audit additionally expects the 13 uniquely named files and coding report in sibling directories. It rejects a missing, duplicate or changed input. Measurements, source pins and deterministic replay output are separate so that timing noise cannot affect byte parity.

Set `GUARD` to the supplied host resource guard script. From this directory the following checks verify the manifest and replay, rebuild the core in a disposable local directory, replay its declarations and compile the successful corpus variants.

```sh
export OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=1
sha256sum -c SHA256SUMS
python3 -I -B run_r4.py --check
python3 -I -B recheck.py "$GUARD" --corpus
```

Omitting `--corpus` limits the guarded rebuild to the core, dependency inspection and a rejected pivot example. [recheck.py](recheck.py) invokes the guard for each compiler or checker process with the Lean pool, an 8 GiB availability floor and 600-second timeout. It pins execution to a single available CPU. The Linux monitor stops a child above 925,000 KiB sampled RSS to leave headroom below 1 GiB. Sampling cannot enforce an allocator-level memory limit. The maximum observed child peak in the recorded runs was 928,248 KiB, including the interrupted original coefficient check. No GPU or external search was used.

The manifest covers the report, four scripts, two JSON records, the Lean source and object, and the saved replay. Original inputs are bound separately by the audit digests. A one-byte change to a disposable replay copy failed manifest verification. Verification of a distributed manifest requires a trusted copy of that manifest.
