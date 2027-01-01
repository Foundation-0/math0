# Four comparator proof modules

Status is `uncompiled_source`. All four public theorems have Lean proof bodies. The two source checkers found no placeholder, added axiom declaration, or native decision tactic. No Lean process ran. Elaboration, tactic completion, the generated dependency graph of the proof terms and kernel acceptance are pending.

## Source and interface

The reference is `openai/math` at `a2bbc6fd79ca59f967fa6599169d1e688ca75185`. Reference paths below start at `lean/ComparatorChallenges/`. Each theorem name, explicit and implicit binder, typeclass, type and proof opener has the same tokens as the corresponding declaration. The line range in the second column includes the original placeholder.

| Public name | Reference | Candidate declaration | Universe declarations |
|---|---|---|---|
| `OAI.NCHitting.universal_hitting` | `FormulaHitting.lean:57-62` | `FormulaHittingProof.lean:132-136` | `u_2` |
| `OAI.Paper092.product_counterexample` | `ProjectionVolume.lean:45-55` | `ProjectionVolumeProof.lean:40-49` | none |
| `OAI.EuclideanRamsey.ramsey_cospherical` | `EuclideanRamseySpherical.lean:19-22` | `EuclideanRamseySphericalProof.lean:179-181` | none |
| `OAI.Grothendieck.elementary_expansion` | `GrothendieckElementaryExpansion.lean:465-472` | `GrothendieckElementaryExpansionProof.lean:100-106` | `u v w` |

**Import qualification.** The original imports remain first, in order. Only Ramsey has an identical complete import list. The other three have the following additional proof dependencies. Complete import-list equality for those three is an outstanding difference from the brief.

| Root | Original imports | Added modules relative to the indicated prefix | Local closure |
|---|---|---|---:|
| Formula | `Mathlib.Data.Matrix.Basic`, `Mathlib.Data.Rat.Defs` | `OAI.Algebra.FormulaHitting` followed by `Multiplicity`, `DimensionBound`, `SystemOutput`, `SeriesFaithfulness`, `JetMatrix` | 23 |
| Projection | `Mathlib` | `OAI.Geometry.ProjectionVolume` followed by `Arithmetic`, `ProductBrightness`, `ProductZonotope`, `ProjectionReconstruction` | 28 |
| Ramsey | `Mathlib` | none | 0 |
| Globular | `Mathlib` | `OAI.CategoryTheory.Globular.CutoffExpansion` | 55 |

The three support trees come from the Git objects of the supplied sparse repository. Each local support file contains one additional status and provenance line followed by the upstream source under the included Apache 2.0 license. All 106 are reachable.

The local graph contains no occurrence of any target name in live code. The four final solution files from the upstream tree are excluded. The formula contraction and multiplicity argument and the globular lifting argument adapt parts of the upstream proofs. These sources reuse substantial existing formal mathematics.

The three `Model.lean` modules supply the challenge definitions. The formula and projection definitions correspond to `FormulaHitting.lean:8-53` and `ProjectionVolume.lean:12-43`.

The globular definitions correspond to `GrothendieckElementaryExpansion.lean:9-459`, with additional helper theorems and a reopened model namespace. Ramsey repeats `EuclideanRamseySpherical.lean:1-17` directly. The comparator input and candidate should be loaded in separate environments because they declare the same names.

## Proof arguments

### Formula hitting

The source argument in `COMPARATOR_WAVE3_FULL_SOLVES.md:13-160` uses residual dimension. The formal proof uses the state count of the supplied acyclic representation. Both binary constructors take a disjoint union. A scalar leaf contributes one state and a variable contributes two. Thus, with m states and L scalar leaves, the exact invariant is

$$m + L = \operatorname{size}(f)+1.$$

This avoids any assumption that all the leaf variables or coefficients are distinct. See `FormulaHittingProof.lean:23-48` and local `OAI/Algebra/FormulaHitting/Representation.lean:281-301`. The formal power series is nonzero by `SeriesFaithfulness.lean:29`. The multiplicity theorem at `Multiplicity.lean:58` gives the strict bound in the first step below. For positive n and s and m at most s+1, the proof uses

$$h < (n-1)\binom m2 + m,\qquad
h\le (n-1)s^2+s\le ns^2 < 2ns^2.$$

The calculation uses the integer strict inequality and the estimate $s(s+1)/2\le s^2$. See `FormulaHittingProof.lean:51-111`. The exceptional dimension is one. In that branch `Formula.lean:30` forces a leaf.

A scalar is detected on the diagonal and a variable maps to the unit entry. In the ordinary branch the first nonzero series coefficient survives truncation by `JetMatrix.lean:29,117`. The coefficient witness rules out the zero function over the given characteristic-zero field.

### Projection volume

The geometric proof follows the support computation of `COMPARATOR_WAVE3_FULL_SOLVES.md:162-269` via the imported facet and zonotope results. In local `OAI/Geometry/ProjectionVolume/`, `ProductBrightness.lean:66` and `ProductZonotope.lean:70` identify the same function in each direction.

Compactness, nonemptiness and convexity of the zonotope give reconstruction by `ProjectionReconstruction.lean:9`. The body hypotheses for the witness come from `SimplexGeometry.lean:68`. The real volumes at `ProductVolume.lean:42` and `ProductZonotope.lean:93` are

$$|K|=1/(10!)^2,\qquad |\Pi K|=121/((9!)^{20}(10!)^{20}).$$

Lines 22-71 of the proof use the original exponent 19, compute the binomial coefficient as 184756 and normalize the ratio to $22355476/22020096$. The positive gap is 335380. Two uses of the positive-denominator inequality clear the simplex constant and the nineteenth power of the volume. The normalization stays in the reals after the measure conversion.

### Euclidean Ramsey

Lines 24-92 of the proof separate the squared norm vector from the range of the center and constant terms by a dual functional on the quotient. Its coordinates have zero mass, zero vector moment and unit squared norm moment. Lines 95-127 transport them using only the distances of the copy. These are the two linear steps of `COMPARATOR_WAVE3_FULL_SOLVES.md:282-306`.

For nonempty tuples, set $M=2s+1$. Choose $M^s$ before the ambient dimension is supplied. Coordinate i of the color is the natural floor of $M$ times the fractional part of $w_i\lVert x\rVert^2/2$. The signed floor inside that fractional part also handles negative weights.

A common color would give an integer N with $|M(1/2-N)|\le s$, whereas the left side is at least $M/2>s$. See `EuclideanRamseySphericalProof.lean:130-210`. The empty tuple is handled separately. The argument works for repeated points, so the upstream injectivity binder is retained and unused.

### Globular elementary expansion

The requested paper reference was a dangling link in the initial checkout. The neighboring copy of `GROTHENDIECK_HODGE_MOTIVES_RAZOR.md:7,58,106-112` explicitly leaves higher surjectivity open. Its noncellular range alone cannot imply the comparator conclusion.

In `GrothendieckElementaryExpansion.lean:413-459` the index k represents degree k+1 and ranges over every natural number. The candidate therefore uses the separate cutoff construction from the supplied formal library.

In local `OAI/CategoryTheory/Globular/`, `CutoffExpansion.lean:83-104` takes cellularity and gives the exact boundary test for the reflected map. For each test in dimension d, choose $q=\max(n,d+1)$. Naturality gives the comparison square. The unit maps are bijective through q by `Colimits.lean:293`.

Lift the d-cell on the left, use injectivity on boundaries to get its prescribed boundary, then lift the joining cell in dimension d+1 on the right. Injectivity in dimension d identifies its two faces. This proves the test on the original map. `Cutoff.lean:26-65` then gives the component bijection and every homotopy bijection. See `GrothendieckElementaryExpansionProof.lean:75-128`.

**Scope of the extra result.** For arbitrary X, `expansion_split` at lines 22-69 uses the pushout retraction and naturality of base cells to construct actual left inverses on the quotients.

Below n, `Colimits.lean:72-78` also gives right inverses. The paper's additional bijectivity for arbitrary X in degrees n and n+1 has not been formalized here. The exact public theorem retains `hX` and covers all degrees for cellular X.

## Verification and replay

The included project pins Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` with automatic implicit parameters disabled, matching the upstream project. No precompiled dependencies or build outputs are included. The project configuration was parsed as TOML. Its behavior under the build system is untested.

Run the static checks from this directory.

```sh
python3 -I -B verify_lean4_wave2_static.py
python3 -I -B verify_lean4_wave2_independent.py
sha256sum -c SHA256SUMS.txt
```

Both programs passed in isolated mode, with optimization, and with warnings as errors. Output bytes were identical across modes within each reference setting, with zero stderr and no bytecode caches. When the entire `refs` directory is absent, the programs use pinned signatures and skip live comparison. A present but incomplete comparator checkout is an error.

The static suite checks the active tokens, scope stacks, pinned source digests and import graph. It tests 51456 multiplicity bounds, formula shape counts through 14 leaves, 60 jet columns, ten sharp instances, the projection identities, signed support and tile grids, 1323 congruent copies, 1681 cutoff choices, 126 split sequences over the rationals and 28 finite fiber squares.

It rejects 54 mutations. The rank tests model a split exact sequence of vector spaces. No finite rank or linear structure is assumed for the actual homotopy quotients. The finite tests exercise proof steps and cannot certify all real, field, measure or categorical claims.

The separate audit records the second implementation and its source checks. The remaining acceptance steps are a serialized `lake build` followed by `leanchecker --fresh` in the matching environment, with a check of the resulting theorem dependencies. Until then, no compilation or kernel result is claimed.
