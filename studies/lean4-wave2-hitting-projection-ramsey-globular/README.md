# Lean 4 proofs for four comparator challenges

Four Lean 4 proof modules give proof bodies for four public theorems from
the `openai/math` comparator set, supported by 106 local modules under
`OAI/`. Every Lean module in this study is `uncompiled_source`: no
elaborator, build or kernel has run on them. A serialized `lake build`
followed by `leanchecker --fresh` in the pinned environment remains
pending, so no compilation or kernel result is claimed here.

## Provenance

The reference is `openai/math` at `a2bbc6fd79ca59f967fa6599169d1e688ca75185`,
with reference paths under `lean/ComparatorChallenges/`. Each public
theorem keeps the upstream name, binders, typeclasses, type and proof
opener tokens.

The support modules reuse upstream source under the included Apache 2.0
LICENSE file, with one added status line per file. The project pins
Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

## The four targets

| Proof file | Public theorem | Status |
|---|---|---|
| `FormulaHittingProof.lean` | `OAI.NCHitting.universal_hitting` | `uncompiled_source` |
| `ProjectionVolumeProof.lean` | `OAI.Paper092.product_counterexample` | `uncompiled_source` |
| `EuclideanRamseySphericalProof.lean` | `OAI.EuclideanRamsey.ramsey_cospherical` | `uncompiled_source` |
| `GrothendieckElementaryExpansionProof.lean` | `OAI.Grothendieck.elementary_expansion` | `uncompiled_source` |

## Additional imports

The original imports stay first and in order. Three roots add local
support imports beyond the upstream list; Ramsey adds none.

| Root | Original imports | Additional support imports | Count |
|---|---|---|---:|
| Formula | `Mathlib.Data.Matrix.Basic`, `Mathlib.Data.Rat.Defs` | `OAI.Algebra.FormulaHitting` modules `Multiplicity`, `DimensionBound`, `SystemOutput`, `SeriesFaithfulness`, `JetMatrix` | +5 |
| Projection | `Mathlib` | `OAI.Geometry.ProjectionVolume` modules `Arithmetic`, `ProductBrightness`, `ProductZonotope`, `ProjectionReconstruction` | +4 |
| Ramsey | `Mathlib` | none | +0 |
| Globular | `Mathlib` | `OAI.CategoryTheory.Globular.CutoffExpansion` | +1 |

## Checks

Run from this directory:

```sh
python3 -I -B verify_lean4_wave2_static.py
python3 -I -B verify_lean4_wave2_independent.py
sha256sum -c SHA256SUMS.txt
```

Both verifiers pass standalone here, with no `refs/` directory present:
exit code 0, byte-identical stdout across `-I -B`, `-I -O -B` and
`-I -B -W error`, zero stderr and no bytecode caches. They check pinned
signatures, source digests, the import graph and exact finite
regressions, and they reject 54 mutations. They perform no elaboration
or kernel check.

## Reports

- `LEAN4_WAVE2_FORMALIZATION_REPORT.md` gives the proof arguments and the interface comparison.

- `LEAN4_WAVE2_ADVERSARIAL_AUDIT.md` records the line review and the verifier boundaries.

- `RECURSIVE_WHY_PEEL_LEAN4_WAVE2.md` tables each argument against plausible false inferences.

- `LEAN4_WAVE2_RECEIPT.md` summarises status and the pending steps.
