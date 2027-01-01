# Verification receipt

## Scope

The seven source files and `README.md` form the deliverable. The manifest covers these eight files and excludes itself, the original briefs and the reference collection. The conclusions concern finite algebra and conditional analytic estimates. No certificate data were ingested.

| File | What was checked |
|---|---|
| `README.md` | Study scope, five investigations, formal verification boundary and standalone commands |
| `NS_MOTIVES_BARE_OPERATOR_BRIDGE.md` | Seven theorems and their proofs across five investigations, with explicit hypotheses, source locations and counterexamples |
| `RECURSIVE_WHY_PEEL_NS_MOTIVES.md` | Eleven questions, each with a control, derivation, falsifier and stopping criterion |
| `MotivicCoercivityRealizationBridge.lean` | Direct standalone elaboration, dependency inspection and statement review |
| `verify_ns_motives_bridge.py` | Primary exact finite calculations and negative controls |
| `verify_ns_motives_bridge_independent.py` | Independently written exact checks with different matrices, algebra, arithmetic and contraction examples |
| `NS_MOTIVES_ADVERSARIAL_AUDIT.md` | Source comparison, proof review and independent test design |
| `NS_MOTIVES_RECEIPT.md` | Scope, reference revisions, verification conditions and output digests |

The flow paper, calculation audit and independent status are pinned respectively to `04d6f97e4a3092e2ab0f210a319eb97b551068ee`, `4fa14c1f263d4cc78788d9670fef7dda10a5b2da` and `bac1631c821ddbb3dafb06a998a53a7ec4346fa5`. Their locations are `buckmaster_ns`, `buckmaster_audit` and `buckmaster_julia` in the reference collection. The source line numbers refer to the supplied snapshots.

## Formal result

**Directly checked with Lean 4.34.1**, revision `5045d0056413266e57c625dcd7c365b10e377c52`. The single source imports `Std`. No project build was used. There are 23 public theorems and one private helper. No proof gaps, native decision shortcuts or added axioms occur. Inspection of the dependencies of all 24 proofs returned only the standard foundations `Quot.sound`, `propext` and `Classical.choice` in the union.

* The quotient proofs establish existence and pointwise uniqueness of descent, joint minimality, closure under transitions, obstruction by a separating pair and preservation of a discrepancy by an injective test.
* The block calculation proves completion of the square on an additive group with a symmetric rational pairing and a supplied solver for the mixed term. Negativity yields the unique orthogonal maximum and the equivalence of strict bounds on its section. The retained coordinate is an index. The scalar specialisation constructs the solver and proves the exact two by two margin.
* The dissipation results use rational energy readouts. They exclude a non-expanding inverse, recurrence after strict loss in a non-expanding semigroup, and conservative recovery. The bounded inverse result assumes arbitrarily attenuated unit modes. The evaluation result assumes a norming pair. Halving supplies a reversible control.

The general rank, graded-algebra construction, flag, tensor and Banach-space arguments are mathematical proofs in the article. Elaboration of the module does not check those proofs or the continuum certificate.

## Standalone execution

The two verifiers use exact integers and rational fractions from the standard library. Each ran as the only file in a fresh temporary directory, without the references, under interpreter version 3.14.8. The three flag sets were `-I -B`, `-I -O -B` and `-I -B -W error`. Each of the six runs returned status zero, with **0 B** on standard error and **PYCACHE=0**. Full standard output matched byte for byte across the three runs of each file. The digests below measure the output streams, including their final line breaks.

| Verifier | Bytes | SHA-256 of standard output |
|---|---:|---|
| Primary | 546 | `fe0b7b4d9e1213953c12d76d41342a4146b5826f5dac662273236baf9177af5c` |
| Independent | 1001 | `4c4cf2e6957d0eb948e20129f68db3500ec20b1a068d6b2fe48d9677a6bca226` |

The primary calculation checks all five investigations. The determinant routine clears denominators and checks exact division. The negative controls include missing directions, an incorrect section, a neutral tilt, inadequate integer widths, a hidden residual and a double root. The seven-product and direct formulas are compared on basis pairs and sign vertices. The support test enumerates 225 nonempty support pairs for each output. The shear test includes all 1,024 states at each bit depth and four prefixes. The independent calculation also compares its determinants with the signed permutation formula and tests all 2,744 basis triples in each of two graded algebras.

## Limits of the result

The status record for Stage 13 has **0 of 64 conditions proved**. That record is inconclusive. The recorded product checks passed, and the version 2.44 hyperbolic sine report describes a finite error. Family 388 concerns unforced flow. The examples establish neither a defect in the recorded run nor a fresh proof of its validity.

The exact correspondence preserves a selected finite pairing. No geometric origin, universal spectral comparison, algebraicity claim or general non-integrability theorem follows. The arithmetic lower bound uses independently variable product errors and exact linear combinations. Exact integer splitting has different hypotheses. The local contraction test depends on full-space estimates.
