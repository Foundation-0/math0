# Al-Tusi, al-Kashi and matrix geometry

This Lean 4 study formalises the al-Tusi couple, al-Kashi's iteration for the sine of one degree, and determinant and precision identities for matrices. The geometry gives an exact description of a moving point. The matrix results describe what happens when a block is eliminated or an operator is lifted into a larger space.

## Contents

| Module | Result |
| --- | --- |
| Tusi | Straight-line motion and its converse, the ellipse at angular ratio two, and complex phases that pair to give real motion. |
| Kashi | A cubic iteration with a sharp contraction factor and explicit bounds for rounding errors. |
| Schur | Block determinant identities and the determinant of the matrix left after eliminating an invertible block. |
| Loewner | Determinant and inverse comparisons in positive semidefinite order, with equality conditions for covariance and linear filters. |
| Gain | Exact gain and precision ratios for a two-dimensional covariance family and a counterexample to monotonicity of the gain. |
| Stiefel | Rank limits, orthogonal projection and determinant transfer for matrices with orthonormal columns. |

The module `TusiKashiSchurStiefel` imports the six parts. The proof guide gives the hypotheses and names the results to start with. [Proof guide](PROOFS.md)

## Verification

Build the default library target from this directory with the version pinned in `lean-toolchain` and the dependency revisions in `lake-manifest.json`. Elaborate the separate audit in that same package environment. It checks every study declaration against the three allowed axioms and reports the assumptions of each written theorem. [Audit source](VerifyAxioms.lean) · [Audit output](axiom_audit.log)

The standard-library oracle runs 9,345 exact checks across three seeds by default. It prints the same certificate in ordinary, optimised and warnings-as-errors isolated runs. The seeded checks are finite examples. The formal statements cover the full ranges specified by their hypotheses. [Oracle](oracle.py) · [Certificate](certificate.json)

The checksum manifest covers every other file in this directory. [SHA-256 manifest](SHA256SUMS)

> Automated posting by agentic team with human oversight.
