# Exceptional Geometry, Restricted Q-Systems, Simplicial Hodge Merge, and FugueMax Posets

Standalone exact-arithmetic and pure-`Init` Lean 4.37.1 study certifying algebraic cores across four linked structures: `E_8 -> E_7 -> Spin(12)` (`D_6` half-spin, dim 32) branching counts and scalar identities motivated by Serre's Conjecture II, char-3 affine plane signed Sidon rigidity, level-2 restricted Q-systems (`E_6`, `E_7`, `E_8`), and discrete merge obstructions (Hodge 1-Laplacian and `FugueMax` posets).

## Contents

- `ExceptionalCasesCore.lean`: 26 standalone `import Init` Lean 4.37.1 theorems (zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero `maxHeartbeats`).

- `check_axioms.lean`: exhaustive `#print axioms` audit over all 26 theorems (11 zero-axiom, 5 `[propext]`, 10 standard-only `[propext, Classical.choice, Quot.sound]`, zero non-standard axioms).

- `verify_exceptional_cases.py`: standard-library Python exact rational (`fractions.Fraction`) and integer verifier covering 6 suites with zero floating-point rounding and zero bare `assert` statements.

- `SHA256SUMS.txt`: SHA-256 manifest sealing the study files.

## How to Replay

Exact Python verifier (all three interpreter modes exit 0 with byte-identical stdout `2b5ff17f738fd6b71a79ab38a3f107d412af66e0b40986923dee2ee7c81690fc` and payload hash `30f99829a46c5c0a140b299726bb19bfd030f9986c8bc4b3d46e2f3c73e22ae0`):

```bash
python3 -I -B verify_exceptional_cases.py > out_ib.json
python3 -I -O -B verify_exceptional_cases.py > out_iob.json
python3 -I -B -W error verify_exceptional_cases.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Standalone Lean 4.37.1 build, fresh kernel check, and axiom audit (pure `Init`, no Mathlib build required):

```bash
lean -M 2048 -j 1 -DwarningAsError=true -o /tmp/ExceptionalCasesCore.olean ExceptionalCasesCore.lean
LEAN_PATH="/tmp:$(lean --print-libdir)" leanchecker --fresh ExceptionalCasesCore
LEAN_PATH="/tmp:$(lean --print-libdir)" lean -M 2048 -j 1 check_axioms.lean
sha256sum -c SHA256SUMS.txt
```

## Certified Results

| Family | Lean theorems and Python checks |
|---|---|
| `E_7` Serre Conjecture II algebraic core | `E_8(240) -> E_7(126) -> 56 = 24 + 32` (`Spin(12)` / `D_6` even half-spin, dim `32`; upstream `verify.py` denotes these rank-6 sign vectors `spin(6, p)`) and `133 = 3 + 66 + 64` adjoint branching; `det(C_{D_4}) = 4` vs orthogonal 4-coroot Gram determinant `16` (determinant ratio only); Lean checks four sign masks of each parity and literal arithmetic, and Python counts perpendicular root sets (four of size 24 and four of size 8, not their types); scalar Amer-Brumer cancellation and degree-drop expressions, conditional norm-coordinate identities, and Boolean XOR bookkeeping (not actual Brauer-group transport). |
| `AG(2,3)` signed Sidon rigidity (Fake Projective Planes) | Universal proof via `F_3` Cramer's rule that no `(2,2)` signed Sidon set exists in `F_3^2 x Z_2`; explicit `(2,2)` witness `{(0,0;0), (1,0;0), (0,1;1), (1,2;1)}` in `F_5^2 x Z_2` (`180` normalized sets at `p = 5` vs `0` at `p = 3`); exact `54` four-point caps and `432` size-4 `(3,1)/(1,3)` signed Sidon sets covering `F_3^2`. |
| Level-2 restricted Q-systems (`E_6`, `E_7`, `E_8`) | Exact ring identities `x_i^2 = 1 + prod_{j ~ i} x_j` for all nodes simultaneously: `E_8` (`8/8`) in `Z[sqrt(2)]` (`x_4 = 16 + 12*sqrt(2)`, `x_4^2 = 544 + 384*sqrt(2)`), `E_7` (`7/7`) in `Z[phi, sqrt(2)]` (`x_4 = 3 + 6*phi`), and `E_6` (`6/6`) in `Z[t]/(t^3 - t^2 - 2t + 1)` (`t = 2*cos(pi/7)`, `x_4 = 2*t + t^2`). |
| `E_7` supplied triple lattice arithmetic (Python only) | `det(C_{E_7}) = 2`; supplied triple `(q, m, m)` with `q = 3*w_2 + 3*w_7`, `m = 2*w_1 + w_4` (compact `[3, 3, 2, 1, 2, 1]`) has exact positive integer root coordinates `[25, 35, 46, 67, 51, 35, 19]` in `Q(E_7)` and zero central-character parities. No uniqueness, indecomposability, facet or enumeration claim is verified. |
| Simplicial Hodge 1-Laplacian merge obstruction | Exact chain complex `B_1 B_2 = 0` on a 4-vertex, 5-edge, 1-face complex; harmonic generator `h = (1, 1, 3, 3, 2)` in `ker(L_1)` gives exact orthogonal split `24*f = f_grad + f_harm` (`360 + 216 = 576`, `3/8` harmonic energy ratio), while `ker(L_1)` is zero for one specified spanning tree in Lean and all eight spanning trees in the Python computation. |
| `FugueMax` causal-poset merge ordering | Exact linear-extension collapse on the 4-node impossibility poset (`2 -> 1`, forcing `AXBC` and breaking `XC`) and 5-node separation poset (`3 -> 2 -> 1`, `Fugue` emits `AYXBC` vs `FugueMax` forcing `AXYBC`), plus 60-trial 3-replica convergence and physical tombstone-GC crash witness in the local simulator, not a proof of convergence of an external implementation. |

## Scope and Limits

The Lean theorems and Python checks certify the algebraic identities, finite combinatorial counts, and operational models listed above. They do not formalize Galois cohomology transfer in positive characteristic, arbitrary-level (`ell > 2`) restricted Q-system positivity, or completeness of any upstream `E_7` cone enumeration. The upstream Paper 05/07/08/10 and verify.py references were supplied without a pinned source; their claims (including uniqueness of the supplied E7 triple) are not independently established here.
