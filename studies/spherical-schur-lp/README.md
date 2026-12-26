# Spherical determinants: Woodbury-Schur duality, quotient-LP slack, and obtuse spectral sandwiches

This study proves determinant sandwiches and spectral majorization bounds for unit configurations $u_1, \dots, u_N \in S^{d-1}$ with Gram matrix $G = U^\top U$ and frame operator $S = U U^\top$. The full manuscript is in `SPHERICAL_SCHUR_LP_THEOREM.md`, the Lean 4.36.0 formalization in `SphericalSchurLPTheorem.lean`, and the exact rational oracle in `verify_theorem_oracle.py`.

## Contents

| File | Role | Verification |
|---|---|---|
| `SphericalSchurLPTheorem.lean` | 90 formal theorems (`0` sorry, targeted Mathlib imports) | `lean -DwarningAsError=true`, `leanchecker --fresh` |
| `VerifyAxioms.lean` | Axiom check over all 90 theorems | Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) |
| `axiom_audit.log` | Saved Lean, `leanchecker --fresh`, and axiom output | Audited locally under Lean `v4.36.0` |
| `verify_theorem_oracle.py` | 7,524 exact `int`/`Fraction`/`Q(sqrt 5)` checks | 3-mode deterministic Python (`-I -B`, `-I -O -B`, `-I -B -W error`) |
| `SPHERICAL_SCHUR_LP_THEOREM.md` | Full proofs, literature notes, and theorem map | Matches Lean and oracle scope disclosures |

## Replay

```sh
cd studies/spherical-schur-lp
sha256sum -c SHA256SUMS
python3 -I -B verify_theorem_oracle.py
```

For Lean verification (`v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), run `lake build` and `lake env leanchecker --fresh SphericalSchurLPTheorem`.
