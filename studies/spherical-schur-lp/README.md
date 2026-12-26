# Spherical determinants: Woodbury-Schur duality, quotient-LP slack, and obtuse spectral sandwiches

This study proves determinant sandwiches and spectral majorization bounds for unit configurations $u_1, \dots, u_N \in S^{d-1}$ with Gram matrix $G = U^\top U$ and frame operator $S = U U^\top$, together with the general $(d, k)$ spherical-simplex integrality gap formula.

## Contents

| File | Role | Verification |
|---|---|---|
| `SphericalSchurLPTheorem.lean` | 90 formal theorems (`0` sorry, 13 targeted Mathlib imports) | `lean -DwarningAsError=true` (`6s`), `leanchecker --fresh` (`359s`, exit `0`) |
| `VerifyAxioms.lean` | Axiom check over all 90 theorems | Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) |
| `axiom_audit.log` | Saved `SphericalSchurLPTheorem` axiom & `leanchecker` output | Audited locally under Lean `v4.36.0` |
| `GeneralSphericalLPGap.lean` | 30 pure-Init theorems (`0` Mathlib): general $\Delta_{\mathrm{LP}}(d, k) = \frac{\rho(k-\rho)}{dq(q+1)}$ and partition optimality | `lean -DwarningAsError=true` (`1.96s`), `leanchecker --fresh` (`50.14s`, exit `0`) |
| `general_dk_gap_axioms.out` | Saved 13-theorem axiom report for `GeneralSphericalLPGap` | Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) |
| `verify_theorem_oracle.py` | 7,524 exact `int`/`Fraction`/`Q(sqrt 5)` checks | 3-mode deterministic Python (`-I -B`, `-I -O -B`, `-I -B -W error`) |
| `verify_general_dk_gap.py` | 820 pairs ($d \le 40$), 914 partitions ($d \le 16$), $m \le 50$ exact `Fraction` oracle | 3-mode deterministic Python PASS (`0` asserts, `0` floats) |
| `SPHERICAL_SCHUR_LP_THEOREM.md` | Full proofs, literature notes, and theorem map | Matches Lean and oracle scope disclosures |

## Replay

```sh
cd studies/spherical-schur-lp
sha256sum -c SHA256SUMS
python3 -I -B verify_theorem_oracle.py
python3 -I -B verify_general_dk_gap.py
```

For Lean verification (`v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), `GeneralSphericalLPGap.lean` runs standalone via `lean -DwarningAsError=true` and `leanchecker --fresh`; `SphericalSchurLPTheorem` runs with `lake build` and `lake env leanchecker --fresh SphericalSchurLPTheorem`.
