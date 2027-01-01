# Coordinate-Free Plebanski Factorization, Half-Spin Clifford S_5 Cliff, Adaptive-Survey Farkas Duality, Period-Scale 6-Jet Collision, and E_5 to Kottler Bridge

This study provides `122` machine-checked theorems in Lean 4.37.1 using only the core `Init` library, paired with an independent zero-float Python verifier (`561` exact checks and `6/6` mutation traps). Every proof compiles with `-DwarningAsError=true`, passes `leanchecker --fresh`, and uses only standard Lean kernel axioms (`0` sorry, `0` custom axioms, `0` unsafe decision tactics).

## What this study proves

The module `PlebanskiHalfSpinFarkasE5Core.lean` (`2,263` lines, `122` public theorems) covers four parts:

| Section | Theorems | Key formalized results |
|---|---:|---|
| Exact foundation | `24` | Integer cancellation and sign lemmas, exact `RatQ` equivalence and order proofs, and `QSqrt2` arithmetic including Brahmagupta-Pell norm multiplicativity in `Z[sqrt(2)]`. |
| Part 1: Plebanski and gravity audits | `34` | Universal 9-variable symmetric matrix factorization `[v]_x adj(K) [v]_x = (Kv)(Kv)^T - (v^T K v) K` and determinant perfect-square theorem `det([v]_x adj(K) [v]_x + det(K) K) = det(K)^2 (det(K) - v^T K v)^2`; non-symmetric birefringence break (`det K_ns = 35`, cleared determinant `35^2 * 1476`, unconditional `41`-adic proof `1476` is not a rational square); 2PN loophole `alpha_c(u) = sqrt(1 - 2u + c u^3)` keeping `beta_PPN = 1` for all `c`; Lovelock linear-ansatz gap; 4D Minkowski null-cone algebra; golden-ratio shadow (`60500 > 34596`); photon-sphere `(3/4)(27/4) = (3/2)^4`; Buchdahl roots and sign (`36 < 1008`); Oppenheim CQ Schur bound; 2x2 Peres-Horodecki PPT; universal discrete CKN Holder `(1/4, 3/4)`. |
| Part 2: Half-spin, Farkas, period scale, and state cones | `46` | Explicit `2^(n-1) x 2^(n-1)` half-spin Clifford operator `T_k` (`n = 2..5`), Gallavotti-Cohen transposition `T_k^T = T_(1-k)`, shifted moments and cubic Pfaffian `tr(M^3) = 24 det(A)`, symmetric collapse, `n = 4` block-diagonal splitting into degree `<= 2` factors mod `11, 13, 17`; `n = 5` exact 5x5 Hamiltonian determinant at `r = 0..5`, all `7` cycle types of `S_5` on `Q_5(u)` (`p in {5, 7, 11, 13, 19, 31, 41}`), and degree-16 `Q`-irreducibility of `chi(3 T_5(1/3))` via Krylov conjugacy, explicit factorizations, zero-division Frobenius Bezout test, and Dedekind subset-sum exclusion across `p in {7, 11, 13}` (`[1,5,5,5]`, `[2]^8`, `[4,12]`); universal weak Farkas duality; Gray-code adaptive surveys for `e = 1..5` (diameters `3..63`, negative mass `2^e - 1`, optimal integer dual `|y_p + y_r| <= 1`); CHSH PR-box `1/2`; 3-bit pinwheel; period-scale `C in {2, 9}` identities, `S = 1440` `Z[sqrt(2)]` bivariate Goursat PDE verification of `28`-monomial 6-jet collision and degree-7 split `(-735/4, 875/16) sqrt(2)`, critical-point degree-6 split `-1/48`; `reset-swap` cone `{(4,3), (1,2)}` vs `(2/3)^k` decay. |
| Part 3: `E_5` to lukewarm Kottler bridge and prime traces | `18` | Universal algebraic congruent-number bridge from any rational non-2-torsion point `(x, y)` on `E_n : y^2 = x^3 - n^2 x` to a 4-rational-horizon lukewarm Kottler spacetime `H = n y^2 / (x^2 + n^2)^2, q = 1` with pairwise residue cancellation; full 2-torsion coset of `P = (-4, 6)` on `E_5` (`x in {-4, 25/4, -5/9, 45}`) collapsing to `2P = (1681/144, -62279/1728)`, area-5 triangle `(3/2, 20/3, 41/6)`, and horizons `{41/36, 41/5, 41/45, -41/4}` at `H = 180/1681`; odd-rank real skew determinant vanishing (`r = 1, 3, 5`) and universal two-sided PSD linear-term vanishing; prime Hasse bounds and trace census up to `p = 97` contrasting CM `E_5` (`13/23` zero traces) with non-CM `37a1` (`2/24` zero traces at `p = 17, 19`); exact `p = 3 (mod 8)` quartic exclusion and `P = 29/10` cutoff refutation (`169/108 > 40/29`). |

## File layout

| File | Role |
|---|---|
| `PlebanskiHalfSpinFarkasE5Core.lean` | Standalone pure-`Init` Lean 4.37.1 proof module (`122` public theorems) |
| `check_axioms.lean` | Prints axiom dependencies for all `122` public theorems |
| `verify_plebanski_halfspin_farkas_e5.py` | Independent zero-float Python stdlib verifier (`561` checks, `6/6` mutation traps) |
| `lean-toolchain` | Pins `leanprover/lean4:v4.37.1` |
| `SHA256SUMS.txt` | SHA-256 manifest for the study files |

## Reproducibility

```sh
TMPD=$(mktemp -d)
lean -DwarningAsError=true -M 2048 -j 1 -o "$TMPD/PlebanskiHalfSpinFarkasE5Core.olean" PlebanskiHalfSpinFarkasE5Core.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh PlebanskiHalfSpinFarkasE5Core
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -DwarningAsError=true -M 2048 -j 1 check_axioms.lean
rm -f "$TMPD/PlebanskiHalfSpinFarkasE5Core.olean" && rmdir "$TMPD"

python3 -I -B verify_plebanski_halfspin_farkas_e5.py
python3 -I -O -B verify_plebanski_halfspin_farkas_e5.py
python3 -I -B -W error verify_plebanski_halfspin_farkas_e5.py
sha256sum -c SHA256SUMS.txt
```

## Verification summary

| Check | Result |
|---|---|
| `lean -DwarningAsError=true -M 2048 -j 1` | Exit `0` (`48.2s`, `0` warnings) |
| `leanchecker --fresh PlebanskiHalfSpinFarkasE5Core` | Exit `0` (`64.7s`) |
| `check_axioms.lean` (`122/122` public theorems) | `16` zero-axiom, `9` `[propext]`, `22` `[propext, Classical.choice]`, `75` standard three, `0` unsafe |
| Uncached kernel axiom closure (`683` roots, `3,143` exact / `3,259` hardened nodes) | `0` policy violations, `0` cache underreports, `0` kernel closure extras |
| Python verifier (3 isolated modes) | Byte-identical stdout (`4a8ee1fef893`), payload `a4833c9aaf40`, `561` checks, `6/6` mutation traps, `0` floats, `0` bare asserts |
