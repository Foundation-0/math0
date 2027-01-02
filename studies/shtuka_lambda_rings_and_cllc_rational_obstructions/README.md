# Shtuka Lambda Rings and CLLC Rational Obstructions

Pure-stdlib exact `int`/`Fraction` verification package crossing Nicholas Bulka's shtuka / lambda-ring work with the `TPColor/categorical-local-langlands-conjecture` preprints, plus exact finite-field Whittaker–Hecke and Schur-index computations over `Q`.

## Contents

| File | Role |
| --- | --- |
| `verify_shtuka_cllc_collision.py` | Zero-dependency exact verifier: 6 checks (`P1..P6`) + 6 adversarial traps (`T1..T6`), pure `int`/`Fraction` arithmetic, no floats, no bare `assert` statements. Byte-identical stdout across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`. |
| `DISCOVERY_MAP_SHTUKA_CLLC.md` | Full discovery report: source inventory, exact verified results table, 3-regime coefficient-ring phase diagram, adversarial traps, and honest scope boundaries. |

## Verified Results

### 1. Rational Taylor-IVT refutation of `G_k(cx) = G_k(x)` primality (P2/T1)

Bulka's `absolute-shtuka-candidate` series `G_k(z) = e^{z^k}/z` satisfies `G_k(cx) = G_k(x) <=> e^{(c^k-1)x^k} = c`. Exact rational Taylor-bracket interval IVT (root brackets of width `< 10^{-10}`, every inequality certified by rigorous rational upper/lower Taylor bounds) proves positive roots exist for **composites `c in {4, 6, 9}` and rational `c = 3/2`** across `k in {1, 2, 3}` — the equation has **zero primality sensitivity**.

This is contrasted against genuine discrete Frobenius–Stepanov rigidity, which the same verifier confirms exactly:

- **Hasse–Weil** `|N_p - (p+1)|^2 <= 4p` on the CM curve `E: y^2 = x^3 + x` for `p in {7, 11, 13, 17, 19, 23}` (with `N_p = p+1` exactly when `p = 3 mod 4`).
- **Stepanov rank**: exact full-rank confluent Vandermonde matrices on the quadratic residues of `F_7` (`6x6`, rank `6`, minimal order-2 polynomial `X^6 - 2X^3 + 1`) and `F_11` (`10x10`, rank `10`, minimal order-2 polynomial `X^10 - 2X^5 + 1`).

### 2. Constructive positive result: `Z_(p)`-integrality of lambda-ring Christol/shtuka series (P1/T2)

Comparing the Cayley tree `C(z) = z exp(C(z))`, the Artin–Hasse power-Frobenius `T_p(z)`, and the Borger lambda-ring Adams–Frobenius `A_{p}(z)` across `p in {2, 3, 5, 7}`:

- `T_p` and `A_{p}` are **100% `Z_(p)`-integral** for all verified degrees, while naive Cayley `C(z)` fails `p`-integrality immediately at `n = p+1` (`v_p = -1`).
- The Borger lambda-ring construction **cures the Artin–Hasse quadratic defect** `v_p(T_p[p^r]) = (p-2)r + (p-1)*C(r,2)` into the **exact linear law** `v_p(A_{p}[p^r]) = (p-2)r`, with exact unit sign `p^{-(p-2)r} A_{p}[p^r] = (-1)^r (mod p)` and a **universal `+1` first-divergence gap** `T_p[p+2] - A_{p}[p+2] = 1`.
- Exact Artin–Hasse telescoping `p log E_p(w) - log E_p(w^p) = p w` verified coefficient-wise.

### 3. SSYT Dual Cauchy and the characteristic-2 `PGL_2` cocycle (P3, P6/T3/T6)

- **Dual Cauchy identity** `prod_{i,j} (1 + x_i y_j) = sum_{lambda subseteq a x b} s_lambda(x) s_{lambda^t}(y)` verified exactly via SSYT enumeration on boxes `2x2` (6 partitions, 15 monomials), `2x3` (10 partitions, 54 monomials), and `3x2` (10 partitions, 54 monomials) — the combinatorial engine underlying Eisenstein–Whittaker compatibility `(W1)`. Dropping the conjugate transpose `lambda -> lambda^t` breaks the identity (trap `T3`).
- **Char-2 `PGL_2` cocycle** `z(g) = ab X_0 + cd X_1` under the Frobenius-twist action, from `PGL2AtTwo.lean`:
  - `SL_2(F_4)` (`|G| = 60`, **3,600 pairs**): **0 cocycle violations** and **0/16 coboundaries** — strictly non-split `0 != [z] in H^1(SL_2(F_4), V^{(1)})`, driving `Ext^{3m}_X(P, P) != 0`.
  - `SL_2(F_2)` (36 pairs): 0 violations but degenerately **splits** (`1/4` coboundary, `v = (1,1)`, since Frob = id on `F_2`).
  - `SL_2(F_3)` (576 pairs): **fails with 280 violations** (`2 != 0` destroys the cocycle in odd characteristic).

### 4. `GL_3(F_2)` Whittaker–Hecke algebra over `Q` (P4/T4)

Direct conjugacy classes `[1, 21, 56, 42, 24, 24]` and the full `6x6` character table verified over exact `Q(sqrt(-7))` by 1st and 2nd orthogonality. The induced Whittaker character `chi_W = [21, -3, 0, 1, 0, 0]` satisfies `<chi_W, chi_W> = 4` (multiplicity-one), giving a 4-dimensional commutative `H_psi(GL_3(F_2))` with generic decomposition `21 = 3_A + 3_B + 7 + 8_St`. A double-coset operator has exact rational charpoly `x^4 + x^3 + 4x^2 - 12x - 16 = (x-2)(x+1)(x^2+2x+8)` with `disc = -28 = -4*7`, proving

`H_psi(GL_3(F_2)) ~=_{Q} Q x Q x Q(sqrt(-7))` — it **cannot split `3_A + 3_B` over `Q`**. Replacing generic `psi` by the trivial character destroys commutativity (trap `T4`).

### 5. `GL_2(F_3)` cyclotomic obstruction and `D_4` vs `Q_8` Schur index (P5/T5)

- `GL_2(F_3)` (`|G| = 48`) requires `zeta_3 not in Q` merely to define a generic Whittaker character `psi`, with commutative 6-dimensional `H_psi` over `Q(zeta_3)`.
- Wild-inertia `D_4` and `Q_8` share identical character tables over `Q_l-bar`, yet over `Q`: `D_4` embeds in `M_2(Q)` (`nu_2 = +1`, Schur index `m_Q = 1`), whereas `Q_8` realizes only in the 4-dimensional rational quaternion division algebra `H_Q subset M_4(Q)` (`nu_2 = -1`, `m_Q = 2`, nontrivial Brauer class `[H_Q] in Br(Q)[2]`).
- **Universal `M_2(Q)` impossibility proof** (trap `T5`): any `I` with `I^2 = -I_2` is `GL_2(Q)`-similar to `I_0 = [[0,-1],[1,0]]`; the operator `L(X) = I_0 X + X I_0` has exact rank 2 with `ker(L) = Q E_1 + Q E_2`, `E_1^2 = E_2^2 = I_2`, `E_1 E_2 + E_2 E_1 = 0`, so `J^2 = (a^2 + b^2) I_2 != -I_2` for all `(a, b) in Q^2` — `Q_8` has no 2x2 rational realization.

## Coefficient Phase Diagram for Rational Categorical Local Langlands

| Coefficient ring | Status | Exact obstruction |
| --- | --- | --- |
| `Z_2[zeta_5]` (integral, `l = 2`) | **FAILS** for `PGL_2` | Characteristic-2 non-split cocycle `0 != [z] in H^1(SL_2(F_4), V^{(1)})` generates unbounded `Ext^{3m}_X(P, P) != 0` |
| `Q` (strict rationals) | **FAILS** naive descent | (i) `H_psi(GL_3(F_2)) ~=_{Q} Q x Q x Q(sqrt(-7))`, `disc = -28`; (ii) `GL_2(F_3)` Whittaker requires `zeta_3 not in Q`; (iii) universal `M_2(Q)` Schur-index proof: `Q_8` has `m_Q = 2` (`nu_2 = -1`) vs `D_4` `nu_2 = +1`, nontrivial `[H_Q] in Br(Q)[2]` |
| `Q_l-bar` (algebraically closed `l`-adic) | **HOLDS** for `GL_n` | `2` inverted, splitting fields (`zeta_p`, `sqrt(-7)`, `sqrt(q)`) present, and `Br(Q_l-bar) = 0` kills every Schur-index obstruction |

## Verification

```bash
python3 -I -B verify_shtuka_cllc_collision.py
python3 -I -O -B verify_shtuka_cllc_collision.py
python3 -I -B -W error verify_shtuka_cllc_collision.py
```

All three modes exit `0` with empty stderr and **byte-identical stdout SHA-256**. **6/6 checks pass, 6/6 traps caught.** Zero bare `assert` statements (AST-verified) across all `.py` files.

## Attribution

- **Nicholas Bulka** (`nicholasbulka.com`): `absolute-shtuka-candidate` (`absolute_shtuka.pdf`) and the lambda-rings/Christol/shtuka companion paper `lambda_rings_christol_and_shtuka.pdf`.
- **TPColor/categorical-local-langlands-conjecture**: `Rational CLLC for GL_n` (Lily Zhang & Evan Li), `Rational FS CLLC`, `Integral CLLC` (Evan Li, Sungwoo Cho, Lily Zhang), and `PGL2_counterexample/PGL2AtTwo.lean`.

## Honest Scope

Finite-field `GL_n(F_q)` Whittaker–Hecke models capture the exact tame/depth-0 and wild-inertia descent obstructions (cyclotomic, splitting-field, Schur-index) without claiming a full proof of `p`-adic `Bun_G` CLLC over non-algebraically-closed fields.
