# Hessenberg Tilted Lattice, Abelian Group-Exponent Split and Post-Tiling Torus Drop

Pure-`Init` Lean 4.36.0 formalization and independent exact-arithmetic verification
of a lower-Hessenberg Toeplitz lattice family, its cyclic quotient, and the
post-tiling drop for cube packings on the torus `(Z / (m^(R+1) + 1))^(R+1)`.

## Main objects

For integers `R >= 1` and `m >= 2`, let `d = R + 1`, `q = m^R`, `n = m^(R+1) + 1`,
and `N = n^R`. Define the `d x d` lower-Hessenberg Toeplitz matrix

```
(M_m^(R))[i][j] = 1                     if j = i + 1
                  (-1)^(i-j) m^(R-(i-j)) if j <= i
                  0                     if j > i + 1
```

with row lattice `Lambda_m^(R) = Z^d M_m^(R)`.

### Theorem 1 — Tilted lattice and group-exponent split

For all `R >= 1` and `m >= 2`:

1. `det(M_m^(R)) = (m^(R+1) + 1)^R`, from the bidiagonal reduction `E M_m^(R)` with
   `det(E) = m^R`. Every leading `k x k` minor equals `m^(d-k) n^(k-1)`.
2. `lambda_1^(infinity)(Lambda_m^(R)) = m^R`. Row 0 attains `m^R`, and no nonzero
   lattice vector has all entries of absolute value below `m^R`.
3. `Z^d / Lambda_m^(R) ~= C_N` is cyclic, witnessed by the integer column `g` with
   `g_0 = 1` and `g_j = (-1)^j m^(R+1-j) n^(j-1)`, and by
   `adj(M_m^(R))[0][R] = (-1)^R`. Hence the cyclic rank-one peak family
   `D_{m^R}(C_{(m^(R+1)+1)^R}) = R + 2` for all `R >= 1`, `m >= 2`.
4. Axis periods are `N` on axis 0 and `n^(R+1-j)` on axis `j` (`1 <= j <= R`),
   all strictly greater than `m^R`; there are no Hajos columns.
5. The group exponent separates `R >= 2` from `R = 1`: for `R = 1`, `n M^{-1}` is
   integral, while for `R >= 2` the entry `(n M^{-1})[0][R] = (-1)^R / n^(R-1)`
   is non-integral, and `N` does not divide `n adj(M_m^(R))[0][R]`.

### Theorem 2 — Post-tiling torus drop

Let `mu(n, R, R+1)` be the maximum, over homomorphisms `A : Z^(R+1) -> (Z/n)^R`,
of the least sup norm of a nonzero integral vector in the kernel. Then
`mu(m^(R+1)+1, R, R+1) < m^R` for all `R >= 2`, `m >= 2`. In particular:

- Unconditional pigeonhole proof for `m = 2` and every `R >= 2`: `R + 1 < 2^R`
  and `gcd(2^R, 2^(R+1)+1) = 1`.
- Universal canonical-generator witness: for `c = (1, m, ..., m^R)` modulo `n`
  and multiplier `t = m^R - m + 1`, the centered sup norm is exactly
  `m^R - m + 1 < m^R`.
- Divisor ceiling: for even `R >= 2`, `3 | n`, giving `mu(n, R, R+1) <= n / 3`.
- Exact values verified exhaustively: `mu(9,2,3) = 3`, `mu(28,2,3) = 8`,
  `mu(17,3,4) = 7`; exhaustive drop existence for `(R,m)` in
  `(2,2), (2,3), (2,4), (2,5), (3,2)`.

### Theorem 3 — Radical-free rational Sturm stability

For cubic lens cells with trace `T(s)`, the closed stability condition `|T(s)| <= 2`
on a rational interval is decided in exact rational arithmetic, with no square
roots and no turning-point computation, by applying the odd-multiplicity Sturm
test to `2 - T` and `2 + T` after stripping endpoint factors.

The stable witness `T(s) = 1 - 5s + 6s^2 - 2s^3` on `[0, 2]` has shifted form
`x(1 - 2x^2)` with `x = s - 1`, satisfies `|T| <= 1`, has Bernstein coefficients
`(1, -7/3, 7/3, -1)` on `[0, 2]` (so the cubic Bernstein box test fails), and has
irrational turning points. Two unstable cubic witnesses are also verified.

## Contents

| Path | Role |
|---|---|
| `lean/HessenbergBasic.lean` | Definitions and entry/cancellation lemmas (12 theorems) |
| `lean/HessenbergDet.lean` | Determinant locality and column/row lemmas (14 theorems) |
| `lean/WindowBounds.lean` | Counting, window, overlap and mass lemmas (21 theorems) |
| `lean/CheckAxioms.lean` | Axiom audit for the main theorems |
| `scripts/verify_independent.py` | Independent exact integer/`Fraction` verifier (11,371 checks) |
| `scripts/audit_r4.sh` | AST audit and 3-mode byte-identical replay |
| `logs/` | Build, checker, axiom and replay logs |
| `VERIFICATION_RECEIPT.md` | Machine-checked receipts and check breakdown |

## Lean scope

The Lean modules import only `Init`, compile with `-DwarningAsError=true`, contain
no `sorry`, no custom `axiom`, no `native_decide`, and the audited theorems depend
only on the standard axioms `[propext, Classical.choice, Quot.sound]`. All 47
theorems are kernel-checked, and both `leanchecker -v` and `leanchecker -v --fresh`
replay successfully.

The files define the full target propositions `latticeGoals R m` and
`torusGoals R m`. Their complete conjunction proofs, the general Sturm decision
rule, and the all-parameter torus drop are established in the accompanying study
memo and checked computationally by `scripts/verify_independent.py`; they are not
yet mechanized end-to-end in Lean.

## Reproduction

```
cd studies/hessenberg-exponent-split-and-torus-drop
export ELAN_NO_OVERRIDE_NOTICE=1
lake build
export LEAN_PATH="$PWD/.lake/build/lib/lean"
leanchecker -v HessenbergBasic
leanchecker -v HessenbergDet
leanchecker -v WindowBounds
leanchecker -v --fresh HessenbergBasic
leanchecker -v --fresh HessenbergDet
leanchecker -v --fresh WindowBounds
lean CheckAxioms.lean
cd scripts && bash audit_r4.sh
```
