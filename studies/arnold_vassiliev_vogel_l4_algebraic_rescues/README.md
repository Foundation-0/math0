# Universal Vassiliev-Vogel Degree-4 Invariants, Arnold (1966) Curvature, ADE Trinities, and Exact Algebraic Rescues

This study bundles a pure-stdlib exact `int`/`Fraction` verifier
(`verify_arnold_vassiliev_vogel_l4_rescues.py`) covering three pillars with
9 checks (`C01`..`C09`) and 8 adversarial traps (`T01`..`T08`).
Zero float literals, zero bare `assert` statements, zero third-party
imports. All arithmetic is exact over `Q` (and `Q(i)`) via
`fractions.Fraction`. Deterministic: three interpreter modes
(`-I -B`, `-I -O -B`, `-I -B -W error`) produce byte-identical stdout
with empty stderr.

## Pillar 1: Universal Vassiliev-Vogel Weight-System Invariants L_1..L_4 (`C01`-`C02`, `T01`-`T02`)

Normalized adjoint k-rung ladder weights on the Vogel plane
`(a, b, c)`, `t = a + b + c`:

```
L_k = Tr_{g x g}(Omega^k) / ((2t)^k dim g)
```

computed from the exact split-Casimir eigenvalues `{-2t, -a, -b, -c}` on
`S^2(g)` and `{-t, 0}` on `Lambda^2(g)`.

- **Universal low degrees (`C01`):** across all 13 simple Lie algebras
  (`A_2..A_4, B_2, B_3, C_3, D_4, D_5, G_2, F_4, E_6, E_7, E_8`) plus the
  generic point `(-2, 7, 11)`, the values are dimension-free and universal:

  ```
  L_1 = 0,   L_2 = 1,   L_3 = -1/4
  ```

  `B_3` (so_7) and `C_3` (sp_6), both of dimension 21, are completely
  blind through degree 3.
- **New exact degree-4 invariant (`C01`):** the first separation happens at
  `k = 4` via the dimension-free Vogel polynomial

  ```
  L_4 = (2 t^3 - 3 t sigma_2 - 3 sigma_3) / (16 t^3)
  ```

  with `sigma_2 = ab + bc + ca`, `sigma_3 = abc`. Exact values:
  `L_4(B_3) = 22/125` vs `L_4(C_3) = 121/512`; also
  `L_4(E_6) = 7/64`, `L_4(E_7) = 8/81`, `L_4(E_8) = 11/120`.
- **Deligne exceptional-line collapse (`C02`):** along Deligne's line
  `(-2, u, 2u - 4)` the condition `Y_2(gamma) = 0` enforces the cubic
  minimal polynomial `(Omega + 2t)(Omega + a)(Omega + b) = 0` on `S^2(g)`
  (verified for `A_1, A_2, G_2, D_4, F_4, E_6, E_7, E_{7.5}, E_8`), and
  `L_4` collapses to the exact rational curve

  ```
  L_4(u) = (6 u^2 - 19 u + 24) / (72 (u - 2)^2)  ->  1/12
  ```

  strictly decreasing across `u = 3..12` toward the asymptotic limit
  `1/12`. Off the line, the cubic relation fails with opposite signs:
  residual `B_3 = -945` vs `C_3 = +1176`.

## Pillar 2: Arnold (1966) Euler-Hydrodynamics Curvature and ADE Trinities (`C03`-`C04`, `T03`-`T04`)

Direct exact covariant-derivative computation from structure constants
(Arnold's formula for the sectional curvature of a right-invariant
metric on a Lie group / diffeomorphism group):

- **SO(3) (`C03`):** round inertia `(1,1,1)` gives `K = +1/4`;
  asymmetric body `(1,2,3)` gives `K(e0,e1) = -1/3` with
  `K(e1,e2) = K(e0,e2) = +1/3`.
- **SDiff(T^2) (`C03`):** exact sparse Fourier cosine subalgebra over `Q`:
  trade-wind `K((1,0),(0,1)) = -1/4`, diagonal
  `K((1,1),(1,-1)) = -1/2`, flat integrable plane
  `K((1,0),(2,0)) = 0`, and an explicit 2-mode **positive-curvature
  pocket**

  ```
  K(cos(1,0)+cos(1,1), cos(2,0)+cos(2,1)) = +17/468 > 0
  ```

- **ADE trinities (`C04`):** exact Cartan determinants
  `det(E_6) = 3`, `det(E_7) = 2`, `det(E_8) = 1` (with
  `det(A_n) = n+1`, `det(D_n) = 4`); McKay binary polyhedral orders
  `|2T| = 24`, `|2O| = 48`, `|2I| = 120` (sums of squared extended
  marks); Coxeter numbers `h(E_6, E_7, E_8) = (12, 18, 30)` exactly
  matching Vogel `t = 3u - 6` at `u = (6, 8, 12)` on the Deligne line.

## Pillar 3: Exact Algebraic Rescues (`C05`-`C09`, `T05`-`T08`)

- **Hopf spinor null-cone isometry (`C05`):** the exact map
  `SL(2, Q(i)) -> SO^+(1, 3; Q)` via
  `(x, y) -> (G, B, R, V) = (|x|^2+|y|^2, |x|^2-|y|^2, 2 Re(x* y), 2 Im(x* y))`
  preserves the null cone `G^2 = B^2 + R^2 + V^2` and the Minkowski inner
  product (exact invariant `320` on the test pair) under any rational
  `SL(2, Q(i))` transformation (det = 1).
- **Metallic-mean crossings and Pade envelope (`C06`):** the crossing
  `G^4 - s^2 G^2 - s^2 = 0` reduces via `u = G^2/s` to `u^2 - s u - 1 = 0`;
  for `s = 1..5` the companion matrix `M_s = [[s,1],[1,0]]` satisfies
  `M_s^2 = s M_s + I` with `M_s^2` in `SL(2, Z)` hyperbolic of trace
  `s^2 + 2` (`s = 1` is the Arnold cat map `[[2,1],[1,1]]`, traces
  `3, 6, 11, 18, 27`), and `G^2 := s M_s` obeys the exact matrix crossing
  law. The Pade envelope identity

  ```
  (1 + a)^{-2} - (1 - 2a) = a^2 (3 + 2a) / (1 + a)^2 > 0   (a > 0)
  ```

  is verified exactly at `a = 1/10, 1/5, 1/2, 1, 5/2`.
- **Platonic mirror-bicone rescue (`C07`):** the cyclic survivor count
  `S(k) = 2^{k-1} - 1 - C(k, (k-1)/2)` at odd Platonic `k = 3, 5, 7, 11, 19`
  gives `[0, 5, 28, 561, 169765]`, uniquely zero at the tetrahedron
  `k = 3`; the Mobius two-bowl link `tau(u) = 1/(2u-1) = sigma(-2u)` with
  `sigma(u) = -1/(u+1)` of order 3, whose composition matrix has
  characteristic polynomial `lambda^2 + 2 lambda - 2` over `Q(sqrt(3))`;
  the cyclotomic value `Phi_120(2) = 4,562,284,561` is prime and
  `== 1 (mod 240)`; and the Klein four-group kernel
  `V_4 = {1, 49, 71, 119} mod 120` (each `x^2 == 1 mod 120`) is exactly
  the complete-splitting kernel of `Q(sqrt(2), sqrt(3), sqrt(5))`, with
  smallest splitting primes `241, 409, 71, 239` in the four classes.
- **SFT discriminant-complement rescue (`C08`):** the depressed cubic
  `f_c(u) = u^3 + u - c` has exact discriminant
  `Delta = -(4 + 27 c^2) < 0` for all real `c` (one-real-root chamber of
  the discriminant complement); at `c = 16`, `Delta = -6916 < 0`,
  `f_16 mod 5` has zero roots in `F_5` (values `{4,1,4,4,2}`, proving
  `Q`-irreducibility), while an exact rational sign change brackets the
  real root `y*` of `(y+1)^4 - y^4 - 8 = 0` in
  `(693843/10^6, 693844/10^6)`.
- **Grand 120 unification (`C09`):** four exact conductor-120 structures
  coincide: `|2I| = 120` (McKay, `E_8`), the Vogel master-pole denominator
  `120/u` (14 divisors `u | 120`, `u >= 3`), the conductor of
  `Q(sqrt(2), sqrt(3), sqrt(5))`, and the prime `239 == 119 (mod 120)`,
  which lies in the Klein `V_4` kernel and splits completely in that field
  (Legendre symbols `(2/239) = (3/239) = (5/239) = +1`).

## Adversarial Trap Table

| Trap | Statement | Exact witness |
|------|-----------|---------------|
| `T01` | `B_3` vs `C_3` (both dim 21) identical on `L_1..L_3` | first split at degree 4: `22/125` vs `121/512` |
| `T02` | Deligne cubic relation fails off the exceptional line | opposite signs: `B_3 = -945`, `C_3 = +1176` |
| `T03` | SO(3) inertia `(1,2,5)` violates the triangle inequality | `K(e0,e1) = -11/10 < -1` |
| `T04` | all 6 single-wave non-parallel pairs on SDiff(T^2) have `K < 0` | `-1/4, -3/20, -3/10, -3/100, -99/260, -11/1700` |
| `T05` | non-`SL(2)` spinor map `diag(2,1)` (det = 2) breaks the isometry | Minkowski inner product inflated 4x: `320 -> 1280` |
| `T06` | linear `1 - 2a` goes negative while the Pade envelope stays positive | at `a = 3/4`: `-1/2 < 0` vs `16/49 > 0` |
| `T07` | non-kernel prime `p = 7` fails complete splitting | Legendre `(2,3,5)/7 = (+1,-1,-1)` |
| `T08` | degree `k = 2` collides rationally, unlike mod-5 protected `k = 4` | `y = 1/2`: `(3/2)^2 - (1/2)^2 = 2` exactly |

## Reproduction

```
cd studies/arnold_vassiliev_vogel_l4_algebraic_rescues

# 3-mode deterministic parity (all exit 0, empty stderr, identical stdout)
python3 -I -B       verify_arnold_vassiliev_vogel_l4_rescues.py
python3 -I -O -B    verify_arnold_vassiliev_vogel_l4_rescues.py
python3 -I -B -W error verify_arnold_vassiliev_vogel_l4_rescues.py

# regenerate results.json
python3 -I -B verify_arnold_vassiliev_vogel_l4_rescues.py --json results.json
```

Expected summary line:

```
VERDICT: ALL_CHECKS_PASS | CORE: 9/9 PASS | TRAPS: 8/8 FIRED | PAYLOAD_SHA12: fb5f90a5fea4
```

`results.json` records the full machine-readable payload (checks, traps,
exact rational witnesses) with canonical SHA-12 `fb5f90a5fea4`.
