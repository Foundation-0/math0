# Exact-Rational Borel Prognostics, Shtarkov-NML Complexity, and Fisher-Rao Information Geometry

A self-contained, pure-stdlib, zero-float verification study. Every quantity below is
certified by exact `Fraction`/`int` arithmetic in `verify_prognostics_nml_infogeom.py`;
the machine-readable certificate is `results.json`. No floats, no third-party imports,
no bare `assert` statements: all 8 checks (`C01..C08`) and 8 adversarial traps
(`T01..T08`) are evaluated with explicit exact comparisons.

## Verification receipt

Run from this directory:

```bash
python3 -I -B verify_prognostics_nml_infogeom.py
python3 -I -O -B verify_prognostics_nml_infogeom.py
python3 -I -B -W error verify_prognostics_nml_infogeom.py
```

All three modes exit 0 with empty stderr, print `CHECKS: 8/8 PASS | TRAPS: 8/8 FIRED`,
and produce byte-identical stdout:

| Mode | stdout SHA-256 |
| :--- | :--- |
| `python3 -I -B` | `ed87f8c6e8ccbe76c4281c31f807879b9fee0585c7adf4d54cf41724db8cb3ab` |
| `python3 -I -O -B` | `ed87f8c6e8ccbe76c4281c31f807879b9fee0585c7adf4d54cf41724db8cb3ab` |
| `python3 -I -B -W error` | `ed87f8c6e8ccbe76c4281c31f807879b9fee0585c7adf4d54cf41724db8cb3ab` |

Each run regenerates `results.json` in place (canonical payload SHA-256 prefix
`20fce1400fff`). Static AST audit of the verifier: 0 bare `assert` statements,
0 float literals, 0 `float()` calls, imports limited to `fractions`, `hashlib`,
`json`, `os`, `sys`.

## Pillar 1: Exact finite-horizon Borel prognostics and determinacy (C01, C02, T01, T02)

- **Gale-Stewart zero-gap vs Blackwell minimax.** On a 4-ply perfect-information
  binary tree (16 rational leaves), exhaustive evaluation over all 32 x 1024 pure
  strategy pairs certifies pure determinacy: `pure_maximin = pure_minimax =
  backward_induction = 1/2`, gap `0`. Under imperfect information pure determinacy
  collapses (T01): Matching Pennies (`0 < 1/2 < 1`); an asymmetric 3x3
  coin-prognostics game with pure maximin `0`, pure minimax `1`, and unique exact
  Nash equilibrium `p* = (5/18, 7/18, 1/3)`, `q* = (1/3, 7/18, 5/18)` with value
  `19/36` certified by exact LP duality; and a 2-stage delayed-reveal tree whose
  recursive Blackwell value `1/2` equals the full 8x8 normal-form LP value,
  certifying Kuhn behavioral equivalence while strictly beating pure maximin `0`
  vs pure minimax `1` (stage-2 values `[[7/10, 3/10], [3/10, 7/10]]`).
- **Optional Stopping Theorem.** Exhaustive enumeration of all 256 binary
  trajectories certifies `E[M_tau] = 0`, adaptive bounded-stake `E[W_tau] = 0`, and
  biased likelihood-ratio conservation `E_p[L_tau] = 1` (`p = 1/3`, `q = 3/5`)
  across 4 bounded stopping rules. Exact Gambler's Ruin on `{0..7}` from `k = 3`:
  absorption `P(hit 7) = 3/7`, `E[tau] = 12`, and quadratic conservation
  `E[S_tau^2 - tau] = (3/7)*49 - 12 = 9 = k^2`.
- **Borel hierarchy at T = 6.** On 64 paths, `Sigma^0_1` (has `11`: 43) +
  `Pi^0_1` (no `11`: Fibonacci `F_8 = 21`) = 64; `Delta^0_2` (`11` before `00`):
  31; stopping-tree Kleene-Brouwer rank 6.
- **Unbounded doubling trap (T02).** For the doubling martingale, every finite
  truncation satisfies `E[W_{tau ∧ T}] = 0` (`T = 1, 5, 10, 20`) yet the pointwise
  limit is `W_tau = +1` a.s.: tail loss mass `2^{-T}(2^T - 1)` reaches
  `1048575/1048576` at `T = 20`, destroying uniform integrability.

## Pillar 2: Exact Shtarkov-NML complexity and the KT vs Laplace crossover (C03, C04, T03, T04)

- **Shtarkov NML.** Exact rational complexity `C_NML(n) = sum_k C(n,k)(k/n)^k((n-k)/n)^{n-k}`
  for `n = 1..14` begins `2, 5/2, 26/9, 103/32, 2194/625, 1223/324, ...` and reaches
  `5.382029` at `n = 14`. It achieves constant multiplicative regret
  `P_ML(x)/P_NML(x) = C_NML(n)` for every `x` and strictly minimizes worst-case
  regret; omitting the normalizer breaks Kraft's inequality (T03: sums
  `2, 5/2, 26/9, 103/32 > 1`).
- **Regret hierarchy.** For all `n = 2..14`:
  `C_NML(n) < max_k R_KT = 4^n / C(2n,n) < max_k R_Lap = n + 1`
  (at `n = 14`: `5.382029 < 6.691381 < 15`). Both KT and Laplace satisfy exact
  Kolmogorov sequential consistency.
- **Sharp interior crossover at n* = 10.** For `n = 2..9` KT beats Laplace only at
  the extremes `k in {0, n}` (at `n = 9, k = 1`: `P_KT/P_Lap = 32175/32768 < 1`).
  At `n* = 10` KT first wins in the interior `k in {1, n-1}`
  (`133705/131072 > 1`), while Laplace strictly beats KT at `k = floor(n/2)` for
  all `n = 2..14`.
- **NML horizon inconsistency (T04).** NML fails Kolmogorov marginalizability at
  `n = 2 -> 3`: `P_NML^(3)(000) + P_NML^(3)(001) = 31/78 != 2/5 = P_NML^(2)(00)`,
  an exact discrepancy of `-1/390`. No horizon-free sequential predictor realizes
  exact NML.

## Pillar 3: Exact Fisher-Rao alpha-curvature and dual-flat Bregman geometry (C05, C06, T05, T06)

- **Metric and determinant.** On interior rational points of `Delta_1..Delta_4`,
  exact matrix algebra certifies `g g^{-1} = I` with
  `g_ij = delta_ij/p_i + 1/p_0`, `g^ij = p_i delta_ij - p_i p_j`, and exact
  determinant `det g = (prod p_i)^{-1}` (`25/6, 36, 1250/3, 50625/8`). On `Delta_1`,
  `det g = (p(1-p))^{-1}` recovers the Jeffreys/KT `Beta(1/2, 1/2)` prior.
- **Universal alpha-connection curvature law.** Exact Christoffel, Ricci, and
  scalar curvature computed from scratch for `alpha in {-1, -1/2, 0, 1/2, 1, 2}`
  certify Einstein proportionality `R_ik = (1 - alpha^2)(d-1)/4 * g_ik` and

  ```
  R^(alpha)(Delta_d) = (1 - alpha^2) * d(d-1)/4
  ```

  Levi-Civita (`alpha = 0`) gives the sphere of radius 2: `0, 1/2, 3/2, 3` for
  `d = 1..4`. Dual-flat iff `alpha = ±1` (`R = 0`); at `alpha = 2` curvature flips
  strictly negative (`-3/2, -9/2, -9`) (T05).
- **Bregman Pythagorean and Legendre duality.** For Brier `F_B`, asymmetric
  Reciprocal `F_{-1}(p) = sum 1/p_i`, and asymmetric Cubic `F_3(p) = (1/3) sum p_i^3`,
  exact orthogonal triples satisfy both `D_F(p||r) = D_F(p||q) + D_F(q||r)` and
  Legendre-Fenchel duality `D_F(p||q) = D_{F*}(theta_q||theta_p)`. For true Shannon
  KL on `Delta_3` with linear m-family `p_0 + p_1 = 3/5`, the exact zero-float
  exponential-ratio Pythagorean identity
  `e^{60 D(p||r)} = e^{60 D(p||q)} * e^{60 D(q||r)}` holds with
  `e^{60 D(q||r)} = 531441/4096`.
- **Asymmetry / Euclidean / triangle traps (T06).** Reversing `(p, r)` leaves
  residual `-767637/3385600`; Euclidean orthogonal projection leaves Bregman
  residual `13/32`; and the triple `(1/2,1/4,1/4), (1/4,1/2,1/4), (1/8,3/4,1/8)`
  violates the triangle inequality (`214/9 > 101/9`).

## Pillar 4: Channel capacity = minimax redundancy, Fisher-Rao EIG, and MAP-reset Kalman (C07, C08, T07, T08)

- **Exact channel capacity.** `BEC(1/3)`: capacity = minimax redundancy =
  `2/3` bits (`2^{3D} = [4, 4]`). `BSC(1/5)`: `e^{5C} = 8192/3125`, strictly
  minimax optimal. Universal exact-rational Z-channel family `Z(m/(m+1))`,
  `m = 1..4`: optimum satisfies `q_1*/q_0* = m^m/(m+1)^{m+1}` and
  `e^C = 1 + m^m/(m+1)^{m+1} in {5/4, 31/27, 283/256, 3381/3125}` with exact input
  KL equalization. The symmetric prior is strictly suboptimal (T07): on `Z(1/2)`
  the optimum is `pi* = (3/5, 2/5)`, `Q* = (4/5, 1/5)`, `e^C = 5/4`, while the
  naive symmetric prior degrades worst-case redundancy to `4/3` (squared excess
  `31/144`).
- **Fisher-Rao projector and EIG.** The ambient inverse covariance
  `P_FR(p) = diag(p) - p p^T` (`d = 1..4`) has exact nullity 1 with kernel
  `span{1}`, exact tangent inverse, oblique projector `G P_FR = I - 1 p^T`, and
  gauge-invariant local EIG `(1/2) dl^T P_FR dl = (1/2) Var_p(dl)`; the Euclidean
  score norm is not gauge-invariant (T08: `10/3` vs `563/3` under shift). The
  Bregman-EIG Jensen gap exposes an exact `Delta_1` Brier-Cubic collapse
  (`162/1925 = 162/1925` on `BSC(1/5)`) vs strict ternary `Delta_2` separation
  (`1/45`, `377/22050`, `425/108`).
- **MAP-reset Kalman via Gaussian dual-flatness.** In natural precision
  coordinates the MAP reset (`P_0 = 36`, `R = 1`) is exact e-geodesic addition:
  `Lambda_post = 1/36 + 1 = 37/36`, giving gain `K = 36/37`, EIG ratio
  `e^{2 EIG} = 37`, and parallel associative-scan composition `P_2 = 36/73`.
  Naive mean-averaging blows variance up by `1369/144 > 9.5x` (T08).

## Files

| File | Role |
| :--- | :--- |
| `verify_prognostics_nml_infogeom.py` | Pure-stdlib zero-float exact oracle (checks C01-C08, traps T01-T08) |
| `results.json` | Machine-readable certificate regenerated by every run |
| `README.md` | This study summary |
