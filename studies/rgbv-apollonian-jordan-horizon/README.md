# Apollonian Lorentz, Hopf Instanton, Hurwitz-Jordan, and Horizon Inertia Study

This standalone study uses exact integer arithmetic, commutative-ring identities, and pure `Init` Lean 4.37.1 proofs to certify four algebraic results. It links optical Stokes boosts to Apollonian packings, rules out rational Hopf instanton actions across division algebras, classifies sign-matrix Jordan spectra and prime quaternion splits, and pins down the conformal horizon law with a static-metric no-go triangle.

## Contents

- `RgbvApollonianJordanHorizonCore.lean`: 35 public `import Init` Lean 4.37.1 theorems across four pillars, with zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, and zero `maxHeartbeats` overrides.

- `check_axioms.lean`: `#print axioms` audit over all 35 public theorems (5 zero-axiom, 1 `[propext]`, 29 standard `[propext, Classical.choice, Quot.sound]`, zero custom axioms).

- `verify_rgbv_apollonian_jordan.py`: standalone Python verifier using exact integers, `fractions.Fraction`, and quadratic-field arithmetic across all four suites, with zero floats and zero bare `assert` statements.

- `SHA256SUMS.txt`: SHA-256 manifest covering the study files.

## How to Replay

Run the exact Python verifier across all three interpreter modes. All three runs exit 0 with byte-identical stdout SHA-256 `b4d49f137111d33e67baeab33c6521e2eebcb9919e1224d9d0e2ae98ee7c851c`:

```bash
python3 -I -B verify_rgbv_apollonian_jordan.py > out_ib.json
python3 -I -O -B verify_rgbv_apollonian_jordan.py > out_iob.json
python3 -I -B -W error verify_rgbv_apollonian_jordan.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `RgbvApollonianJordanHorizonCore.lean` with warnings treated as errors, run the fresh kernel checker, inspect axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/RgbvApollonianJordanHorizonCore.olean" RgbvApollonianJordanHorizonCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh RgbvApollonianJordanHorizonCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/RgbvApollonianJordanHorizonCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Certified Results

| Pillar | Exact theorems and witnesses proved |
|---|---|
| Mueller-Lorentz theta group, metallic clocks, and Hadamard-Apollonian forms (11 theorems) | Over any commutative ring, Mueller boost matrices satisfy `M(d)^T eta M(d) = eta`, `det(M) = 1`, and `tr(M) = 2 + s^2`, and the `SL_2 -> SO^+(2,1)` Stokes map preserves `G^2 - B^2 - R^2`. Integral Stokes preservation holds iff a `SL_2(Z)` matrix lies in the theta subgroup `Gamma_theta` (exact index 3 in `SL_2(Z)`). Metallic clocks obey a parity dichotomy separating odd `s` (even squares into `Gamma_theta`, cubes preserve trace parity) from even `s` (`M(s)` already in `Gamma_theta`), with golden cube trace `tr(M(1)^3) = 17 = 1 + 4^2`. The Walsh-Hadamard transform `H_4` maps `G^2 - B^2 - R^2 - V^2` to `4` times the Descartes Apollonian form `2*sum(b_i^2) - (sum b_i)^2`, conjugates Apollonian Vieta flips to signed reflections, hits exact index 16 in `Z^4` via the `D_4` lattice law `g = b = r = v (mod 2)` and `4 | (g+b+r+v)`, and matches Gaussian spinor lifts at curvature `k = 1`. |
| Hopf instanton non-quantization and Pythagorean Berry dichotomy (8 theorems) | For every positive integer `s >= 1`, `s^2 + 4` is never a square, `sqrt(s^2 + 4)` is irrational over `Q`, and the crossing quartic `x^4 + u*x^2 - u` (for `u = s^2`) is irreducible over `Q` with neither a rational root nor a rational quadratic split. Exact ring reductions evaluate `(c_1*x + c_3*x^3)^2` modulo `x^4 + u*x^2 - u` and force strict positivity of the `x^2` coefficient, ruling out `Q`-rational Hopf instanton actions for every `s >= 1` across `D in {2, 4, 8}`. In contrast, Pythagorean triples `(m, n)` give exact rational Berry phases on `x^2 + y^2 = z^2`, illustrated by `(3, 4, 5)` and `(5, 12, 13)` with the `(13, 125)` witness. |
| Hurwitz-Jordan spectra and odd-prime Plucker splitting (9 theorems) | Uniform `J_3(A)` blocks give `sqrt(D)` shifts that are integers only at `D in {1, 4}` and irrational at `D in {2, 8}`. Integer quaternions are associative, and integer octonions satisfy Degen's 8-square norm law and left alternativity `x*(x*y) = (x*x)*y`. Over `{-1, +1}^D`, `D = 2` gives an even split (`2` and `2`), `D = 4` splits `128 : 128` across `256` pairs, and `D = 8` obeys the universal mod-4 parity law `(x*y)_k = 2 - 2*(wt(x) + wt(y)) (mod 4)`, zero uniformity, and an exact 16-solution axis bijection for all `65,536` pairs, with Hamming `[8, 4, 4]` spectrum `{16, 112, 128}` at base `1^8`. Every odd prime `p` has `(a, b)` with `p | (a^2 + b^2 + 1)` by pigeonhole, yielding a universal `Mat_2(Z/pZ)` quaternion splitting and Hopf-Plucker rank collapse, while `a^2 + b^2 + 1` is never `0 (mod 4)` (characteristic 2 ramification). |
| Horizon `(1 + a)^(-2)` uniqueness, Legendre wall, and static-metric no-go triangle (7 theorems) | The conformal factor `(1 + a)^(-2)` is completely monotone as the Erlang-2 Laplace transform `t*exp(-t)` (not a single RC pole), with exact Laguerre Hankel determinants `H_n = (n!)^2` and Stieltjes coefficients `[2, 1, 3, 2, 4, 3, 5, 4, 6, 5]`. Cauchy-Schwarz proves `m_2 >= m_1^2 / m_0` for every degree-n positive measure and characterizes unique equality at a single point mass. Matching the horizon law fixes `a = (1 + a)^(-2)` versus the `4/9` Legendre wall at `a = 1/2`. Any static isotropic metric with flat rotation curves, Solar-System PPN `gamma = 1`, and fixed light-deflection ratio hits a three-way algebraic contradiction; replacing the bare law by an AQUAL scalar action restores exact Noether momentum conservation over any commutative ring, checked at a rational witness with net force `-66/25`. |

## Scope and Limits

The Lean proofs and Python checks certify the algebraic, lattice, division-algebra, number-theoretic, and dynamical identities listed above. They do not formalize analytic Lie-group manifolds, continuous Laplace transforms beyond their exact moment matrices and S-fractions, or full gravitational field equations beyond the static-metric algebraic system and AQUAL Noether identity.
