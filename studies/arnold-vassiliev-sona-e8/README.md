# Chokwe Sona, Euler Curvature, Coxeter E8 Isometry, and Discriminant Strata Study

This standalone study uses exact integer arithmetic, commutative ring identities, and pure `Init` Lean 4.37.1 proofs to certify four algebraic results. It proves the 4x torus Vassiliev law and Arf obstruction for Chokwe sona knots, the `su(3)` Euler curvature sign flip, the integer `W_8/4` isometry of `E_8`, and the composite degree `N = 6` gap in Vassiliev branching complexity.

## Contents

- `ArnoldVassilievSonaE8Core.lean`: 27 public `import Init` Lean 4.37.1 theorems across four pillars, with zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, and zero `maxHeartbeats` or `maxRecDepth` overrides.

- `check_axioms.lean`: `#print axioms` check over all 27 public theorems (1 zero-axiom, 2 `[propext, Classical.choice]`, 24 standard `[propext, Classical.choice, Quot.sound]`, zero custom axioms).

- `verify_arnold_vassiliev_sona_e8.py`: independent Python verifier using exact `int` and `fractions.Fraction` arithmetic across all four pillars, with zero floats and zero bare `assert` statements.

- `SHA256SUMS.txt`: SHA-256 manifest covering the study files.

## How to Replay

Run the exact Python verifier across all three interpreter modes. All three runs exit 0 with byte-identical stdout SHA-256 `24a3d298a3a85fc77b0822862c451ef87d350c0e287e000c7a932a0819412081`:

```bash
python3 -I -B verify_arnold_vassiliev_sona_e8.py > out_ib.json
python3 -I -O -B verify_arnold_vassiliev_sona_e8.py > out_iob.json
python3 -I -B -W error verify_arnold_vassiliev_sona_e8.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `ArnoldVassilievSonaE8Core.lean` with warnings treated as errors, run the fresh kernel checker, inspect axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/ArnoldVassilievSonaE8Core.olean" ArnoldVassilievSonaE8Core.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh ArnoldVassilievSonaE8Core
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/ArnoldVassilievSonaE8Core.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Certified Results

| Pillar | Exact theorems and witnesses proved |
|---|---|
| Chokwe sona Vassiliev law, Lagrangian `Arf = 0`, mod-16 Kirchhoff congruence, and `2x5` `Arf = 1` obstruction (7 theorems) | For every coprime grid `(m, n)`, `24` divides `(m^2 - 1)(n^2 - 1)`, the bare sona invariant `v_2 = (m^2 - 1)(n^2 - 1)/6` is four times the torus knot value `(m^2 - 1)(n^2 - 1)/24`, and `32` divides `v_2` whenever both dimensions are odd. The Conway polynomial at `z = 2i` gives the universal mod-16 determinant congruence `det = (-1)^g (mod 16)` when `4 | v_2`. Every bipartite Lagrangian `F_2` quadratic form of genus `g` has exactly `2^(2g - 1) + 2^(g - 1)` zeros, forcing `Arf = 0`. On the bare `2x3` grid, the sona knot is left-handed `7_4` (`det = 15, v_2 = 4, v_3 = 48`), refuting trefoil folklore. Direct Polyak-Viro walks certify `1x2` through `3x5`, confirm the `2x2` and `2x3` `Arf = 0` trap, refute `4^k | a_(2k)` at `3x4` (`a_4 = 78`) and `3x5` (`a_8 = 209`), and construct the minimal 2-mirror `Arf = 1` knots on `2x5` (`Theta_{1,5,5}`, `tau = 35, v_2 = 9`) and `3x4` (`tau = 429, v_2 = 17`). |
| `SDiff(T^2)` curvature collapse, `+17/468` positive island, Zeitlin `su(3)` sign flip, and Fjortoft triad (8 theorems) | Over any commutative ring, single-mode torus fluid pairs satisfy the exact identity that forces non-positive sectional curvature `K(cos k, cos l) <= 0` for all nonzero wavevectors `k != +-l`, with strict negativity iff `det(k, l) != 0`. In the untruncated Lie algebra `SDiff(T^2)`, the 2-mode pair `cos(1,0) + cos(1,1)` and `cos(2,0) + cos(2,1)` achieves exact positive curvature `+17/468`. The Zeitlin `su(3)` sine-bracket satisfies all 512 Jacobi triples; its 4-dimensional cosine sector collapses universally to `so(3) + R` (basis determinant `8`), and its discrete Laplacian `(3, 3, 6, 6)` flips 5 of 6 pairwise curvatures strictly positive (`-1/3`, four copies of `+3/16`, and `+5/24`). Every fluid triad obeys the Fjortoft energy-enstrophy inertia ratio and a universal commutative-ring Cauchy-Schwarz floor for `E * Omega_2 - Omega_1^2`. |
| Arnold Coxeter boundary foldings, `H_8` covering radius, and exact `W_8/4` `E_8` isometry (6 theorems) | All eight Arnold boundary foldings (`E_6 -> F_4`, `D_4 -> G_2`, universal `D_(n+1) -> B_n`, and universal `A_(2n-1) -> C_n`) hold over `Z[t]` and every commutative ring. Direct Cartan reflections verify exact Coxeter monodromy orders `h = 6, 6, 10, 10, 12, 12, 30` and Cayley-Hamilton annihilation for `G_2, D_4, B_5, D_6, F_4, E_6, E_8`. The extended Hamming `[8, 4, 4]` code `H_8` has weight distribution `(1, 14, 1)` and covering-radius partition `256 = 16 + 112 + 128`, proved distinct from the `F_2` quadratic zero counts of `E_8` (`136`) and `D_6` (`32`). The `8x8` Sylvester Walsh-Hadamard transform satisfies `W_8^2 = 8 I` and `dot(W_8 u, W_8 v) = 8 dot(u, v)` over any commutative ring, and `F = W_8 / 4` with two-sided inverse `G = W_8 / 2` gives an exact integral Euclidean isometry from the 240 `D_8^+` roots (`112 + 128`) onto the 240 `Lambda(H_8)` roots (`16 + 224`), splitting `112 D_8 -> (0, 112)` and `128 Spin^+(16) -> (16, 112)`. |
| Khayyam `{r_4 = 0}` stratum, Arnold `A_(N-1)` cusp discriminant, and Vassiliev Legendre-Witt drop (6 theorems) | Over any commutative ring, the Khayyam cubic conic-pencil resolvent `R_f(u) = u^3 - b u^2 + a c u - c^2` equals the Ferrari resolvent of `x * f(x)` with universal discriminant law `disc(R_f) = c^2 * disc(f)`, yielding an explicit `c = 0` witness where `disc(f) = 900` while `disc(R_f) = 0`. For every `N >= 2`, the cyclotomic star `z^N - t` hides all Newton power sums `p_1 = ... = p_(N-1) = 0` with `p_N = N t`. Universal sign parity and direct `(2N - 1) x (2N - 1)` Sylvester determinants for `N = 2..8` match `(-1)^C(N-1,2) N^N t^(N-1)`. Strong induction proves `n - s_p(n) = (p - 1) v_p(n!)` and `s_p(n) = 1 <-> exists k, n = p^k` for all `p >= 2` and `n >= 1`, separating composite `N = 6` (`vassilievTC 6 = 4 < 5`) and certifying the prime-power equivalence for all `2 <= N <= 64`. |

## Scope and Limits

The Lean proofs and Python checks certify the algebraic, combinatorial, lattice, and finite-dimensional Lie-algebra results listed above. They do not formalize infinite-dimensional diffeomorphism manifolds, continuous knot ambient isotopy outside the Polyak-Viro and Kauffman models, or cohomology rings of braid configuration spaces beyond the exact Legendre-Witt formulas.
