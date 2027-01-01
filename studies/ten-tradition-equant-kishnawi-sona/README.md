# Vicarious Equant Obstruction, Affine SRAM Swizzle, Smooth Orthogonal Groups, and Sona Curve Separation

This study provides a standalone pure-`Init` Lean 4.37.1 proof module and an independent Python verifier for four exact results: the vicarious equant cubic curve obstruction, the al-Kishnawi affine bank-swizzle coprimality law, the prime-5 versus prime-3 exact orthogonal-group dichotomy with rational Cayley `SO(3, Q)`, and the Chokwe Sona crossing-versus-smoothing separation.

## Contents

- `TenTraditionEquantKishnawiSona.lean`: 105 theorems in pure `Init` Lean 4.37.1, with zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.

- Proves exact vicarious equant series coefficients through `O(e^5)` (`-1/4 e^2 sin 2M` residual for bisection `a = 1`, unique `O(e^2)` lock at `a = 5/4` leaving `-35/64 e^3 sin M + 43/192 e^3 sin 3M`), universal Sylvester elimination forbidding any simultaneous `O(e^3)` match, and modular descent proving neither `e^3` Kepler harmonic has a rational root `a = p/q`.

- Proves the affine shared-memory bank swizzle law `(c + a * r) mod N`: a four-way conflict-free stride along rows, columns, main diagonals, and anti-diagonals exists if and only if `gcd(N, 6) = 1`, ruling out `N = 32` and certifying `N = 31, a = 2`.

- Proves the universal collapse of `SO(2, Z[1/6])` to `C_4` (90-degree turns only) and non-existence of two-square sums equal to odd powers of 3, contrasted with infinite-order `(3/5, 4/5)` powers in `SO(2, Z[1/5])` (`(3 + 4i)^k mod 5 = (3, 4)`), an exact `SO(3, Z[1/25])` rotation, and universal Cayley `SO(3, Q)` orthogonality (`C^T C = D^2 I_3`) and determinant (`det C = D^3`).

- Proves the Chokwe Sona 45-degree billiard separation on `2x3` (`16` monolinear crossing configurations versus `15` Temperley-Lieb planar smoothings) and `3x3` (`240` versus `192`), matching the planar smoothing counts to exact Kirchhoff reduced-Laplacian determinants (`det L' = 15, 192`).

- `verify_ten_tradition_r4.py`: 445-line standalone Python verifier with zero bare `assert` statements reproducing the full symbolic Fourier-logarithm equant reversion through `O(e^5)`, exhaustive swizzle checks for `N = 2..64`, `SO(2, Z[1/6])` / prime-5 / Cayley checks, and independent full-state undirected cycle counts plus exact Bareiss determinants on `2x3` and `3x3`.

- `SHA256SUMS.txt`: SHA-256 checksums for the verified files in this directory.

## Verification

Compile and verify the Lean module with Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh`:

```bash
lean -DwarningAsError=true -R . -o TenTraditionEquantKishnawiSona.olean TenTraditionEquantKishnawiSona.lean
LEAN_PATH=. leanchecker --fresh TenTraditionEquantKishnawiSona
```

Run the independent Python verifier across all three isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical stdout with empty stderr:

```bash
python3 -I -B verify_ten_tradition_r4.py
python3 -I -O -B verify_ten_tradition_r4.py
python3 -I -B -W error verify_ten_tradition_r4.py
```
