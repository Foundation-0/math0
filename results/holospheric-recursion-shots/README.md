# Holospheric recursion: six exact shots

`verify_holospheric_shots.py` proves or falsifies six independent exact
statements in integer and rational arithmetic, with the standard library
only, no `math` import, no float and no bare `assert`. Every check goes
through `check`, which raises on failure.

## Shots

1. **V1 Henriksson unit-circle interval.** Every root of
   `P_t(X) = 1 - tX + tX^24 - X^25` lies on `|X| = 1` at 12 rational samples
   in `[-1, 25/23]`, and some root lies off the circle at 8 outside samples.
   Exact Sturm counts on the reciprocal degree-24 polynomial; the endpoint is
   the discriminant degeneration
   `(23t^2+25)^2 - 2300t^2 = (23t^2-25)^2`.
2. **V2 Davenport-Minkowski dictionary.** Exact rank-2 table `mu(n,2,3)` for
   `2 <= n <= 32`; Minkowski `mu^3 <= n^2` with equality exactly at
   `n = 8, 27`; the `D_9` window `{27,30,31,32}`; the non-monotone island
   `mu(28)=mu(29)=8 < mu(27)=9`.
3. **V3 Phi_6 braid.** `m^3+1 = (m+1) Phi_6(m)` and
   `(2m)^3+1 = (2m+1) Phi_6(2m)`, and
   `gcd(Phi_6(m), Phi_6(2m)) = 7` exactly when `7 | Phi_6(m)` (that is,
   `m = 5 mod 7`), otherwise 1; for `m <= 2000`, from
   `4 Phi_6(m) = (2m-3)(2m+1) + 7`.
4. **V4 Hessenberg hidden spectrum.** For the tilted lattice `M_m^(R)` with
   `det = (m^(R+1)+1)^R` and `lambda_1 = m^R`, the shifted characteristic
   polynomials are `s^2+1` (R=1), `s^3+2ms-1` (R=2) and
   `s^4+3m^2s^2-2ms+m^4+1` (R=3); hence 0, 1, 0 real eigenvalues by exact
   Sturm counts for `m = 2..40`, with the determinant rechecked for
   `R = 1..4`.
5. **V5 cyclotomic radii and rank-2 cliffs.** For `m <= 600` the plateau
   `n = m^3+r`, `1 <= r <= m-1`, has `floor(n/m) = m^2` and `m` not dividing
   `n`; the break at `r = m` is `n = m Phi_4(m)` with
   `Z/n = Z/m x Z/(m^2+1)` (coprime factors). The three radii are
   `m^3 = m*m^2`, `m^3+1 = (m+1) Phi_6(m)` and `m^3+m = m Phi_4(m)`, and the
   exact V2 table restores the peak: `mu(8)=mu(10)=4>mu(9)`,
   `mu(27)=mu(30)=9>mu(28)=mu(29)`.
6. **V6 sharp spectral defect.** With `d = s+k`, `A = sum x_i - kc` and
   retained `lambda_i = c+x_i` against `k` missing modes,
   `(s+2)F - 2kc^2(d+2) = sum_i (2x_i+A)^2 + sum_{i,j}(x_i-x_j)^2` where
   `F = (sum lambda_i - dc)^2 + 2 sum (lambda_i-c)^2`; hence
   `F >= B_k = 2kc^2(d+2)/(d-k+2)`, sharp at `lambda = c + kc/(s+2)`.
   Verified for `d <= 16`, every `k` and four rational `c`; the witness
   `d=4, k=1, c=1/4` attains `F = 3/20`.

## Run

```bash
python3 -I -B verify_holospheric_shots.py
python3 -I -O -B verify_holospheric_shots.py
python3 -I -B -W error verify_holospheric_shots.py
```

All three modes exit 0 with identical stdout
(SHA-256 `eaecb879fa1cf36f19dd8eae6f7549fe44974fafb3e1891269d944068976c1a8`)
and `ALL PASS checks=374799`.
