# Lag-1 Sato-Tate / Kesten-McKay Unification, All-Rank Vogel T_4(B_n) < T_4(C_n), and From-Scratch B_{47,inf} Quartic S_4 Hecke Field

Self-contained exact verifier for three results, computed with zero
floating point, zero hardcoded Brandt matrices, and zero bare `assert`
statements (stdlib-only integer and `Fraction` arithmetic).

## Part A: True lag-1 Sato-Tate equals the predictive-coding Brownian bridge, generalized to all finite-q Kesten-McKay measures

1. **Lag-1 Sato-Tate Woodbury identity.** In the true squared Hasse
   variable `u = x/2 - 1 = cos(2 theta)`, the lag-1 Sato-Tate Toeplitz
   matrix `G_N^(ST,u) = (1/2) L_N` satisfies the exact rank-1 Woodbury
   identity `2 G_N^(ST,u) = H_eq(N) + e_N e_N^T`, where `H_eq(N)` is the
   predictive-coding equilibrium chain precision (diag `[2,...,2,1]`,
   off-diag `-1`) with inverse `H_eq^{-1}_{i,j} = min(i+1, j+1)`. The
   product is the exact Brownian-bridge inverse
   `2 (min(i+1,j+1) - (i+1)(j+1)/(N+1))`, certified by direct
   multiplication `G * G^{-1} = I` for `N = 2..16`, with closed forms
   `det = (N+1)/2^N`, `q_TT = binom(N+2, 3)`, and
   `Q_odd = (1/3) binom(N+3, 5)`.
2. **Sharp finite-N threshold sandwich.** The exact `N = 2` root is
   `x = 4 + 3/w`, and for `N = 3..16` the critical threshold satisfies
   `1/(w q_UU_tilde) < x_*(N) - 4 < 1/(w Q_odd) < 360/(w N^5)` for
   weights `w in {1/5, 1, 5}`: the true lag-1 law is 4x sharper than the
   old lag-2 matrix (at `N = 12`, `Q_odd` is 1001 vs 364, ratio 11/4).
3. **Finite-q Kesten-McKay factorization.** For every `q` in
   `{2, 3, 4, 5, 7, 11}` and `N = 2..12`, the finite-q Kesten-McKay
   Toeplitz matrix in `u = cos(2 theta)` factors exactly as
   `G_N^(KM,u)(q) = (q/(2(q-1))) M_N(q) K_N(1/q)`, a Robin-boundary
   Laplacian times an AR(1) exponential kernel, with closed-form
   determinant, `q_TT`, `Q_odd`, exact `N = 2` root
   `4 + (3q-1)/(q w)`, and a sharp sandwich below
   `360 q(q+1) / (w (q-1)^2 N^5)`, whose coefficient decreases monotonically
   to the Sato-Tate limit `360/(w N^5)` as `q` grows (180/180
   `(q, N, w)` triples certified).
4. **Live Toeplitz collision.** The exact `Q` matrix-polynomial Toeplitz
   determinant keeps the from-scratch Brandt matrix `B_47(5)` and the
   Ramanujan `q = 3` barbell strictly positive definite for `N = 2..10`,
   while the non-Ramanujan `q = 4` and `q = 5` barbells flip strictly
   negative at `N = 5` and `N = 4` respectively. Dropping the Robin
   boundary term breaks the factorization (corner mismatch `1/4` at
   `q = 3, N = 6`).

## Part B: Universal Vogel bridge T_4 = 8 dim + 103 + 16 L_4 and the all-rank theorem T_4(B_n) < T_4(C_n)

1. **48 simple Lie algebras plus a generic point.** Direct split-Casimir
   traces across `A_2..A_12`, `B_2..B_12`, `C_2..C_12`, `D_3..D_12`,
   `G_2`, `F_4`, `E_6`, `E_7`, `E_8`, and the generic point `(-2, 7, 11)`
   certify `L_1 = 0`, `L_2 = 1`, `L_3 = -1/4`, `T_1 = d+2`,
   `T_2 = 2d+9`, `T_3 = 4d+33`, and the universal degree-4 bridge
   `T_4(g) = 8 dim(g) + 103 + 16 L_4(g)` at all 49 points
   (`B_3`: `34227/125` vs `C_3`: `8793/32`; `B_2 = C_2 = 1691/9`).
   Degree 3 is blind (`B_3` and `C_3` agree on `L_1..L_3` and
   `T_1..T_3`); only degree 4 separates them.
2. **Exact symbolic all-rank proof.** Pure `Z[n]` polynomial algebra
   from the Vogel parameters proves
   `T_4(B_n) - T_4(C_n) = -3(n-2) Q(n) / ((2n-1)^3 (n+1)^3)` with
   `Q(n) = 16n^4 + 52n^3 + 8n^2 - 61n - 15`. Shifting `n = m + 3` gives
   `Q(m+3) = 16m^4 + 244m^3 + 1340m^2 + 3119m + 2574`, all five
   coefficients strictly positive, proving `T_4(B_n) < T_4(C_n)` for
   EVERY rank `n >= 3`, independently confirmed pointwise for `n = 2..12`.

## Part C: From-scratch B_{47,inf} Ogg-Monster prime and the first quartic S_4 Hecke field (degree tower 1 -> 2 -> 3 -> 4)

1. **Maximal order and Ogg Monster prime.** Exact HNF + LLL + LDL^T
   arithmetic on `O_0 = <1, i, (1+j)/2, (i+k)/2>` in
   `B_{47,inf} = (-1, -47 / Q)` (split primes `{3, 5, 7}`, zero hardcoded
   matrices) certifies `disc(O_0) = 2209 = 47^2`, class number `h = 5`,
   unit counts `[4, 2, 2, 6, 2]`, Eichler mass `23/12`, weighted
   self-adjointness `W = diag(3, 6, 6, 2, 6)`, Hecke commutation, an
   exact `M_2(F_11)` split (16/16 basis products), the ramified radical
   `I_47^2 = 0` (rank 4 -> 2 mod 47), and the Ogg Monster-Prime theorem
   `B(47) = I_5`.
2. **Irreducible full S_4 quartic field.** The monic degree-4 cuspidal
   Hecke factors for `ell = 2, 3, 5, 7` have discriminants
   `[1, 16, 4096, 16] * 1957` with `1957 = 19 * 103` square-free; all
   4/4 are irreducible over `Q` with 4/4 irreducible Ferrari resolvent
   cubics, so all four generate the same full-`S_4` (order 24) quartic
   field, contrasted against the dihedral `D_4` quartic
   `x^4 - 5x^2 + 5` whose resolvent cubic has the rational root `z = -5`.
3. **Zero-float Ramanujan, Hankel, and Graph Zeta RH.** Exact `Q[x]`
   Sturm sequences certify 16/16 strict Ramanujan roots
   `|alpha_i| < 2 sqrt(ell)`; quartic Newton Hankel determinants are
   strictly positive through rank 4 per prime and through `d = 0..5` for
   the combined 16-root measure, while the fake totally-real quartic
   `x^4 - x^3 - 7x^2 + x + 5` survives `B_0 = 17/16 > 0` yet fails Sturm
   (3 of 4 roots in `(0, 8)`) and flips `det H_1 = -321/32 < 0`. Exact
   palindromic degree-8 Ihara-Bass factors (matching the full Brandt
   determinants) certify the Graph Zeta RH for `ell = 2, 3, 5`; the
   wrong-sign variant breaks the Eisenstein pole at `u = 1`.

## Contents

- `verify_kesten_mckay_vogel_b47_quartic.py` - self-contained stdlib-only
  exact verifier (10 checks C01-C10, 8 adversarial traps T01-T08).
- `results.json` - deterministic machine-readable result artifact written
  by the verifier on each run.

## Verification

Run from this directory:

```text
python3 -I -B verify_kesten_mckay_vogel_b47_quartic.py
python3 -I -O -B verify_kesten_mckay_vogel_b47_quartic.py
python3 -I -B -W error verify_kesten_mckay_vogel_b47_quartic.py
```

All three modes exit 0, produce zero bytes on stderr, report
`CHECKS: 10/10 PASS | TRAPS: 8/8 FIRED`, and produce byte-identical
stdout (verified with `cmp`).

## Receipts

- Verifier SHA-256 (55613 bytes):
  `75f7ef6ffec948cd45c9b75d99cd70a45003ceb669131429e575e0eaa3016478`
- Stdout SHA-256 (1803 bytes, identical in all three modes):
  `3b6a1f452745f8e6a5812f47ac882b4e14e321bbdeb605175655266557aa5b50`
- results.json SHA-256 (9602 bytes, deterministic across runs):
  `5cebd3099f44c6511fd559817ca6fe1d315842f5ad5330638e7432cbaa686e83`
- Payload SHA-256 (first 12 hex of canonical JSON):
  `a6f6211b00b4`
