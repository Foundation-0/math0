# Hasse-Toeplitz Exact Threshold Law x Confluent Derivative-Hankel x Dual-Flat Unification

Exact rational verification study. Pure Python stdlib (`int` / `fractions.Fraction`
only): zero floats, zero bare asserts, zero third-party imports. Deterministic
across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.

## How to run (3-mode verification)

```
python3 -I -B verify_hasse_toeplitz_confluent_dual_flat.py
python3 -I -O -B verify_hasse_toeplitz_confluent_dual_flat.py
python3 -I -B -W error verify_hasse_toeplitz_confluent_dual_flat.py
```

All three modes exit 0, write 0 bytes to stderr, and print byte-identical stdout
(SHA-256 `486ab2af0f0db7fdc7e3ba4c84d67b4475652043acac2337c0a92e1bfc656aae`).
The run reports `10/10` core checks PASS and `8/8` adversarial traps FIRED, and
writes `results.json` next to the script (byte-identical across runs, SHA-256
`ad3f955c7ce292078e4cb5254c789255981b9bad38022a220785408d16e0ee4d`,
payload digest `c8e33662ce9c`). An alternate output path can be passed with
`--json <path>`.

## Pillar 1: Hasse-Toeplitz exact threshold law x_*(N) and Sato-Tate 1440/(w N^5) scaling

- Chebyshev-Rosati rank-2 identity: for every rational x (u = x/2 - 1),
  `T_{|i-j|}(u) = T_i(u) T_j(u) + (B(x)/4) U_{i-1}(u) U_{j-1}(u)` with boundary
  weight `B(x) = x(4 - x)`. Via the matrix determinant lemma,
  `det G_N(x) < 0` iff `x > 4` and `w (x(x-4)/4) q_UU_tilde(x) > 1`
  (verified exactly for N = 1..7, uniform and harmonic weights), with
  centrosymmetric orthogonality `q_TU(4) = ((N-1)/2) q_TT(4)`.
- Exact staircase on the 8-prime curve E: y^2 = x^3 + x + 1:
  `x_*(2) = 394907754/12685673` (approx 31.13021705, exact rational root of
  `det G_2 = 0`); certified monotone brackets
  `x_*(3..8) = 6.26043678, 4.47928800, 4.04254337, 4.00507835, 4.00025489, 4.00001985`
  lock onto `4 + 1/q_UU_tilde(4)` with linearized ratio 1.000206 at N = 8.
  Harmonic weights (N = 3..6): 5.090219, 4.262184, 4.017016, 4.001961.
- Finite-rank cliff: the 8 primes have exact Toeplitz rank r = 13
  (`det G_13^(0) > 0`, `det G_14^(0) = 0`). At N = 14 = r + 1,
  `det G_14(4) > 0`; at N = 15 = r + 2 (nullity 2) an explicit
  `ker(G_15^(0)) cap T_15(u)^perp` vector certifies `v^T G_15(x) v < 0` for
  `x = 4 + 10^-6`, `4 + 10^-24`, `4 + 10^-100`, i.e. `x_*(15) = 4+`.
- Continuous Sato-Tate Toeplitz matrix `(G_N^ST)_{i,j} = delta_{i,j} - (1/2) delta_{|i-j|,2}`:
  `det G_N^ST = (m_e+1)(m_o+1)/2^N`, and the exact closed-form dipole
  `Q_odd^ST(N) = N(N+1)(N+2)(N+3)(N+4)/1440 = (1/12) binom(N+4,5)` for even N
  (odd N: `(N-1)(N+1)(N+2)(N+3)(N+5)/1440`), proving the universal scaling
  `x_*^ST(N) - 4 ~ 1440/(w N^5)`. Catalan-Rosati quartet:
  `det H_d(C, xC, RC, BC) = (1, 1, 2d+3, d+2)` and `Pal_n(0) = binom(2n-1, n-1)`.

## Pillar 2: Nilpotent T_div mod-2 squarefree parity and the confluent Jordan-Hankel law

- Divisor matrix `T_div` with `(T_div)_{n,d} = d/n` for `d | n`, `d < n`:
  strictly lower triangular, `det(I - z T_div) = 1`, all `Tr(T_div^k) = 0`,
  exact nilpotency index `floor(log2 N) + 1` for N in {8, 12, 16, 24, 32, 64, 128}
  with telescoping extremal entry `(T_div^{k-1})_{2^{k-1},1} = 1/2^{k-1}`, and
  exact divisor-chain resolvents `(I +/- T_div)^{-1} e_1 = (mu(n)/n, f(n)/n)`.
- Mod-2 parity: `f(n) == mu(n)^2 (mod 2)` for all n = 1..512 (odd iff n is
  squarefree; `f(210) = 75`). The squarefree divisor-lattice incidence matrix
  equals the transpose of the m-fold Kronecker power of the Arikan G_2 polar
  kernel verbatim for P_m = 2, 6, 30, 210 (m = 1..4) and is an exact involution
  mod 2.
- Confluent derivative-Hankel repair: applying `z d/dz`
  (`t_k^(a) = (a + k) s_k`) satisfies the exact a-invariant law
  `det H_{2R}((a+k) s_k) = (-1)^R (prod m_r^2 lam_r^2) prod_{i<j} (lam_i - lam_j)^8 != 0`.
  Verified on {1/2, 1/2, -1/3} (`det H_4 = 390625/15116544` for
  a in {0, 1, 7/3}, recovering `((x-1/2)(x+1/3))^2` where `det H_3(s) = 0`),
  on R = 3 spectrum {1/2, -1/3, 1/5}, and on cyclic 4th roots
  (`det H_4(s) = -1/16`, `det H_8((a+k) s_k) = 2^-24`, breaking Pascal
  shift-invariance blindness). A true Jordan block J_2(1/2) + (-1/3) yields
  `det H_3(mu) = -625/1296` recovering `(x-1/2)^2 (x+1/3)`; the `z d/dz`
  Newton-Fredholm ODE plus exact `Q[z]` GCD (`gcd(D, D') = z - 2` vs `1`)
  extracts exact multiplicities directly.

## Pillar 3: Dual-flat Kalman precision, 6^p write-gate contraction, NML -1/390, all-L H_eq(L)

- Fisher-Rao conjugation `P_FR(p) = D (I - v v^T) D` on rational Pythagorean
  simplex points (nullity 1, `det g_red = (prod p_i)^{-1}`); Amari alpha
  curvature `R^(alpha) = (1 - alpha^2) d(d-1)/4 = 0` iff alpha = 1 or -1
  (dual-flat).
- Sequential Bayes matches parallel natural-parameter addition exactly:
  `P_n = 36/(36n+1)` for n = 1..12 (`P_1 = 36/37`, `P_12 = 36/433`).
  The naive mean inflates variance by `1369/144`; a frozen gain `K = 36/37`
  inflates the n = 2 variance by `97309/50653` (more than 1.92x).
- Krasnoselskii-Mann write-gate with lambda = 1/2 proves the exact contraction
  `err_ungated(p)/err_gated(p) = 6^p` for all p = 1..12
  (`6^12 = 2176782336`).
- Shtarkov NML non-realizability:
  `P_NML^(3)(000) + P_NML^(3)(001) = 31/78` vs `P_NML^(2)(00) = 2/5`, an exact
  discrepancy of `-1/390`, whereas KT and Laplace are sequentially consistent
  (n = 1..11) with exact first interior k = 1 crossover at n* = 10
  (`32175/32768 < 1 < 133705/131072`).
- All-L equilibration Hessian `H_eq(L) = (I - S_L)^T (I - S_L)`:
  `det = 1`, `tr(H_eq^{-1}) = L(L+1)/2`; the Sturm matrix
  `M(s) = (1+s) H_eq(L) + s e_L e_L^T` has closed leading minors
  `(k+1)(1+s)^k` (k < L) and `(1+s)^{L-1}(1+(L+1)s)`; and `4 I_L - H_eq(L)`
  has leading minors `[2, 3, ..., L, 2L+1] > 0` for L = 1..12, a two-line
  Sylvester proof that `lambda_max(H_eq(L)) < 4`.

## Scope and provenance

- All arithmetic is exact over Q; every displayed decimal is an exact rational
  truncated for readability, never a float computation.
- 10 core checks (C01..C10) and 8 adversarial traps (T01..T08). The traps
  document known blindness modes that the exact checks must defeat: unweighted
  Turan masking, sub-threshold Hasse tolerance, standard Hankel rank collapse
  and cyclic shift-invariance blindness, T_div trace/Fredholm blindness,
  characteristic-2 vs characteristic-0 divergence, non-dual-flat curvature and
  naive-mean Kalman blowup, ungated write-loop explosion and frozen-gain
  suboptimality, and NML causal non-realizability.
- Finite-scope honesty: each statement is verified exactly for the ranges
  listed above (N, n, L, p bounds). Universal laws are asserted only where the
  script proves a closed form; anything beyond the verified range is
  conjectural.
- Files: `verify_hasse_toeplitz_confluent_dual_flat.py` (verifier),
  `results.json` (deterministic output artifact), `README.md` (this file).
