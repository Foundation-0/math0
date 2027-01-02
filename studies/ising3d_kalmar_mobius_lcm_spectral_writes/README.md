# Exact Cross-Domain Algebra Study

This study verifies five exact-algebra findings with a pure-stdlib Python
verifier (`verify_ising3d_kalmar_lcm_spectral.py`): integer and `Fraction`
arithmetic only, no float literals, no bare `assert` statements, no third-party
imports. Every claim below is checked by an exact computation that prints
`8/8 PASS` and `8/8 TRAPS FIRED` and writes `results.json` next to the script.

## 1. 3D Ising Arithmetic Construction (arXiv:2612.31314v1)

Checks C01, C07, C08; traps T01, T02.

- Table 1 of arXiv:2612.31314v1 gives four finite-lattice boxes whose exact
  Newton sums are G_1 = -y^3, G_2 = -6y^5 + 7y^6, G_3 = -45y^7 + 108y^8 - 64y^9.
- The moment transform of Theorem 4.3 divides cleanly by (1 - y)^n and reproduces
  the integer polynomials Pal_1 = [1, 1, 1], Pal_2 = [3, 6, 9, 8, 7],
  Pal_3 = [10, 30, 60, 85, 105, 84, 64].
- The Kummer differential annihilator prod_{j=1}^{d_v} (1 - k^2/j^2) equals 1 at
  k = 0 and 0 for all 0 < |k| <= d_v (d_v in {2, 4, 6}), and it matches a direct
  C_4 spin-sum polynomial 1 + 4ty + (4y + 2y^2)t^2 + 4t^3 y + t^4 computed both
  by enumerating spins and by Kummer constant-term extraction.
- Trap T01: at degree 7 the degree-6 annihilator returns +1716 != 0, proving the
  C_7 bound is sharp.
- Trap T02: perturbing one Table-1 box weight from 10 to 9 leaves a nonzero
  remainder, so the (1 - y) divisibility is exact and not an accident of the
  coefficients.
- Lemma B.1 contraction: (1/32)(10/9)^6 = 31250/531441 < 1/16, an exact rational
  proof of the Lee-Yang zero-free polydisk bound |R_v| <= 1/16.
- Cross-domain identity (C07): Pal_n(0) = C(2n-1, n-1) = [1, 3, 10, 35, 126, 462]
  for n = 1..6, identical to the Rosati-Selberg Catalan Hankel determinant
  det H_0(R^{n-1} C). Both sequences come from the same unit-circle variable
  x = 4 cos^2(theta/2) in [0, 4].

Scope limit: the construction needs periodic cubes with L > 2n, so the finite
volume grows like (2n+1)^3 (27, 125, 343, 729, 1331 for n = 1..5). That is an
exponential finite-lattice cost in n, not a closed form for the critical
temperature T_c.

## 2. Kalmar-Mobius Resolvent Duality and Bost-Connes Dirichlet Inverse

Checks C02, C03; traps T03, T04.

- With the 24x24 proper-divisor operator T_div (entry d/n when d divides n and
  d < n), exact rational inversion gives (I + T_div)^{-1} e_1 = mu(n)/n and
  (I - T_div)^{-1} e_1 = f(n)/n, where mu is the Mobius function and f is the
  Kalmar ordered-factorization function (f(1) = 1, f(n) = sum over proper
  divisors d of n of f(d)).
- Prime-power law: f(p^k) = 2^{k-1} exactly for p in {2, 3, 5} with p^k <= 256.
- A 16x16 Bost-Connes nilpotent semigroup V_a V_b = V_{ab} (zero-truncated at
  16) yields an exact Dirichlet inverse:
  (sum_n V_n / n) (sum_n mu(n) V_n / n) = I.
- The Method 2 resonator Phi(n), the sum of divisors d of n with
  2 <= d <= floor(sqrt(n)), satisfies Phi(n) = 0 if and only if n is prime, for
  all n = 2..120 (30 primes found), with uniform composite gap Phi(n) >= 2.
- Trap T03: f is not multiplicative (f(6) = 3 != f(2)f(3) = 1) and
  f(p^3) = 4 != 3! = 6 (f(8) = f(27) = 4).
- Trap T04: truncating the sieve at floor(sqrt(n)) - 1 misclassifies every prime
  square p^2 in {4, 9, 25, 49, 121} as prime.

Scope limit: Method 2 is exactly trial division up to floor(sqrt(n)); it is a
finite exact sieve, not a new primality criterion, and a uniform-in-L Weil
Riemann hypothesis statement remains open.

## 3. Sparse Binary Codebook Gauge and Cross-Architecture Stitching

Check C04; trap T05.

- A 6-concept by 10-word binary codebook P in {0,1}^{6x10} preserves the exact
  linear analogy king - man + woman = queen, and the analogy survives arbitrary
  full-column-rank mixings W_A = M_A P and W_B = M_B P.
- Softmax shift-gauge invariance: adding an arbitrary per-context constant to
  the logits leaves the centered logits (I - 11^T/10) applied to them unchanged.
- Zero-error linear stitching: T_{A->B} = M_B M_A^{-1} satisfies
  T_{A->B} W_A = W_B with Frobenius error exactly 0 when rank(M) = K, and the
  stitched model reproduces the original logits exactly.
- Trap T05: compressing K = 6 concepts into d = 4 < K dimensions makes M^T M
  singular (rank 4, determinant 0), so superposition collapse destroys the
  stitching map.

## 4. Double-Sided SO(6; Q) Cayley Spectral Writes

Checks C05, C07; traps T06, T07.

- An exact rational Cayley rotation R = (I - A)(I + A)^{-1} in SO(6; Q)
  (R^T R = I, det R = 1) splits its columns into 4 protected bands and 2 recall
  bands.
- The double-sided update dW_t = P_out dW_raw (I - P_{U_{t-1}}), with
  P_out = I - R_prot R_prot^T, gives exactly zero protected-band drift, zero
  interference on the pretraining keys, and zero sequential batch-1 forgetting,
  while still writing nonzero signal into the recall band.
- Trap T06: omitting P_out (an unprojected LoRA-style write) leaks Frobenius
  drift squared 518960/121 > 100 into the protected bands.
- Trap T07, the input-rank saturation wall: once rank U_t = d_in = 5, the right
  projector I - P_{U_t} is identically zero, so no further write is possible.
  Unbounded memory therefore requires O(1) external associative tables rather
  than an ever-growing in-weight key space.

## 5. 1D FEM Helmholtz Shallow-Well Bound Mode and Exact Ridge KKT

Check C06; trap T08.

- The 1D finite-difference Helmholtz operator H = -Delta_h + V on 15 sites with a
  shallow attractive core V_c = -1/100 always admits a bound mode: the exact
  Rayleigh quotient on the constant vector is -1/1500 < 0 and the exact LDL^T
  factorization has exactly 1 negative pivot (Neumann and Dirichlet boundaries
  alike).
- Trap T08: flipping the core to repulsive V_c = +1/100 makes H strictly positive
  definite (Rayleigh quotient +1/1500, all 15 pivots positive, 0 bound modes),
  so the bound mode comes from the attractive well and not from discretization.
- Exact gradient-free ridge: the normal equations (X^T X + lam I) w* = X^T y with
  lam = 1/2 solve with KKT stationarity residual exactly 0 and separate all 5
  training samples with exact sign match.

## Reproduction

From the repository root:

```bash
python3 -I -B studies/ising3d_kalmar_mobius_lcm_spectral_writes/verify_ising3d_kalmar_lcm_spectral.py
python3 -I -O -B studies/ising3d_kalmar_mobius_lcm_spectral_writes/verify_ising3d_kalmar_lcm_spectral.py
python3 -I -B -W error studies/ising3d_kalmar_mobius_lcm_spectral_writes/verify_ising3d_kalmar_lcm_spectral.py
```

The script also runs standalone from inside the study folder
(`python3 -I -B verify_ising3d_kalmar_lcm_spectral.py`). It has zero external
dependencies (Python 3 standard library only) and writes `results.json` into its
own directory regardless of the working directory.

## Verification receipts

- All 3 modes exit 0 with 0 bytes on stderr and byte-identical stdout:
  SHA-256 `f71a875a6648efb7df094854acf9a4a61a67d75205fd43f7f073bb6983f8cde0`.
- Core checks: 8/8 PASS (C01..C08). Adversarial traps: 8/8 FIRED (T01..T08).
- AST audit of the verifier: 0 `ast.Assert` nodes, 0 float literals, stdlib-only
  imports.
