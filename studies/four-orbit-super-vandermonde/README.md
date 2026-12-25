# Four-Orbit Super-Vandermonde Factorization and All-Depth $p$-Adic Lifting

For $f_q(x) = q x (1 + x)$ and four integer initial states $X = (a, b, c, d)$, form the $4 \times 4$ Casoratian determinant

$$D_q(X) = \det\!\bigl[f_q^{\circ j}(x_i)\bigr]_{1 \le i \le 4,\; 0 \le j \le 3}.$$

Pulling out column and row scalings via `liftRow` and `red` separates $D_q(X)$ into a Vandermonde base factor $B_q(X) = q^{10} a b c d \prod_{i < j}(x_j - x_i)$ and an explicit residual polynomial $R_q(X)$ that is strictly positive for $q, a, b, c, d > 0$ and affine in $q$:

$$D_q(X) = B_q(X)\, R_q(X), \qquad R_q(X) = 10 + 2q + \sum_{i=1}^4 x_i\bigl(2 + h_1^{(i-1)}\bigr) H_q\!\bigl(h_1^{(i)}, h_2^{(i)}, h_3^{(i)}\bigr),$$

where $h_r^{(i)}$ denotes the complete homogeneous symmetric polynomial of degree $r$ in $(x_1, \dots, x_i)$ and $H_q(s, h, k) = 6 + 4q + (2 + 6q)s + 4qh + qk$.

## Structural consequences

- **Universal nonsingularity and positive Hankel determinants:** Whenever $q, a, b, c, d > 0$, $R_q(X) > 0$, so $D_q(X) \ne 0 \iff \Delta(X) \ne 0$. Because $f_q(x) = q x (1 + x) > x$ for every $q, x > 0$, any single positive orbit is strictly increasing, which makes every positive order-four quadratic-orbit Hankel determinant strictly positive (`order_pos`, `hankel_pos`).
- **Exact valuation transfer and sharp quadratic jet:** For any prime $p$ and $N = v_p(B_q(X))$, $v_p(D_q(X)) = N + v_p(R_q(X))$. If $g \mid \gcd(X)$, then $R_q(X) \equiv L_q(X) := 10 + 2q + (12 + 8q)\sum_i x_i \pmod{g^2}$, so $p^{N+k} \mid D_q(X) \iff p^k \mid L_q(X)$ for every $k \le 2 v_p(g)$. At $p = 5$, the Hankel pairs $(q, u_0) = (5, 40)$ and $(15, 30)$ give $(N, v_5(D), v_5(L)) = (30, 32, 3)$ and $(30, 33, 2)$, blocking cubic extension in both directions (`sharp`). The same two-sided cubic wall holds at $p = 3$ via $(1, 12)$ and $(1, 48)$ (`sharp_three`).
- **All-depth odd-prime lifting:** Because $R_q(X)$ is affine in $q$ with $q$-slope $S(X) \equiv 2 \pmod p$ whenever $p \mid \gcd(X)$, every odd prime $p = 1 + 2m$ (including $p = 3$ with $m = 1$) satisfies $p \mid 1 + m S(X)$. Iterating $r_0 = 0$, $r_{j+1} = r_j + m R_{r_j}(X)$ gives $p^{N+k} \mid D_q(X) \iff p^k \mid (q - r_k)$ for every $k \ge 0$ (`allDepths`, `allDepths_three`).
- **The $p = 2$ wall and quartic-rate shifted lifting:** For every integer 5-tuple $(q, a, b, c, d) \in \mathbb{Z}^5$ — with no divisibility hypothesis on $X$ — the residual is universally even: $2 \mid R_q(X)$ (`residual_even`). On even nodes $(2a, 2b, 2c, 2d)$, the $q$-slope obeys a sharp mod-$32$ cancellation $S(2X) \equiv 2 \pmod{32}$ (`two_adic_slope_mod32`), so $v_2(S) = 1$ blocks unshifted lifting at $p = 2$ while the jet congruence picks up one extra power of two: $8 \mid R_q(2X) - L_q(2X)$ (`two_adic_jet_boost`, sharp at mod $16$ via `sharp_two_nodes`). Peeling off the universal factor of $2$ via $R_q(2X) = 2 R^*_q(X)$ leaves an affine residual whose slope satisfies $S^* \equiv 1 \pmod{16}$, which restores exact all-depth 2-adic lifting with a $+1$ valuation shift (`allDepths_two`) and yields quartic-rate convergence — four bits of precision per iteration:
  $$2^{N + 1 + 4k} \mid D_q(2a, 2b, 2c, 2d) \iff 2^{4k} \mid \bigl(q - r_k^{(2)}\bigr), \qquad r_{j+1}^{(2)} = r_j^{(2)} - R^*_{r_j^{(2)}}(a, b, c, d).$$

## Formalization (`FourOrbitSuperVandermonde.lean`)

Standalone Lean 4.36.0 (`import Init` only, zero Mathlib, compiled with `-DwarningAsError=true` and replayed through `leanchecker -v` and `leanchecker --fresh`). Every theorem depends solely on subsets of `[propext, Classical.choice, Quot.sound]`.

- **Super-Vandermonde factorization and positivity:** `step`, `cols`, `rows`, `factor`, `positive`, `regular`, `order_pos`, `orbit_lt`, `hankel_pos`.
- **Valuation transfer, quadratic jet, and odd-prime lifting:** `shift`, `valuation`, `jet`, `law`, `sharp`, `liftLaw`, `allDepths`, `prime_two`, `prime_three`, `prime_five`, `allDepths_three`, `sharp_three`.
- **Prime $p = 2$ parity wall and quartic-rate shifted lifting:** `residual_even`, `R_even_eq_two_Rhalf`, `two_adic_slope_mod32`, `two_adic_jet_boost`, `liftLawPow`, `allDepths_two`, `allDepths_two_quartic`, `sharp_two_nodes`.

## Scope and open questions

- All results here apply to order-four determinants of the quadratic map $f_q(x) = q x (1 + x)$ over $\mathbb{Z}$. Order-$m \ge 5$ super-Vandermonde residuals, higher-degree polynomial dynamics $f_q(x) = q x (1 + x)^r$, and all-depth lifting when the nodes themselves vary with $q$ (as in the Hankel curve $X(q)$) remain open.
- Literature priority for the explicit positive residual, sharp cubic boundary witnesses, and quartic-rate shifted 2-adic lifting remains unconfirmed.

## Verification

```bash
lean -DwarningAsError=true -o FourOrbitSuperVandermonde.olean FourOrbitSuperVandermonde.lean
leanchecker -v FourOrbitSuperVandermonde
leanchecker --fresh FourOrbitSuperVandermonde
lean -DwarningAsError=true CheckAxioms.lean
python3 -I -B verify_four_orbit_super_vandermonde.py
python3 -I -O -B verify_four_orbit_super_vandermonde.py
python3 -I -B -W error verify_four_orbit_super_vandermonde.py
```

The exact-integer Python oracle (`verify_four_orbit_super_vandermonde.py`, zero bare asserts, zero floats) independently checks 3,000 randomized general and Hankel cases across three seeds, 144 positive Hankel determinants, 7,776 universal-evenness tuples, 200 quartic-rate 2-adic lift trajectories, 100 $p = 3$ lift trajectories, sharp boundary witnesses at $p = 2, 3, 5$, and 1,635 negative controls across all three execution modes with byte-identical output.
