# Why-Peel Audit: Self-Similar PDE Generalization and Polar Quadratic Grading

This exploratory note considers three hypotheses from the self-similar Navier-Stokes generalization study (`u3_pde_generalization_engine.py`, R4 three-mode SHA-256 `585d75006f6e`, and `U3PdeGeneralization.lean`) using four qualitative checks: metric or sign artifact (T1), hidden scope limit (T2), mechanism check (T3), and coordinate-free bedrock (T4).

All analytic interpretations, external source paths and certificate claims
below are modelling hypotheses or unverified context, not proved here.
The Lean module contains arithmetic under stated assumptions only. No external
source revision is known, so line references are not evidence. The polar
comparison is between a constant interval and higher-degree polynomials;
the Lean numerical inequality does not derive the enclosure bounds.

## Finding A: 1D De Gregorio C^1 shrinking no-go vs CLM H^2 coercivity

**Assumed scaling relation.** For the generalized Constantin-Lax-Majda (gCLM) equation `d_t omega + a u d_x omega = omega u_x` with `u_x = H[omega]`, any odd self-similar profile `omega(y) ~ c_1 |y|^alpha sgn(y)` (`alpha > 0`, `c_0 = u_x(0) > 0`) satisfies `alpha (mu + a c_0) = c_0 - 1`.

At `a = 1, alpha = 1` (De Gregorio `C^1` with `omega'(0) != 0`), this forces `mu = -1 < 0` for every `c_0`. By contrast, CLM (`a = 0, mu = 1, c_0 = 2`, exact profile `-2y/(1 + y^2)`) has origin damping `Gamma_s(0) = s - 3/2 > 0` for every `s >= 2` with smooth weight `beta = 0`.

**T1 (Sign or convention check).** Flipping `y -> -y` preserves oddness of `omega` and evenness of `u_x`. Flipping `mu -> -mu` swaps shrinking blowup (`mu > 0`) for expanding collapse (`mu < 0`).

Changing the sign of `a` moves from De Gregorio (`a = +1`, advective cancellation) to Cordoba-Cordoba-Fontelos (`a = -1`, where `mu = 2 c_0 - 1 > 0` at `c_0 > 1/2`). The `a = +1, alpha = 1` cancellation is invariant under amplitude rescaling.

**T2 (Scope limits and escapes).** The no-go applies only to odd `C^1` continuous self-similar (CSS) profiles with `omega'(0) != 0`. Three genuine escapes remain open: cusp profiles with `0 < alpha < 1` and `c_0 > 1/(1 - alpha)` (such as `c_0 > 2` at `alpha = 1/2`), flat-origin profiles with `omega'(0) = 0`, and non-self-similar or discrete self-similar (DSS) blowup.

**T3 (Mechanism).** In De Gregorio (`a = 1`), the local advection slope `a u_x(0) y` cancels the stretching factor `u_x(0)` in the derivative identity `(a c_0) omega'(0) - c_0 omega'(0) = 0`, removing `c_0` from `mu` at order `alpha = 1`.

In CLM (`a = 0`), advection is absent, so `mu = c_0 - 1 = 1 > 0` and higher derivatives gain `+(s - 1/2) mu` faster than the `1 - c_0` destabilization at `s = 0, 1`.

**T4 (Bedrock).** The exact obstruction is an algebraic cancellation of the leading scaling exponent `alpha(1 - a) = 0` in the local transport-stretching balance at the origin, independent of the global non-local Hilbert transform tail.

## Finding B: 3D viscous MHD five-pillar transfer vs ideal and Hall MHD walls

**Hypothesis.** Viscous resistive 3D MHD (`nu > 0, eta > 0`) may admit a transfer of the five proposed operator pillars of the 3D Navier-Stokes self-similar certificate: `mu = 1/2`, Lorentz scaling gap `0`, both magnetic parity sectors invariant for `eps_u = +1`, and high-`k` elliptic recovery of positive-definite `(2, 0, 0)` block-Schur inertia.

One supplied form with `nu = eta = 0, alpha = -1, sigma = 2` is indefinite at all `k^2`; no general ideal MHD indefiniteness result follows. Hall MHD breaks parity unless `eps_B = det R_*` and the supplied scalar symbol has strictly negative slope when `d_i ||B||_inf > eta` and is constant alpha at equality.

**T1 (Skew-adjoint vs symmetric check).** Linearized Alfven propagation `+- (B_bar . grad) delta B` is first-order in `k` and skew-adjoint in `L^2`, so it cancels from the symmetric real-part energy form. Only zero-order background gradients (`grad B_bar`, `grad U_bar`, bounded by `sigma`) enter the symmetric symbol, and `nu k^2, eta k^2` strictly dominate `sigma` for `k^2 > sigma / sqrt(nu eta)`.

**T2 (Scope limits).** The finite coefficient examples do not establish that coercivity or finite-rank Schur transfer holds for 3D viscous MHD and do not construct or prove the existence of a 3D viscous MHD blowup profile. Finding a numerical DSS profile with small defect remains a separate numerical search problem.

**T3 (Mechanism).** In Hall MHD, `d_i curl((curl B) x B)` introduces a second-order nonlinear derivative `O(k^2)` of `delta B` proportional to `d_i B_bar`. Because resistivity is also `O(k^2)`, the principal high-`k` symbol becomes `(eta - d_i ||B_bar||_inf) k^2`, which has negative slope when `d_i ||B_bar||_inf > eta`; at equality the supplied full scalar symbol is alpha. The spectrum interpretation is unproved.

**T4 (Bedrock).** A proposed sufficient-model heuristic is that the differential order of the dissipative principal symbol strictly exceeds the differential order of the destabilizing stretching commutator (`2 > 1` in NS and viscous MHD; `2 = 2` in Hall MHD; `0 = 0` in inviscid Euler, ideal MHD, and inviscid Boussinesq).

## Finding C: Polar quadratic grading x = 1 - u^2 on SplineCells.Q with zero CFL cost

**Claim.** On the polar cell `x in [1 - 1e-4, 1]` forced by `_away_from_pole` (`tail.py:63`), `SplineCells.Q` (`bounds/bernstein.py:203-209`) has constant interval radius `7.071e-3`, whereas exact rational polynomial enclosures of `Q(u) = u sqrt(2 - u^2)` under `x = 1 - u^2` reach `4.420e-12` at degree 3 (`1.600e9x` tighter) and `3.453e-21` at degree 7 (`2.048e18x` tighter), with zero time-stepping CFL cost.

**T1 (Apples-to-apples degree check).** Part of the `10^9x` to `10^18x` ratio compares degree-3 and degree-7 polynomials against a degree-0 interval box.

Even compared against a degree-7 polynomial directly in `x`, however, `Q(x) = sqrt(1 - x^2)` has infinite derivatives at `x = 1`, so any Markov mean-value Legendre derivative remainder bound is `+inf` on a cell touching `x = 1` and polynomial approximation stalls algebraically at `O(h^{1/2} / d^2)`. In `u`, `Q(u)` is analytic on `[0, 1]` with exponential convergence.

**T2 (Integration costs).** `SplineCells.Q` is one geometric factor inside `tail.py` and `holds/enclosures.py`. Adopting `u = sqrt(1 - x)` inside the full certificate requires either evaluating `Q` through a `u`-polynomial enclosure on polar cells or re-expressing angular B-splines in `u`.

In addition, explicit PDE time-steppers under quadratic grid clustering do incur a severe normal-direction CFL penalty near `u = 0`.

**T3 (Mechanism).** Under `x = 1 - u^2`, `1 - x^2 = u^2 (2 - u^2)` pulls out the factor `u^2`, moving the square-root branch points from `x = 1` to `u = +-sqrt(2)`. On `[0, 1]`, `2 - u^2 >= 1` stays bounded away from zero, and the Legendre angular Laplacian maps to `((2 - u^2)/4)(d_u^2 + (1/u) d_u) - (u/2) d_u`, which is regular on every even polynomial `u^{2k} = (1 - x)^k`.

**T4 (Bedrock).** The double cover `x = 1 - u^2` lifts the Bernstein ellipse of `Q` from radius `rho_x = 1` (collapsed at the pole branch point) to `rho_u = sqrt(2) + 1 > 2.414`. Because `tail.py` and `CellLayer` verify static spatial inequalities rather than explicit time steps, static enclosures capture the full analyticity lift with zero CFL penalty.
