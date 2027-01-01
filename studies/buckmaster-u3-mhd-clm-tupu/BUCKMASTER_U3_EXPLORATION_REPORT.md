# Self-Similar PDE Blowup Generalization: Operator Feasibility, Obstruction Matrix, and Polar Quadratic Grading

This report is a heuristic research map, not an established transfer of a PDE
certificate. It compares supplied algebraic coefficient models and suggests
questions for fluid equations. No PDE, weighted-space reduction, operator,
profile or Schur elimination is formalised. Literature and external source
claims are unverified in this package. The paths and line references below are
historical notes from an unidentified revision; they cannot serve as pinned
evidence, and the external certificate is not asserted here.

All numerical checks in this report come from `u3_pde_generalization_engine.py` (Python standard library `int` and `fractions.Fraction`, zero bare `assert` statements, three-mode stdout SHA-256 `585d75006f6e`, body SHA-256 `65348e044662aeec`, status `U3_PDE_GENERALIZATION_PASS`).

## 1. Five Bare Operators of the Self-Similar CAP Architecture

Unverified source notes referencing `navier-stokes/lean/ExtendedCoerciveChallenge.lean` (`baseDensity`, `pieceEpsPos`, `pieceMuPos`, `transportPart`), `certificate/nsorbit/weights/tail.py`, `certificate/nsorbit/bounds/bernstein.py` (`SplineCells`), and `certificate/nsorbit/final.py`, suggest the following five proposed operator pillars:

- **O1 (Self-similar weighted drift):** For `u(x, t) = (T - t)^(-p) U(y, sigma)` with `y = x / (T - t)^mu`, integrating `<(p + s mu) v + mu (y . grad) v, v>` in `L^2(|y|^(-2 beta))` gives exact origin damping `alpha_0(p, mu, d, s, beta) = p + s mu - mu (d - 2 beta) / 2`.

  In 3D NS (`p_u = 1/2, p_omega = 1, mu = 1/2, d = 3, beta = 0`), this gives `alpha_u(0) = -1/4` and `alpha_omega(0) = +1/4`, matching `(1 / 4 - convZ cl y) * xo ^ 2` in `ExtendedCoerciveChallenge.lean:17`.

- **O2 (Elliptic high-`k` coercive shield):** Viscosity adds `+nu k^2` (`(convD - c) x2^2 + (1 - convD) xc^2`), ensuring the linearized operator has only finitely many unstable directions (`n_neg`) removable by finite-rank `CellLayer` Schur elimination.

- **O3 (DSS glide parity and rotating-frame Doppler gap):** In `pieceEpsPos` and `pieceMuPos`, `frameFreq = 2 pi (l / P - a m n)` separates high `(n, l)` modes, while discrete parity `R_*` decouples symmetry sectors.

- **O4 (Finite-rank block-Schur inertia):** Exact rational `LDL^T` and Sylvester inertia certify coercivity of the coupled finite-dimensional core after projecting out unstable and symmetry modes.

- **O5 (Static spatial Bernstein and polar enclosures):** Compactified `(t, x) in [0, 1]^2` with `t = r / (r + L_0)`, `x = cos(theta)`, and polar factor `Q(x) = sqrt(1 - x^2)` (`bounds/bernstein.py:203-209`, `tail.py:63-66` `_away_from_pole: 1 - x >= 1e-4`).

## 2. Heuristic feasibility matrix (not PDE verdicts)

Formal support is limited to coefficient substitutions for NS/Boussinesq/Euler,
generic finite form identities and supplied parity/symbol arithmetic for MHD,
the assumed-scaling-law implication for De Gregorio, and integer conditions
and polynomial identities for CLM. None of the analytic interpretations or
assertions of transfer, global regularity, spectral behaviour or coercivity are
established by these formal statements.

| Target PDE | Scaling `(p_omega, mu, d)` | Smooth Origin Drift `alpha_omega(0)` (`beta = 0`) | High-`k` or High-`s` Shield | DSS Doppler / Parity (`O3`) | Verdict and First Obstruction |
| --- | --- | ---: | --- | --- | --- |
| **3D Viscous NS** (baseline) | `(1, 1/2, 3)` | `+1/4` | `+nu k^2` (elliptic) | Full `(n, l)` + glide `(-1)^n` | Baseline modelling premise (not certified here) |
| **3D Viscous MHD** (`nu, eta > 0`) | `(1, 1/2, 3)`, `p_B = 1/2` | `+1/4` | `+nu k^2, +eta k^2` beats `sigma` for `k^2 > sigma / sqrt(nu eta)` | Both `eps_B = +-1` close for `eps_u = +1` | Candidate transfer target; high-`k` positivity of supplied finite form only |
| **3D Ideal MHD** (`nu = eta = 0`) | `(1, mu, 3)` free `mu` | `1 - 3 mu / 2` | None (`(1, 0, 1)` at all `k^2`) | Continuous Alfven spectrum `+-i (B_bar . k)` | Candidate obstruction; one fixed form is indefinite, no PDE spectrum established |
| **3D Hall MHD** (`nu, eta > 0`) | `(1, 1/2, 3)` | `+1/4` | `(eta - d_i ||B_bar||_inf) k^2` | Only `eps_B = det R_*` closes | Supplied scalar symbol has negative slope for `d_i ||B_bar||_inf > eta`; at equality it is constant alpha. Candidate obstruction only: `O(k^2)` whistler matches resistivity order (`+1/2` vs `-1/2`) |
| **2D Viscous Boussinesq** | `(1, 1/2, 2)`, `p_theta = 3/2` | `+1/2` (`theta`: `+1`) | `+nu k^2` | `theta(R x) = -theta(x)` | Literature regularity claim (hypotheses not checked here) |
| **2D Inviscid Boussinesq** | `(1, mu, 2)`, `p_theta = 2 - mu` | `1 - mu` (`-1` at `mu = 2`) | `Gamma_s = 1 + (s - 1) mu + s lam_min(Sym grad U_bar)` | Half-plane boundary / CSS | Two walls: smooth weight fails for `mu > 1` (needs Hardy `beta > 1 - 1/mu`, `beta_crit = 1/2` at `mu = 2`); infinite negative spectrum if `-lam_min >= mu` (`+9` vs `-11` at `s = 20`) |
| **3D Axisym. Euler with Swirl** | `(1, mu, 3)`, `n = 0` | `1 - 3 mu / 2` (`0` at `mu = 2/3`) | `Gamma_s` linear in `s` (no `+nu k^2`) | `frameFreq = 0` (`n = 0`, CSS) | Two walls: azimuthal Doppler vanishes; smooth origin drift fails for `mu > 2/3` (needs 3D Hardy `beta > 3/2 - 1/mu`) |
| **1D De Gregorio** (`a = 1`) | `(1, mu, 1)` | `1 - mu / 2` | `Gamma_s(0) = ((s - 1/2)/alpha - 1)(c_0 - 1)` | Odd `omega`, CSS | Exact `C^1` no-go: `alpha (mu + a c_0) = c_0 - 1` forces `mu = -1 < 0` for all `c_0` at `a = alpha = 1`; shrinking requires cusp `alpha < 1` and `c_0 > 1 / (1 - alpha)` |
| **1D CLM** (`a = 0`) / small-`a` gCLM | `(1, 1, 1)`, `c_0 = 2` | `-3/2` (`s = 0`), `+1/2` (`s = 2`) | `Gamma_s(0) = s - 3/2 > 0` for all `s >= 2` | Exact CSS `-2y / (1 + y^2)` (21 pts exact) | Minimal inviscid prototype: only `s in {0, 1}` unstable, smooth weight `beta = 0` coercive in `H^2` |

### Hypotheses for further work

- **Why viscous 3D MHD may be a transfer candidate:** Viscosity and resistivity lock `mu = 1/2` and supply `+nu k^2, +eta k^2` high-`k` shielding. Scalar velocity blocks promote to `2 x 2` velocity-magnetic blocks with zero Lorentz scaling gap and both `eps_B = +-1` sectors invariant under `eps_u = +1`.

- **Why inviscid Euler and Boussinesq need an architectural upgrade:** Without `+nu k^2`, finite-rank Schur coercivity turns into an infinite-frequency characteristic-expansion condition `mu > sup_y (-lam_min(Sym grad U_bar(y)))`. Origin drift also turns negative above `mu_crit` (`2/3` in 3D, `1` in 2D), forcing singular Hardy weights `|y|^(-2 beta)` where Biot-Savart compactness fails.

- **Why 1D CLM is the minimal inviscid testbed:** Smooth weight `beta = 0` is already strictly coercive in `H^2` (`Gamma_s(0) = s - 3/2 > 0` for `s >= 2`), whereas De Gregorio (`a = 1`) hits a one-line algebraic no-go (`mu = -1`) for shrinking `C^1` CSS profiles.

## 3. Model polar quadratic grading `x = 1 - u^2`

The external SplineCells claims and source references remain unpinned and
unverified. The numerical comparison below uses a constant-interval
enclosure and a higher-degree polynomial on the same cell. It is not
like-for-like, nor a measured certificate-level speedup. Lean compares
supplied rational numbers; it does not derive either cited remainder bound.


In the 3D Navier-Stokes certificate (`certificate/nsorbit/bounds/bernstein.py:203-209` and `weights/tail.py:63-66`), the angular coordinate `x = cos(theta) in [0, 1]` hits the square-root branch point of `Q(x) = sqrt(1 - x^2)` at `x = 1`.

`_away_from_pole` enforces `1 - x >= h_min = 1e-4` for every interior knot. On the polar cell `[1 - h, 1]`, `SplineCells.Q` builds a constant ball radius `rad(Q) = sqrt(2 h - h^2) / 2 = O(h^(1/2))`, stalling at `7.070891e-3` for `h = 1e-4`, while any Markov mean-value Legendre derivative bound diverges to `+inf` at `x = 1`.

Applying the quadratic change of variables `x = 1 - u^2` (`u in [0, 1]`) rewrites `Q(u) = u sqrt(2 - u^2)`, moving the branch points to `u = +-sqrt(2)` (analytic across `[0, 1]`) and yielding exact rational remainder bounds:

| Enclosure on `Q = sqrt(1 - x^2)` | Domain | Model remainder bound | Ratio to model constant interval |
| --- | --- | ---: | ---: |
| `SplineCells.Q` (`bernstein.py:207`) | `x in [1 - 1e-4, 1]` | `7.070891e-3` | `1x` (baseline) |
| `x = 1 - u^2`, degree-3 polynomial | `u in [0, 1e-2]` (same cell) | `4.420e-12` | `1.600e9x` |
| `x = 1 - u^2`, degree-7 polynomial | `u in [0, 1e-2]` (same cell) | `3.453e-21` | `2.048e18x` |
| `x = 1 - u^2`, degree-11 (quarter cell) | `x in [15/16, 1]` (`u in [0, 1/4]`) | `6.970e-12` | removes `_away_from_pole` cutoff |
| `x = 1 - u^2`, degree-11 / 21 (global) | Full `[0, 1]` (0 subdivisions) | `9.063e-4` / `1.106e-5` | global analytic cover |

### Angular Laplacian and Static Enclosure Trade-Off

Under `x = 1 - u^2`, the Legendre angular Laplacian becomes `d_x((1 - x^2) d_x f) = ((2 - u^2)/4)(d_u^2 f + (1/u) d_u f) - (u/2) d_u f`. This identity was checked in exact `Fraction` arithmetic on `(1 - x)^k = u^(2k)` for `k = 0..8` and Legendre `P_2(x)` (exact eigenvalue `-6`), with no pole singularity on smooth axisymmetric fields.

Explicit time-steppers under quadratic grid clustering near a boundary pay a normal-direction CFL penalty. By contrast, `tail.py` and `CellLayer` verify static spatial inequalities with no time step, so quadratic polar grading removes the `O(h^(1/2))` bottleneck in `SplineCells.Q` at zero CFL cost.

## 4. Verification Receipt

- Script: `u3_pde_generalization_engine.py`
- Three isolated Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`): 3/3 PASS, empty stderr, 0 bare `assert` statements, `stdout_sha256 = 585d75006f6e`, `body_sha256 = 65348e044662aeec`, `U3_PDE_GENERALIZATION_PASS`.
