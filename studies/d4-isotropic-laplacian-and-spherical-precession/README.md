# The nine-point Laplacian, spherical precession and carrier demodulation

This Lean 4 study identifies the unique normalised nine-point Laplacian with a rotation-invariant leading error. It also proves how a spin moves in a fixed field and how removing a carrier phase changes the differences of a sampled signal.

## Nine-point Laplacian

A stencil is a table of weights applied to a lattice site and its neighbours. The rotations and reflections of the square form the group $D_4$. Its invariant $3\times3$ tables have three weights, one each for the centre, edges and corners. The space has dimension 3, or 2 when the stencil annihilates constants. The lattice operator commutes with $D_4$ if and only if its table is invariant.

For a $D_4$ table whose weights sum to zero, the Fourier symbol is the multiplier on a plane wave. With edge weight $w_o$ and corner weight $w_d$, it is
$$
\hat L(\xi)=2w_o(\cos\xi_1+\cos\xi_2-2)+4w_d(\cos\xi_1\cos\xi_2-1).
$$

Rotation invariance through degree four holds exactly when $w_o=4w_d$, including the zero stencil. A single $45^\circ$ turn already detects any failure of this condition. The normal form that factors out $g_0=w_o+2w_d$ requires $g_0\ne0$ (`zero_sum_normal_form`).

Annihilating constants and normalising the quadratic term to $-|\xi|^2$ gives
$$
\frac16\begin{bmatrix}1&4&1\\4&-20&4\\1&4&1\end{bmatrix}.
$$
Uniqueness holds among all nine-parameter tables. Isotropy through degree four forces $D_4$ symmetry (`nine_point_unique`). The five-point stencil's quartic coefficient is $1/12$ along an axis and $1/24$ after a $45^\circ$ turn.

The nine-point symbol is $-|\xi|^2+\frac1{12}|\xi|^4+O(|\xi|^6)$ (`ninePoint_expansion`). Its leading error is still second order in the mesh spacing, with the same coefficient in every direction. Only the zero stencil in this $D_4$ zero-sum family is isotropic through degree six (`no_sixth_order_isotropy`). The Taylor remainder bounds hold on all of $\mathbb R^2$.

The symbol is nonpositive exactly when $w_o\ge0$ and $w_o+2w_d\ge0$ (`symbol_nonpos_iff`). When both are positive, the origin is its only zero on $[-\pi,\pi]^2$. For $w_o=0$ the checkerboard mode is undamped. The lattice energy result assumes $w_o,w_d\ge0$. On the periodic lattice, $\sum_x u(x)^2$ is nonincreasing along $u'=g_0Lu$ for $g_0\ge0$.

The nine-point symbol takes values in $[-16/3,0]$ and attains $-16/3$. An explicit Euler step has amplification of magnitude at most one at every frequency exactly when $0\le\tau\le3/8$ (`ninePoint_euler_iff`).

## Spherical precession

The Landau-Lifshitz-Gilbert equation has velocity $V=-\gamma\,s\times H-\alpha\,s\times(s\times H)$ for spin $s$ in field $H$. It preserves the length of $s$ and gives $(s\cdot H)'=\alpha|s\times H|^2$ for fixed $H$.

At $\gamma=0$ the spin stays in the span of $s_0$ and $H$ for a fixed field. The plane also stays invariant if a varying field remains in it (`meridian_trap_of_field_in_plane`).

With an unrestricted moving field, every differentiable curve on the unit sphere solves the equation at $\gamma=0$ and $\alpha=1$ if $H(t)=s'(t)$ (`zero_precession_moving_field`). The fixed-field theorem leaves open whether a coupled spin system needs precession.

Explicit updates formed by linear combinations of in-plane states and velocities preserve the plane at $\gamma=0$ for arbitrary coefficients. An implicit midpoint step preserves it when $1+\frac{h\alpha}{2}m\cdot H\ne0$, where $m$ is the midpoint. At $\alpha=1$, $h=4$ and $H=e_3$, the factor vanishes and a step from $-e_3$ to $e_1$ is possible (`implicit_midpoint_can_escape`).

For a fixed field, equal initial lengths and equal initial $s\cdot H$ give the same alignment history at fixed damping for any precession rates (`alignment_independent_of_precession`). Off the field axis on the unit sphere, the azimuth advances at $\gamma|H|$ and $s\cdot\hat H=\tanh(\alpha|H|t+c)$ for a constant $c$.

Pure precession preserves the signed area $A=s\cdot(u\times v)$. With damping, the infinitesimal rate for tangent $u,v$ is $A'=-2\alpha(s\cdot H)A$ (`area_rate`).

Rodrigues' rotation formula gives a unique trajectory for every initial spin when $\alpha=0$. For general $\alpha$ the study constructs the unique trajectory on the unit sphere off the field axis. The statements about trajectories apply to any solution under their stated hypotheses.

## Carrier demodulation

Multiplying a sequence $\psi_t$ by $e^{i\omega t}$ gives the envelope $\Psi_t=e^{i\omega t}\psi_t$. The map is a bijection, preserves magnitude and depends on $\omega$ modulo $2\pi$ on integer times.

With $\Delta\psi_t=\psi_{t+1}-\psi_t$, the change of phase gives $e^{i\omega(t+1)}\Delta\psi_t=\Delta\Psi_t+(1-e^{i\omega})\Psi_t$. The same operator identity iterates to every order (`carrier_demod_diff_iterate`).

For the central second difference $\delta^2$ the identity is

$$
e^{i\omega t}\delta^2\psi_t
=\cos\omega\,\delta^2\Psi_t
-i\sin(\omega)(\Psi_{t+1}-\Psi_{t-1})
-4\sin^2(\omega/2)\Psi_t.
$$

The drift term vanishes identically as an operator when $\sin\omega=0$. These identities hold for arbitrary sequences and impose no slowness on the envelope. For the off-axis spin trajectory, removing the carrier at frequency $\gamma|H|$ from the transverse component sampled at integer times leaves an envelope of constant phase (`precession_envelope`).

[PROOFS.md](PROOFS.md) gives the proof arguments and Lean names. The study formalises classical mathematics. It did not include a literature search.

## Reproduce

Run from this directory with Lean `v4.36.0`, Mathlib `v4.36.0` and Python 3.11 or later. The oracle uses only the Python standard library.

```bash
set -euo pipefail
lake exe cache get
lake build
lake env lean -DwarningAsError=true VerifyAxioms.lean | diff axiom_audit.log -

for module in Stencil Symbol Isotropy Dissipation Precession Trajectory Demodulation PrecessionCarrier; do
  lake env leanchecker "LaplacianPrecession.$module"
done

python3 -I -B verify_laplacian_precession.py --json | diff certificate.json -
python3 -I -O -B verify_laplacian_precession.py --json | diff certificate.json -
python3 -I -B -W error verify_laplacian_precession.py --json | diff certificate.json -
sha256sum -c --strict SHA256SUMS
```

The build treats warnings as errors. Kernel replay runs each of the eight modules in its own process and trusts the compiled Mathlib imports. The axiom audit prints 63 theorem reports and checks all 327 declarations, including 146 named theorems, for dependencies beyond `propext`, `Classical.choice` and `Quot.sound`.

The independent oracle runs 2,477 checks at the seed recorded in the certificate. It uses rational points on the unit circle for angles, dual numbers for derivatives, and polynomial arithmetic and Gaussian elimination for the isotropy checks. It tests the remainder bounds at 21 rational points with a rational tolerance of $10^{-12}$. The other identity checks use exact arithmetic.

The oracle tests instances. The Lean proofs establish the general results. The count can vary with the seed because the oracle skips the normal form when $w_o+2w_d=0$.
