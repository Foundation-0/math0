# Planar nine-well Riesz potentials, asymptotic two-well density, and $2^d$ cross-polytope minima

Seven positive point charges in the plane suffice to create nine nondegenerate local minima of the $s$-Riesz potential $V(p) = \sum_i w_i |p - a_i|^{-s}$ for every $s > 0$, because an equilateral triangle with a tuned central charge produces three isotropic equilibria simultaneously and the cubic angular term splits each into three strict wells. On a large triangular lattice in a disc, the same local stiffness yields at least $2N - O_s(\sqrt{N})$ minima from $N$ positive charges for every fixed $s > 0$, with equal charges available whenever $s > 1$. In arbitrary dimension $d$, adding a sufficiently small positive central charge to the unit cross-polytope when $s > d - 2$ fixes the entire equilibrium portrait: every equilibrium lies on one of the $3^d - 1$ symmetric rays, the total equilibrium count is $2(3^d - 1 - d)$, and exactly $2^d$ of them are strict local minima; without the central charge, interior onset on a support-$k$ ray ($k \ge 2$) occurs precisely when $3k < d + 2$.

This study extends the numerical nine-well observation in [`riesz-simplex-open-questions`](../riesz-simplex-open-questions/) and the finite-dimensional cross-polytope onset table in [`riesz-tao-braid-transcendence`](../riesz-tao-braid-transcendence/) to all exponents $s > 0$ and all dimensions $d$, paired with a standalone Pure-`Init` Lean 4.36.0 formalisation (`RieszNineWellsCrossPolytope.lean`, 49 public theorems) and an exact rational Python verifier (`verify_riesz_nine_wells_cross_polytope.py`).

## Main results

Let $M_{d,s}(N)$ denote the maximum number of nondegenerate local minima of a positive $s$-Riesz potential $\sum_{i=1}^N w_i |p - a_i|^{-s}$ in $\mathbb{R}^d$ ($w_i > 0$), and $n_s(m)$ the minimum number of positive planar charges required for $m$ strict minima. Set $b = 1 + s/2 > 1$.

1. **Planar three-way splitting and nine wells (Theorem 1).** For every $s > 0$ and every $3 \le N \le 7$,
   $$M_{2,s}(N) \ge 2N - 5, \qquad\text{so in particular } M_{2,s}(7) \ge 9.$$
   Three unit charges at the cube roots of unity together with a central charge $q_0 > 0$ achieve simultaneous force balance and Hessian isotropy at $(-t^*, 0)$ and its $C_3$ orbit precisely when $y = 3t^*/(1 - t^* + (t^*)^2)$ satisfies $(1 - y)(1 + y)^b = 1$, which has a unique root $y^* \in (0, 1)$ corresponding to $t^* \in (0, 2 - \sqrt{3}) \subset (0, 1/2)$. At that point the homogeneous cubic angular potential $c_1 \cos\theta + c_3 \cos 3\theta$ has closed-form radial coefficients
   $$P(t) = \frac{6}{(1 + t)R}, \qquad T(t) = \frac{9(1 - t)}{(1 + t)R^2}, \qquad T(t) - P(t) = \frac{3(1 - 2t)}{R^2} > 0,$$
   where $R = 1 - t + t^2$. Because $0 < c_1/(3c_3) = \frac{(b-1)P(t)}{(b+1)T(t)} < 1$ throughout $t \in (0, 1/2)$, placing a sufficiently small positive charge at each of $k \in \{1, 2, 3\}$ isotropic wells splits each into three strict local minima, giving $5, 7, 9$ minima for $N = 5, 6, 7$. At inverse square ($s = 2$), an explicit 7-charge rational configuration produces 9 disjoint closed balls $\overline{B}(p_k, 10^{-12})$ on each of which $\nabla^2(V/2) \succ \frac{191}{200} I_2$ and the outward radial derivative on the boundary sphere exceeds $\frac{91}{200}\rho^2 > 0$.

2. **Asymptotic two-well bound per charge (Theorem 2).** For every fixed $s > 0$,
   $$M_{2,s}(N) \ge 2N - O_s(\sqrt{N}), \qquad n_s(m) \le \frac{m}{2} + O_s(\sqrt{m}).$$
   Every $C_3$-symmetric shell around a deep hole (triangle centroid) of the equilateral triangular lattice exerts zero net force and an isotropic positive-definite Hessian $(b - 1) W I_2 \succ 0$. For $s > 1$, the force kernel $r^{-(s+1)}$ is absolutely integrable over $\mathbb{R}^2 \setminus B_R$, so equal charges in a disc keep the macroscopic boundary force $O_s(R^{1-s})$ across all interior triangles, leaving $2N - O_s(\sqrt{N})$ strict minima. For $0 < s \le 1$, weighting the lattice charges by the disc Riesz equilibrium density $(1 - |z|^2)^{s/2 - 1}$ cancels the macroscopic gradient inside the disc via the Möbius automorphism identities.

3. **Centrally charged cross-polytopes and interior onset (Theorem 3).** Place unit charges at $\pm e_1, \dots, \pm e_d \in \mathbb{R}^d$ and a central charge $q > 0$ at $0$:
   - **Off-ray exclusion:** because $\phi(u) = \big((R - 2u)^{-b} - (R + 2u)^{-b}\big)/u$ is strictly increasing in $u > 0$, every equilibrium for every $q \ge 0$ and $s > 0$ has all nonzero coordinates equal in magnitude and therefore lies on one of the $3^d - 1$ symmetric rays.
   - **Spectrum and Morse count:** on any support-$k$ ray ($1 \le k \le d$), the active tangential eigenvalue $\lambda_a$ is strictly positive (multiplicity $k - 1$), the inactive tangential eigenvalue $\lambda_i$ is strictly negative (multiplicity $d - k$), and the radial eigenvalue $\lambda_r$ shares the sign of $q'(t)$. When $s > d - 2$ ($2b > d$) and $0 < q < q_{\max}(d, s)$, each of the $2d$ vertex rays ($k = 1$) carries one equilibrium of index $d - 1$, each of the $3^d - 1 - 2d$ multi-support rays ($k \ge 2$) carries an inner/outer pair of indices $d - k$ and $d - k + 1$, the total equilibrium count is $2(3^d - 1 - d)$, the signed Morse sum equals $(-1)^{d-1} \cdot 2d$, and the exact count of strict local minima is $2^d$ (the inner branch on $k = d$).
   - **Universal interior-onset criterion:** without the central charge ($q = 0$), the odd Taylor coefficients of the radial derivative $f(z)$ factor as $2b \binom{b+2j}{2j}\big(\frac{2b-1}{2j+1} - (k - 1)\big)$ for $j \ge 1$, while the leading $z^1$ coefficient is $2b(2b - d)$, independent of $k$. At the central threshold $2b = d$, the $z^3$ coefficient is strictly positive on support $k \ge 2$ if and only if $3k < d + 2$; when $3k \ge d + 2$ every coefficient for $2b \le d$ is nonpositive (strictly negative for $j \ge 2$), excluding interior equilibria at or below $s = d - 2$.
   - **Octahedral witness ($d = 3, s = 2$):** at $q = 1342/1820523$, all 8 octant points $(\pm 1/12, \pm 1/12, \pm 1/12)$ are exact nondegenerate strict local minima with radial eigenvalue $5860556800/472729139$ and doubly degenerate tangential eigenvalue $822083584/472729139$.

## Scope and verification status

| Component | Formalised in Pure-`Init` Lean 4.36.0 | Exact Python oracle | Written analytic proof (`ANALYSIS.md`) |
|---|---|---|---|
| Planar 7-charge 9-well certificate (`s = 2`, $\nabla^2(V/2) \succ \frac{191}{200}I$, 3+10 negative controls) | `NineWells` (9 theorems, 0 axioms) | Block 1 | §1.4 |
| Planar force balance, isotropy, closed forms $P, T, T - P$, cubic Fourier identity, universal $0 < c_1/(3c_3) < 1$ | `PlanarIsotropyAndSplitting` (9 theorems) | Block 2 (200 rational tests) | §1.1–§1.3 |
| Uniqueness of $(1 - y)(1 + y)^b = 1$ root & perturbation splitting for real $s > 0$ | — | Bracket checks ($b = 2\dots 9$) | §1.1–§1.3 |
| $C_3$ triangular-lattice shell isotropy & Möbius disc identities | `PlanarIsotropyAndSplitting` (2 theorems) | Block 6 | §2 |
| Asymptotic disc truncation & boundary-force decay $M_{2,s}(N) \ge 2N - O_s(\sqrt{N})$ | — | — | §2 |
| Octahedral witness $q = 1342/1820523$, exact spectrum, 8 octants, negative control | `OctahedralWells` (7 theorems, 0 axioms) | Block 4 | §3.5 |
| Universal cross-polytope equilibrium count $2(3^d - 1 - d)$ & Poincaré–Hopf sum $(-1)^{d-1}\cdot 2d$ | `CrossPolytopeUniversal` (10 theorems) | Block 3 ($d = 1\dots 24$) | §3.2 |
| Universal $3k < d + 2$ onset criterion, central threshold $2b = d$, monotonicity, sign-change lemma, $q(1) < 0$, $d = 3\dots 24$ partition `(22, 77, 198)` | `CrossPolytopeUniversal` (9 theorems) | Block 5 ($297$ classes) | §3.4 |
| Universal off-ray exclusion ($\phi$ strictly increasing) and $\lambda_a > 0 > \lambda_i$ for integer $b \ge 1$ | `CrossPolytopeUniversal` (3 theorems) | Block 3 (300 full Hessians & dets) | §3.1, §3.3 |
| Unrestricted optimality of $M_{2,s}(N)$ vs $2N - 5$ and sharp asymptotic constant | Open | Open | §4 |

The Lean file imports only `Init` (no Mathlib), compiles under Lean 4.36.0 with `-DwarningAsError=true`, passes both `leanchecker -v` and `leanchecker --fresh`, and has all 49 public theorems depending strictly on standard axioms `⊆ [propext, Classical.choice, Quot.sound]` (zero `sorry`, `admit`, custom axioms, `native_decide`, or `unsafe`). Analytic steps involving real exponents $b \in (1, \infty)$, implicit-function perturbation, and disc-truncation error bounds are given in [`ANALYSIS.md`](ANALYSIS.md) rather than formalised in Lean. Independent literature priority has not been established.

## Replay

From this directory with Lean 4.36.0 (`elan`) and Python 3.12+:

```sh
lean -DwarningAsError=true -o RieszNineWellsCrossPolytope.olean RieszNineWellsCrossPolytope.lean
LEAN_PATH=".:$(lean --print-libdir)" lean -DwarningAsError=true VerifyAxioms.lean
LEAN_PATH=".:$(lean --print-libdir)" leanchecker -v RieszNineWellsCrossPolytope
LEAN_PATH=".:$(lean --print-libdir)" leanchecker --fresh RieszNineWellsCrossPolytope

python3 -I -B verify_riesz_nine_wells_cross_polytope.py
python3 -I -O -B verify_riesz_nine_wells_cross_polytope.py
python3 -I -B -W error verify_riesz_nine_wells_cross_polytope.py
sha256sum -c SHA256SUMS
```

All three Python execution modes produce byte-identical stdout and regenerate `RIESZ_NINE_WELLS_CROSS_POLYTOPE_CERT.json` byte-for-byte.
