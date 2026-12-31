# Analytic proofs and algebraic reductions

Throughout, a positive $s$-Riesz potential in $\mathbb{R}^d$ has the form
$$V(p) = \sum_{i=1}^N w_i |p - a_i|^{-s}, \qquad w_i > 0, \quad s > 0,$$
with squared-distance exponent $p_{\exp} = s/2 > 0$ and force exponent $b = 1 + s/2 > 1$. Writing $r_i = |p - a_i|^2$ and $v_i = p - a_i$, the gradient and Hessian are
$$\nabla V(p) = -s \sum_{i=1}^N w_i r_i^{-b} v_i, \qquad \nabla^2 V(p) = s \sum_{i=1}^N w_i r_i^{-b}\left(\frac{2b}{r_i} v_i v_i^\top - I_d\right).$$

---

## 1. Planar nine-well construction and $M_{2,s}(N) \ge 2N - 5$ ($3 \le N \le 7$)

### 1.1 Simultaneous force balance and Hessian isotropy

Place three unit charges at the cube roots of unity in $\mathbb{R}^2$,
$$a_1 = (1, 0), \qquad a_2 = \left(-\tfrac{1}{2}, \tfrac{\sqrt{3}}{2}\right), \qquad a_3 = \left(-\tfrac{1}{2}, -\tfrac{\sqrt{3}}{2}\right),$$
and a central charge $q_0 > 0$ at $a_0 = (0, 0)$. Consider a point $p = (-t, 0)$ on the negative $x$-axis with $t \in (0, 1/2)$. The reversed displacements $a_i - p$ have squared norms
$$r_1 = (1 + t)^2, \qquad r_0 = t^2, \qquad r_2 = r_3 = \left(\tfrac{1}{2} - t\right)^2 + \tfrac{3}{4} = 1 - t + t^2 =: R.$$
Define the normalised force weights $\tilde{\mu}_i := w_i (R / r_i)^b$, so $\tilde{\mu}_2 = \tilde{\mu}_3 = 1$, $u := \tilde{\mu}_1 = (R / (1 + t)^2)^b$, and $v := \tilde{\mu}_0 = q_0 (R / t^2)^b$. Because $(1 + t)^2 = (1 - t + t^2) + 3t = R + 3t$ (`PlanarIsotropyAndSplitting.physical_distance_ratio`), introducing $y := 3t / R$ gives $(1 + t)^2 / R = 1 + y$, hence the physical weight ratio is
$$u = (1 + y)^{-b}.$$

By reflection symmetry $Y \mapsto -Y$, $\partial_Y V(p) = 0$ and $\partial_{XY} V(p) = 0$. Force balance ($\partial_X V(p) = 0$) and Hessian isotropy ($\partial_{XX} V(p) = \partial_{YY} V(p)$) are two linear equations in $(u, v)$:
$$u(1 + t) + v t + 2\left(t - \tfrac{1}{2}\right) = 0, \qquad u + v + 2\,\frac{(t - 1/2)^2 - 3/4}{R} = 0.$$
Their unique solution (`planar_force_balance`, `planar_hessian_isotropy`) is
$$u(t) = 1 - \frac{3t}{R} = 1 - y, \qquad v(t) = \frac{3t(2 - t)}{R} = (2 - t)y.$$
Both are strictly positive whenever $0 < y < 1$, which corresponds to $t \in (0, 2 - \sqrt{3}) \subset (0, 1/2)$ because $y'(t) = 3(1 - t^2)/R^2 > 0$ maps $(0, 2 - \sqrt{3})$ bijectively onto $(0, 1)$.

Equating the algebraic and physical expressions for $u$ yields the isotropy equation
$$(1 - y)(1 + y)^b = 1.$$
Let $g(y) = \log(1 - y) + b\log(1 + y)$ on $[0, 1)$. Then $g(0) = 0$, $g(y) \to -\infty$ as $y \to 1^-$, and
$$g'(y) = \frac{(b - 1) - (b + 1)y}{1 - y^2}.$$
Because $b > 1$, $g$ increases strictly on $(0, \frac{b-1}{b+1})$ to a strictly positive maximum and then decreases strictly to $-\infty$ on $(\frac{b-1}{b+1}, 1)$. Therefore $(1 - y)(1 + y)^b = 1$ has a unique root $y^*(b) \in (\frac{b-1}{b+1}, 1)$, yielding a unique radius $t^*(b) \in (0, 2 - \sqrt{3})$ and a unique positive central charge $q_0^*(b) = v(t^*)((t^*)^2 / R)^b > 0$.

At $p_* = (-t^*, 0)$, the Hessian is isotropic and its trace is strictly positive:
$$\Delta V_4(p_*) = s \sum_{i=0}^3 w_i r_i^{-b} (2b - 2) = s^2 \sum_{i=0}^3 w_i r_i^{-b} > 0,$$
so $\nabla^2 V_4(p_*) = \kappa I_2$ with $\kappa = \frac{1}{2}\Delta V_4(p_*) > 0$. By $C_3$ rotational symmetry, all three points $p_*, \omega p_*, \omega^2 p_*$ are simultaneously nondegenerate isotropic local minima.

### 1.2 Exact cubic angular potential and closed forms for $P(t)$ and $T(t)$

Expanding $V_4(p_* + \delta)$ to third order in $\delta = \rho(\cos\theta, \sin\theta)$ and normalising by the positive prefactor $(b - 1)b R^{-b}$ yields the homogeneous cubic form
$$Q_3(\theta) = \sum_{i=0}^3 \tilde{\mu}_i \left( -\frac{2 h_i}{r_i} + \frac{4(b + 1)}{3}\frac{h_i^3}{r_i^2} \right), \qquad h_i = (a_i - p_*)\cdot (\cos\theta, \sin\theta).$$
Setting $l = \cos\theta$ and $m = \frac{1}{\sqrt{3}}\sin\theta$ so that $l^2 + 3m^2 = 1$, exact polynomial elimination (`planar_cubic_fourier_identity`, `planar_P_closed_form`, `planar_T_closed_form`, `planar_T_minus_P_closed_form`) gives
$$Q_3(\theta) = (b - 1) P(t) \cos\theta + \frac{b + 1}{3} T(t) \cos 3\theta =: c_1 \cos\theta + c_3 \cos 3\theta,$$
where the initial four-site sums collapse identically to
$$P(t) = \frac{u}{1 + t} + \frac{5 - t}{R} = \frac{6}{(1 + t)R}, \qquad T(t) = \frac{u}{1 + t} + \frac{v}{t} + \frac{2(\frac{1}{2} - t)\big(\frac{9}{4} - (\frac{1}{2} - t)^2\big)}{R^2} = \frac{9(1 - t)}{(1 + t)R^2},$$
with difference
$$T(t) - P(t) = \frac{3(1 - 2t)}{R^2}.$$
Hence for every $b > 1$ and every $t \in (0, 1/2)$ (`planar_cubic_splitting_bounds`),
$$0 < P(t) < T(t) \qquad\text{and}\qquad 0 < \frac{c_1}{3c_3} = \frac{(b - 1)P(t)}{(b + 1)T(t)} = \frac{b - 1}{b + 1}\cdot\frac{2R}{3(1 - t)} < 1.$$

### 1.3 Simultaneous three-way splitting for $N = 5, 6, 7$

Add tiny charges of equal mass $\varepsilon > 0$ at $m \in \{1, 2, 3\}$ of the three isotropic equilibria $p_*, \omega p_*, \omega^2 p_*$. Near each perturbed site $p_j$, write $p = p_j + \rho(\cos\theta, \sin\theta)$ with $\rho = \rho_0 (1 + \eta)$ where $\rho_0 := (s \varepsilon / \kappa)^{1/(s+2)}$ balances the radial repulsion $-s\varepsilon \rho^{-s-1}$ against the isotropic restoring force $\kappa \rho$. Then
$$V(p_j + \rho e^{i\theta}) = V_4(p_j) + \frac{\varepsilon}{\rho^s} + \frac{\kappa}{2}\rho^2 + \gamma \rho^3 (c_1 \cos\theta + c_3 \cos 3\theta) + O(\rho^4) + O(\varepsilon),$$
with $\gamma > 0$. Minimising in $\rho$ fixes a smooth circular trough $\rho(\theta) = \rho_0 + O(\rho_0^2)$ of strictly positive radial second derivative $\kappa(s + 2) + O(\rho_0) > 0$. Along the circle, the leading angular potential $g(\theta) = c_1 \cos\theta + c_3 \cos 3\theta$ has derivative
$$g'(\theta) = -\sin\theta \Big( c_1 + 3c_3 (4\cos^2\theta - 1) \Big).$$
Because $0 < c_1/(3c_3) < 1$:
- $\theta = \pi$ satisfies $g'(\pi) = 0$ and $g''(\pi) = c_1 + 9c_3 > 0$ (strict minimum);
- $\cos\theta_+ = +\frac{1}{2}\sqrt{1 - c_1/(3c_3)} \in (0, 1/2)$ defines two symmetric roots $\pm\theta_+$ with $g''(\pm\theta_+) = 24 c_3 \sin^2\theta_+ \cos\theta_+ > 0$ (two more strict minima);
- $\theta = 0$ and $\cos\theta_- = -\cos\theta_+$ are three nondegenerate maxima on the circle.

Because all three angular minima are nondegenerate and the radial curvature is strictly positive, the implicit function theorem produces three distinct nondegenerate strict local minima near each split site for sufficiently small $\varepsilon > 0$, while each unsplit isotropic equilibrium shifts by $O(\varepsilon)$ and remains nondegenerate. Starting from $N = 3$ (1 central minimum) and $N = 4$ (3 isotropic minima), splitting $1, 2, 3$ sites yields $5, 7, 9$ nondegenerate strict local minima for $N = 5, 6, 7$, establishing $M_{2,s}(N) \ge 2N - 5$ for $3 \le N \le 7$ and all $s > 0$.

### 1.4 Explicit inverse-square ($s = 2$) nine-ball certificate

At $s = 2$ ($b = 2$), $(1 - y)(1 + y)^2 = 1$ gives $y^* = (\sqrt{5} - 1)/2$ and $t^* \approx 0.17615$, $q_0^* \approx 0.001485$. Perturbing cleanly to rational coordinates $t = 7/40 = 0.175$, $q_0 = 1500/10^6$, and $\varepsilon = 1/10^6$ gives the 7-site system in `NineWells` with total charge $W = 3001503/10^6 < 4$.

Let $F(p) = \frac{1}{2} V(p) = \frac{1}{2}\sum_{i=1}^7 w_i |p - a_i|^{-2}$. For one unit site at $0$, the third derivative tensor satisfies
$$D^3\left(\tfrac{1}{2}|x|^{-2}\right)[u, v, w] = |x|^{-5}\Big(-24(e\cdot u)(e\cdot v)(e\cdot w) + 4(e\cdot u)(v\cdot w) + 4(e\cdot v)(u\cdot w) + 4(e\cdot w)(u\cdot v)\Big)$$
with $e = x/|x|$, so its operator norm is bounded by $(24 + 4 + 4 + 4)|x|^{-5} = 36|x|^{-5}$. On each of the 9 closed balls $\overline{B}(p_k, \rho)$ of radius $\rho = 10^{-12}$, `NineWells.geometry` and `NineWells.nine_certificates` certify in exact integer arithmetic:
1. Pairwise disjointness: $|p_j - p_k| > 2\rho$ (`apart 400 centres = true`, `scale_checks`).
2. Uniform site clearance: $|p_k - a_i| > 201/10000$, hence $|q - a_i| > 201/10000 - \rho > 1/50$ throughout $\overline{B}(p_k, \rho)$ (`clearance`).
3. Center Hessian and gradient: $\nabla^2 F(p_k) \succ I_2$ and $|\nabla F(p_k)| < \rho/2$.
4. Uniform convexity on the ball: by the mean-value bound, for all $q \in \overline{B}(p_k, \rho)$,
   $$\|\nabla^2 F(q) - \nabla^2 F(p_k)\|_{\mathrm{op}} < 36 \cdot 4 \cdot 50^5 \cdot \rho = \frac{9}{200}$$
   (`variation`), so $\nabla^2 F(q) \succ (1 - 9/200) I_2 = \frac{191}{200} I_2$ everywhere on $\overline{B}(p_k, \rho)$.
5. Existence and uniqueness of an interior minimum: for every boundary point $q \in \partial B(p_k, \rho)$,
   $$\nabla F(q)\cdot(q - p_k) = \nabla F(p_k)\cdot(q - p_k) + \int_0^1 (q - p_k)^\top \nabla^2 F\big(p_k + \tau(q - p_k)\big)(q - p_k)\,d\tau > \left(\frac{191}{200} - \frac{1}{2}\right)\rho^2 = \frac{91}{200}\rho^2 > 0$$
   (`positive_margin`). Therefore the global minimiser of $F$ on the compact ball $\overline{B}(p_k, \rho)$ cannot lie on $\partial B(p_k, \rho)$; it lies strictly inside $B(p_k, \rho)$ and is the unique critical point and strict nondegenerate local minimum in $\overline{B}(p_k, \rho)$.

---

## 2. Asymptotic bound $M_{2,s}(N) \ge 2N - O_s(\sqrt{N})$

Consider the equilateral triangular lattice $\Lambda$ of edge length $2$ in $\mathbb{R}^2$. Each interior vertex belongs to $6$ unit equilateral triangles and each triangle has $3$ vertices, so a disc $B_R$ of large radius $R$ contains $N = c_0 R^2 + O(R)$ lattice sites and $2N - O(R) = 2N - O(\sqrt{N})$ equilateral triangles completely inside $B_{R - L_0}$.

Shift the origin to the centroid of any interior triangle; the lattice decomposes into $C_3$-orbits of circumradius $\ge 2/\sqrt{3}$ (`min r = 4/3`). By `PlanarIsotropyAndSplitting.c3_orbit_isotropy`, every $C_3$-orbit at squared distance $r$ contributes zero net force, zero off-diagonal Hessian, and isotropic diagonal Hessian $3(b - 1) r^{-b} I_2 \succ 0$ for every $b > 1$ ($s > 0$). Summing over shells inside a local ball of radius $L_0$ around the centroid gives a uniform local restoring stiffness $\kappa_s I_2 \succ 0$ independent of $R$.

- **Short- and intermediate-range regime ($s > 1$) with equal charges:** For equal unit charges on $\Lambda \cap B_R$, the force from all lattice sites outside $B_{L_0}(p)$ is bounded by $C \int_{L_0}^\infty r^{-(s+1)} \cdot 2\pi r\,dr = O_s(L_0^{1 - s})$. Choosing $L_0 = L_0(s)$ large enough makes the residual macroscopic force and Hessian perturbation strictly smaller than the local contraction margin at every triangle centroid in $B_{R - L_0}$, producing at least $2N - O_s(\sqrt{N})$ nondegenerate strict local minima from $N$ equal charges.
- **Long-range regime ($0 < s \le 1$) with equilibrium-weighted charges:** For $0 < s < 2$, the continuous Riesz equilibrium measure $\mu_s(z)\,dA(z) \propto (1 - |z|^2)^{s/2 - 1}\,dA(z)$ has constant $s$-Riesz potential on the unit disc $B_1$ (via the conformal Möbius change of variables $z = (w + x)/(1 + xw)$ whose squared-modulus and distance identities are verified in `PlanarIsotropyAndSplitting.mobius_disc_identities`), hence identically zero macroscopic gradient inside $B_1$. Discretising $\mu_s$ onto the rescaled triangular lattice in $B_R$ with weights proportional to $(1 - |a_i|^2 / R^2)^{s/2 - 1}$ cancels the macroscopic far-field gradient up to $O_s(R^{-\delta})$ on $B_{(1 - \eta_R)R}$ with $\eta_R = O_s(R^{-\gamma})$ (contributing $O_s(\sqrt{N})$ excluded boundary triangles when matched with the local boundary buffer), leaving the local positive-definite $C_3$ lattice Hessian dominant at $2N - O_s(\sqrt{N})$ centroids.

Inverting $m = 2N - O_s(\sqrt{N})$ yields $n_s(m) \le m/2 + O_s(\sqrt{m})$ for every fixed $s > 0$, with equal charges whenever $s > 1$.

---

## 3. Centrally charged cross-polytopes in $\mathbb{R}^d$

Place unit charges at $\pm e_1, \dots, \pm e_d$ and a central charge $q \ge 0$ at $0 \in \mathbb{R}^d$.

### 3.1 Off-ray exclusion

At any equilibrium $p = (p_1, \dots, p_d) \ne 0$, setting $R = 1 + |p|^2$ and $C(p) = \sum_{j=1}^d (|p - e_j|^{-2b} + |p + e_j|^{-2b}) + q |p|^{-2b} > 0$, the equation $\partial_i V(p) = 0$ reads
$$p_i C(p) = (R - 2p_i)^{-b} - (R + 2p_i)^{-b}.$$
For every coordinate with $p_i \ne 0$, dividing by $p_i$ yields $\phi(|p_i|) = C(p)$ where
$$\phi(u) := \frac{(R - 2u)^{-b} - (R + 2u)^{-b}}{u} = \sum_{m=0}^\infty 2 \binom{b + 2m}{2m + 1} 2^{2m+1} R^{-b - 2m - 1} u^{2m}.$$
Every coefficient in the series is strictly positive for $b > 0$, so $\phi$ is strictly increasing on $(0, R/2)$ (and for all integer $b \ge 1$ this strict monotonicity is proved directly by cleared-denominator induction in `CrossPolytopeUniversal.off_ray_force_strict_mono`). Therefore all nonzero coordinates $|p_i|$ must be equal: every equilibrium lies on one of the $3^d - 1$ symmetric rays $(\pm x, \dots, \pm x, 0, \dots, 0)$ with support size $k \in \{1, \dots, d\}$.

### 3.2 Radial profile, equilibrium count $2(3^d - 1 - d)$, and Poincaré–Hopf balance

By signed permutation symmetry, consider $p = (x, \dots, x, 0, \dots, 0)$ ($k$ entries equal to $x > 0$) and set $t := k x > 0$, $D := k + t^2$, and $z := 2t / D \in (0, 1)$. Solving $\partial_1 V(p) = 0$ for the required central charge $q = q(t)$ yields
$$q(t) = t^{2b - 1}\left[ k\left( \frac{1 - t}{(D - 2t)^b} - \frac{1 + t}{(D + 2t)^b} \right) - \frac{2(d - k)t}{D^b} \right],$$
with exact derivative
$$q'(t) = \frac{k t^{2b - 2}}{D^b} f(z), \qquad f(z) = \frac{c - hz}{(1 - z)^{b+1}} - \frac{c + hz}{(1 + z)^{b+1}} - 2b(d - k)z,$$
where $c = 2b - 1$ and $h = b(k + 1) - 1$. Expanding $(1 \mp z)^{-(b+1)} = \sum_{m=0}^\infty (\pm 1)^m \binom{b+m}{m} z^m$ and applying `CrossPolytopeUniversal.radial_taylor_factor`,
$$f(z) = 2b(2b - d) z + \sum_{j=1}^\infty 2b \binom{b + 2j}{2j}\left(\frac{2b - 1}{2j + 1} - (k - 1)\right) z^{2j + 1}.$$
Notice the $z^1$ coefficient $2b(2b - d)$ is independent of $k$ (`central_threshold_independent_of_k`).

Now assume $s > d - 2$, i.e. $2b > d$:
- **Vertex rays ($k = 1$, $2d$ rays):** Every coefficient of $f(z)$ is strictly positive (`vertex_ray_all_positive`), so $q'(t) > 0$ on $(0, 1)$, $q(0^+) = 0$, and $q(1^-) = +\infty$. Every $q > 0$ gives **exact 1 equilibrium** on each vertex ray, with $q'(t) > 0$.
- **Multi-support rays ($2 \le k \le d$, $3^d - 1 - 2d$ rays):** Because $\frac{2b - 1}{2j + 1} - (k - 1)$ is strictly decreasing in $j$ (`taylor_coeff_strictly_decreasing`, `unimodal_at_most_one_sign_change`), the Taylor sequence of $f(z)$ starts positive ($2b(2b - d) > 0$) and changes sign at most once. By Descartes' rule of signs for convergent power series on $(0, 1)$, $f(z)$ has at most one root in $(0, 1)$. At the face barycentre $t = 1$, $q(1) = -2k(k + 3)^{-b} - 2(d - k)(k + 1)^{-b} < 0$ (`face_boundary_negative`), whereas $q(t) > 0$ for small $t > 0$. Thus $q(t)$ rises strictly from $0$ to a unique positive peak $q_{\max}(d, k, s) > 0$ and then decreases strictly through $0$ to $q(1) < 0$ (and stays negative for $t \ge 1$). Hence for every $0 < q < \min_{2 \le k \le d} q_{\max}(d, k, s)$, each multi-support ray carries **exact 2 equilibria**: an inner root with $q'(t) > 0$ and an outer root with $q'(t) < 0$.

Summing over all rays (`choose_two_pow_sum`, `multiSupportRays_eq`, `total_equilibria_closed_form`):
$$2d + 2 \sum_{k=2}^d 2^k \binom{d}{k} = 2d + 2(3^d - 1 - 2d) = 2(3^d - 1 - d).$$

### 3.3 Exact Hessian spectrum and $2^d$ minima

By $S_k \times S_{d - k}$ symmetry, the $d \times d$ Hessian $\nabla^2 V(p)$ at any support-$k$ equilibrium diagonalises into three eigenspaces:
1. **Radial** (span of $(1, \dots, 1, 0, \dots, 0)$, multiplicity $1$): $\lambda_r = 2(b - 1) k^b t^{1 - 2b} q'(t)$, sharing the sign of $q'(t)$.
2. **Active tangential** (orthogonal complement inside $\mathbb{R}^k$, multiplicity $k - 1$): with $h_0 = 1 + t^2/k$, $A = (1 - z)^{-b}$, $B = (1 + z)^{-b}$,
   $$\lambda_a = \frac{4(b - 1)}{h_0^{b+1} z}\left[ b z \left(\frac{A}{1 - z} + \frac{B}{1 + z}\right) - (A - B) \right] = \frac{4(b - 1)}{h_0^{b+1} z}\sum_{m=1}^\infty 4m \binom{b + 2m}{2m + 1} z^{2m+1} > 0$$
   (proved universally for integer $b \ge 1$ in `active_tangential_eigenvalue_pos`).
3. **Inactive tangential** ($\mathbb{R}^{d - k}$, multiplicity $d - k$):
   $$\lambda_i = \frac{4(b - 1)}{h_0^{b+1} z}\big( 2 b z - (A - B) \big) = -\frac{4(b - 1)}{h_0^{b+1} z}\sum_{m=1}^\infty 2 \binom{b + 2m}{2m + 1} z^{2m+1} < 0$$
   (proved universally for integer $b \ge 1$ in `inactive_tangential_eigenvalue_neg`).

Thus a support-$k$ equilibrium has Morse index $d - k$ when $q'(t) > 0$ and $d - k + 1$ when $q'(t) < 0$. It is a strict local minimum (index $0$) if and only if $k = d$ and $q'(t) > 0$: exactly the inner branch on the $2^d$ full-support rays, giving **$2^d$ nondegenerate local minima**. On every $k \ge 2$ ray, the inner and outer equilibria have opposite parity indices $(-1)^{d-k} + (-1)^{d-k+1} = 0$, leaving the exact Poincaré–Hopf signed count $(-1)^{d-1}\cdot 2d$ (`poincare_hopf_signed_count`), matching $\chi(\mathbb{R}^d \setminus \{2d + 1\text{ sites}\})$.

### 3.4 Universal interior-onset criterion $3k < d + 2$ ($q = 0$)

Without the central charge ($q = 0$), a support-$k$ equilibrium ($k \ge 2$) exists at $t \in (0, 1)$ precisely when $q(t) = 0$. Evaluate $f(z)$ at the central threshold $2b = d$ ($s = d - 2$), where the $z^1$ coefficient vanishes identically:
- **If $3k \ge d + 2$:** the $z^3$ coefficient has numerator $(d - 1) - 3(k - 1) = d + 2 - 3k \le 0$, and for every $2b \le d$ and every $j \ge 1$ (`central_onset_all_nonpositive`), all Taylor coefficients of $f(z)$ are $\le 0$ (and strictly $< 0$ for $j \ge 2$). Hence $f(z) < 0$ on $(0, 1)$, so $q(t) < 0$ throughout $(0, 1)$ whenever $s \le d - 2$. No interior equilibrium exists at or below $s = d - 2$; equilibria emerge only from the origin at $s = d - 2$.
- **If $3k < d + 2$:** at $2b = d$, the $z^1$ coefficient is $0$ while the $z^3$ coefficient is strictly positive (`interior_onset_criterion`), so $q(t) > 0$ for small $t > 0$ while $q(1) < 0$. Thus $q(t)$ already has an interior zero in $(0, 1)$ at $s = d - 2$, and by continuity an interior saddle-node fold occurs at a critical exponent strictly below $d - 2$.

Across $3 \le d \le 24$, the $297$ support classes $(d, k)$ partition into $22$ vertex classes ($k = 1$), $77$ interior-onset classes ($k \ge 2, 3k < d + 2$), and $198$ central-onset classes ($k \ge 2, 3k \ge d + 2$) (`onset_counts_d3_to_24`).

### 3.5 Rational octahedral witness ($d = 3, s = 2$)

Setting $d = k = 3$, $b = 2$ ($s = 2 > d - 2 = 1$), and $t = 1/4$ ($x = 1/12$) places the equilibrium at $(\pm 1/12, \pm 1/12, \pm 1/12)$. The squared distances to the 7 sites are $123/144$ (three nearest vertices), $171/144$ (three farthest vertices), and $3/144$ (origin), giving exact central charge $q = 1342/1820523$, radial Hessian eigenvalue $5860556800/472729139 > 0$, and doubly degenerate tangential eigenvalue $822083584/472729139 > 0$ (`OctahedralWells`).

---

## 4. Open questions

1. **Unrestricted planar minimum count:** Is $M_{2,s}(N) = 2N - 5$ sharp for small $N$ (in particular $N = 5, 6, 7$), or can non-symmetric planar configurations exceed $2N - 5$?
2. **Sharp asymptotic ratio:** Does $\lim_{N\to\infty} M_{2,s}(N)/N = 2$ hold for planar positive $s$-Riesz potentials, or can multiscale nested splitting beat slope $2$?
3. **Transcendence of cross-polytope interior onsets:** For the $77$ interior-onset classes with $3k < d + 2$ ($d \le 24$), are the fold exponents $s_{\text{onset}}(d, k) < d - 2$ transcendental, extending the regular-simplex transcendence theorem in [`riesz-tao-braid-transcendence`](../riesz-tao-braid-transcendence/)?
