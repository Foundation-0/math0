# Report: derivations behind the prime-mirror Cayley backbone

This report collects the mathematics behind the six theorems in `lean/`, the exact checks in `scripts/`, and the structural limits they expose. The motivating picture comes from Viktor Arvidsson's November 2026 abstract and plain-language guide. We had only those two documents, so the analysis below concerns the operators they name, not the arguments of the full manuscript.

## 1. The delay and its modulus

For a real $p > 1$ put $z_p(s) = p^{-(s - 1/2)} = p^{1/2 - s}$. Then

$$\lvert z_p(s)\rvert = p^{1/2 - \sigma}, \qquad s = \sigma + it.$$

This is below 1, equal to 1 or above 1 exactly as $\sigma$ is above, on or below $1/2$. On the line, $t \mapsto \mathrm{diag}(p^{-it})$ is a Kronecker flow on the torus. Off it, the delay is a strict contraction or a strict expansion. The rest of this report is about what survives when this fact is pushed through a Cayley transform, and about what it cannot reach.

## 2. Theorems 1 and 2: area law and totient seam

The cancellation $(1 - r_0/r)\,r = r - r_0$ holds away from $r = 0$. A single point is Lebesgue-null, so

$$\int_{r_0}^{R} 2\pi\Big(1 - \frac{r_0}{r}\Big) r\,dr = \int_{r_0}^{R} 2\pi(r - r_0)\,dr = \pi(R - r_0)^2$$

for all real $r_0, R$. This includes intervals through the origin, where the left integrand is undefined at one point (`T1_area_law`).

The seam is multiplicativity. $\varphi(n)/n = \prod_{p \mid n}(1 - 1/p)$ comes straight from Euler's product. Möbius inversion of $\sum_{d \mid n}\varphi(d) = n$ gives $\sum_{d \mid n}\mu(d)/d = \varphi(n)/n$ (`T2_totient_seam_moebius`). Both identities hold verbatim for Beurling integers, because neither uses addition of integers.

## 3. Theorem 3: the Julia cell

$J(r) = \begin{pmatrix} -r & \sqrt{1 - r^2} \\ \sqrt{1 - r^2} & r \end{pmatrix}$ is symmetric with $J^2 = I$ for $r^2 \le 1$. Loading port 2 with the delay $z$ gives the Redheffer product

$$J_{11} + J_{12}\,z\,(1 - J_{22}z)^{-1} J_{21} = \frac{z - r}{1 - rz} =: S(r, z),$$

and expanding $\lvert 1 - rz\rvert^2 - \lvert z - r\rvert^2$ gives the norm defect

$$1 - \lvert S\rvert^2 = \frac{(1 - r^2)(1 - \lvert z\rvert^2)}{\lvert 1 - rz\rvert^2}.$$

Take $r = p^{-1/2}$ and $z = z_p(s)$. Then $rz = p^{-s}$ is the Euler pivot, and $1 - r^2 p^{-s} = 1 - p^{-s-1}$ is the adjacent factor. The defect has the sign of $1 - p^{1 - 2\sigma}$, which is the sign of $\sigma - 1/2$, whenever $1 - p^{-s} \ne 0$; that holds automatically off $\operatorname{Re} s = 0$ (`T3c_sign_gap`, `pivot_ne_zero_of_re_ne_zero`).

The same cell is a scalar passive network. With admittance $Y = \kappa(1 - z)/(1 + z)$, $\kappa = (1 + r)/(1 - r)$, one has $S = (1 - Y)/(1 + Y)$ and $1 - \lvert S\rvert^2 = 4\operatorname{Re} Y / \lvert 1 + Y\rvert^2$. Passivity $\operatorname{Re} Y \ge 0$ holds exactly when $\lvert z\rvert \le 1$. This is the scalar case of $I - S^\dagger S = 2(I + Y^\dagger)^{-1}(Y + Y^\dagger)(I + Y)^{-1}$, and the oracle checks it on a $\mathbb{Q} \times \mathbb{Q}[i]$ grid.

## 4. Theorem 4: confinement, and what it assumes

Let $W$ be a linear isometry of $\ell^2(\text{primes})$. Suppose $\eta \ne 0$, $\zeta := Z(\rho)\eta \in \ell^2$ and $\eta = W\zeta$. Then $\lVert\eta\rVert^2 = \lVert Z(\rho)\eta\rVert^2$. With $\delta = \operatorname{Re}\rho - 1/2$ and $w_p = \log p > 0$, this reads $\sum_p (1 - e^{-2\delta w_p})\lvert\eta_p\rvert^2 = 0$. Every term has the sign of $\delta$, and at least one is nonzero, so $\delta = 0$. The rescaled form $\sum_p \tanh(\delta w_p)\,\lvert\hat\eta_p\rvert^2 = 0$, with $\hat\eta_p = \sqrt{(1 + e^{-2\delta w_p})/2}\;\eta_p$, is an exact rewriting of the same sum (`T4a_contact_normal_form`).

The theorem is correct and not vacuous: `T4_hypotheses_satisfiable` exhibits $W = \mathrm{id}$, $\rho = 1/2$, $\eta = e_2$. All of its strength, though, sits in the hypothesis that a zero of $\zeta$ produces such an $\eta$. The oracle's controls show that both side conditions are needed. Without the isometry, $W = 2I$ with $\lvert z\rvert = 1/2$ has fixed vectors. With weights of mixed sign, the balance $x + 4/x = 5$ has the root $x = e^{-2\delta} = 4$, so $\delta \ne 0$.

## 5. Theorem 5a: antiperiodic-vacuum taming

In any ring, if $I + Z$ is a unit then

$$(I - VZ)(I + Z)^{-1} = \big((I + Z) - (V + I)Z\big)(I + Z)^{-1} = I - (V + I)\,Z(I + Z)^{-1}.$$

At the antiperiodic vacuum $V = -I$ the right side is exactly $I$. For diagonal $Z(s)$, the entries of $Z(I + Z)^{-1}$ are

$$\frac{z}{1 + z} = \frac{1}{2}\Big(1 - \frac{1 - z}{1 + z}\Big) = \frac{1}{2}\Big(1 - \tanh\big(\tfrac{s - 1/2}{2}\log p\big)\Big),$$

so the tamed load stays bounded on both open half-planes, away from the points of the line where $p^{-it} = -1$. If $V + I$ is trace class, $\det\big(I - (V + I)Z(I + Z)^{-1}\big)$ is therefore a genuine Fredholm determinant on $\operatorname{Re} s \ne 1/2$. That infinite-dimensional statement is not formalised here; the finite-dimensional identity is (`T5a_cayley_taming_ring`, `T5a_cayley_taming`, `T5a_vacuum`, `T5a_scalar_half_tanh`).

## 6. Theorem 5b: constant-phase reflection

Let $V$ be unitary, $Z = \mathrm{diag}(z_k)$ with every $z_k \ne 0$, and $W = \mathrm{diag}(1/\bar z_k)$. Write $\bar Z = \mathrm{diag}(\bar z_k)$, so $\bar Z W = I$ and $VV^* = I$. Then

$$I - VW = (-V)(I - V^*\bar Z)W, \qquad I + W = (I + \bar Z)W.$$

Also $I - V^*\bar Z = (I - ZV)^*$, and $\det(I - ZV) = \det(I - VZ)$ by Sylvester's identity. Hence

$$D_V(W) = \frac{\det(-V)\,\overline{\det(I - VZ)}\,\det W}{\overline{\det(I + Z)}\,\det W} = \det(-V)\,\overline{D_V(Z)}.$$

For $z_k(s) = p_k^{-(s - 1/2)}$ with real $p_k > 0$, conjugation commutes with the positive real base, so $z_k(1 - \bar s) = 1/\overline{z_k(s)}$. This gives the reflection law $D_V(1 - \bar s) = \det(-V)\,\overline{D_V(s)}$. The phase has modulus 1 because $\overline{\det V}\det V = \det(V^*V) = 1$.

Nonvanishing off the line is the kernel argument of §4 in finite dimensions. If $(I - VZ)v = 0$ with $v \ne 0$, then $\sum\lvert v_k\rvert^2 = \sum\lvert z_k\rvert^2\lvert v_k\rvert^2$. This fails when every $\lvert z_k\rvert < 1$ ($\sigma > 1/2$) and when every $\lvert z_k\rvert > 1$ ($\sigma < 1/2$). And $\det(I + Z) \ne 0$ because no $\lvert z_k\rvert = 1$. Both hypotheses are sharp. With mixed moduli, $V = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and $Z = \mathrm{diag}(2, 1/2)$ give $\det(I - VZ) = 0$. On the line, $V = I$ and $z = 1$ give zero as well.

## 7. Theorem 6: the helicoid limit

For $r > 0$, $(\sqrt{r^2 + a^2} - r)(\sqrt{r^2 + a^2} + r) = a^2$. Since $\sqrt{r^2 + a^2} + r \ge 2r$, it follows that $0 \le \sqrt{r^2 + a^2} - r \le a^2/(2r)$. Continuity then gives $\sqrt{r^2 + a^2} \to r$, and the warped line element $\sqrt{r^2 + a^2}\,d\theta$ tends to $r\,d\theta$ as $a \to 0^+$, at the explicit rate $a^2\lvert d\theta\rvert/(2r)$.

## 8. What the backbone cannot reach

**The pole at $s = 1$.** $b^*(s) = \zeta(s)/\zeta(s + 1) = \sum_n \varphi(n)\,n^{-s-1}$ converges absolutely only for $\operatorname{Re} s > 1$. Its simple pole at $s = 1$ has residue $1/\zeta(2) = 6/\pi^2$. Truncation cannot see that pole. $b_P(s) = \prod_{p \le P}(1 - p^{-s-1})/(1 - p^{-s})$ is finite at $s = 1$, where it equals $\prod_{p \le P}(1 + 1/p)$; it diverges only as $P \to \infty$. The oracle computes it exactly: it first exceeds 2, 3, 4, 5, 6 and 7 at $P = 5, 13, 31, 89, 239$ and $617$. Every finite $D_V(1)$ is finite and nonzero; the oracle bounds $\det(I - VZ(1))$ away from 0 using rational brackets for $p^{-1/2}$.

The zeros and poles of each finite $b_P$ sit on single lines. Zeros need $\lvert p^{-s-1}\rvert = 1$, that is $\operatorname{Re} s = -1$; poles need $\operatorname{Re} s = 0$. No finite stage has anything on $\operatorname{Re} s = 1/2$, so the zeros of $\zeta$ in the strip exist only in the limit. In $\ell^2$, $Z(s)$ is trace class only for $\operatorname{Re} s > 3/2$, so determinant identities in the strip need regularisation. Any limiting kernel state must stay nonzero and lie in $\ell^2$ together with $Z(\rho)\eta$.

**The archimedean factor.** By §6, $\lvert D_V(1 - \bar s)\rvert = \lvert D_V(s)\rvert$. For $\zeta$, $\zeta(1 - \bar s) = \overline{\zeta(1 - s)} = \overline{\chi(1 - s)\,\zeta(s)}$, and $\lvert\chi(1 - s)\rvert$ grows like $(\lvert t\rvert/2\pi)^{\sigma - 1/2}$. If $\zeta = E\,D_V$ on a reflection-symmetric region, $E$ has to carry that growth.

**Beurling primes.** `T5b_prime_mirror` takes arbitrary reals $p_k > 1$, so integers never enter Theorem 5. Informally, Theorems 3 and 4 should hold for any real $q > 1$ with $\log q > 0$, since their arguments appear to use only $\lvert q^{1/2 - s}\rvert = q^{1/2 - \operatorname{Re} s}$; this extension is not formalised or checked in Lean, because `T3c_sign_gap` takes a natural number $p \ge 2$ and `T4_isometric_fixed_point_confinement` is stated on $\ell^2$ of the natural primes. Generalised prime systems with zeros off the line exist (Diamond, Montgomery and Vorhauer, *Math. Ann.* 2006). A proof built on this backbone therefore has to use additive structure of $\mathbb{Z}$ at a step that is not in it, such as Poisson summation, the functional equation, or the integer lattice in some essential way.

**Circularity.** With $\rho_0 = \sigma_0 + it_0$ and $s = \sigma + it$,

$$\lvert s - \rho_0\rvert^2 - \lvert s - (1 - \bar\rho_0)\rvert^2 = (\sigma - \sigma_0)^2 - (\sigma - 1 + \sigma_0)^2 = (1 - 2\sigma_0)(2\sigma - 1).$$

So the mirror factor $B$ of the README is unimodular on the line. For $\sigma_0 > 1/2$ it contracts on the right and expands on the left: the same sign law as the Julia defect. On $\operatorname{Re} s \ge 1$, $\lvert s - \rho_0\rvert \ge 1 - \sigma_0 > 0$ and $\lvert s - (1 - \bar\rho_0)\rvert \ge \sigma_0 > 0$, so $B$ is zero-free and pole-free there. Replacing $b^*$ by $B\,b^*$ changes no modulus on the line and nothing structural on the anchor half-plane. A planted off-line zero is invisible to any check of $E = \Delta_{\mathrm{phys}}/b^*$ made only there.

## 9. Verification record

| Check | Result |
|---|---|
| `lake build` (Mathlib `v4.33.1`) | pass, no warnings |
| Unfinished proofs / added axioms | 0 / 0 |
| `#print axioms`, 48 theorems | `propext`, `Classical.choice`, `Quot.sound` only (`T5a_cayley_taming_ring` uses `propext` alone) |
| `leanchecker --fresh` on both modules | exit 0 |
| `oracle_verify.py` | 7,999 exact checks, 0 failures, 23/23 negative controls, 3/3 positive checks |
| `blaschke_diagnostic.py` | 12,400 exact checks, 0 failures, 2/2 negative controls, 5/5 positive checks |
| Interpreter parity (`-I -B`, `-I -O -B`, `-I -B -W error`) | byte-identical output, 3/3 |
| Floats or `assert` statements in either script | 0 |
