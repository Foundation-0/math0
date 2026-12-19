# Theorems, proofs and the why-peel

Notation follows Moran and Cordella, [arXiv:2612.22234](https://arxiv.org/abs/2612.22234), Sections 2, 3 and 7, with one change. The paper writes $d=\alpha+1$, so the dimension of the affine span is called $m$ here.

Sites $a_1,\dots,a_N\in\mathbb R^n$ are distinct, $N\ge2$, and their affine span $\Pi$ has dimension $m\le N-1$. Put $k=N-1-m$. Charges $q_i>0$, exponent $\alpha>0$, $d=\alpha+1$, $r=1-1/d$, $c_i=q_i^{1/d}$. On the open simplex $\Delta^\circ\subset\mathbb R^N$,

```math
G(\lambda)=\sum_i c_i\lambda_i^{\,r},\qquad J(\lambda)=\sum_{i<j}\|a_i-a_j\|^2\lambda_i\lambda_j,\qquad F=\tfrac1r\log G-\log J .
```

Write $p_\lambda=\sum_i\lambda_ia_i$, $T_\Delta=\{v:\sum_iv_i=0\}$ and $K=\{v\in T_\Delta:\sum_iv_ia_i=0\}$, so $\dim K=k$. Let $P$ be the relative interior of the convex hull of the sites, with the sites themselves removed. For $x\in P$ the fiber $K_x=\{\lambda\in\Delta^\circ:p_\lambda=x\}$ is a nonempty open convex polytope of dimension $k$. The reduced quotient is

```math
\widetilde F(x)=\sup_{\lambda\in K_x}F(\lambda).
```

At an equilibrium $p$ the paper's $\Lambda(p)$, $R_i=\|p-a_i\|^2$, $\kappa$ and $S=\sum_i\lambda_i n_in_i^{\mathsf T}$ on $T\Pi$ are as in Lemma 2.1, and $\operatorname{In}=(n_+,n_-,n_0)$ counts eigenvalue signs.

## 0. What the paper states, and what was wrong

The paper is correct as written. Section 2 opens with the standing hypothesis

> Throughout, $a_1,\dots,a_N\in\mathbb R^n$ are affinely independent, $\Pi$ is their affine span, of dimension $N-1$, …

and Proposition 7.2 ("$p$ is a local minimum of $V_\alpha|_\Pi$ if and only if $\lambda$ is a local minimum of $F$ … No nondegeneracy is assumed") lives under it. Its "only if" half inverts $\Lambda$ near $p$ by the inverse function theorem, which needs $\dim\Pi=N-1$. The concluding remarks say themselves that for sources that are not affinely independent "minima of the potential no longer correspond to maxima of a function on a simplex."

The unqualified reading, that Proposition 7.2 survives without affine independence, was an error in our own working notes. Those notes also defined the reduction with an infimum over the fiber, which is the wrong sign. The published [Riesz simplex study](../riesz-simplex-open-questions/README.md) already used the supremum and already observed that full $F$ has saddles at the square's centre. Nothing in it relied on the unqualified statement.

Several parts of the paper hold without affine independence, by inspection of their proofs. These are Lemma 2.1, with "open simplex" read as positive barycentric combinations and (3) needing only that the vectors $p-a_i$ span $T\Pi$, together with Eqs. (2.4)–(2.6), Lemma 3.1, the raw Hessian (3.5), Lemma 7.1 with (7.1), and the "if" half of Proposition 7.2. Lemma 3.1 still gives a bijection, because $\lambda_i\propto q_iR_i^{-d}$ is forced by (3.3). What fails is the dimension count behind (3.6), hence (3.4) and the inertia clause of Lemma 3.2, and the "only if" half of Proposition 7.2.

## 1. Fiber concavity and the reduced quotient

**Theorem 1.** Let $x\in P$.

1. $F|_{K_x}$ has exactly one critical point $\lambda^*(x)$, its strict global maximum, with negative definite Hessian there. Hence $\lambda^*$ and $\widetilde F=F\circ\lambda^*$ are real-analytic on $P$.
2. If $\lambda$ is a critical point of $F$ on $\Delta^\circ$ then, for $v\in K$,

```math
d^2F(\lambda)[v,v]=-\frac1{dJ}\sum_i\frac{R_i}{\lambda_i}\bigl(v_i-\lambda_i\tau\bigr)^2,\qquad \tau=\frac{\sum_iv_iR_i}{J},
```

which is negative for $v\ne0$.

*Proof.* On $K_x$ the parallel-axis identity gives $J(\lambda)=\ell_x(\lambda):=\sum_i\lambda_i\|x-a_i\|^2$, a positive linear form. As $G$ is homogeneous of degree $r$,

```math
F(\lambda)=\tfrac1r\log G\bigl(\pi_x(\lambda)\bigr),\qquad \pi_x(\lambda)=\lambda/\ell_x(\lambda).
```

The map $\pi_x$ is a diffeomorphism of $K_x$ onto $\{\mu>0:\sum_i\mu_ia_i=(\sum_i\mu_i)x,\ \ell_x(\mu)=1\}$, a convex set, with inverse $\mu\mapsto\mu/\sum_i\mu_i$. The function $\log G$ is strictly concave on the positive orthant: $\operatorname{Hess}\log G\preceq\operatorname{Hess}G/G$, which is diagonal and negative. So $F\circ\pi_x^{-1}$ has at most one critical point, which is its strict maximum. The closure of $K_x$ is compact and $F$ extends continuously to it, since $G>0$ there and $\ell_x>0$ there ($\ell_x=0$ would need $x=a_i$). A maximum at a boundary point $\bar\lambda$ is impossible. For $\lambda^0\in K_x$ the derivative of $t\mapsto F(\bar\lambda+t(\lambda^0-\bar\lambda))$ tends to $+\infty$ as $t\downarrow0$, through the terms $c_i r(t\lambda^0_i)^{r-1}\lambda^0_i$ with $\bar\lambda_i=0$. At an interior critical point the Hessian transforms by congruence under $\pi_x$, so it is negative definite. The analytic implicit function theorem gives (1). For (2) put $w=0$ in (3.5) and expand $\sum_i\frac{R_i}{\lambda_i}(v_i-\lambda_i\tau)^2=\sum_i\frac{R_iv_i^2}{\lambda_i}-\tau^2J$. It vanishes only when $v=\tau\lambda$, and $\sum_iv_i=0$ then forces $v=0$. ∎

On the unit square with equal charges and $\lambda=(\tfrac14,\tfrac14,\tfrac14,\tfrac14)$ the direction $v=(1,-1,1,-1)$ lies in $K$, and $d^2F[v,v]=-16/d$, which is $-32/3$ for the Coulomb exponent. With $\kappa=4$, that is $q_i=R_i^{3/2}$, $\operatorname{Hess}V|_\Pi=2I$.

## 2. The Schur-complement inertia law

**Theorem 2.** Let $p$ be an equilibrium and $\lambda=\Lambda(p)$.

1. $\lambda=\lambda^*(p)$. The critical points of $V_\alpha|_\Pi$, of $\widetilde F$ on $P$ and of $F$ on $\Delta^\circ$ correspond bijectively under $p\leftrightarrow\Lambda(p)$.
2. For $v\in T_\Delta$ put $w=\sum_iv_ia_i$, $u=v-\tau\lambda$, $b_i=a_i-p$ and $u^*_i=(\lambda_i/R_i)\,b_i^{\mathsf T}S^{-1}w$. Then

```math
d^2F(\lambda)[v,v]=\frac1J\,w^{\mathsf T}\Bigl(2I-\frac1d S^{-1}\Bigr)w\;-\;\frac1{dJ}\sum_i\frac{R_i}{\lambda_i}\bigl(u_i-u_i^*\bigr)^2 .
```

3. $\operatorname{Hess}\widetilde F(p)=\frac1J\bigl(2I-\frac1dS^{-1}\bigr)=\max\{d^2F(\lambda)[v,v]:v\in T_\Delta,\ \sum_iv_ia_i=w\}$ as quadratic forms in $w$.
4. $\operatorname{In}\operatorname{Hess}\widetilde F(p)=\operatorname{In}\operatorname{Hess}V_\alpha|_\Pi(p)=(n_+,n_-,n_0)$, and

```math
\operatorname{In}\bigl(d^2F(\lambda)|_{T_\Delta}\bigr)=(n_+,\ n_-+k,\ n_0).
```

5. With $V=\kappa J$ at $p$,

```math
\tfrac1\alpha\operatorname{Hess}\log V_\alpha|_\Pi(p)-\operatorname{Hess}\widetilde F(p)=\frac1{dJ}\,S^{-1}(2dS-I)^2\succeq0,
```

whose kernel is the kernel of $\operatorname{Hess}V_\alpha|_\Pi(p)$.

*Proof.* (1) $\lambda$ is critical for $F$, in particular on $K_p$, so it is $\lambda^*(p)$ by Theorem 1. Since $\lambda^*(x)$ is stationary along the fiber, $d\widetilde F(x)=0$ exactly when $\lambda^*(x)$ is critical for $F$ on $\Delta^\circ$. Lemma 3.1 identifies those points with equilibria.

(2) The map $v\mapsto u$ is a bijection from $T_\Delta$ onto $\{u:\sum_iR_iu_i=0\}$, with inverse $u\mapsto u-\lambda\sum_iu_i$, and $\sum_iu_ib_i=w$. The bracket in (3.5) equals $\sum_i(R_i/\lambda_i)u_i^2$. Now $u^*$ satisfies $\sum_iu^*_ib_i=SS^{-1}w=w$ and $\sum_iR_iu^*_i=0$, because $\sum_i\lambda_ib_i=0$. The cross term $\sum_i(R_i/\lambda_i)u^*_i(u_i-u^*_i)=w^{\mathsf T}S^{-1}\sum_i b_i(u_i-u^*_i)$ vanishes. Pythagoras gives $\sum_i(R_i/\lambda_i)u_i^2=w^{\mathsf T}S^{-1}w+\sum_i(R_i/\lambda_i)(u_i-u_i^*)^2$, and $1-r=1/d$ finishes. This is the Gauss–Markov identity $\min\{u^{\mathsf T}Wu:Bu=w\}=w^{\mathsf T}(BW^{-1}B^{\mathsf T})^{-1}w$ with $W=\operatorname{diag}(R_i/\lambda_i)$ and $BW^{-1}B^{\mathsf T}=S$.

(3) Along $x(t)=p+tw$, any smooth lift $\lambda(t)\in K_{x(t)}$ with $\lambda(0)=\lambda$ gives $\widetilde F(x(t))\ge F(\lambda(t))$, with equality at $t=0$. As $dF(\lambda)$ vanishes on $T_\Delta\ni\lambda''(0)$, comparing second derivatives gives $d^2\widetilde F[w,w]\ge d^2F[\lambda'(0),\lambda'(0)]$. The lift $\lambda^*(x(t))$ gives equality. By (2) the maximum over $v$ is attained at the lift of $u^*$.

(4) The $K$-block of $d^2F$ is negative definite by Theorem 1. Haynsworth additivity $\operatorname{In}(M)=\operatorname{In}(M_{KK})+\operatorname{In}(M/M_{KK})$ applies, and the Schur complement is the maximum in (3), a form on $T_\Delta/K\cong T\Pi$. The congruence $2dS-I=d\,S^{1/2}(2I-d^{-1}S^{-1})S^{1/2}$ and (2.3), whose proof does not use independence, finish.

(5) At $p$, $V=\sum_iq_iR_i^{-\alpha}=\kappa\sum_i\lambda_iR_i=\kappa J$ and $dV=0$, so $\frac1\alpha\operatorname{Hess}\log V=\frac2J(2dS-I)$. Subtract and factor: $\frac1J\bigl(4dS-4I+d^{-1}S^{-1}\bigr)=\frac1{dJ}S^{-1}(2dS-I)^2$. ∎

The identity in (5) also holds on a simplex, where $\widetilde F$ is $F$ in barycentric coordinates, so it sharpens Lemma 3.2 there too. The two Hessians are congruent and also ordered, with an explicit gap that vanishes exactly on the degenerate directions.

$\widetilde F$ is not a monotone function of $V_\alpha$. For $\mu\in K_x$ Lemma 7.1 gives $F(\mu)=\log\Phi(x,\mu)$, so

```math
\widetilde F(x)=\max_{\mu\in K_x}\log\Phi(x,\mu)\ \le\ \max_{\mu\in\Delta^\circ}\log\Phi(x,\mu)=\tfrac1\alpha\log V_\alpha(x).
```

The unrestricted maximiser $\Lambda(x)$ lies in $K_x$ exactly when $E(x,q)=0$, so the inequality is strict off equilibria. The reduced quotient is the fiber-restricted Hölder envelope. It touches $\alpha^{-1}\log V_\alpha$ from below exactly at the critical points.

## 3. The corrected Proposition 7.2

**Theorem 3.** Let $p$ be an equilibrium and $\lambda=\Lambda(p)$. No nondegeneracy is assumed.

1. $p$ is a local minimum of $V_\alpha|_\Pi$ if and only if $p$ is a local minimum of $\widetilde F$. Strictness corresponds.
2. If $k\ge1$ then $\lambda$ is never a local minimum of $F$ on $\Delta^\circ$. It is a strict local maximum along $\lambda+K$, and $d^2F(\lambda)$ has at least $k$ negative eigenvalues, exactly $n_-+k$.
3. The unqualified equivalence "$p$ is a local minimum of $V_\alpha|_\Pi$ iff $\lambda$ is a local minimum of $F$" holds for a configuration exactly when $k=0$ or $V_\alpha|_\Pi$ has no local minimum. For every $m\ge1$, $N\ge m+2$ and $\alpha>(m-2)/2$ some positive charges make it fail. For $\alpha\le(m-2)/2$ it holds vacuously.

*Proof.* (1) By (7.1) applied at $\lambda^*(x)$, $\widetilde F\le\alpha^{-1}\log V_\alpha$ on $P$, with equality at $p$. If $\widetilde F\ge\widetilde F(p)$ near $p$, then $\alpha^{-1}\log V_\alpha(x)\ge\widetilde F(x)\ge\widetilde F(p)=\alpha^{-1}\log V_\alpha(p)$.

For the converse let $\Theta(y)=p_{\Lambda(y)}$. Since $y-\Theta(y)=\sum_i\Lambda_i(y)(y-a_i)=E(y,q)/W(y)$ with $W=\sum_jq_jR_j^{-d}$, and $W(p)=\kappa$, $D_pE=\kappa(I-2dS)$,

```math
D\Theta(p)=I-\kappa^{-1}D_pE(p)=2dS ,
```

which is invertible on $T\Pi$. So $\Theta$ is a local diffeomorphism of $\Pi$ fixing $p$. For $x$ near $p$ take $y=\Theta^{-1}(x)$. Then $\Lambda(y)\in K_x$, and the first inequality of (7.1) gives $\widetilde F(x)\ge F(\Lambda(y))\ge\alpha^{-1}\log V_\alpha(y)\ge\alpha^{-1}\log V_\alpha(p)=\widetilde F(p)$. Since $x\ne p$ forces $y\ne p$, strictness passes in both directions. On a simplex each fiber is a single point, and inverting $\Theta$ is the paper's inversion of $\Lambda$ read through barycentric coordinates.

(2) This is Theorem 1(2) with Theorem 2(4).

(3) For $k\ge1$ the right-hand side is never true, by (2). So the equivalence holds iff the left-hand side is never true. For $\alpha\le(m-2)/2$, $\operatorname{tr}(2dS-I)=2d-m\le0$. When this is negative no Hessian at a critical point is positive semidefinite. When it is zero, $V_\alpha|_\Pi$ is harmonic off the sites and has no local minimum. For $\alpha>(m-2)/2$ take a regular simplex in $\mathbb R^m$ with centroid $p$, where $S_0=I/m$ and $2dS_0-I=(2d/m-1)I\succ0$. Add $k$ further distinct sites $a_j$ anywhere in $\mathbb R^m\setminus\{p\}$ with weight $\varepsilon$ each, and put $b_j=a_j-p$. Give the simplex vertices the weights $(1-k\varepsilon)w_i$, where $w$ are the barycentric coordinates of $x_\varepsilon=p-\varepsilon\sum_jb_j/(1-k\varepsilon)$ (equivalently of $(p-\varepsilon\sum_ja_j)/(1-k\varepsilon)$). The total weight is then 1 and its barycentre is $(1-k\varepsilon)x_\varepsilon+\varepsilon\sum_ja_j=p$ for every $p$. Since $x_\varepsilon\to p$, which is interior to the simplex, all weights are positive for small $\varepsilon>0$ and $2dS-I\succ0$ by continuity. With $q_i=\lambda_iR_i^d$, $p$ is a nondegenerate minimum of $V_\alpha|_\Pi$ and $\lambda$ a saddle of $F$. ∎

## 4. What the verifier checks

[`verify_reduced_quotient.py`](verify_reduced_quotient.py) uses the standard library and `fractions` only, and writes [`REDUCED_QUOTIENT_CERT.json`](REDUCED_QUOTIENT_CERT.json). At each equilibrium it takes $q_i=\lambda_iR_i^d$ ($\kappa=1$). It builds the full $N\times N$ Hessian of $F$ from $G$, $J$ and their derivatives and checks stationarity of $F$ and $V$. It computes $K$ by exact row reduction and forms the Schur complement. It then checks Theorem 1(2), Theorem 2(2)–(5) and $D\Theta=2dS$ as rational identities, the split in Theorem 2(2) on every basis vector of $T_\Delta$ and every pairwise sum.

Inertia is computed by symmetric elimination with $2\times2$ pivots and, independently, by Descartes' rule on the characteristic polynomial, which is exact for real-rooted polynomials. The two must agree.

| Section | Content |
|---|---|
| `square` | $-32/3$ against $2I$; $-16/d$, inertia $(2,1,0)$ against $(2,0,0)$ for seven exponents |
| `sweep` | 2,164 equilibria on rational grids: triangle (control, $k=0$), square, scalene quadrilateral, pentagon, hexagon, triangle with an interior site, centrally symmetric hexagon and octagon, $m=1$ with $N=3,4$, $m=3$ with $N=5,6$; $\alpha\in\{1/2,1,2,3\}$ |
| `degenerate` | Coulomb equilibrium on the quadrilateral $(0,0),(5,0),(4,3),(1,4)$ at $\lambda=(1/3,1/12,1/3,1/4)$ with $\operatorname{In}V=(1,0,1)$, $\operatorname{In}d^2F=(1,1,1)$; a rhombus at $\alpha=1$ |
| `vanishing_charge` | fourth weight $\varepsilon\to0$ at a fixed point: $\operatorname{Hess}\widetilde F$ converges to the triangle's at rate $O(\varepsilon)$, while $\varepsilon\,d^2F\vert_K\to-R_4/(dJ)$ |
| `minimal_family` | $V$-minima with $F$-index exactly $k$ for $m=1,2,3$ and $N$ up to 8; the five-site space configuration at $\alpha=1/2$ (harmonic), $\alpha=1$ (inertia $(2,1,0)$) and $\alpha=1/4$ (local maximum of $V$ and of $F$) |
| `mutations_rejected` | six wrong claims rejected, including the unqualified equivalence, the infimum convention, a missing $1/d$, $\widetilde F=\alpha^{-1}\log V$ and a shift of $N-m$ |
| `float_envelope` | $\widetilde F$ by direct fiber maximisation: finite-difference Hessian equals the Schur formula, contact with $\alpha^{-1}\log V$ at $p$, strict gap nearby; booleans only |

All 116,935 checks pass. The certificate is byte-identical under `-I -B`, `-I -O -B` and `-I -B -W error`. Source mutations that drop the $1/d$, flip the fiber sign, remove the shift $k$, change the gap factor, halve $D\Theta$ or alter $-32/3$ each make the verifier fail.

## 5. Why-peel

| Level | Question | Answer |
|---|---|---|
| 0 | What is observed? | On the square, $d^2F=-32/3$ along $K$ while $\operatorname{Hess}V_\alpha\vert_\Pi=2I$. A strict minimum of the potential sits at a saddle of the quotient. |
| 1 | Why the saddle? | Along a fiber $J$ is affine and $G$ strictly concave, so $F$ is projectively strictly concave there. Every critical point carries $k$ negative fiber directions. |
| 2 | Why does a reduction repair it? | The negative-definite fiber block can be eliminated. The maximum over the fiber is the Schur complement, and by Gauss–Markov it is exactly the paper's form $(1/J)(2I-S^{-1}/d)$. |
| 3 | Why the same inertia as $V$? | Haynsworth additivity, then Sylvester's law through $2dS-I=d\,S^{1/2}(2I-S^{-1}/d)S^{1/2}$. |
| 4 | Why do minima match without nondegeneracy? | Two envelopes of the same Hölder pairing $\Phi$. $\widetilde F$ is the fiber-restricted maximum and $\alpha^{-1}\log V_\alpha$ the unrestricted one, and they touch at equilibria. The map $\Theta$ has differential $2dS$, which is invertible whatever the rank of the sites. |
| 5 | Bedrock | Strict concavity of power sums, the second-order envelope theorem, Haynsworth's inertia additivity and the Gauss–Markov minimum-norm identity. All are textbook facts; nothing below them is specific to charges. |

## 6. Neighbouring directions

**Dimension.** The shift is $k=N-1-m$ in every dimension. The sweep covers $m=1$ (shifts 1, 2), $m=2$ (shifts 1, 2, 3, 5) and $m=3$ (shifts 1, 2). On a line $2dS-I=2d-1>0$, so every equilibrium is a minimum on the line and a saddle of $F$ of index $N-2$.

**Duality.** $\alpha^{-1}\log V_\alpha$ and $\widetilde F$ are the maxima of $\log\Phi(x,\cdot)$ over $\Delta^\circ$ and over $K_x$. Their Hessian gap $\frac1{dJ}S^{-1}(2dS-I)^2$ is the price of the fiber constraint at second order.

**Vanishing charge.** As a site's weight $\lambda_i$ tends to zero, the fiber curvature along the direction with $v_i=1$ diverges like $-R_i/(dJ\lambda_i)$, while $\operatorname{Hess}\widetilde F$ stays continuous and tends to the smaller configuration's. The full inertia of $F$ jumps by the lost fiber directions, and the reduced one does not move.

**Other Schur complements.** $-d^2F$ is positive definite on $K$, so $-\operatorname{Hess}\widetilde F$ is the same elimination as a Dirichlet-to-Neumann map $L_{BB}-L_{BI}L_{II}^{-1}L_{IB}$ with the fiber as interior nodes. The Gauss–Markov step reads $S^{-1}$ as an effective resistance for conductances $\lambda_i/R_i$ along the vectors $a_i-p$. Only the linear algebra transfers. No physical claim is made.

**Minimal failures.** $N=m+2$ suffices in each dimension: three points on a line, the square, and five sites in $\mathbb R^3$. The certified five-site instance has $S=\operatorname{diag}(5/13,5/13,3/13)$, a minimum exactly for $\alpha>7/6$, checked at $\alpha=2,3$. Theorem 3(3) covers every $\alpha>1/2$.

## 7. Scope

Proved here: Theorems 1–3 for all $N\ge2$, all $m$ and all $\alpha>0$. The checks are exact rational instances of these identities, not a substitute for the proofs.

Not addressed: whether four sites in convex position can give $\widetilde F$ more than the two local minima already known, and whether local minima of $V_\alpha|_\Pi$ are always nondegenerate when $k\ge1$. Proposition 7.3 works along chords in $\lambda$, and Theorem 3(1) does not transfer it to $\widetilde F$.
