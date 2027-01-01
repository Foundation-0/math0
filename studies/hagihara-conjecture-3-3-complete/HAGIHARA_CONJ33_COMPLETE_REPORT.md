# Hagihara's Conjecture 3.3 (arXiv:2611.10920v2): a complete proof of the necessity direction

**Status.** Conjecture 3.3 of F. Hagihara, *Positivity Proofs for Third-Order Holonomic Sequences via Differences Scaled by Rational Functions*
(arXiv:2611.10920v2) is proved here in all cases. Theorem 3.1 (II) of that paper already gives the
sufficiency direction. This report proves the remaining necessity direction, for all real
rational $P,Q\in\mathbb R(x)$ under the paper's hypothesis, in every sub-case (II-1), (II-2), (II-3)
and at every failure order. In fact it proves something stronger: if condition (II) fails, then all
ultimately positive solutions lie on one line of the 3-dimensional solution space.

**Novelty tag.** `N1_provisional`. The result is new relative to arXiv:2611.10920v2,
whose author states that the technique "fails to prove the necessity in cases (II-2) and (II-3)",
and whose Theorem 3.4 covers only part of (II-1). The proof below and the two verifiers have
undergone an independent review that shared no code with them. The tag stays provisional until
a full prior-art search completes. In
particular, the discrete Levinson / Benzaid–Lutz asymptotic theory may already imply the analytic
core (§3) in some form (see §10).

**What is machine-checked and what is proved by hand.**
- The two programs check the algebraic claims specified in `CLAIMS_SPEC.md` and the 16 supplied
  rational witnesses using exact arithmetic. See §11 for the respective coverage.
  The explanatory estimates and the passage from the identities to the theorem require proof by hand.
- The analytic estimates (§3–§8) are complete, self-contained hand proofs written out below. They
  are not machine-formalised (no Lean).

---------------------------------------------------------------------------------------------------

## 1. The statements being settled (from arXiv:2611.10920v2)

**Recurrence (normalised form (5)).**
$$f(n+3)=f(n+2)+P(n)\,f(n+1)+Q(n)\,f(n),\qquad P,Q\in\mathbb R(x),$$
with no poles of $P,Q$ on $\mathbb N=\{0,1,2,\dots\}$ and $0\notin Q(\mathbb N)$. The solutions form
a 3-dimensional real vector space, parametrised by $(f(0),f(1),f(2))\in\mathbb R^3$.

**Orders (§2.1 of the paper).** $P\ge Q$ means $P(x)\ge Q(x)$ for all sufficiently large $x$.
For $d\in\mathbb N$: $P\succeq_d Q$ iff $P(x)>Q(x)-Mx^{-d}$ (eventually) for some $M>0$, and
$\preceq_d$ is defined similarly. $P\succ_d Q$ iff for every $M\in\mathbb R$, $P(x)>Q(x)+Mx^{-d}$
(eventually); $\prec_d$ is defined similarly.

For rational functions these orders reduce to leading terms at $x=\infty$. If $F\in\mathbb R(x)$
is not identically zero, write $F=c\,x^{e}+(\text{lower})$ with $c\ne0$, its *leading term*. Then:
- $F\succeq_d 0$ iff $F\equiv0$, or $c>0$, or $e\le -d$;
- $F\prec_d 0$ iff $F\not\equiv0$, $c<0$ and $e>-d$.

**Ultimate positivity and robustness (Definition 1.1, Theorem 1.2).** $f$ is *ultimately positive*
if $f(n)>0$ for all sufficiently large $n$. Following Theorem 1.2 of the paper, *robustly* means
"the ultimate positivity of $f$ is preserved under small perturbations of the initial values".
Equivalently, the initial vector of $f$ is an interior point of the set of initial vectors of
ultimately positive solutions. (In Lemma 5.6 the paper phrases the same notion as
robustness under perturbation of the coefficients of a linear combination of basis solutions.)

**Theorem 3.1 (Hagihara; sufficiency).** Let $P,Q\in\mathbb R(x)$ with $0\notin Q(\mathbb N)$. If (I)
or (II) holds, then (5) admits a robustly ultimately positive solution.
- (I) $1\le\lim_{x\to\infty}P(x)\le\infty$ and $Q\ge -P$.
- (II) $-\tfrac13-\tfrac1{9x^2}\preceq_3P(x)\prec_2 1-\tfrac2x$ and $Q(x)\succeq_d R_P(x)$, where,
  writing $P=p_0+p_1/x+p_2/x^2+p_3/x^3+O(x^{-4})$:
  - **(II-1)** If $-\tfrac13<p_0$: let $s=\sqrt{1+3p_0}$, $a=\frac{1+s}{3}$ and
    $b=p_2a+\frac{(a+p_0+p_1)^2}{4\sqrt{1+3p_0}}$. Then
    $R_P=a^3-a^2-p_0a-\frac{p_1a}{x}-\frac{b}{x^2}$ and $d=3$.
  - **(II-2)** If $p_0=-\tfrac13$ and $p_1>0$: $R_P=\frac1{27}-\frac{p_1}{3x}$ and $d=2$.
  - **(II-3)** If $(p_0,p_1)=(-\tfrac13,0)$: $R_P=\frac1{27}-\frac{p_2}{3x^2}-\frac{c}{x^3}$ and
    $d=4$, where $c=\frac{p_2+p_3}{3}+\frac{2}{81\sqrt3}(1+9p_2)^{3/2}$.

  The truncation orders are confirmed verbatim against the paper: (II-1) $d=3$, (II-2) $d=2$
  (so (II-2) has no $x^{-2}$ term and its failure orders are $e\ge-1$), (II-3) $d=4$.

**Conjecture 3.3 (Hagihara).** Let $P,Q\in\mathbb R(x)$ satisfy
$-\tfrac13-\tfrac1{9x^2}\preceq_3P\prec_2 1-\tfrac2x$ and $0\notin Q(\mathbb N)$. Then (5) admits a
robustly ultimately positive solution **if and only if** condition (II) of Theorem 3.1 holds.

The "if" direction is exactly Theorem 3.1 (II), which the paper proves. We use it as stated in v2 and
have not re-audited its proof. The open part is "**only if**". The paper's partial evidence is as
follows:
- **Theorem 3.4** (threshold property): under $P\prec_3 0$ and $P\succeq_3-\frac14-\frac1{16x^2}$,
  (5) has an ultimately positive solution iff $Q\succeq_3R_P$. This is part of (II-1) only.
- **Theorem 3.5**: sharpness examples.
- The explicit statement that their technique fails for necessity in (II-2) and (II-3).

## 2. Main theorem and the case exhaustion

> **Theorem A.** Let $P,Q\in\mathbb R(x)$ have no poles on $\mathbb N$, $0\notin Q(\mathbb N)$, and
> $-\tfrac13-\tfrac1{9x^2}\preceq_3P\prec_2 1-\tfrac2x$. If condition (II) fails, i.e.
> $Q\not\succeq_d R_P$, then the set of ultimately positive solutions of (5) is contained in a
> linear subspace of dimension $\le1$. In particular (5) has no robustly ultimately positive
> solution.
>
> **Corollary (Conjecture 3.3).** Together with Theorem 3.1 (II), Conjecture 3.3 holds.

*Proof of the corollary from Theorem A.* The initial-value map $f\mapsto(f(0),f(1),f(2))$ is a
linear bijection onto $\mathbb R^3$. A line in $\mathbb R^3$ has empty interior, so no
ultimately positive solution survives every small perturbation of its initial values. $\square$

### 2.1 The hypothesis on $P$, unpacked
The simultaneous bounds force $P$ to be bounded at infinity. With that understood,
the leading-term rule of §1 gives the following equivalences.
- $P\prec_2 1-\frac2x$ iff $p_0<1$, or $p_0=1$ and $p_1<-2$.
- $P\succeq_3-\frac13-\frac1{9x^2}$ iff one of the following holds:
  - $p_0>-\frac13$;
  - $p_0=-\frac13$ and $p_1>0$;
  - $p_0=-\frac13$, $p_1=0$ and $p_2>-\frac19$;
  - $p_0=-\frac13$, $p_1=0$ and $p_2=-\frac19$, with $p_3,\dots$ arbitrary.

Hence, setting $s=\sqrt{1+3p_0}\in[0,2]$, exactly the following three cases occur:

| case | parameters | $a=\frac{1+s}3$ | $k=3-\frac1a=\frac sa$ |
|---|---|---|---|
| (II-1) | $p_0\in(-\frac13,1)$, or $p_0=1$ with $p_1<-2$ | $(\frac13,1]$ | $(0,2]$ |
| (II-2) | $p_0=-\frac13$, $p_1>0$ | $\frac13$ | — |
| (II-3) | $p_0=-\frac13$, $p_1=0$, $p_2\ge-\frac19$ | $\frac13$ | — |

Two elementary consequences of the hypothesis, used in Lemma Q∞:
- **$P(n)<1$ for all large $n$.** Apply $P\prec_2 1-\frac2x$ with $M=1$:
  $P(x)<1-\frac2x+\frac1{x^2}=(1-\frac1x)^2<1$ for large $x$.
- **$|P(n)|\le1$ for all large $n$.** In addition, $P\succeq_3-\frac13-\frac1{9x^2}$ gives
  $P(x)>-\frac13-\frac1{9x^2}-Mx^{-3}>-1$ for large $x$.

### 2.2 What "(II) fails" means
Let $D:=Q-R_P\in\mathbb R(x)$. Then $Q\not\succeq_dR_P$ iff $D\not\equiv0$ and its leading term
$c_Dx^{e}$ has $c_D<0$ and $e>-d$. Let $r_0:=\lim R_P$: this is $a^3-a^2-p_0a$ in (II-1) and
$\frac1{27}$ in (II-2) and (II-3). The failure orders, and the lemma handling each, are:

| failure order $e$ | (II-1), $d=3$ | (II-2), $d=2$ | (II-3), $d=4$ |
|---|---|---|---|
| $e\ge1$ ($Q\to-\infty$) | Lemma Q∞ (§4) | Lemma Q∞ | Lemma Q∞ |
| $e=0$ ($q_0<r_0$) | Lemma P (§5) | Lemma P | Lemma P |
| $e=-1$ | √n regime (§8.4) | cube-root regime (§6) | cube-root regime (§6) |
| $e=-2$ | Euler regime (§8.3) | — (not a failure: $-2\le-d$) | cube-root regime (§6) |
| $e=-3$ | — (not a failure) | — | Euler/indicial regime (§7) |

This table is exhaustive. Every $P$ allowed by the hypothesis lies in exactly one column (§2.1),
and every failure of $Q\succeq_dR_P$ has a unique integer order $e>-d$, so it lies in exactly one
row. For $e\le-1$ we have $q_0=r_0$, and lower-order agreement holds as needed, because $e$ is the
order of the *first* disagreement. At $p_0=1$, condition (I) cannot conflict with this table. Indeed,
$-P-R_P=(2+p_1)^2/(8x^2)+O(x^{-3})>0$ eventually. See §9 for degeneracies.

## 3. The Dominant-Pair Lemma (DPL)

The following is self-contained: no Levinson, Poincaré–Perron or Birkhoff–Trjitzinsky theorem is
used.

**Setting.** For $n\ge N_0$, in a common coordinate system with common bounds, every real solution of (5) is encoded by coordinates
$(r(n),w(n))\in\mathbb R\times\mathbb C$, related to $(f(n),f(n+1),f(n+2))$ by an invertible
real-linear map that may depend on $n$. These coordinates satisfy
$$r(n+1)=\rho_n r(n)+e_r(n),\qquad w(n+1)=\lambda_n w(n)+e_w(n),\qquad
|e_r(n)|,|e_w(n)|\le\varepsilon_n\big(|r(n)|+|w(n)|\big),$$
with $\rho_n\in\mathbb C$ (in our applications real, possibly negative) and $\lambda_n\in\mathbb C$.
Put $\delta_n:=|\lambda_n|-|\rho_n|$ and $\psi_n:=\operatorname{Arg}\lambda_n$. Assume:
1. $\delta_n>0$, $\varepsilon_n/\delta_n\to0$, and $\sum_n\delta_n/|\lambda_n|=\infty$;
2. $0<\psi_n$, $\limsup\psi_n<\pi/2$, $\sum_n\psi_n=\infty$, and
   $\varepsilon_n/(|\lambda_n|\psi_n)\to0$;
3. there is a sequence $g(n)=\pi_n f(n)$ with $\pi_n>0$ (so $g$ has the sign of $f$) and
   $$g(n)=2\operatorname{Re}\big(t\,w(n)\big)+l(n),\qquad |l(n)|\le\theta_n|w(n)|+\Theta|r(n)|,$$
   with $t\ne0$ constant, $\theta_n\to0$ and $\Theta<\infty$.

Only $|\rho_n|$ enters these hypotheses. The sign of $\rho_n$ is never used: at $a=1$ in (II-1) we
have $\rho_n\to-1$.

**DPL.** Under 1–3, the ultimately positive solutions of (5) lie in a linear subspace of dimension
$\le1$.

*Proof.* Fix $N_1\ge N_0$ with $\varepsilon_n\le\delta_n/8$ for $n\ge N_1$, and let $K$ be the cone
$K:=\{|r|\le|w|\}$. Two preliminary facts: the coordinate maps are bijective, and solutions of (5)
are determined by their state at any single time, because the companion matrix has determinant
$Q(n)\ne0$. Hence for a nonzero solution $(r(n),w(n))\ne(0,0)$ for every $n$.

**(i) The cone is invariant, $|r|/|w|\to0$ in it, and solutions inside it oscillate.** Suppose
$|r(n)|\le|w(n)|$ for a nonzero solution at some $n\ge N_1$. Then
$$|w(n+1)|\ge(|\lambda_n|-2\varepsilon_n)|w(n)|\ge(|\lambda_n|-\tfrac{\delta_n}4)|w(n)|,\qquad
|r(n+1)|\le(|\rho_n|+2\varepsilon_n)|w(n)|\le(|\lambda_n|-\tfrac{3\delta_n}4)|w(n)|.$$
So $|r(n+1)|\le|w(n+1)|$. Also $w(n+1)\ne0$, because $|\lambda_n|-\delta_n/4>|\rho_n|\ge0$ and
$w(n)\ne0$: if $w(n)=0$ then $r(n)=0$, so the solution is zero. By induction the solution stays in
$K$ forever.

Now let $\eta_n:=|r(n)|/|w(n)|$. Then
$$\eta_{n+1}\le\frac{(|\rho_n|+\varepsilon_n)\eta_n+\varepsilon_n}{|\lambda_n|-2\varepsilon_n}
\le(1-c_n)\eta_n+b_n,\qquad c_n:=\frac{\delta_n}{2|\lambda_n|}\in(0,\tfrac12],\quad
b_n:=\frac{2\varepsilon_n}{|\lambda_n|}=4\frac{\varepsilon_n}{\delta_n}c_n=o(c_n).$$
Given $\vartheta>0$, eventually $b_n\le\vartheta c_n$, and then
$(\eta_{n+1}-\vartheta)^+\le(1-c_n)(\eta_n-\vartheta)^+$. Since
$\prod(1-c_j)\le e^{-\sum c_j}=0$, this gives $\limsup\eta_n\le\vartheta$. Hence $\eta_n\to0$.

Next, the argument of $w$. Write $w(n+1)=\lambda_nw(n)(1+\xi_n)$ with
$|\xi_n|\le2\varepsilon_n/|\lambda_n|\le\frac14$. The argument increment is
$\varphi_n=\psi_n+\operatorname{Arg}(1+\xi_n)$, and $|\operatorname{Arg}(1+\xi_n)|\le
\arcsin|\xi_n|\le\frac\pi2|\xi_n|\le\pi\varepsilon_n/|\lambda_n|=o(\psi_n)$ by hypothesis 2.
Hence, eventually:
- $\frac12\psi_n\le\varphi_n\le\frac43\psi_n$;
- $\varphi_n<\frac43\cdot\frac\pi2=\frac{2\pi}3$, since $\limsup\psi_n<\pi/2$;
- $\sum\varphi_n=\infty$.

So a continuous lift $\vartheta_n$ of $\arg(t\,w(n))$ increases to $\infty$ in steps shorter than
$2\pi/3$. It therefore lands in every arc $[2\pi m-\frac\pi3,2\pi m+\frac\pi3]$ and every arc
$[2\pi m+\frac{2\pi}3,2\pi m+\frac{4\pi}3]$ (each of length $2\pi/3$) for all large $m$. At such
times $2\operatorname{Re}(tw)\ge|t||w|$, respectively $\le-|t||w|$. Meanwhile
$|l(n)|\le(\theta_n+\Theta\eta_n)|w(n)|<|t||w(n)|$ eventually. So $g$, and hence $f$, takes both
signs infinitely often. A solution that enters $K$ at a time $\ge N_1$ is therefore not
ultimately positive.

**(ii) Solutions that never enter the cone span at most a line.** Let $S$ be the set of nonzero
solutions with $|r(n)|>|w(n)|$ for all $n\ge N_1$. We claim any two elements of $S$ are linearly
dependent.

Suppose instead that $X^{1},X^{2}\in S$ are independent. For $n\ge N_1$,
$|r^{i}(n+1)|\le|\rho_n||r^i|+\varepsilon_n(|r^i|+|w^i|)\le(|\rho_n|+\frac{\delta_n}4)|r^i(n)|$.
So $G(n):=|r^1(n)|+|r^2(n)|$ satisfies $G(m)\le G(N)\prod_{j=N}^{m-1}(|\rho_j|+\frac{\delta_j}4)$.

Fix $N\ge N_1$. The real-linear functional $X\mapsto r_X(N)$ on the 2-dimensional span of
$X^1,X^2$ has a nonzero kernel element $Y=c_1X^1+c_2X^2$ with $|c_1|+|c_2|=1$. Since $Y\ne0$, we
get $w_Y(N)\ne0$ and $Y(N)\in K$. By (i), $Y$ stays in $K$ and
$|w_Y(m)|\ge|w_Y(N)|\prod_{j=N}^{m-1}(|\lambda_j|-\frac{\delta_j}4)$. But also
$|w_Y(m)|\le|c_1||w^1(m)|+|c_2||w^2(m)|\le G(m)$. Combining the two bounds,
$$|w_Y(N)|\le G(N)\prod_{j=N}^{m-1}\frac{|\rho_j|+\delta_j/4}{|\lambda_j|-\delta_j/4}
\le G(N)\prod_{j=N}^{m-1}\Big(1-\frac{\delta_j}{2|\lambda_j|}\Big)\xrightarrow[m\to\infty]{}0,$$
so $w_Y(N)=0$. This is a contradiction. Hence $S\cup\{0\}$ lies in a line $\ell$.

Combining (i) and (ii): every ultimately positive solution lies in $S$, hence in $\ell$. $\square$

> **Remark (correction of a tempting shortcut).** A "5-line" argument for (ii) runs as
> follows: pick $Y\in\operatorname{span}(X^1,X^2)$ with $r_Y(N)=0$; then $Y$ enters the cone,
> "contradicting $X^1,X^2\in S$". This is **not** valid on its own. The set $S$ is not known to be
> a linear space, so $Y$ entering the cone contradicts nothing about $X^1$ and $X^2$. The
> dimension count (a 2-plane always meets the kernel of the functional $r(N)$) is correct and is
> used above. What closes the argument is the *growth comparison*: inside the cone, $w$ grows at
> rate $\ge|\lambda|-\delta/4$, while elements of $S$ grow at rate $\le|\rho|+\delta/4$. The
> divergence $\sum\delta_j/|\lambda_j|=\infty$ makes the quotient of the two products tend to 0.
> This is exactly where hypothesis 1 is needed.

**Diagonal-plus-error form.** In every application below, after explicit invertible changes of
variables, the state $Z(n)=(r,w,\bar w)$ satisfies
$Z(n+1)=(\operatorname{diag}(\rho_n,\lambda_n,\bar\lambda_n)+E_n)Z(n)$. Then
$|e_r|,|e_w|\le2\|E_n\|_{\max}(|r|+|w|)$, so we may take $\varepsilon_n:=2\|E_n\|_{\max}$. Real
solutions do correspond to $(r,w,\bar w)$ with $r$ real, because the eigenvector of the real
eigenvalue is real and the two complex eigenvectors are conjugate.

## 4. Lemma Q∞ (failure at $e\ge1$, i.e. $Q\to-\infty$)

> **Lemma Q∞.** If $P(n)\le1$ and $Q(n)\le-L$ with $L\ge3$ for all $n\ge N$, then (5) has **no**
> ultimately positive solution.

*Proof.* Suppose $f(n)>0$ for all $n\ge n_0\ge N$, and write $f_j=f(n_0+j)$. Positivity and
$P\le1$, $Q\le-L$ give $f_{j+3}\le f_{j+2}+f_{j+1}-Lf_j$. Put $F_3=f_2+f_1-Lf_0$,
$F_4=F_3+f_2-Lf_1$, $F_5=F_4+F_3-Lf_2$. Then:
- $f_3\le F_3$ directly;
- $f_4\le f_3+f_2-Lf_1\le F_4$, since the coefficient of $f_3$ is $+1$;
- $f_5\le f_4+f_3-Lf_2\le F_5$.

Expanding (claim R11, machine-checked):
$$F_5=-(L-3)f_2-(L-2)f_1-2Lf_0<0\quad(L\ge3,\ f_0,f_1,f_2>0).$$
So $0<f_5\le F_5<0$, a contradiction. $\square$

*Application.* If $e\ge1$ then $Q(n)\to-\infty$, so $Q(n)\le-3$ eventually, and $P(n)<1$
eventually (§2.1). This uses only $P\le1$; the stronger fact $|P(n)|\le1$ also holds (§2.1).
Witness W12 has $P=-\frac13$, $Q=-x-1$, $Q\le-5$ and $|P|\le1$ for $n\ge4$, and $N=4$ is
certified minimal for $L=5$. (Lemma Q∞ gives more than Theorem A asks for here: *no* ultimately positive
solution at all.)

## 5. Lemma P (failure at $e=0$: $Q\to q_0<r_0$)

> **Lemma P.** Let $p_0\in[-\frac13,1]$ and $q_0<r_0(p_0)$, where $r_0=a^3-a^2-p_0a$, which equals
> $\frac1{27}$ at $p_0=-\frac13$. Then $\chi(Z)=Z^3-Z^2-p_0Z-q_0$ has one real root $z$ and a
> non-real pair $u\pm iv$ ($v>0$), with $|u\pm iv|>|z|$ and $u>0$.

*Proof.*
- **Shape of the root set.** $Z\mapsto Z^3-Z^2-p_0Z$ has critical points $\frac{1\pm s}3$. The
  larger one, $a$, for $s>0$, is the local minimum, with value $r_0$; for $s=0$ the map is monotone. So
  $q_0<r_0$ means exactly one real root $z$, which is simple and lies left of $\frac{1-s}3\le\frac13$.
  The other two roots are a non-real conjugate pair.
- **$u>0$.** Vieta gives $z+2u=1$, so $u=\frac{1-z}2>0$.
- **Dominance.** Vieta also gives $u^2+v^2-z^2=-p_0-z$ (claim R7). Since $\chi<0$ left of $z$ and
  $\chi>0$ right of it, $z<-p_0$ is equivalent to $\chi(-p_0)=-p_0^3-q_0>0$. Claim R2 gives
  $r_0+p_0^3=\frac{(1+s)^2s^3(s-2)}{27}\le0$ for $s\in[0,2]$. Hence $q_0<r_0\le-p_0^3$, so
  $\chi(-p_0)>0$, so $z<-p_0$, so $|u+iv|^2>z^2$. $\square$

*Application of DPL.* The companion matrices $C(n)\to C_\infty$, whose characteristic polynomial is
$\chi$. $C_\infty$ is diagonalised by the Vandermonde matrix of the distinct roots $z,\lambda,
\bar\lambda$ (eigenvectors $(1,\mu,\mu^2)$). Take $\rho_n=z$, $\lambda_n=\lambda=u+iv$ (constant),
and $\varepsilon_n=O(\|C(n)-C_\infty\|)\to0$. Then:
- $\delta=|\lambda|-|z|>0$ is constant;
- $\psi=\operatorname{Arg}\lambda\in(0,\frac\pi2)$, since $u,v>0$;
- $g=f=r+w+\bar w$, so $t=1$ and $l=r$.

All DPL hypotheses hold. This includes $q_0=0$, where $z=0$: $C_\infty$ is singular but every
$C(n)$ is invertible, which is all the DPL needs. It also includes $p_0=1$ ($s=2$), where
$r_0=-p_0^3$ and the strict inequality $q_0<r_0$ is what makes $\chi(-p_0)>0$.

## 6. The triple-root cases (II-2), (II-3): reduction and the cube-root regime ($e\in\{-1,-2\}$)

**g-form (claim R1).** For $p_0=-\frac13$ put $g(n)=3^nf(n)$, $B:=9P+3$, $A:=9P+27Q+2$. Then
exactly
$$\Delta^3g(n)=B(n)\,\Delta g(n)+A(n)\,g(n).$$

**$A$ and $B$ through $D=Q-R_P$.**
- (II-2): $B=\frac{9p_1}n+O(n^{-2})$ and $A=27D+O(n^{-2})$, because
  $9(-\frac13+\frac{p_1}x)+27(\frac1{27}-\frac{p_1}{3x})+2=0$.
- (II-3): $B=\frac{9p_2}{n^2}+O(n^{-3})$ and $A=27D+\frac{9p_3-27c}{n^3}+O(n^{-4})$.

So a failure at order $e\in\{-1,-2\}$ gives $A=-\kappa n^{e}(1+O(1/n))$ with $\kappa=-27c_D>0$. For
(II-2) only $e=-1$ occurs.

**Cube-root coordinates (claim R5).** Let $h_n=\kappa^{1/3}n^{e/3}\to0$, $\sigma_n=h_n/h_{n+1}$
and $X=(g,\Delta g/h,\Delta^2g/h^2)$. Exactly,
$$X(n+1)=\begin{pmatrix}1&h&0\\0&\sigma&\sigma h\\ \sigma^2A/h^2&\sigma^2B/h&\sigma^2\end{pmatrix}X(n)
=\big(I+h_n(M_0+E_n)\big)X(n),\qquad M_0=\begin{pmatrix}0&1&0\\0&0&1\\-1&0&0\end{pmatrix},$$
with
$$E_n=\begin{pmatrix}0&0&0\\0&\frac{\sigma-1}h&\sigma-1\\ \frac{\sigma^2A}{h^3}+1&\frac{\sigma^2B}{h^2}&\frac{\sigma^2-1}h\end{pmatrix}\to0.$$
Each entry of $E_n$ tends to 0:
- $\sigma-1=O(1/n)$, so $(\sigma-1)/h=O(n^{-1-e/3})\to0$ ($n^{-2/3}$ for $e=-1$, $n^{-1/3}$ for
  $e=-2$);
- $\sigma^2A/h^3=-1+O(1/n)$;
- **$\sigma^2B/h^2\to0$**, trivially if $B\equiv0$, and otherwise because $B/h^2=O(n^{\operatorname{ord}B-2e/3})$:
  - (II-2), $e=-1$: $O(n^{-1/3})$;
  - (II-3), $e=-1$: $O(n^{-4/3})$;
  - (II-3), $e=-2$: $O(n^{-2/3})$.

  The last case holds **whatever the sign of $p_2$**, so it covers $p_2\in[-\frac19,0)$, where
  $B<0$. For example W4 has $p_2=-\frac1{18}$, $B=-\frac1{2}x^{-2}+\dots$ and $A=-x^{-2}+\dots$.
  The verifier checks $3\operatorname{ord}B<2e$ for each cube-root witness.

$M_0$ has $\det(\mu I-M_0)=\mu^3+1$, eigenvalues $-1,\omega,\bar\omega$ with
$\omega=e^{i\pi/3}$, and eigenvectors $(1,\mu,\mu^2)$. With the constant Vandermonde change of
basis, $\rho_n=1-h_n$ and $\lambda_n=1+h_n\omega$, and $\varepsilon_n=o(h_n)$. By claim R5,
$|\lambda_n|^2=1+h+h^2$ and $|\lambda_n|^2-(1-h)^2=3h$, so $\delta_n=\frac{3h_n}{|\lambda_n|+|\rho_n|}
\ge\frac32h_n$ eventually, since $0<h_n<1$ and $|1+h_n\omega|\le1+h_n$. Also $\psi_n=\arctan\frac{(\sqrt3/2)h}{1+h/2}\asymp h_n\to0$. Since
$\sum h_n=\infty$ (exponent $-\frac13$ or $-\frac23$), the DPL hypotheses hold:
- $\varepsilon/\delta\to0$ and $\sum\delta/|\lambda|=\infty$;
- $\sum\psi=\infty$ and $\varepsilon/(|\lambda|\psi)=o(1)$;
- $g=r+w+\bar w$.

This settles (II-2) at $e=-1$ and (II-3) at $e=-1$ and $e=-2$. The restriction $p_2\ge-\frac19$ applies only to (II-3).

## 7. Case (II-3), failure at $x^{-3}$: the Euler (indicial) regime

Here $q_0=\frac1{27}$, $q_1=0$, $q_2=-\frac{p_2}3$ and $q_3+c<0$. Then $B=\frac{9p_2}{n^2}+O(n^{-3})$
and $A=\frac{\alpha_3}{n^3}+O(n^{-4})$ with $\alpha_3=9p_3+27q_3$.

**Euler coordinates (claim R4).** With $X=(g,n\Delta g,n^2\Delta^2g)$, exactly
$$X(n+1)=\begin{pmatrix}1&\frac1n&0\\0&1+\frac1n&\frac{n+1}{n^2}\\(n+1)^2A&\frac{(n+1)^2B}{n}&(1+\frac1n)^2\end{pmatrix}X(n)
=\Big(I+\frac Mn+O(n^{-2})\Big)X(n),\qquad M=\begin{pmatrix}0&1&0\\0&1&1\\\alpha_3&9p_2&2\end{pmatrix}.$$
Its characteristic polynomial is the indicial cubic
$\det(\gamma I-M)=\Phi(\gamma)=\gamma(\gamma-1)(\gamma-2)-9p_2\gamma-\alpha_3$, with eigenvectors
$(1,\gamma,\gamma(\gamma-1))$. With $\gamma=1+\tau$, $s=1+9p_2=3t^2$ ($t\ge0$, which needs
$p_2\ge-\frac19$) and $C=9p_2+\alpha_3$:
$$\Phi(1+\tau)=\tau^3-s\tau-C=(\tau-t)^2(\tau+2t)-(C+2t^3).$$

**Exact match with Hagihara's threshold (claim R4).** We have $27(q_3+c)=C+2t^3$, because
$\frac{2}{81\sqrt3}(3t^2)^{3/2}=\frac{2t^3}{27}$. So failure at $x^{-3}$ is equivalent to
$C+2t^3<0$, which (for $t\ge0$) is equivalent to $C<0$ and $27C^2>4s^3$. Hagihara's (II-3)
threshold is exactly the lower discriminant boundary. All roots are real exactly for $-2t^3\le C\le 2t^3$.
Above the upper boundary a complex pair reappears with smaller real part than the real root.

**Roots when $C+2t^3<0$.**
- $F(\tau)=(\tau-t)^2(\tau+2t)\ge0$ for $\tau\ge-2t$, while $\Phi(1+\tau)=F(\tau)-(C+2t^3)>0$
  there. So every real root has $\tau<-2t$.
- $F$ is increasing on $(-\infty,-t]$, so there is exactly one real root $\tau_r<-2t\le0$.
- The two other roots are non-real. Since the roots sum to zero, their real part is
  $-\tau_r/2>0>\tau_r$.

So $\operatorname{Re}\gamma_c-\gamma_r=-\frac32\tau_r>0$ and $\operatorname{Im}\gamma_c=:v>0$.

**DPL.** With the constant eigenbasis, $\rho_n=1+\frac{\gamma_r}n$, $\lambda_n=1+\frac{\gamma_c}n$
and $\varepsilon_n=O(n^{-2})$. Then:
- $\delta_n=\frac{\operatorname{Re}\gamma_c-\gamma_r}{n}+O(n^{-2})$;
- $\psi_n=\frac vn+O(n^{-2})$;
- $\sum\delta/|\lambda|=\sum\psi=\infty$ (harmonic series);
- $\varepsilon/\delta=O(1/n)$ and $\varepsilon/(|\lambda|\psi)=O(1/n)$;
- $g=r+w+\bar w$.

**Boundary $p_2=-\frac19$ ($s=t=0$).** Here $\Phi(1+\tau)=\tau^3-C$, failure means $C<0$, and
$\tau_r=C^{1/3}<0$; nothing changes. Witness W2 is $C=-1$, $\Phi=(\gamma-1)^3+1$. **Range
$p_2\in(-\frac19,0)$:** handled by the same argument (W3: $p_2=-\frac1{18}$, $\Phi=\gamma(\gamma^2-
3\gamma+\frac52)$, roots $0,\frac32\pm\frac i2$). **Exact boundary $C=-2t^3$** ($q_3+c=0$, so
(II) holds): $\Phi$ has a double real root for $t>0$ and a triple root at $1$ for $t=0$, and Theorem A says nothing there, as it should.
Witness W14 ($s=3$, $C=-2$, $\Phi=(\gamma+1)(\gamma-2)^2$) certifies that this boundary case is
classified as "holds".

## 8. Case (II-1): $p_0\in(-\frac13,1)$, or $p_0=1$ with $p_1<-2$

### 8.1 Double-root form and the $(u,v,\varphi)$ system
Let $s=\sqrt{1+3p_0}\in(0,2]$, $a=\frac{1+s}3\in(\frac13,1]$, $k=3-\frac1a=\frac sa\in(0,2]$ and
$g(n)=f(n)/a^n$. By claim R2,
$$\Delta^3g=-k\Delta^2g+\beta\Delta g+\alpha g,\qquad \beta=\frac{P-p_0}{a^2},\quad
\alpha=\frac{(P-p_0)a+Q-r_0}{a^3},$$
together with $3a^2-2a-p_0=0$, $3a-1=s$ and $r_0=-\frac{(1+s)^2(2s-1)}{27}$. Unperturbed, the
modes are $1$ (double; this is $\chi$'s double root $a$, rescaled) and $1-k$ (the fast mode
$\frac{1-2s}{3}$, rescaled). We have $|1-k|<1$ iff $a<1$, and $1-k=-1$ at $a=1$.

With $u=g+\Delta g/k$, $v=\Delta g+\Delta^2g/k$, $\varphi=\Delta^2g$ (claim R3):
$$u'=u+v,\quad v'=v+\tfrac Lk,\quad \varphi'=(1-k)\varphi+L,\qquad L=\beta\Delta g+\alpha g,$$
$$\Delta g=v-\tfrac\varphi k,\qquad g=u-\tfrac vk+\tfrac{\varphi}{k^2}.$$
This system is $X'=GX$ with the matrix $G$ of claim R8.

**$\alpha,\beta$ through $D$.**
$(P-p_0)a+Q-r_0=D+\frac{p_2a-b}{x^2}+O(x^{-3})$, using $Q-r_0=D-\frac{p_1a}x-\frac b{x^2}$. So
$\beta=\frac{b_1}n+\dots$ with $b_1=\beta_1=p_1/a^2$, and:
- failure at $e=-1$: $\alpha=\frac{a_1}n+O(n^{-2})$ with $a_1=\frac{q_1+p_1a}{a^3}=c_D/a^3<0$;
- failure at $e=-2$: $\alpha=\frac{\alpha_2}{n^2}+O(n^{-3})$ with $\alpha_2=\frac{p_2a+q_2}{a^3}$
  and $q_2+b=c_D<0$.

### 8.2 Refined coordinates (claim R8)
Put $\nu=\alpha/k$, $\zeta=-\beta/k^2+\alpha/k^3$, $\mu=\zeta/k$, and
$R(n)=\begin{pmatrix}1&0&0\\0&1&-\mu\\\nu&0&1\end{pmatrix}$, which has $\det R=1$. In
$Y=R(n)^{-1}X$ we have $Y(n+1)=NY(n)$ with $N=R(n+1)^{-1}GR(n)$. This near-identity change
removes the leading slow–fast coupling. The machine-checked expansions (R8) are:

| entry | Euler ($\varepsilon=1/n$, $\alpha=O(n^{-2})$) | √n ($\varepsilon=n^{-1/2}$, $\alpha=O(n^{-1})$) |
|---|---|---|
| $N_{00},N_{01}$ | $1,\ 1$ (exact) | $1,\ 1$ |
| $N_{02}$ | $\frac{b_1}{k^3}\varepsilon+O(\varepsilon^2)$ | $O(\varepsilon^2)$ |
| $N_{10}$ | $\frac{a_2}k\varepsilon^2+O(\varepsilon^3)$ | $\frac{a_1}k\varepsilon^2+O(\varepsilon^4)$ |
| $N_{11}$ | $1+\frac{b_1}k\varepsilon+O(\varepsilon^2)$ | $1+(\frac{b_1}k-\frac{a_1}{k^2})\varepsilon^2+O(\varepsilon^4)$ |
| $N_{12}$ | $O(\varepsilon^2)$ | $O(\varepsilon^4)$ |
| $N_{20}$ | $O(\varepsilon^3)$ | $O(\varepsilon^4)$ |
| $N_{21}$ | $b_1\varepsilon+O(\varepsilon^2)$ | $O(\varepsilon^2)$ |
| $N_{22}$ | $1-k-\frac{b_1}k\varepsilon+O(\varepsilon^2)$ | $1-k+(\frac{a_1}{k^2}-\frac{b_1}k)\varepsilon^2+O(\varepsilon^4)$ |

All entries are convergent power series in $1/n$ for large $n$, because $\alpha,\beta$ are rational
in $n$. So each $O(\cdot)$ is a genuine bound for $n\ge N_0$. The only divisions are by $k>0$.
**Purpose of refinement.** After the slow scalings below, and before fast scaling, the
Euler cross-block norms are initially $O(1)$ and $O(n^{-2})$, with possible cancellation.
Refinement gives $O(n^{-1})$ and $O(n^{-2})$. In the square-root case they change from
$O(n^{-1/2})$ and $O(n^{-1})$ to $O(n^{-1})$ and $O(n^{-3/2})$.
The fast scalings in §§8.3–8.4 balance these upper bounds.

### 8.3 Euler regime (failure at $x^{-2}$)
Take slow coordinates $(Y_0,nY_1)$ and fast coordinate $r=n^{1/2}Y_2$ (scaling exponent
$m=\frac12$).
- **Slow block.** $\begin{pmatrix}N_{00}&N_{01}/n\\(n+1)N_{10}&(n+1)N_{11}/n\end{pmatrix}
  =I+\frac{M_s}n+O(n^{-2})$ with $M_s=\begin{pmatrix}0&1\\ \alpha_2/k&1+\beta_1/k\end{pmatrix}$.
- **Cross-couplings.** Each is $O(n^{-3/2})$: $N_{02}n^{-1/2}$, $(n+1)N_{12}n^{-1/2}$,
  $(n+1)^{1/2}N_{20}$ and $(n+1)^{1/2}N_{21}/n$.
- **Fast diagonal.** $\rho_n=(1+\frac1n)^{1/2}N_{22}$.

**Discriminant (claim R6).** $\det(\gamma I-M_s)=\gamma^2-(1+\frac{\beta_1}k)\gamma-\frac{\alpha_2}k$,
and its discriminant is
$\big((k+\beta_1)^2+4k\alpha_2\big)/k^2=\frac{4(3a-1)(q_2+b)}{a^4k^2}$. Since $3a-1=s>0$,
*Hagihara's $b$ is exactly the discriminant threshold*: failure ($q_2+b<0$) is equivalent to a
non-real slow pair $\gamma_c=\frac{k+\beta_1}{2k}+iv$, $v>0$. With the eigenvectors $(1,\gamma)$,
take $\lambda_n=1+\gamma_c/n$; the error is $\varepsilon_n=O(n^{-3/2})$, and
$\psi_n\sim v/n$, so $\varepsilon/\psi=O(n^{-1/2})$.
- **$a<1$:** $|\rho_n|\to|1-k|<1=\lim|\lambda_n|$, so $\delta_n\to1-|1-k|>0$. (At $k=1$,
  i.e. $a=\frac12$, $s=\frac12$, $r_0=0$, the fast mode is $\rho_n\to0$; that is harmless.)
- **$a=1$** ($k=2$, $b_1=p_1<-2$, $\rho_n<0$): $|\rho_n|=1+\frac{(1+p_1)/2}{n}+O(n^{-2})$ and
  $|\lambda_n|=1+\frac{(2+p_1)/4}{n}+O(n^{-2})$. So $\delta_n=\frac{-p_1/4}{n}+O(n^{-2})>0$ (claim
  R10), and $\varepsilon/\delta=O(n^{-1/2})$. Sufficient scalings are $m\in(0,1)$ with
  $m<\frac{2-p_1}4$, and $m=\frac12$ qualifies.

The case $k+\beta_1=0$ (slow pair purely imaginary at first order) needs no special treatment:
$\delta$ comes from the fast-mode gap or from $-p_1/4$, and nothing divides by $k+\beta_1$.

**Observable.** $g=u-\frac vk+\frac{\varphi}{k^2}=(1+\frac\nu{k^2})Y_0-\frac{Y_1}k+(\frac\mu k+
\frac1{k^2})Y_2$, with $Y_0=2\operatorname{Re}w$, $nY_1=2\operatorname{Re}(\gamma_cw)$ and
$Y_2=n^{-1/2}r$. So $t=1$, $\theta_n=O(|\nu|+1/n)\to0$, and $\Theta$ is bounded. The DPL applies.

### 8.4 √n regime (failure at $x^{-1}$)
Set $\varepsilon=n^{-1/2}$, $\kappa=-a_1>0$, $\eta=\sqrt{\kappa/k}$ (so $a_1=-k\eta^2$) and
$h=\eta\varepsilon$. Take slow coordinates $(Y_0,Y_1/h)$ and fast coordinate $r=n^{1/4}Y_2$
($m=\frac14$). The slow block is
$S=\begin{pmatrix}N_{00}&N_{01}h\\N_{10}/h'&N_{11}h/h'\end{pmatrix}
=\begin{pmatrix}1&\eta\varepsilon\\-\eta\varepsilon&1\end{pmatrix}+O(\varepsilon^2)$. Its diagonal
corrections are unequal at order $\varepsilon^2$: $0$ and $c\,\varepsilon^2$, with
$c=\frac12+\frac{b_1}k+\frac{\eta^2}k$, where the $\frac12$ comes from $h/h'=(1+\varepsilon^2)^{1/2}$.

**K-transform (claim R9).** With $K(n)=\kappa'(n)\begin{pmatrix}0&1\\1&0\end{pmatrix}$ and
$\kappa'=-\frac{c\,\varepsilon}{4\eta}$,
$$(I+K(n+1))\,S\,(I+K(n))^{-1}=\begin{pmatrix}1+\frac c2\varepsilon^2&\eta\varepsilon\\-\eta\varepsilon&1+\frac c2\varepsilon^2\end{pmatrix}+O(\varepsilon^3).$$
The main term $\begin{pmatrix}x&y\\-y&x\end{pmatrix}$ is diagonalised *exactly* by the constant
vectors $(1,\pm i)$, with the plus vector giving eigenvalue $\lambda_n=x+iy=1+\frac c2\varepsilon^2+i\eta\varepsilon$.
Write $\widehat S=(I+K)(Y_0,Y_1/h)^T$. Since $K=O(\varepsilon)$, both $I+K$ and its inverse
are eventually bounded. Put $\rho_n=(1+1/n)^{1/4}N_{22}$. Every cross-coupling is $O(\varepsilon^{5/2})$:
- $N_{02}\varepsilon^{1/2}$, $N_{21}h/\varepsilon'^{1/2}$: both $O(\varepsilon^{5/2})$.
- $N_{12}\varepsilon^{1/2}/h'$, $N_{20}/\varepsilon'^{1/2}$: both $O(\varepsilon^{7/2})$ before the bounded change.

So $\varepsilon_n=O(n^{-5/4})$. Also $\psi_n\sim\eta n^{-1/2}$, so $\sum\psi=\infty$ and
$\varepsilon_n/\psi=O(n^{-3/4})$.
- **$a<1$:** $\delta_n\to1-|1-k|>0$.
- **$a=1$:** $|\lambda_n|=1+\frac{c/2+\eta^2/2}{n}+O(n^{-2})$, i.e. slow exponent
  $\frac14+\frac{p_1}4+\frac{3\kappa}8$, and
  $|\rho_n|=(1+\frac1n)^{1/4}|N_{22}|=1+\frac{1/4+p_1/2+\kappa/4}{n}+O(n^{-2})$. So
  $\delta_n=\frac{-p_1/4+\kappa/8}{n}+O(n^{-2})>0$ (claim R10), and $\varepsilon_n/\delta=O(n^{-1/4})$.
  Sufficient scalings are $m\in(0,\frac12)$, and $m=\frac14$ is used.

**Purpose of the K-transform.** The unaveraged error is generally of order $\varepsilon^2$.
For $a=1$ this bound alone does not give a little-oh estimate relative to the gap.
If $c=0$, the transformation is already the identity.

**Observable.** $Y_0=\big((I+K)^{-1}\hat S\big)_0=2\operatorname{Re}w+O(\varepsilon)|w|$ and
$Y_1=O(\varepsilon)|w|$. So $g=2\operatorname{Re}w+l$ with $\theta_n=O(n^{-1/2})$. The remaining $Y_2$ term in §8.3 is $O(n^{-1/4})|r|$. The DPL applies.

## 9. Degenerate-parameter audit (no division by zero, no uncovered value)

| value | where it could bite | status |
|---|---|---|
| $s=\frac12$ ($a=\frac12$, $k=1$, $r_0=0$, fast mode $0$) | §8 | only $|\rho_n|$ enters; $\rho_n\to0$ is allowed; no division by $1-k$ anywhere (R8 divides only by $k$) |
| $q_0=0$ | Lemma P | $z=0$ allowed; $C_\infty$ singular but every $C(n)$ invertible ($Q(n)\ne0$) |
| $r_0=0$ with $q_0<0$ | Lemma P | covered |
| $p_0=1$ ($s=2$, $a=1$, $k=2$, $\rho\to-1$) | §5, §8 | $r_0=-p_0^3$ and $q_0<r_0$ strict gives $\chi(-p_0)>0$; gaps $-p_1/4$ and $-p_1/4+\kappa/8$ use only $p_1<0$ |
| $p_1=0$ in (II-1) | §8 | $b_1=0$; nothing changes (needs $a<1$, since $a=1$ forces $p_1<-2$) |
| $k+\beta_1=0$ | §8.3 | never divided by; the slow pair is then $\pm iv/n$ at first order |
| $p_2=-\frac19$ ($s=t=0$) | §7 | $\tau_r=C^{1/3}<0$ |
| $p_2\in[-\frac19,0)$, $B<0$ | §6, §7 | cube-root: $B/h^2=O(n^{-2/3})$ or $O(n^{-4/3})$, sign irrelevant; Euler: $t\ge0$ real |
| $B\equiv0$ ($P\equiv-\frac13$) | §6 | trivially fine |
| $C+2t^3=0$ (boundary) | §7 | this is "(II) holds", not a failure (W14) |
| $\eta,\kappa,h,v=\operatorname{Im}\gamma_c$ | §6–8 | all $>0$ by construction ($c_D<0$; non-real roots) |

## 10. Scope, honesty and prior art

**Proved here.** Theorem A, and hence Conjecture 3.3 in full ("only if" by Theorem A, "if" by
Hagihara's Theorem 3.1 (II)). The result covers all $P,Q\in\mathbb R(x)$, including irrational
coefficients; this matters because $R_P$ in (II-1)/(II-3) generally has irrational coefficients.
The exact witnesses use $\mathbb Q(x)$ only for machine-checkability. The proof never uses the
rationality of coefficients, only that $P,Q$ are real rational functions, so that all expansions
at $\infty$ converge.

**Stronger than asked.**
- If (II) fails, the ultimately positive solutions lie in a line. This can be sharp.
  For W2 we have $A\equiv0$, so $g\equiv1$ and $f(n)=3^{-n}$ give a positive ray.
- When $Q\to-\infty$ there is no ultimately positive solution at all (Lemma Q∞).

**Not proved here / relied upon.**
- Theorem 3.1 (II) (sufficiency) is used as stated in v2; its proof was not re-audited.
- The analytic arguments (§3–§8) are careful hand proofs. They are not formalised in a proof
  assistant. The specified algebraic checks are described below (§11).

**Prior art (provisional).**
- The DPL is an elementary instance of dichotomy / Levinson-type reasoning for perturbed linear
  difference systems (Benzaid–Lutz 1987; Elaydi, *An Introduction to Difference Equations*,
  3rd ed., Ch. 8). An expert might derive the necessity direction from those general theorems plus our
  regime reductions. We give a self-contained proof instead.
- The reductions used here to go beyond the partial necessity results of arXiv:2611.10920v2 are:
  - identifying Hagihara's (II-3) constant $c$ with the lower discriminant boundary of the indicial
    cubic ($27(q_3+c)=C+2t^3$);
  - identifying his (II-1) constant $b$ with the slow-pair discriminant;
  - the refined coordinates and K-transform for the $a=1$ boundary;
  - the cube-root regime covering $p_2<0$.
- Before this work, the necessity in (II-2) and part of (II-3) had been established in a companion
  study in this repository, using a Kneser–Casoratian criterion that needed $B\ge0$. The
  present proof is uniform and subsumes it.
- No published proof of Conjecture 3.3 was found in the time available. A full literature check
  is still pending, hence `N1_provisional`.

## 11. Machine verification

### 11.1 `verify_conj33_complete.py` (trusted verifier; `ACCEPT (14 checks)`)
The verifier uses `int`/`Fraction` only. It AST-audits its own source and rejects any of the
following: a float or complex literal, `/` or `/=`, `assert`, `float`, `eval`, `exec`, `compile`,
`__import__`, attribute access to `__truediv__`, or an import outside
`{ast, os, re, stat, sys, fractions}`.

The certificate must pass all of these:
- be a regular, non-symlink file of at most 1 MiB, in strict UTF-8;
- parse under a hand-written strict JSON parser:
  - duplicate keys, depth $\ge64$, raw control characters and lone surrogates are rejected;
  - only plain integers are allowed: no floats, exponents, `-0` or booleans-as-ints;
- be **byte-identical to its canonical re-serialisation** (indent 1, sorted keys, ASCII,
  final newline).
- have an exact key set at every level (no extra or missing keys);
- write every rational as a lowest-terms string.

`MANIFEST`, `STATEMENTS` (7 short summaries read under §§1–9) and `PROTO` are pinned.
V00 compares text. The mathematical hypotheses are in the report. V12 and V13 check
the supplied records for consistency. Use `SHA256SUMS` to identify the exact inputs.
The verifier reports the exceptions listed in its entry point as `REJECT`.

| check | content |
|---|---|
| V00 | format; pinned MANIFEST (14 checks, 16 witnesses, 4 orbits); 7 pinned statements; protocol |
| V01 | R1: $\Delta^3g=B\Delta g+Ag$ for $g=3^nf$; $(\lambda-\frac13)^3$ expansion |
| V02 | R2: double-root form; $3a^2-2a-p_0=0$, $3a-1=s$, $r_0=-\frac{(1+s)^2(2s-1)}{27}$, $r_0+p_0^3=\frac{(1+s)^2s^3(s-2)}{27}$ |
| V03 | R3: exact $(u,v,\varphi)$ system and inverse formulas |
| V04 | R4: exact Euler matrix; $\det(\gamma I-M)=\Phi$; $\Phi(1+\tau)$; $27(q_3+c)=C+2t^3$; $(\tau-t)^2(\tau+2t)$ split; eigenvectors |
| V05 | R5: exact cube-root matrix; $\mu^3+1$; eigenvectors; $|1+h\omega|^2$ identities |
| V06 | R6: $k+\beta_1$; discriminant identity; characteristic polynomial of $M_s$ |
| V07 | R7: $u^2+v^2-z^2=-p_0-z$; $\chi(-p_0)=-p_0^3-q_0$ |
| V08 | R8: 18 refined-coordinate series claims (formal series with symbolic $k^{\pm1},b_j,a_j$) |
| V09 | R9: K-transform, $Z=(1+\frac c2\varepsilon^2)I+\eta\varepsilon J+O(\varepsilon^3)$ |
| V10 | R10: $a=1$ gap exponents $-p_1/4$ (Euler) and $-p_1/4+\kappa/8$ (√n) |
| V11 | R11: Lemma Q∞ majorant identity $F_5=-(L-3)F_2-(L-2)F_1-2LF_0$ |
| V12 | R12: 16 witnesses (poles/zeros on $\mathbb N$ via the rational-root theorem, Laurent data, case, Hagihara threshold, verdict, failure order, regime data); exact threshold-sign self-tests |
| V13 | 4 exact rational orbits ($n<300$, illustrative sign changes) and the Casoratian $W(n+1)=Q(n)W(n)$ |

### 11.2 Exact witnesses (R12)

| id | case / regime | verdict |
|---|---|---|
| W1 | (II-3) Euler $x^{-3}$, $p_2=\frac19$, $C=-2$, $4s^3-27C^2=-76$ | fails |
| W1c | same $P$, $C=4$ | holds (control) |
| W2 | (II-3) $p_2=-\frac19$, $s=0$, $C=-1$, $\Phi=(\gamma-1)^3+1$ | fails |
| W2c | same $P$, $C=1$ | holds (control) |
| W3 | (II-3) $p_2=-\frac1{18}$, $C=-\frac12$ | fails |
| W4 | (II-3) $p_2=-\frac1{18}<0$, cube-root $x^{-2}$, $B<0$ | fails |
| W5 | (II-3) cube-root $x^{-1}$ | fails |
| W6 | (II-3) $q_0=\frac1{54}<\frac1{27}$ (Lemma P) | fails |
| W7 | (II-1) $s=\frac14$, Euler $x^{-2}$, $q_2+b=-\frac{11}{2304}$ | fails |
| W8 | (II-1) $s=1$, √n $x^{-1}$, $\alpha_1=-\frac98$ | fails |
| W9 | (II-1) $a=1$, $p_1=-3$, Euler $x^{-2}$, gap $\frac34$ | fails |
| W10 | (II-1) $a=1$, √n $x^{-1}$, gap $\frac{13}{16}$ | fails |
| W11 | (II-2) $p_1=1$, cube-root $x^{-1}$ | fails |
| W12 | (II-3) $Q=-x-1$ (Lemma Q∞; $N=4$ minimal for $L=5$) | fails |
| W13 | (II-1) $a=1$, $q_0=-2<r_0=-1$ (Lemma P) | fails |
| W14 | (II-3) exact boundary $C=-2t^3$, $q_3+c=0$, $\Phi=(\gamma+1)(\gamma-2)^2$ | holds (boundary control) |

Exact orbits (V13) show sign changes for W4, W5, W8 and W10 over the specified finite ranges.

### 11.3 Independent re-checker (`independent_recheck.py`)

`independent_recheck.py` was written from `CLAIMS_SPEC.md` alone (no other project
file was read). It transcribes the claims into literal
tables, parses them with a private AST evaluator into exact (Laurent-)polynomials, rational
functions and truncated series, and recomputes each object independently with `int`/`Fraction`
arithmetic only. It AST-audits its own source before running (no floats, no `/`, no `assert`,
no `eval`/`exec`/`compile`/`__import__`, imports outside `{ast, os, re, sys, fractions}`
rejected). Measured result (exit 0, empty stderr):

```
INDEPENDENT RECHECK: ALL 11 IDENTITY CLAIMS (R1-R11) AND 16 WITNESSES (R12) VERIFIED
```

stdout SHA-256 `b43a7510c515606fe008122f780ebe969919c913d12f662e813a3a47961a7e61` (byte-identical across all three R4 modes, §11.5).

### 11.4 Adversarial mutation harness (`mutation_test.py`)

`mutation_test.py` attacks both programs. Kill criterion: a mutant is killed iff on at least
one input of its test set its (exit code, stdout) differs from the reference behaviour.
Certificate/file/argument mutants must make the unmodified verifier exit 1 with a single
`REJECT:` line and empty stderr; verifier-source mutants are run on the golden certificate
plus targeted malicious inputs; re-checker-source mutants are run against the golden
reference. A run counts as a crash iff its exit code is not in {0,1} or its stderr is
nonempty. Measured result (exit 0, empty stderr):

```
golden verifier: exit 0, stdout sha256 7f24944915bc61b7d34bd27cb705b76abdfbd188279f81978e0e17e8169f1a93
golden recheck : exit 0, stdout sha256 b43a7510c515606fe008122f780ebe969919c913d12f662e813a3a47961a7e61
verifier certificate/file/argument mutants               1287 / 1287 killed
verifier source mutants                                    89 /   89 killed
independent_recheck source mutants (claim literals)       414 /  414 killed
configuration equivalence audit (CONFIG_* truncation/depth/grid)   32 /   32 behavior-identical
crashes (exit not in {0,1} or nonempty stderr) across all mutant runs: 0
mutant id list sha256 6fe4686a9a708259c5f795a3229b94b21b6153c76de456079d3c6c8c34a779ee
TOTAL 1790 kill-rate mutants, 1790 killed, 0 survivors, kill rate 100%
```

- verifier input (certificate / file / argument) mutants: **1287/1287 killed (100%)**
- verifier source mutants: **89/89 killed (100%)**
- re-checker source mutants (claim literals + self-audit liveness): **414/414 killed (100%)**
- configuration equivalence audit: **32/32 `CONFIG_*` mutants behavior-identical to golden**
  (the `CONFIG_*` tables -- series truncation orders, Laurent depth, hypothesis-grid
  points -- are labeled "configuration (not claims)" in `independent_recheck.py`; a +1
  perturbation there is an equivalent mutant, so each must leave behaviour unchanged,
  which the harness enforces loudly, and they are excluded from the kill-rate denominator)
- survivors: **0**; crashes: **0** (the harness exits 0 with empty stderr).

### 11.5 R4 parity & SHA-256 manifest

`run_r4.sh` runs each of the three scripts under three interpreter modes
(`-I -B`, `-I -O -B`, `-I -B -W error`) and requires exit 0, empty stderr and
byte-identical stdout across the modes. Measured result: **9/9 runs exit 0 with empty
stderr; stdout parity per script: YES** (Python 3.14.8).

| script | stdout SHA-256 (all 3 modes) |
|---|---|
| `verify_conj33_complete.py` | `7f24944915bc61b7d34bd27cb705b76abdfbd188279f81978e0e17e8169f1a93` |
| `independent_recheck.py` | `b43a7510c515606fe008122f780ebe969919c913d12f662e813a3a47961a7e61` |
| `mutation_test.py` | `90c50c214afddfa9702a4e08d91aa489da44e6e1a44e2ce94fb57f66fad79eaf` |

Verifier final line: `ACCEPT (14 checks)`.

Use `SHA256SUMS` for the versioned files. The runner generates `R4.json` and
`R4_logs/` locally. Reproduce the checks with the following commands.

```sh
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 bash run_r4.sh   # 9/9, parity YES, 100% kills
sha256sum -c SHA256SUMS                                            # all OK
```
