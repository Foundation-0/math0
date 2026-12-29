# Determinants of spherical configurations: Woodbury–Schur duality, quotient-LP slack, and sharp spectral sandwiches

## Abstract

For unit vectors $u_1,\dots,u_N\in\mathbb R^d$ with Gram matrix $G=U^\top U$ and frame operator $S=UU^\top$ we study the many-body potential $\Phi_\lambda(U)=\log\det(I_N+\lambda G)=\log\det(I_d+\lambda S)$. We prove:

1. **LP–determinant pinch (Theorem 2).** The slack of any Delsarte certificate with $c_2>0$ controls $\|S-\frac Nd I\|_F$, and so squeezes $\det(I+\lambda G)$ between two explicit values that coincide exactly when the certificate is tight.
2. **Coherence sandwich (Theorem 3).** If $|\langle u_i,u_j\rangle|\le s$, then $\det(I+\lambda G)$ is at least an explicit two-level product. We characterise equality; besides equiangular tight frames (ETFs) it includes every ETF with one vector deleted.
3. **Obtuse spectral sandwich (Theorem 4, main result).** If $\langle u_i,u_j\rangle\le 0$ and $N=d+k$, $1\le k\le d$, the spectrum of $S$ lies, in majorization order, between that of $k$ mutually orthogonal regular simplices of balanced dimensions $\lfloor d/k\rfloor,\lceil d/k\rceil$ and that of $\lfloor N/2\rfloor$ orthogonal antipodal pairs. All equality cases are determined on both sides. This gives sharp bounds for $\det(I+\lambda G)$, every $e_m(S)$, and the frame potential.
4. **Multi-block version (Theorem 5).** For a union of $k$ obtuse blocks the Schur chain rule gives a sharp lower bound, attained by nested antipodal frames.
5. **Rank versus LP (Theorem 6).** At $(d,N,s)=(3,5,0)$ the pair-distribution LP of *every* degree returns only the Welch value $25/3$ for $\operatorname{tr}S^2$; the true minimum is $17/2$. This is the first pair $(d,k)$ with $k\nmid d$.

Section 9 separates classical from new material; Section 10 states what is machine-checked and what is proved only here.

## 0. Notation

$u_i\in S^{d-1}$, $d\ge2$, $U=[u_1,\dots,u_N]$, $g_{ij}=\langle u_i,u_j\rangle$, $m:=N/d$. Eigenvalues of $S$ are $\mu_1\ge\dots\ge\mu_d\ge0$, so $\sum\mu_i=\operatorname{tr}S=N$ and $\sum\mu_i^2=\operatorname{tr}S^2=\sum_{i,j}g_{ij}^2$. The **domain** of $U$ is $\{\lambda: I+\lambda S\succ0\}=\{\lambda>-1/\lambda_{\max}(G)\}$.

$P_k=P_k^{(d)}$ is the zonal (Gegenbauer) polynomial with $P_k(1)=1$; $P_0=1$, $P_1=t$, $P_2=\frac{dt^2-1}{d-1}$. Put $M_k=\sum_{i,j}P_k(g_{ij})$. Schoenberg's theorem gives $M_k\ge0$.

$x\prec y$ is majorization: equal sums, and each top-$j$ partial sum of $x$ is at most that of $y$. By Hardy–Littlewood–Pólya, $x\prec y$ iff $\sum h(x_i)\le\sum h(y_i)$ for all convex $h$; if $h$ is strictly convex and equality holds then $x$ is a permutation of $y$. "Obtuse" means $g_{ij}\le0$ for all $i\ne j$.

## 1. Woodbury–Schur duality and block calculus

**Theorem 1.** Partition $U=(U_1,\dots,U_k)$, $S_j=U_jU_j^\top$, $A_j=I_d+\lambda\sum_{i<j}S_i$, and let $\lambda$ be in the domain.

(a) $\det(I_N+\lambda G)=\det(I_d+\lambda S)$, and $e_r(G)=e_r(S)$ for all $r$ (both vanish for $r>\min(N,d)$).

(b) *Chain rule.* $\det(I_N+\lambda G)=\prod_{j=1}^k\det\big(I+\lambda U_j^\top A_j^{-1}U_j\big)$; the $j$-th factor is the Schur complement of blocks $<j$ in blocks $\le j$.

(c) *Leave-one-out.* If $\Sigma_j$ is the Schur complement of all other blocks, then $[(I+\lambda G)^{-1}]_{jj}=\Sigma_j^{-1}$ and
$$\sum_j\operatorname{tr}\Sigma_j^{-1}=N-d+\operatorname{tr}(I_d+\lambda S)^{-1}\ \ge\ N-d+\frac{d^2}{d+\lambda N},$$
with equality, for $\lambda\neq0$, iff $S=mI$.

(d) *Fischer.* For $\lambda>0$, $\det(I+\lambda G)\le\prod_j\det(I+\lambda U_j^\top U_j)$, with equality iff $U_i^\top U_j=0$ for all $i\ne j$.

(e) *Best target block.* Let $\lambda>0$, let $A=I+\lambda S_{\rm sens}$ have eigenvalues $a_1\le\dots\le a_d$, and define $\nu$ by $\sum_i(\nu-a_i)_+=\lambda n$. For any $n$ unit target vectors, the Schur complement satisfies $\det\Sigma_{T\mid{\rm sens}}\le\prod_i\max(\nu/a_i,1)$. The bound is attained iff $n\ge L:=\#\{i:a_i<\nu\}$.

*Proof.* (a) The block matrix $\begin{pmatrix}I_d&-\lambda U\\U^\top&I_N\end{pmatrix}$ has determinant $\det(I_N+\lambda U^\top U)$ and $\det(I_d+\lambda UU^\top)$ by its two Schur complements; compare coefficients of $\lambda^r$.
(b) $\det(A_j+\lambda U_jU_j^\top)=\det A_j\det(I+\lambda U_j^\top A_j^{-1}U_j)$ by (a) applied to $A_j^{-1}\lambda U_j$ and $U_j^\top$; telescope.
(c) The first claim is block inversion. For the trace, $(I+\lambda U^\top U)^{-1}=I-\lambda U^\top(I+\lambda S)^{-1}U$ and $\operatorname{tr}\lambda S(I+\lambda S)^{-1}=d-\operatorname{tr}(I+\lambda S)^{-1}$. Then use strict convexity of $x\mapsto1/(1+\lambda x)$ with $\sum\mu_i=N$.
(d) $A_j\succeq I$ gives $U_j^\top A_j^{-1}U_j\preceq U_j^\top U_j$. Equality of determinants of ordered positive matrices forces equality, so $(I-A_j^{-1})U_j=0$, and $\ker(I-A_j^{-1})=\ker\sum_{i<j}S_i$.
(e) Diagonalise $A$ and set $W=\operatorname{diag}(\max(\nu,a_i))\succeq\nu I$. Concavity of $\log\det$ gives, with $T$ the target frame operator,
$$\log\det(A+\lambda T)\le\log\det W+\operatorname{tr}W^{-1}(A+\lambda T)-d\le\log\det W+\sum_i\frac{a_i}{w_i}+\frac{\lambda n}{\nu}-d=\log\det W,$$
since $w_i-a_i=(\nu-a_i)_+$ is nonzero only where $w_i=\nu$. Equality forces $A+\lambda T=W$, so $\operatorname{rank}T=L\le n$. Conversely let $n\ge L$. Then $T=(W-A)/\lambda$ is PSD with trace $n$ and rank $L$. Write $T=VV^\top$ with $V\in\mathbb R^{d\times n}$. If some diagonal entry of $V^\top V$ is $<1$, another is $>1$; a plane rotation of these two columns makes one of them exactly $1$ and leaves $VV^\top$ unchanged. After at most $n-1$ rotations all columns are unit. ∎

## 2. The quotient-LP bridge

**Theorem 2.** Let $f=\sum_{k=0}^r c_kP_k$ be any polynomial.

(a) *Master identity.* For every configuration,
$$Nf(1)-c_0N^2=c_1\Big\|\sum_iu_i\Big\|^2+\frac{d\,c_2}{d-1}\Big\|S-\frac Nd I\Big\|_F^2+\sum_{k\ge3}c_kM_k+\sum_{i\ne j}\big(-f(g_{ij})\big).$$

(b) *Slack controls tightness.* Assume $c_1,c_3,\dots,c_r\ge0$, $c_2>0$, and $f(g_{ij})\le0$ for $i\neq j$ ($c_0$ may have any sign). Then
$$\|S-mI\|_F^2\le\frac{d-1}{d}\cdot\frac{N(f(1)-c_0N)}{c_2}.$$
If also $N\ge d$, there is a tight frame $V$ with $VV^\top=mI$ and $\|U-V\|_F^2\le(d-1)(f(1)-c_0N)/c_2$.

(c) *Pinch.* Under (b) put $\delta=\sqrt{N(f(1)-c_0N)/(d^2c_2)}$. For $\lambda>0$ with $1+\lambda(m-(d-1)\delta)>0$,
$$\big(1+\lambda(m+\delta)\big)^{d-1}\big(1+\lambda(m-(d-1)\delta)\big)\ \le\ \det(I_N+\lambda G)\ \le\ (1+\lambda m)^d .$$
If $c_0>0$ then $N\le f(1)/c_0$; when equality holds, $\delta=0$, both ends coincide, and $S=mI$.

*Proof.* (a) $\sum_{i,j}f(g_{ij})=\sum_kc_kM_k$ with $M_0=N^2$, $M_1=\|\sum u_i\|^2$, and
$$\tfrac{d-1}{d}M_2=\operatorname{tr}S^2-\tfrac{N^2}{d}=\|S-mI\|_F^2 .\tag{2.1}$$
Separate the diagonal terms $Nf(1)$.
(b) All other terms on the right are nonnegative. For the frame, $N\ge d$ lets us write $U=S^{1/2}W$ with $WW^\top=I_d$; take $V=\sqrt m\,W$. Then $\|U-V\|_F^2=\sum(\sqrt{\mu_i}-\sqrt m)^2\le\sum(\mu_i-m)^2/m$.
(c) The upper bound is AM–GM. The lower bound is Theorem 3(a), since (b) says $\operatorname{tr}S^2\le N^2/d+d(d-1)\delta^2$. ∎

The bridge runs *many-body → pair → LP*: the proof of Theorem 3 bounds $\log\det(I+\lambda S)$ below by $\alpha d+\beta N+\gamma\sum_{i,j}g_{ij}^2$ with $\gamma<0$. That is a pair potential, so a Delsarte certificate can bound it.

**Exact deficit.** Let $\tau=1+\lambda m$ and $Z=\frac\lambda\tau(S-mI)$, so $\operatorname{tr}Z=0$. On the domain, Taylor's formula applied to $\theta\mapsto-\log(1+\theta z)$ gives
$$\log\frac{(1+\lambda m)^d}{\det(I+\lambda G)}=\int_0^1(1-\theta)\,\big\|Z(I+\theta Z)^{-1}\big\|_F^2\,d\theta\ \ge\ \frac{\lambda^2\,\|S-mI\|_F^2}{2\tau^2\max\!\big(1,\max_i(1+\lambda\mu_i)/\tau\big)} .$$
The last step uses $-\log y+y-1\ge(y-1)^2/(2\max(1,y))$. So for $\lambda\ne0$ the upper bound in (c) is attained iff $U$ is a tight frame.

**Sharp instances.** In each case $f$ vanishes on all off-diagonal inner products, $c_0,c_2>0$, all $c_k\ge0$, and $N=f(1)/c_0$:

| configuration | $d$ | $f(t)$ | $N$ |
|---|---|---|---|
| regular simplex | any | $(t+\frac1d)(t+1)$ | $d+1$ |
| cross-polytope | any | $t(t+1)$ | $2d$ |
| icosahedron | 3 | $(t+1)(t^2-\frac15)$ | 12 |
| 24-cell (inner products restricted to $\{-1,\pm\frac12,0\}$) | 4 | $(t+1)(t+\frac12)t(t-\frac12)$ | 24 |
| $E_8$ roots | 8 | $(t+1)(t+\frac12)^2t^2(t-\frac12)$ | 240 |

The 24-cell row is a bound for codes with that finite inner-product set. Its $f$ is positive on part of $(-\frac12,0)$, so it does not prove a kissing bound.

## 3. The two-level window and the coherence sandwich

For $\lambda>0$ write $L(\delta)=(1+\lambda(m+\delta))^{d-1}(1+\lambda(m-(d-1)\delta))$.

**Theorem 3.** Let $\lambda>0$.

(a) *Window.* Let $\delta_*\ge0$ be given by $\operatorname{tr}S^2=\frac{N^2}{d}+d(d-1)\delta_*^2$. Then $\det(I+\lambda G)\le L(-\delta_*)$, and $\det(I+\lambda G)\ge L(\delta)$ for every $\delta\ge\delta_*$ with $1+\lambda(m-(d-1)\delta)>0$. Equality in the lower bound holds iff $\delta=\delta_*$ and $S$ has spectrum $\{(m+\delta)^{(d-1)},m-(d-1)\delta\}$; in the upper bound iff $S$ has spectrum $\{(m-\delta_*)^{(d-1)},m+(d-1)\delta_*\}$.

(b) *Coherence.* Suppose $|g_{ij}|\le s$ for $i\ne j$ and put $\delta_s^2=\dfrac{N(1+(N-1)s^2)-N^2/d}{d(d-1)}$, which is $\ge0$ (Welch). If $1+\lambda(m-(d-1)\delta_s)>0$, then
$$L(\delta_s)\le\det(I+\lambda G)\le(1+\lambda m)^d .$$
Equality on the left holds iff $|g_{ij}|=s$ for all $i\ne j$ and $S=(m+\delta_s)I-d\delta_s\,vv^\top$ for a unit vector $v$. Equivalently, $U$ is equiangular and adjoining the single vector $\sqrt{d\delta_s}\,v$ makes it a tight frame.

(c) *Equality families.* (i) ETFs ($\delta_s=0$). (ii) $N=d$, $0\le s\le\frac1{d-1}$, $g_{ij}=-s\,\varepsilon_i\varepsilon_j$ with signs $\varepsilon_i$; here $\delta_s=s$. (iii) Any ETF of $M\ge d+1$ vectors with one vector deleted; here $\delta_s=1/d$.

*Proof.* Let $\kappa(y)=\frac{\log y-(y-1)}{(y-1)^2}$, $\kappa(1)=-\frac12$. Then $\kappa'(y)=\frac{y-1/y-2\log y}{(y-1)^3}$. The numerator vanishes at $1$ and has derivative $(1-1/y)^2$, so $\kappa$ is strictly increasing on $(0,\infty)$; also $\kappa\le0$.

*Lower bound.* The case $\delta=0$ is trivial. Let $\delta>0$, $a=m+\delta$, $b=m-(d-1)\delta$, $A=1+\lambda a$, $B=1+\lambda b$, $x_i=(1+\lambda\mu_i)/A$, $\beta=B/A<1$. By Cauchy–Schwarz on the other $d-1$ deviations, $(\mu_i-m)^2\le\frac{d-1}{d}\sum_j(\mu_j-m)^2\le(d-1)^2\delta^2$. Hence $\mu_i\ge b$ and $x_i\ge\beta>0$. Monotonicity gives $\log x_i\ge(x_i-1)+\kappa(\beta)(x_i-1)^2$, with equality only for $x_i\in\{1,\beta\}$. Now $1-\beta=\lambda d\delta/A$, and
$$\sum(x_i-1)=\beta-1,\qquad\sum(x_i-1)^2=\frac{\lambda^2}{A^2}\Big(\sum(\mu_i-m)^2+d\delta^2\Big)\le(1-\beta)^2 .$$
Since $\kappa(\beta)<0$, summing gives $\sum\log x_i\ge\log\beta$, i.e. $\det\ge A^{d-1}B$. Equality needs $\delta=\delta_*$ and $\mu_i\in\{a,b\}$; the trace then forces multiplicities $d-1$ and $1$.

*Upper bound.* Replace $\delta$ by $-\delta_*$. Here $m-\delta_*\ge0$ because $\operatorname{tr}S^2\le N^2$. Now $x_i\le\beta$ with $\beta>1$, the pointwise inequality reverses, and $\sum(x_i-1)^2=(\beta-1)^2$ exactly.

(b) $\operatorname{tr}S^2=N+\sum_{i\ne j}g_{ij}^2\le N+N(N-1)s^2$, so $\delta_*\le\delta_s$; apply (a). This is Theorem 2(c) for $f=t^2-s^2$.

(c) (ii) $G=(1+s)I-sJ$ up to signs, so its spectrum is $(1+s)^{(d-1)},1-(d-1)s$. (iii) $S=\frac MdI-uu^\top$ has spectrum $(\frac Md)^{(d-1)},\frac Md-1$, and $m=\frac{M-1}d$. ∎

**Remarks.** For $N=d$ the lower bound is $(1+\lambda(1+s))^{d-1}(1+\lambda(1-(d-1)s))$, the symmetric case of the Brent–Osborn–Smith determinant bound. For $N>d$ one could still apply that bound to the $N\times N$ matrix. Whenever that bound is positive, it is the minimum of $\prod(1+\lambda x_i)$ over real $x\in\mathbb R^N$ with the same sum and square-sum budget: the lower-bound proof above, with $N$ in place of $d$, never uses $x_i\ge0$. The two-level vector of Theorem 3(b) padded with $N-d$ zeros is one such $x$. So Theorem 3(b) is at least as strong, and strictly stronger unless $N=d+1$, $s=1/d$. We do not classify all equiangular sets of type (b): this is the question of which Seidel matrices have spectrum $\{-\frac1s\,(N-d),\ \frac{a-1}s\,(d-1),\ \frac{b-1}s\,(1)\}$.

## 4. Obtuse configurations: the two-sided spectral sandwich

**Theorem 4.** Let $u_1,\dots,u_N\in S^{d-1}$ be obtuse. Then $N\le2d$. Let $p=\lfloor N/2\rfloor$, $\varepsilon=N-2p$, and
$$\Lambda^{+}=(2^{(p)},1^{(\varepsilon)},0^{(d-p-\varepsilon)}).$$
If $N=d+k$ with $1\le k\le d$, write $d=qk+\rho$, $0\le\rho<k$, and
$$\Lambda^{-}=\Big(\big(1+\tfrac1q\big)^{(q(k-\rho))},\ \big(1+\tfrac1{q+1}\big)^{((q+1)\rho)}\Big).$$
If $N\le d$ put $\Lambda^-=(1^{(N)},0^{(d-N)})$. Then
$$\boxed{\ \Lambda^-\prec\operatorname{spec}(S)\prec\Lambda^+\ }$$

*Equality on the left* holds iff $U$ is a union of $k$ mutually orthogonal regular simplices, $k-\rho$ of dimension $q$ and $\rho$ of dimension $q+1$ (for $N\le d$: iff $U$ is orthonormal).

*Equality on the right* holds iff $U$ consists of mutually orthogonal pieces of one of these forms: $p$ antipodal pairs, plus one further unit vector if $N$ is odd; or, for $N$ odd, $p-1$ antipodal pairs and one triple $\{e,e',-(\cos\theta\,e+\sin\theta\,e')\}$ with $e\perp e'$ and $0<\theta<\pi/2$.

**Corollary 4.1.** For $N=d+k$, $1\le k\le d$, and every $\lambda>-\frac12$,
$$(1+2\lambda)^{p}(1+\lambda)^{\varepsilon}\le\det(I_N+\lambda G)\le\Big(1+\lambda\tfrac{q+1}{q}\Big)^{q(k-\rho)}\Big(1+\lambda\tfrac{q+2}{q+1}\Big)^{(q+1)\rho}.$$
Moreover $e_r(\Lambda^+)\le e_r(S)\le e_r(\Lambda^-)$ for all $r$, and
$$(k-\rho)\Big(1+\frac1q\Big)+\rho\Big(1+\frac1{q+1}\Big)\le\sum_{i\ne j}g_{ij}^2\le2p,\qquad\lambda_{\max}(S)\ge1+\frac1{\lfloor d/k\rfloor},\quad\lambda_{\min}(S)\le1+\frac1{\lceil d/k\rceil}.$$

**Corollary 4.2 (where rank beats Welch/LP).** For $\lambda\ne0$ the upper bound in 4.1 is at most the Welch value $(1+\lambda N/d)^d$, with equality iff $k\mid d$. For $N>d$ and $\lambda>0$ both are below the rank-blind $N$-point value $(1+\lambda)^N$.

*Proof of 4.1 and 4.2.* $-\log(1+\lambda x)$ is convex on $[0,2]$, $-e_r$ is Schur-convex on $\mathbb R^d_{\ge0}$, and $x^2$ and the partial sums are covered by majorization. The constant vector $(N/d)^{(d)}$ is majorized by every vector with the same sum, and equals $\Lambda^-$ iff $\rho=0$. Finally $x\log(1+\lambda N/x)$ is strictly increasing in $x$. ∎

**Proof of Theorem 4.**

*Structure lemma (classical).* Join $i,j$ if $g_{ij}\ne0$ and let $C$ be a connected component. Then $\operatorname{rank}(u_i)_{i\in C}\ge|C|-1$. Indeed, let $\sum_Cx_iu_i=0$ with $x\ne0$. As $g_{ij}\le0$ off the diagonal, $\|\sum|x_i|u_i\|^2\le\|\sum x_iu_i\|^2=0$. If $x_l=0$, pairing $\sum|x_i|u_i=0$ with $u_l$ gives $\sum_i|x_i|g_{il}=0$, a sum of nonpositive terms, so $l$ has no neighbour in $\operatorname{supp}x$. Connectedness forces $\operatorname{supp}x=C$. So every nonzero dependency has full support, and the dependency space has dimension $\le1$. Distinct components span orthogonal subspaces.

*Right side.* For a unit vector $x$, $x^\top Gx+|x|^\top G|x|=\sum_{i,j}(x_ix_j+|x_ix_j|)g_{ij}\le2\sum x_i^2=2$, and $|x|^\top G|x|\ge0$. Hence
$$\lambda_{\max}(S)=\lambda_{\max}(G)\le2 .\tag{4.1}$$
So $N=\operatorname{tr}S\le2d$, and a vector in $[0,2]^d$ with sum $N$ has top-$j$ sums at most $\min(2j,N)$; that is, it is $\prec\Lambda^+$.

*Left side, $N\le d$.* $S$ and $G$ have the same nonzero spectrum, and $\operatorname{spec}(S)$ is $\operatorname{spec}(G)$ padded by $d-N$ zeros. $\operatorname{spec}(G)$ has mean $1$, so Jensen gives the claim; equality iff $G=I$.

*Left side, $N=d+k$.* Let $h$ be convex on $[0,\infty)$. Let the dependent components have ranks $r_1,\dots,r_c$ (sizes $r_j+1$), let the independent ones have total size $a$, and let $z=d-a-\sum r_j$. Counting vectors, $c=k+z$. Within a component of size $n$ and rank $r$ the $r$ nonzero eigenvalues have sum $n$, so by Jensen
$$\sum_ih(\mu_i)\ge z\,h(0)+a\,h(1)+\sum_{j=1}^{c}r_jh\big(1+\tfrac1{r_j}\big).\tag{4.2}$$
Now apply three further convexity steps.
 1. $h(0)+r\,h(1+\frac1r)\ge(r+1)h(1)$. Use it on $z$ of the dependent components, leaving $k$ of them and $z=0$.
 2. $a\,h(1)+r\,h(1+\frac1r)\ge(r+a)\,h(1+\frac1{r+a})$. This absorbs all independent directions into one dependent component. Now $k$ ranks remain, with $\sum r_j=d$.
 3. $r\mapsto r\,h(1+\frac1r)$ is convex on $(0,\infty)$, being the perspective $(r,t)\mapsto r\,h(t/r)$ restricted to $t=r+1$. So the sum over $k$ positive integers with sum $d$ is smallest when they differ by at most $1$.

This is $\sum h(\Lambda^-)$, which proves $\Lambda^-\prec\operatorname{spec}(S)$.

*Equality on the left.* Take $h$ strictly convex. Steps 1 and 2 are strict when used, since $0,1,1+\frac1r$ are distinct. In step 3 the function is strictly convex because $1+\frac1r$ is injective, so the ranks are the balanced ones. Equality in (4.2) makes each component a tight frame of $r+1$ unit vectors in $\mathbb R^r$. Then $G_C=\frac{r+1}r(I-vv^\top)$ with $v$ a unit vector. The unit diagonal gives $v_i^2=\frac1{r+1}$, so $g_{ij}=\pm\frac1r$, hence $-\frac1r$: a regular simplex. The converse is a direct computation.

*Equality on the right.* Now $\operatorname{spec}(G)\subset\{0,1,2\}$ with $2$ occurring $p$ times and $1$ occurring $\varepsilon$ times. Let $Gx=2x$, $x$ supported on a component $C$. Equality in the proof of (4.1) gives $G|x|=0$, so $C$ is dependent and $|x|$ has full support; it also gives $x_ix_j<0$ whenever $g_{ij}\ne0$. By connectedness $x$ is unique up to scale. So each component has eigenvalue $2$ at most once, and only if it is dependent. An independent component therefore has all eigenvalues $1$ and is a single vector. A dependent one of size $n$ has eigenvalue $0$ once, $2$ exactly $t\le1$ times, and $1$ exactly $o$ times, with $n=1+t+o=2t+o$. So $t=1$ and $n=2+o$, where $o\le\varepsilon\le1$. Size $2$ is an antipodal pair. Size $3$ has $\operatorname{tr}G_C^2=5$, so $\sum_{i<j}g_{ij}^2=1$; then $0=\det G_C=1-1+2g_{12}g_{13}g_{23}$, so one inner product vanishes, giving the stated triple. The converse: $S=I+u_3u_3^\top$ on the plane of the triple. ∎

**Graph form.** A nonnegatively weighted graph without isolated vertices has normalized Laplacian $I-D^{-1/2}BD^{-1/2}$. This is the Gram matrix of an obtuse unit configuration of rank $N-\#\text{components}$. So Theorem 4 says: *among such graphs on $N$ vertices with at least $k$ components, the normalized Laplacian spectrum is least, in majorization order, exactly at the disjoint union of $k$ balanced cliques (the complement of a Turán graph), each clique with constant edge weight.* In this language (4.1) is the classical bound $\lambda_{\max}\le2$.

**Dual certificate.** For $h(x)=-\log(1+\lambda x)$, $\lambda>0$, steps 1–3 combine into one linear certificate, which is how the Lean proof runs. Let $\varphi(r)=r\log(1+\lambda(1+\frac1r))$, $\beta=\varphi(q+1)-\varphi(q)$, $\alpha=\varphi(q)-q\beta$. Then $\varphi(r)\le\alpha+\beta r$ for all integers $r\ge1$, $\log(1+\lambda)\le\beta$, and $\alpha\le\beta$. Summing over components,
$$\log\det(I+\lambda G)\le\beta N-(\beta-\alpha)\dim\ker G,\qquad\dim\ker G\ge N-d .$$

## 5. Rigidity and stability at the cross-polytope

The certificate $f=t(1+t)$ in Theorem 2(a) gives, for **every** configuration,
$$\|S-mI\|_F^2+\Big\|\sum u_i\Big\|^2+\sum_{i\neq j}\big(-g_{ij}(1+g_{ij})\big)=\frac{N(2d-N)}d.\tag{5.1}$$

**Corollary 5.1.** (i) If $N=2d$ and $U$ is obtuse, then $S=2I$, $\sum u_i=0$ and $g_{ij}\in\{0,-1\}$ for $i\ne j$: $U$ is a cross-polytope.
(ii) If $N=2d$ and $g_{ij}\le s$ for $i\neq j$, with $s\ge0$, then
$$\|S-2I\|_F^2+\Big\|\sum u_i\Big\|^2+\sum_{g_{ij}<0}|g_{ij}|(1-|g_{ij}|)\le2d(2d-1)\,s(1+s).$$
So all moments, and each negative inner product relative to $\{0,-1\}$, are $O(d^2s)$-close to those of the cross-polytope.

*Proof.* For $N=2d$ the right side of (5.1) is $0$. In (i) all terms on the left are $\ge0$. In (ii) move the at most $N(N-1)$ terms with $g_{ij}>0$ to the right; each is at most $s(1+s)$. ∎

## 6. Unions of obtuse blocks

**Theorem 5.** Let $U=(U_1,\dots,U_k)$ with each $U_j$ obtuse of size $n_1\ge\dots\ge n_k$. (Equivalently, the graph $\{ij:g_{ij}>0\}$ is properly $k$-coloured.)

(a) $\lambda_{\max}(S)\le2k$ and $N\le2kd$.

(b) $\operatorname{spec}(S)\prec w$, where $w_i=\sum_j\big[\min(2i,n_j)-\min(2i-2,n_j)\big]$ for $1\le i\le d$. So $\det(I+\lambda G)\ge\prod_i(1+\lambda w_i)$ for $\lambda>-\frac1{2k}$.

(c) *Conditional Schur bound.* For $\lambda\ge0$ and each $j$, whatever the order of the blocks,
$$\det\big(I+\lambda U_j^\top A_j^{-1}U_j\big)\ge\Big(\frac{1+2j\lambda}{1+2(j-1)\lambda}\Big)^{n_j/2},\qquad\det(I+\lambda G)\ge\prod_{j=1}^k\Big(\frac{1+2j\lambda}{1+2(j-1)\lambda}\Big)^{n_j/2}.$$

(d) For $\lambda>-\frac1{2k}$, $(1+2k\lambda)^{N/(2k)}\le\det(I+\lambda G)\le(1+\lambda N/d)^d$. If $N=2kd$ both are equalities.

(e) *Sharpness.* (b) is attained for all $n_1\ge\dots\ge n_k$ with $n_j\le2d$, by nested blocks $U_j=\{\pm e_1,\dots,\pm e_{\lfloor n_j/2\rfloor}\}$ together with $e_{\lceil n_j/2\rceil}$ when $n_j$ is odd. If all $n_j$ are even, the same example attains (c).

*Proof.* By (4.1) $0\preceq S_j\preceq2I$, and $\operatorname{tr}S_j=n_j$. This gives (a). Ky Fan's inequality gives $\sum_{i\le l}\mu_i(S)\le\sum_j\sum_{i\le l}\mu_i(S_j)\le\sum_j\min(2l,n_j)=\sum_{i\le l}w_i$, with equality at $l=d$ since $n_j\le2d$; this is (b).
(c) $A_j\preceq(1+2(j-1)\lambda)I$, so $\det(I+\lambda U_j^\top A_j^{-1}U_j)\ge\det(I+\lambda_jU_j^\top U_j)$ with $\lambda_j=\lambda/(1+2(j-1)\lambda)$. For $B=2$, concavity of $\log$ on $[0,B]$ gives $\log(1+\lambda_j\mu)\ge\frac\mu B\log(1+\lambda_jB)$. Summing over the spectrum of $S_j$, the determinant is $\ge(1+2\lambda_j)^{n_j/2}$, and $1+2\lambda_j=\frac{1+2j\lambda}{1+2(j-1)\lambda}$. Multiply by Theorem 1(b).
(d) is the same chord argument with $B=2k$ applied to $S$; at $N=2kd$ the two ends agree.
(e) In the example $S=\sum_jS_j$ is diagonal with entries $w_i$. For even $n_j$ the value $2j$ has multiplicity $(n_j-n_{j+1})/2$ (with $n_{k+1}=0$), and $\prod_j(1+2j\lambda)^{(n_j-n_{j+1})/2}$ telescopes to (c). ∎

## 7. The minimal obstruction: rank information invisible to the pair LP

For $N$ points with inner products in $[-1,s]$ the **pair LP** ranges over positive measures $\nu$ on $[-1,s]$ of mass $N-1$ with $1+\int P_k\,d\nu\ge0$ for all $k\ge1$. Every Delsarte certificate, of any degree, is a dual solution of it.

**Theorem 6.** For $(d,N,s)=(3,5,0)$ the minimum of $\operatorname{tr}S^2=N(1+\int t^2d\nu)$ over the pair LP is $25/3=N^2/d$. The minimum over actual obtuse configurations is $17/2$, attained only by an antipodal pair orthogonal to an equilateral triangle. Correspondingly, for $\lambda>0$,
$$\det(I+\lambda G)\le(1+2\lambda)\big(1+\tfrac32\lambda\big)^2=\big(1+\tfrac53\lambda\big)^3-\tfrac1{12}\lambda^2-\tfrac7{54}\lambda^3 .$$
No pair $(d,k)$ with $d\le3$, $1\le k\le d$, other than $(3,2)$ has $k\nmid d$.

*Proof.* The value $17/2$ and the determinant bound are Theorem 4 with $q=\rho=1$, $k=2$. The LP value is $\ge N^2/d$ by $k=2$. For attainment take
$$\nu=\tfrac12\delta_{-1}+\tfrac32\delta_{-1/3}+2\delta_0 .$$
Its mass is $4$ and $5(1+\frac12+\frac32\cdot\frac19)=\frac{25}3$. We must show $m_k:=1+\frac{(-1)^k}2+\frac32P_k(-\frac13)+2P_k(0)\ge0$ for all $k$. For $k\le12$ this is a finite exact computation, with $m_1=m_2=m_5=0$. For $k\ge12$, Laplace's integral $P_k(t)=\frac1\pi\int_0^\pi(t+i\sqrt{1-t^2}\cos\phi)^kd\phi$ gives $|P_k(t)|\le B_{12}(t)$, where
$$B_K(t)=\frac1\pi\int_0^\pi\big(t^2+(1-t^2)\cos^2\phi\big)^{K/2}d\phi=\sum_{j=0}^{K/2}\binom{K/2}jt^{K-2j}(1-t^2)^j\,4^{-j}\binom{2j}j,$$
because the integrand's base is $\le1$. Exact evaluation gives $\frac12-\frac32B_{12}(\frac13)>0$, which settles odd $k$ (where $P_k(0)=0$), and $\frac32-\frac32B_{12}(\frac13)-2B_{12}(0)>0$, which settles even $k$. ∎

So no Delsarte certificate of any degree can rule out a five-point obtuse tight frame in $\mathbb R^3$, although none exists. We claim this LP gap only for $(3,5,0)$. We do not know the LP value for general $k\nmid d$, and we make no claim about 3-point semidefinite bounds.

## 8. Sharpness boundaries

* **The obtuse hypothesis is needed.** Some five-point sets in $\mathbb R^3$ with positive inner products exceed the bound of Theorem 6 (exhibited by the oracle).
* **$\delta_s$ cannot be lowered.** At an ETF minus one vector, Theorem 3(b) fails for any smaller $\delta$.
* **Balance matters.** For fixed $k$ every unbalanced splitting into simplices has strictly smaller determinant, for each $\lambda\neq0$ in the domain.
* **$c_2>0$ is needed in Theorem 2(b).** For $f=t-s$ with $s<0$ the slack sees only the centroid; $N\le d$ vectors with $g_{ij}=s$ (possible for $|s|\le\frac1{N-1}$) are far from tight.
* **Odd $N$ on the right of Theorem 4 is not rigid:** there is a one-parameter family of extremals.

## 9. What is classical and what is new

Labels: **N0** classical; **N1** a new form, combination or explicit constant obtained from known tools; **N2** we did not find the statement in the literature. N2 records a limited search (nine web queries and partial reads of four papers), not a proof of novelty. Expert checking is needed before any priority claim.

| Statement | Label | Nearest known results |
|---|---|---|
| Thm 1(a)–(d) | N0 | Sylvester, Woodbury, Schur, Fischer |
| Thm 1(e) water-filling | N0/N1 | optimal CDMA sequences (Viswanath–Anantharam 1999) |
| Welch bound, $N\le f(1)/c_0$, identity (2.1) | N0 | Welch; Delsarte–Goethals–Seidel; Benedetto–Fickus |
| Thm 2 slack ⇒ frame deficit ⇒ determinant pinch | N1 | slack identities are standard; we did not find the determinant pinch |
| Thm 3(a) window | N0/N1 | extremising $\sum h(\mu_i)$ at two fixed power sums (Cirtoaje's equal-variable method) |
| Thm 3(b) at $N=d$ | N0 | Brent–Osborn–Smith 2015 |
| Thm 3(b),(c) for $N>d$, ETF minus one vector | N1/N2 | none found |
| Structure lemma, $N\le2d$, bound (4.1) | N0 | Rankin; W. Kuperberg 2007; Chung, *Spectral Graph Theory* |
| **Thm 4**, both majorizations with all equality cases | **N2** | Kuperberg: splitting into $k$ orthogonal pieces. Dragnev–Musin: balanced simplices for $k=2$, logarithmic *pair* energy. Musin: majorization of pairwise *distances*. None treats Gram or frame-operator spectra |
| Cor. 5.1(i) | N0 | uniqueness of the $2d$-point code at angle $\pi/2$ |
| Cor. 5.1(ii) | N1 | none found |
| Thm 5(a),(d) | N1 | subadditivity of $\lambda_{\max}$ |
| Thm 5(b),(c),(e) | N1/N2 | Ky Fan plus (4.1); we did not find the nested extremal statement |
| **Thm 6** explicit all-degree LP solution | **N2** | none found |

*Limits of the search.* Musin's paper and Dragnev–Musin's were read through an HTML conversion, verbatim for the main theorems and only in summary for later sections. The body of Das–Sun (ELA 29, 2015) on normalized Laplacian spectral radius and energy could not be read; its abstract concerns connected graphs.

## 10. Verification status

| Statement | Lean 4 (`SphericalSchurLPTheorem.lean`) | Exact oracle |
|---|---|---|
| Thm 1(a) | `woodbury_det`, `gram_frame_det` | yes, with $e_r$ |
| Thm 1(b),(d) | `block_chain` ($\lambda\ge0$), `block_fischer` ($\lambda\ge0$, inequality) | yes |
| Thm 1(c) | `resolvent_trace` ($\lambda\ge0$, trace identity) | yes |
| Thm 1(e) | not formalized | upper bound only |
| (2.1), Thm 2(a),(b),(c) | `frame_deficit`, `lp_master_identity`, `lp_slack_frame`, `lp_det_pinch`, `lp_bound` | yes |
| Thm 2(b) nearby tight frame; exact deficit integral | not formalized | not in oracle |
| Upper bound and equality iff tight, on the full domain | `det_upper`, `det_upper_eq_iff` | yes |
| Thm 3(a) lower, 3(b) lower inequality | `window_lower`, `det_lower_window`, `coherence_det_lower` | yes |
| Thm 3(a) upper; equality cases of 3(a),(b) | not formalized | families of 3(c) |
| Thm 4, right: $\lambda_{\max}\le2$, $N\le 2d$, $(1+2\lambda)^{N/2}\le\det$ | `obtuse_bessel`, `blocks_card_le`, `blocks_det_lower` ($k=1$) | yes, with odd-$N$ refinement |
| Thm 4, left: determinant form, $\lambda>0$ | `turan_det_upper` | yes, with all $e_r$ and $\operatorname{tr}S^2$ |
| Thm 4: full majorization; equality classification | not formalized | consequences and extremal examples |
| (5.1), Cor. 5.1(i), (ii) without the last sum | `orthoplex_identity`, `crosspolytope_rigid`, `crosspolytope_stable` | yes |
| Thm 5(a),(c),(d) | `blocks_card_le`, `nested_blocks_lower`, `blocks_det_lower` | yes, with (b),(e) |
| Thm 6 determinant bound | `five_obtuse_in_R3` | yes |
| Thm 6 LP solution | not formalized | yes, all degrees via $B_{12}$ |

In Lean, zonal terms of degree $\ge3$ enter through the hypothesis `hr : 0 ≤ ∑ i, ∑ j, r (gramM u i j)`, because Schoenberg's theorem is not in Mathlib. Degrees $0,1,2$ are proved, which covers $f=t^2-s^2$ and $f=t(1+t)$ without extra hypotheses. The oracle tests finitely many exact instances; it supports the general proofs but does not replace them. The $E_8$ determinant on the $240$-point side is checked modulo two primes, while $S=30I$ is checked exactly.

## References

Bibliographic details for Brent–Osborn–Smith, Das–Sun, Dragnev–Musin, Kuperberg and Musin were seen in the search; the others are cited from memory and should be checked before publication.

* J. J. Benedetto, M. Fickus, *Finite normalized tight frames*, Adv. Comput. Math. 18 (2003).
* R. P. Brent, J. H. Osborn, W. D. Smith, *Note on best possible bounds for determinants of matrices close to the identity matrix*, Linear Algebra Appl. 466 (2015), 21–26.
* F. R. K. Chung, *Spectral Graph Theory*, AMS, 1997.
* V. Cirtoaje, *The equal variable method*, J. Inequal. Pure Appl. Math. 8 (2007).
* K. C. Das, S. Sun, *Extremal graph on normalized Laplacian spectral radius and energy*, Electron. J. Linear Algebra 29 (2015).
* P. Delsarte, J.-M. Goethals, J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6 (1977).
* P. D. Dragnev, O. R. Musin, *Log-optimal $(d+2)$-configurations in $d$-dimensions*, arXiv:1909.09909.
* W. Kuperberg, *Optimal arrangements in packing congruent balls in a spherical container*, Discrete Comput. Geom. 37 (2007).
* A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of Majorization and Its Applications*, Springer, 2011.
* O. R. Musin, *Majorization and minimal energy on spheres*, arXiv:2001.04067.
* R. A. Rankin, *The closest packing of spherical caps in $n$ dimensions*, Proc. Glasgow Math. Assoc. 2 (1955).
* I. J. Schoenberg, *Positive definite functions on spheres*, Duke Math. J. 9 (1942).
* P. Viswanath, V. Anantharam, *Optimal sequences and sum capacity of synchronous CDMA systems*, IEEE Trans. Inform. Theory 45 (1999).
* L. R. Welch, *Lower bounds on the maximum cross correlation of signals*, IEEE Trans. Inform. Theory 20 (1974).
