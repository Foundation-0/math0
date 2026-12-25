# Proofs

$\mathbb K$ is $\mathbb R$ or $\mathbb C$, $H(u,\beta)=I-\beta uu^*$, and $s=\lVert u\rVert^2$. Lean names are in `code`.

## 1. Reflectors (`Reflector.lean`)

**Product rule.** Since $(uu^*)^2=s\,uu^*$,
$$H(u,\beta)H(u,\beta')=H(u,\ \beta+\beta'-\beta\beta's)$$
(`householder_mul`). Also $H(u,\beta)^*=H(u,\bar\beta)$, and for $u\ne0$, $H(u,\beta)=I$ iff $\beta=0$.

**Unitarity.** Both $H^*H$ and $HH^*$ equal $H(u,\ \beta+\bar\beta-|\beta|^2s)$. For $u\ne0$ this is $I$ iff $\beta+\bar\beta=|\beta|^2s$ (`householder_unitary_iff`). For $s=1$, $|1-\beta|^2=1-(\beta+\bar\beta)+|\beta|^2$, so the condition is $|1-\beta|=1$.

**Determinant.** $\det(I-\beta uu^*)=1-\beta u^*u$ by $\det(I-AB)=\det(I-BA)$ (`det_householder`).

**Spectrum** ($s=1$). $Hu=(1-\beta)u$, and $Hw=w$ if $\langle u,w\rangle=0$. For $\mu\ne1$, $\mu I-H(u,\beta)=(\mu-1)H(u,-\beta/(\mu-1))$, whose determinant vanishes iff $\mu=1-\beta$. For $\mu=1$ the matrix is $\beta uu^*$, which is singular in dimension at least two (`spectrum_householder`). In dimension one the spectrum is $\{1-\beta\}$.

**Real and complex.** With $s=1$ the product rule reads $1-(\beta+\beta'-\beta\beta')=(1-\beta)(1-\beta')$. Over $\mathbb R$, $|1-\beta|=1$ leaves $\beta\in\{0,2\}$, and $H(u,2)^2=H(u,0)=I$ (`householder_real_obstruction`).

Over $\mathbb C$, $z\mapsto H(u,1-z)$ is an injective continuous homomorphism from the circle group onto the unitary reflectors along $u$ (`phaseHom_embedding`).

## 2. Compact WY (`CompactWY.lean`)

**Merge.** For blocks of any width, expanding the product gives the identity in `wy_merge`.

$$(I-U_1T_1U_1^*)(I-U_2T_2U_2^*)=I-[U_1\ U_2]\begin{pmatrix}T_1&-T_1U_1^*U_2T_2\\0&T_2\end{pmatrix}[U_1\ U_2]^*$$

One reflector is the case $U=[u]$, $T=[\beta]$. Appending it gives the recurrence (`wyT_succ`), and induction gives $Q_r=I-U_rT_rU_r^*$ for arbitrary vectors and scalars (`householder_product_wy`). $T$ is upper triangular with diagonal $\beta_1,\dots,\beta_r$.

**Orthogonality identity.** Write $G=U^*U$, $C=U_1^*U_2$ and $X=-T_1CT_2$, and suppose $T_i+T_i^*=T_i^*G_iT_i$. The blocks of $T^*GT$ are

- The top right block is $T_1^*G_1X+T_1^*CT_2=-(T_1+T_1^*)CT_2+T_1^*CT_2=X$.
- The bottom right block is $X^*G_1X+X^*CT_2+T_2^*C^*X+T_2^*G_2T_2=T_2+T_2^*$, because the first three terms cancel in the same way.

So the merge preserves the identity (`wy_merge_gram`), and likewise $T+T^*=TGT^*$. For one column it says $\beta+\bar\beta=|\beta|^2\lVert u\rVert^2$, which is unitarity when $u\ne0$ (`householder_wy_orthogonality`). If all $\beta_j\ne0$, multiplying by $T^{-*}$ and $T^{-1}$ gives $T^{-1}+T^{-*}=U^*U$.

For $u_1=0$, $\beta_1=1$ the factor is $I$, but $T+T^*=[2]$ and $T^*GT=[0]$. This is consistent with $Q$ being unitary, since unitarity gives only $U(T+T^*-T^*GT)U^*=0$.

## 3. Reassociation (`KetBra.lean`)

Applying $\sum_jv_jk_j^*$ to $q$ gives $\sum_jv_j\langle k_j,q\rangle$. For $m$ queries this is $(VK^*)Q=V(K^*Q)$.

The two orders are written as programs whose only charged step is one multiply-add, so a product of an $a\times b$ and a $b\times c$ matrix costs $abc$. The totals are $mnd+dmn=mn(2d)$ and $nd^2+md^2$ (`ket_bra_operation_counts`).

Dividing by $d\ge1$, the second is smaller iff
$$d(m+n)<2mn,$$
that is, iff $d$ is below the harmonic mean of $m$ and $n$ (`ket_bra_crossover`). For $m=n$ this is $d<n$. For fixed $m$ it never happens if $2m\le d$, and otherwise it happens iff $n>dm/(2m-d)$.

## 4. Impulse trains (`Oscillator.lean`, `Selectivity.lean`)

Let $\lambda=e^{-\gamma}e^{i\omega}$ and $z_{t+1}=\lambda z_t+\alpha p_t$.

**Bound.** Induction gives $z_T=\alpha\sum_{t<T}\lambda^{T-1-t}p_t$. If $|z_T|\le|\alpha|/(1-e^{-\gamma})$, then $|z_{T+1}|\le e^{-\gamma}|\alpha|/(1-e^{-\gamma})+|\alpha|=|\alpha|/(1-e^{-\gamma})$. At $\omega=0$ with an impulse at every step the bound is the limit (`bibo_bound_sharp`).

**Steady state.** Between impulses $z$ is multiplied by $\lambda$, so $z_{mP+1}=\alpha\sum_{k=0}^m\lambda^{Pk}\to\alpha/(1-\lambda^P)$. Also $|1-re^{i\theta}|^2=1-2r\cos\theta+r^2$. The value right after an impulse is the largest in its cycle (`amplitude_le_after_impulse`).

**Real multipliers.** For $\gamma>0$ and $\alpha\ne0$, the amplitude $A(P)=|\alpha|/(1-e^{-\gamma P})$ at $\omega=0$ is strictly decreasing. For any real $\lambda=x$ and $P\ge3$, $x^P\le|x|^P<x^2$, so $A(P)<A(2)$ (`real_multiplier_obstruction`).

**Period against half-period.** Let $\omega=2\pi/(2h)$ and $r=e^{-\gamma h}$ for $\gamma>0$ and $h\ge1$. Assume $\alpha\ne0$ so the amplitude ratios are defined. The phases $e^{i\omega\cdot2h}=1$ and $e^{i\omega h}=-1$ give the following ratios, with $A_0$ denoting the amplitude at zero frequency.

$$\frac{A(2h)}{A(h)}=\frac{1+r}{1-r^2}=\frac1{1-r}>1,\qquad\frac{A_0(2h)}{A_0(h)}=\frac{1-r}{1-r^2}=\frac1{1+r}<1.$$

Their quotient is $\frac{1+r}{1-r}=\coth(\gamma h/2)$, stated in Lean as $\cosh/\sinh$. The comparison holds for every $r\in(0,1)$. As $\gamma\to0^+$ the first ratio tends to infinity and is asymptotic to $1/(\gamma h)$ (`selectivity_ratio_asymptotics`).

**All periods.** With $\gamma>0$ and $\alpha\ne0$, let $\omega=2\pi/P^*$ and $\rho=e^{-\gamma P}$. If $P$ is a larger multiple of $P^*$, then $1-e^{-\gamma P}>1-e^{-\gamma P^*}$. If $P^*\nmid P$, then $c=\cos\omega P\le\cos\omega$.

- If $c\le0$, then $1-2\rho c+\rho^2>1$.
- If $c>0$, then $1-2\rho c+\rho^2\ge1-c^2\ge\sin^2\omega$.

So $P^*$ is the unique maximizer if $\cos\omega\le0$ or $1-e^{-\gamma P^*}<\sin\omega$ (`resonant_global_max`). For $P^*=6$, $e^{-\gamma}=\frac12$ the squared denominators are $\frac34$ at $P=1$ and $(\frac{63}{64})^2$ at $P=6$, so period $1$ wins (`resonance_not_global_max`).

## 5. Crest factor (`CrestFactor.lean`)

If all $m$ blocks are unit vectors in $\mathbb R^k$, the mean square is $m/(mk)=1/k$. Coordinates are at most $1$ in absolute value, so the crest factor is at most $\sqrt k$. Equality needs a coordinate $\pm1$, which forces the rest of that block to vanish: the block is $\pm e_j$ (`product_sphere_crest_bound`).

For any nonzero $x\in\mathbb R^N$, $\max|x_i|\le\lVert x\rVert=\sqrt N\,\mathrm{RMS}(x)$, with equality at $e_1$. With $N=mk$ the two sharp ceilings have ratio $\sqrt m$ (`crest_ceiling_reduction`). The product lies on the sphere of radius $\sqrt m$. Rescaling it to the unit sphere preserves the crest factor (`crest_smul`).

For $k=3$, the ceiling $\sqrt 3$ lies between $1.732$ and $1.733$ because $1.732^2=2.999824<3<3.003289=1.733^2$.

## 6. Grid rounding (`GridRounding.lean`)

If each coordinate moves by at most $1/(2L)$, a block moves by at most $\sqrt k/(2L)$ and the relative squared error is at most $\frac{m\,k/(4L^2)}m=\frac k{4L^2}$ (`sphere_uniform_grid_error`). Nearest-point rounding $c\mapsto\mathrm{round}(Lc)/L$ satisfies the hypothesis and stays in $[-1,1]$ (`gridRound_spec`).

**Parity gap.** Let $v$ be a unit vector, $Y_j=2Lv_j$, and let $n_j/L$ be the chosen grid point, so $|Y_j-2n_j|\le1$. Let $o_j=2n_j\pm1$ be the midpoint on the same side of $2n_j$ as $Y_j$. With $t_j=|Y_j-o_j|\in[0,1]$ the error in coordinate $j$ is $(1-t_j)/(2L)$.

Since $\sum o_j^2\equiv k\pmod4$ and $\sum Y_j^2=4L^2$, for $4\nmid k$ the two sums differ by at least $1$. Bounding each squared difference gives
$$1\le\Big|\sum_j(o_j^2-Y_j^2)\Big|\le(4L+1)\sum_jt_j .$$

Because $(1-t)^2\le1-t$ on $[0,1]$, the squared error of the block is at most
$$\frac{k-\sum t_j}{4L^2}\le\frac{k-\frac1{4L+1}}{4L^2}$$
(`parity_gap`). For $k=4$ and odd $L$ the vector $(\frac12,\frac12,\frac12,\frac12)$ attains $k/(4L^2)$ (`grid_error_attained_dim_four`).

For $k=3$, $L=127$ the plain bound is $3/64516=4.65001\ldots\cdot10^{-5}$ and the refined one is $\frac{1526}{509\cdot64516}=4.64696\ldots\cdot10^{-5}$ (`bloch_grid_error_127`).
