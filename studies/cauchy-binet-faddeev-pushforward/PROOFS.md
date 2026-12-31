# Proofs

Let $R$ be a commutative ring and let $u\in R^{N\times d}$ have the points $u_i$ as rows. Write $W=\mathrm{diag}(w)$, $S=\sum_iw_iu_iu_i^\top=u^\top Wu$, $G=uu^\top$, and $e_k(S)=[\lambda^k]\det(I+\lambda S)$ (`detCoeff`).

## 1. Weighted expansion (`Basic.lean`, `CauchyBinet.lean`)

The proof uses the Weinstein–Aronszajn identity and the principal-minor expansion from Mathlib.

- (WA) $\det(I+AB)=\det(I+BA)$ for rectangular $A,B$, hence $e_k(AB)=e_k(BA)$ (`detCoeff_mul_comm`).
- (PM) $e_k(M)$ is the sum of the $k\times k$ principal minors of $M$.

**Cauchy–Binet.** Let $A$ be $p\times n$ and $B$ be $n\times p$. The top coefficient is $\det(AB)=e_p(AB)=e_p(BA)$. By (PM) this is $\sum_{|J|=p}\det\bigl((BA)_{J,J}\bigr)=\sum_J\det(B_J)\det(A_J)$ (`cauchy_binet`).

**Weighted expansion.** $e_p(S)=e_p(u^\top\cdot Wu)=e_p(WG)$, and $(WG)_{I,I}=W_I\,G_I$, so each principal minor is $\bigl(\prod_{i\in I}w_i\bigr)\det G_I$ (`weighted_cauchy_binet_charpoly`).

**Ordered tuples.** A tuple with a repeated index gives a Gram matrix with two equal rows, so its determinant is $0$. The other $p$-tuples are the $p!$ enumerations of the $p$-subsets, and permuting rows and columns together changes neither the weight nor the determinant (`sum_tuples_with_image`, `ordered_tuple_pushforward`).

**Vanishing.** If $p>d$ and $v$ is $p\times d$, then $\det(vv^\top)=e_p(vv^\top)=e_p(v^\top v)=0$, because $\det(I+\lambda v^\top v)$ has degree at most $d$. So every term is zero (`pushforward_vanishes_above_dim`).

## 2. Signs and counts (`Positivity.lean`, `Counting.lean`)

Cauchy–Binet with $A=u_I$ and $B=u_I^\top$ gives $\det G_I=\sum_{|J|=p}(\det u_{I,J})^2$ (`det_gram_eq_sum_sq`), so non-negative weights give non-negative terms and coefficients.

For the counts, $2\binom N2=N(N-1)$ gives $NK<\binom N2\iff 2K+1<N$. For $2\le p\le N-2$, Pascal's rule and induction on $N$ give $\binom N2\le\binom Np$ (`choose_two_le_choose`). Put $K=d^2$ to get `subset_count_dominates`.

## 3. The Faddeev–LeVerrier matrices (`Faddeev.lean`)

**Coefficients of the adjugate.** Let $P=\mathrm{adj}(I+\lambda S)$ and let $P_m$ be its $\lambda^m$ coefficient. Comparing coefficients in $(I+\lambda S)P=\det(I+\lambda S)I$ gives $P_0=I$ and $P_m+SP_{m-1}=e_mI$. This is the recursion for $B_m$, so $P_m=B_m$ for all $m$ (`coeff_adjugate`).

**Termination.** By induction $B_m=\sum_{k\le m}(-1)^ke_{m-k}S^k$ (`faddeevB_eq_sum`). Since $[\lambda^{d-k}]\chi_S=(-1)^ke_k$, this gives $(-1)^dB_d=\chi_S(S)=0$ by Cayley–Hamilton. Together with $e_m=0$ for $m>d$ it follows that $B_m=0$ for all $m\ge d$, and the adjugate expansion and the factorization of $\det(I+\lambda S)I$ are finite sums over $m<d$ (`adjugate_one_add_X_smul`, `one_add_X_smul_mul_sum`).

**Trace identity.** Differentiating the Leibniz sum gives Jacobi's formula $(\det A)'=\mathrm{tr}(\mathrm{adj}(A)A')$ for polynomial matrices (`derivative_det`). For $A=I+\lambda S$ the coefficient of $\lambda^{m-1}$ is $m\,e_m=\mathrm{tr}(B_{m-1}S)$. No division is used. Over a $\mathbb Q$-algebra one can divide by $m$, which gives a recursion without determinants (`faddeevLeVerrier_eq`).

## 4. Rank-one updates and the quadratic resolvent (`Resolvent.lean`)

**Determinant lemma.** $\det(A+xy^\top)=\det A+y^\top\mathrm{adj}(A)x$. Mathlib has the case where $\det A$ is a unit. If $\det A$ is a non-zero-divisor, pass to the total ring of fractions, into which $R$ embeds. For general $A$ use $\lambda I+A$ over $R[\lambda]$, whose determinant is monic, and set $\lambda=0$ (`det_add_vecMulVec`).

- $\det(I+tS+\mu\,xx^\top)=\det(I+tS)+\mu\,x^\top\mathrm{adj}(I+tS)x$, as an identity in $R$ and in $R[\mu]$ (`det_rank_one_bordering`, `det_rank_one_bordering_polynomial`).

- If $I+tS$ is invertible, its inverse is the adjugate divided by the determinant, which gives the quadratic resolvent (`thomson_schur_quadratic_resolvent`).

- With $\mu=c\lambda$ the change of $\det(I+\lambda S)$ is $c\sum_{p<d}\lambda^{p+1}x^\top B_px$, so $e_{p+1}$ changes by exactly $c\,x^\top B_px$, with no power of $\lambda$ left over (`detCoeff_add_rank_one`).

- Expand $e_{p+1}(S+xx^\top)$ over subsets of the $N+1$ points. The subsets without $x$ give $e_{p+1}(S)$, and those with $x$ give $x^\top B_p(S)x=\sum_{|I|=p}\bigl(\prod_{i\in I}w_i\bigr)\det G_{\{x\}\cup I}$ (`quadratic_eq_bordered_gram_sum`).

## 5. Orientation (`Chirality.lean`)

$Q$ is orthogonal if $Q^\top Q=I$, and it acts by $X\mapsto XQ^\top$.

**Determinants.** $(\det Q)^2=1$, so $\det Q=\pm1$ in an integral domain. If $M(XQ^\top)$ is $M(X)Q^\top$ or $Q\,M(X)$, then $\det M(XQ^\top)=\det Q\,\det M(X)$ (`det_covariant`).

For $M=c\,U(X)^\top F(X)$, the transformation depends on how $U$ and $F$ move with $X$.

| $U$ | $F$ | $M(XQ^\top)$ | $\det M$ under a reflection |
| :-- | :-- | :-- | :-- |
| invariant | equivariant | $M(X)Q^\top$ | changes sign |
| equivariant | invariant | $Q\,M(X)$ | changes sign |
| equivariant | equivariant | $Q\,M(X)\,Q^\top$ | unchanged |

**Invariants.** $XQ^\top(XQ^\top)^\top=XX^\top$, so every function of the Gram matrix is unchanged (`gram_blind_to_chirality`). The scatter matrix becomes $QSQ^\top$, so its characteristic polynomial, all $e_k$, and $x^\top B_kx$ for a query point that moves with the cloud are unchanged (`scatter_blind_to_chirality`).

**Separation.** If $\det Q=-1$, $2\neq0$ and $\det M(X)\ne0$, then $\det M(XQ^\top)=-\det M(X)\neq\det M(X)$ although the Gram matrices agree (`det_separates_mirror_image`). So $\det M$ is not a function of the Gram matrix unless it is identically zero (`det_not_function_of_gram`). For $M=W^\top X$ the Gram matrix does determine the square, $(\det W^\top X)^2=\det(W^\top GW)$ (`det_sq_function_of_gram`).

**Limits.** In a domain with $2\ne0$, if $XQ^\top=X$ for an orthogonal $Q$ with $\det Q=-1$, the sign law forces $\det M(X)=0$ (`det_eq_zero_of_achiral`). Over a field with $2\ne0$, a cloud with $Xn=0$ and $n^\top n\ne0$ is fixed by the reflection $I-\frac{2}{n^\top n}nn^\top$, whose determinant is $-1$ (`det_eq_zero_of_hyperplane`).
