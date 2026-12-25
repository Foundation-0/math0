# Proofs

All matrices are real. The quantity `frobSq` is $\lVert M\rVert_F^2=\sum_{ij} M_{ij}^2=\operatorname{tr}(M^\top M)$. The theorem `frobSq_eq_norm_sq` identifies it with the square of Mathlib's Frobenius norm.

## Orthonormal rows

Let $QQ^\top=1_d$. Then $Q(Q^\top s)=s$ and $\langle Q^\top s,Q^\top t\rangle=\langle s,QQ^\top t\rangle=\langle s,t\rangle$ (`stiefel_transpose_isometry`).

Let $P=Q^\top Q$. It is symmetric and idempotent, with $\operatorname{tr}P=\operatorname{tr}(QQ^\top)=d$. The relation $PQ^\top=Q^\top$ shows that $P$ fixes the range of $Q^\top$. Since $Q(x-Px)=0$, the residual is orthogonal to that range, which gives Pythagoras (`stiefel_projector`).

## Procrustes

Expanding $\operatorname{tr}((A-BQ)^\top(A-BQ))$ with $A^\top A=(BQ)^\top(BQ)=1_k$ gives $2k-2\operatorname{tr}(Q^\top B^\top A)$ (`procrustes_frobenius_eq`).

The bound assumes a singular value decomposition $B^\top A=U\operatorname{diag}(\sigma)V^\top$. Cycling the factors in the trace gives $\operatorname{tr}(Q^\top B^\top A)=\sum_j\sigma_jR_{jj}$ with $R=V^\top Q^\top U$ orthogonal. Each column of $R$ has norm one, so $R_{jj}\le1$. Since $\sigma_j\ge0$, the trace is at most $\sum_j\sigma_j$.

At $Q=UV^\top$ we have $R=1$, so equality holds and the distance is minimised (`procrustes_von_neumann_bound`). The minimum can have several minimisers when $B^\top A$ is singular.

To prove `exists_svd`, take an orthonormal eigenbasis $v_i$ of $M^\top M$ with eigenvalues $l_i\ge0$ and set $\sigma_i=\sqrt{l_i}$. The vectors $Mv_i/\sigma_i$ at indices with $\sigma_i\ne0$ are orthonormal. Extend them to an orthonormal basis $u_i$.

At the remaining indices $\lVert Mv_i\rVert^2=l_i=0$, so $Mv_i=\sigma_i u_i$ holds for every $i$. This gives the decomposition and ensures the minimum is attained (`procrustes_isLeast`).

## Ky Fan and rigidity

Write $K=W\operatorname{diag}(\lambda)W^\top$ with $W$ orthogonal and $\lambda$ decreasing. Use one-based subscripts here, so $\lambda_k$ is at index $k-1$ in Lean. For $X^\top X=1_k$, set $Y=W^\top X$ and $\Pi=YY^\top$.

The matrix $\Pi$ is a symmetric idempotent of trace $k$. In particular, $\Pi_{ii}=\sum_j\Pi_{ij}^2$, so $0\le\Pi_{ii}\le1$. Also $\operatorname{tr}(X^\top KX)=\sum_i\lambda_i\Pi_{ii}$. For any real $\mu$,

$$
\sum_{i\le k}\lambda_i-\operatorname{tr}(X^\top KX)
=\sum_{i\le k}(\lambda_i-\mu)(1-\Pi_{ii})+\sum_{i>k}(\mu-\lambda_i)\Pi_{ii}.
$$

The terms in $\mu$ cancel because $\sum_i\Pi_{ii}=k$ (`deficit_eq`). For $k\le n$, choose $\mu$ with $\lambda_i\ge\mu$ for $i\le k$ and $\lambda_i\le\mu$ for $i>k$. Every term is then nonnegative (`ky_fan_le`). The first $k$ columns of $W$ attain the bound (`ky_fan_attained`).

Suppose $0<k<n$ and $\lambda_k>\mu>\lambda_{k+1}$. At a maximiser every term vanishes, so the diagonal of $\Pi$ has $k$ ones followed by zeros. The row square identity forces all off-diagonal entries to vanish. Therefore $XX^\top=W\operatorname{diag}(1_{i\le k})W^\top$ is the same for every maximiser (`maximizer_projector`).

For two maximisers $U,V$ this gives $V=VV^\top V=U(U^\top V)$, with $U^\top V$ orthogonal. Multiplying $V=UQ$ on the left by $U^\top$ gives the unique $Q$ (`spectral_gap_orthogonal_rigidity`). Conversely, $UQ$ attains the bound for every $Q\in O(k)$, so the maximisers form one orbit (`maximizers_eq_orbit`).

If $\lambda_k=\lambda_{k+1}$, the frames $(w_1,\dots,w_{k-1},w_k)$ and $(w_1,\dots,w_{k-1},w_{k+1})$ both attain the bound. The last vector in the second frame is orthogonal to the first frame, so their spans differ (`gap_collapse_nonunique`). This gives `unique_maximizer_iff_gap`. The case $K=\mathrm{diag}(2,1,1)$ and $k=2$ is explicit in `spectral_gap_collapse_nonunique`.

## Gauge transformations

For invertible $G$, $(UG)(WG^{-\top})^\top=UGG^{-1}W^\top=UW^\top$. For orthogonal $Q$, taking the trace of $UQQ^\top U^\top$ shows that $\lVert UQ\rVert_F=\lVert U\rVert_F$.

For $k\ge2$, take $G_s=\operatorname{diag}(s,s^{-1},1,\dots,1)$ with $s>0$. Its determinant is one and $\lVert G_s\rVert_F^2=s^2+s^{-2}+k-2$ diverges as $s$ grows. If $U^\top U=1$, then $\lVert UG_s\rVert_F=\lVert G_s\rVert_F$ (`gl_gauge_unbounded_distortion`).

For arbitrary nonzero $U$, stretch a nonzero column and shrink a different column by the reciprocal factor. This keeps the determinant of $G_s$ at one while making $\lVert UG_s\rVert_F$ unbounded (`gauge_distorts_every_nonzero`).

## Finite information

Write $H(X)=-\sum_x p(x)\log p(x)$ and $H(X\mid Y)=-\sum_{x,y}p(x,y)\log[p(x,y)/p(y)]$. Conditional entropy equals both $H(X,Y)-H(Y)$ and $\sum_y p(y)H(X\mid Y=y)$ (`condEntropy_eq`, `condEntropy_eq_avg`).

Mutual information is $I(X;Y)=H(X)-H(X\mid Y)$, and conditional mutual information is $I(X;Z\mid Y)=H(X\mid Y)-H(X\mid Y,Z)$.

For nonnegative $p,q$ of equal mass with $q_i=0\Rightarrow p_i=0$, the inequality $\log x\le x-1$ gives $p_i\log(p_i/q_i)\ge p_i-q_i$, strictly unless $p_i=q_i$. Summing yields $\sum_i p_i\log(p_i/q_i)\ge0$, with equality exactly when $p=q$ (`gibbs`).

Conditional mutual information $I(A;B\mid C)$ is the relative entropy from $p(a,b,c)$ to the probability distribution $q(a,b,c)=p(a,c)p(b,c)/p(c)$ on the support of $C$ (`condMutualInfo_eq_relEntropy`). Gibbs gives nonnegativity and equality exactly when $p=q$, or $p(a,b\mid c)=p(a\mid c)p(b\mid c)$ whenever $p(c)\ne0$ (`condMutualInfo_nonneg_iff`).

In the chain identity, both sides reduce to $H(X\mid Z)-H(X\mid Y,E)$ after cancelling the entropy given all three variables (`info_chain_identity`). Under the Markov hypothesis $X\to(Y,E)\to Z$, the term $I(X;Z\mid Y,E)$ vanishes. The gap is then $I(X;(Y,E)\mid Z)$, which vanishes exactly when $X\to Z\to(Y,E)$ (`info_side_budget_saturation`).

By symmetry, $I(X;E\mid Y)=H(E\mid Y)-H(E\mid Y,X)\le H(E\mid Y)$. Applying Gibbs with $q(e,y)=p(y)/\lvert\mathcal E\rvert$ gives $H(E\mid Y)\le\log\lvert\mathcal E\rvert$ (`condMutualInfo_le_log_card`).

## Two coins

Let $(X,S)$ be uniform on two bits. The pairs $(X,S)$ and $(X,X\oplus S)$ are uniform, so $H(X\mid S)=H(X\mid X\oplus S)=\log 2$. The pair $(S,X\oplus S)$ determines $X$.

For prefix omission, set $A_1=A_2=S$ and $O_1=X\oplus S$. Then $I(X;O_1\mid A_1)=\log 2$. Given $(A_1,O_1)$, the action $A_2$ is already known and contributes zero. Given $O_1$ alone, it contributes $\log 2$ (`prefix_omission_paradox`).

An injective relabelling of $Y$ preserves its joint probabilities with $X$ and hence $H(X\mid Y)$ (`condEntropy_comp`). For $Y=(S,X\oplus S)$, the bijection $f(a,b)=(a,a\oplus b)$ gives $f(Y)=(S,X)$.

Both pairs determine $X$ and give mutual information $\log 2$. The second coordinate of $Y$ leaves conditional entropy $\log 2$, while the second coordinate of $f(Y)$ gives zero (`fiber_bijection_mi_conserved_coord_collapse`).
