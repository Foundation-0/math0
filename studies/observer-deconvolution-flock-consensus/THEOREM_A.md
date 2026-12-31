# Theorem A · Risk, recoverability and information available to a causal observer

**Law 4 · N0.** The observation model, orthogonal projection, Schur complement and innovation update are classical. See [Wiener filtering, MIT 6.011, ch. 11](https://ocw.mit.edu/courses/6-011-introduction-to-communication-control-and-signal-processing-spring-2010/MIT6_011S10_chap11.pdf) and [Kalman, 1960](https://doi.org/10.1115/1.3662552). The practical question here is what survives a restriction to one complex coefficient per pair. Clean and observed vectors have the same dimension for comparisons with the identity. Use centered finite-second-moment variables throughout, or use raw second moments for a homogeneous linear predictor without an intercept. Divide all total risks by dimension to obtain per-coordinate MSE. The ratio is unchanged.

## A1. A cascade is an observation channel under explicit hypotheses

Let $Y_0=X$, $B_i=I+A_i$, $Y_i=B_iY_{i-1}+\eta_i$, with fixed matrices in the correct order. Define
$$
 H=B_L\cdots B_1,\qquad T_i=B_L\cdots B_{i+1},\quad T_L=I.
$$
Substitution, or induction by left-multiplying every old term and adding the new innovation, gives
$$
 Y_L=HX+e,\quad e=\sum_i T_i\eta_i,\quad
 Q=\sum_{i,j}T_i\operatorname{Cov}(\eta_i,\eta_j)T_j^\top.
$$
For mutually uncorrelated noises this simplifies to the recursion $Q_i=B_i Q_{i-1}B_i^\top+Q_{\eta_i}$, starting at zero. Write $P=\operatorname{Cov}X,\ U=\operatorname{Cov}(X,e)$. Then
$$
 C=\operatorname{Cov}(X,Y_L)=PH^\top+U,\quad
 S=\operatorname{Cov}Y_L=HPH^\top+HU+U^\top H^\top+Q.
$$
These identities allow correlated additive errors. Independence is sufficient for $U=0$ under centering. With random gains, a known external environment may be conditioned upon with its own moments. Otherwise the transfer and the input can be dependent. The direct joint-moment result below still applies.

## A2. Exact risk ratio and strict improvement

Assume $S\succ0$. The unique optimum over unrestricted linear estimators is $W=CS^{-1}$. For any receiver $K$, expansion gives
$$
 \operatorname{Cov}(X-KY_L)=P-CS^{-1}C^\top+(K-W)S(K-W)^\top.
$$
The cross term vanishes because $WS=C$. Thus, for positive passive risk,
$$
 \boxed{\frac{R_W}{R_I}=\frac{\operatorname{tr}(P-CS^{-1}C^\top)}
 {\operatorname{tr}(P+S-C-C^\top)}
 =1-\frac{\|(S-C)S^{-1/2}\|_F^2}{R_I}} .
$$
The improvement is strict iff $C\ne S$. If $R_I=0$, the identity already reconstructs perfectly and the ratio is undefined. For singular $S$, any null vector has zero observation variance and hence zero cross-covariance. Replace the inverse by the pseudoinverse on the support. Strict improvement requires $(I-W)S^{1/2}\ne0$. A linear receiver recovers exactly iff its Schur residual is zero. Joint Gaussianity makes the optimal linear estimator the conditional mean, so positive Schur risk then lower-bounds **all** estimators.

For an estimated or restricted map $\widehat W$, the necessary and sufficient test to beat passive is
$$
 \|(\widehat W-W)S^{1/2}\|_F^2 < \|(I-W)S^{1/2}\|_F^2 .
$$
The same test with a comparator in place of $I$ determines a win against any given adapter. A learner that attains the same optimum ties exactly. With transformed observations $KY$, any linear downstream estimator is also a linear estimator from $Y$. Invertible rescaling therefore cannot create statistical information. Improvement in reconstruction SNR is compatible with unchanged intrinsic channel SNR.

**Causality.** At depth $t$ the formula can use only $Y_t$ or the stacked history up to $t$. Let $Z$ be the previous stack and $V=Y_t-C_{Y_tZ}S_Z^{-1}Z$ its new orthogonal innovation. The optimal update adds $C_{XV}S_V^{-1}V$ to the old estimate. Orthogonality to $Z$ yields a risk drop $\|C_{XV}S_V^{-1/2}\|_F^2$, strictly positive iff $C_{XV}\ne0$ on support. In the model with independent new noise and an already observed $Y_{t-1}$, $V=\eta_t$ and this drop is **zero** for the original target. Repeatedly treating downstream transformations as independent sensors double-counts evidence. A causal current-only readout can still improve over passing that current vector through unchanged.

## A3. Three distinct walls

For a real attenuated mode $Y=hX+e$, let $0<h<1,\ P=p>0,\ Q=q\ge0,\ U=0$. Use $S=h^2p+q$. With positive raw risk,
$$
 R_I=(1-h)^2p+q,\quad w_* = hp/S,\quad R_*=pq/S,\quad
 R_*/R_I=\frac{pq}{(h^2p+q)((1-h)^2p+q)}.
$$
The completion $S R(w)-pq=(Sw-hp)^2$ applies for all real gains.

| Boundary | Exact statement |
|---|---|
| Unbiased inversion | $R_{1/h}=q/h^2$. It loses to passive iff $q>h^2p(1-h)/(1+h)$. Equivalently the received power SNR $h^2p/q$ is below $(1+h)/(1-h)$ for $q>0$. It multiplies noise power by $h^{-2}$ regardless of that risk comparison. |
| Wiener noise gain | For $q>0$, output noise power exceeds input noise power iff $q<h(1-h)p$. At equality $w_*=1$ and there is no risk improvement. Elsewhere Wiener improves over passive even when it amplifies the noise component. There is no correctly specified Wiener regime with worse MSE. |
| Information loss | $R_*/p=1/(1+h^2p/q)$ for $q>0$. A relative error target $0<\delta<1$ requires received SNR at least $1/\delta-1$. At $h=0$ with independent noise an unobserved centered mode retains its full prior risk. |

For example $h=1/2,p=1$ gives two different thresholds $1/12$ and $1/4$. At $q=1/6$ the inverse has risk $2/3$, passive $5/12$ and Wiener $2/5$. For complex $h\ne0$, replace $h^2$ with $|h|^2$, $(1-h)^2$ with $|1-h|^2$ and use $w_*=p\bar h/S$. An inverse loses exactly when $(|h|^{-2}-1)q>|1-h|^2p$. With correlated errors use A2. There is no single matrix threshold without specifying directions and covariances.

## A4. A rational check with three noncommuting layers

Use
$$
 B_1=\begin{pmatrix}1&1/2\\0&1/2\end{pmatrix},\quad
 B_2=\begin{pmatrix}1/2&0\\1/2&1\end{pmatrix},\quad
 B_3=\operatorname{diag}(1,1/2),\quad
 P=I,\quad (Q_{\eta_1},Q_{\eta_2},Q_{\eta_3})=(I/4,I/16,I/16).
$$
Each coordinate of the input and the three innovations is an independent random sign times its standard deviation. Multiplication gives
$$
 H=\begin{pmatrix}1/2&1/4\\1/4&3/8\end{pmatrix},\quad
 Q=\begin{pmatrix}3/16&1/32\\1/32&5/32\end{pmatrix},\quad
 W=\begin{pmatrix}1&0\\-1/30&16/15\end{pmatrix}.
$$
The [verifier](verify_observer_flock_exact.py) checks the matrix normal equation, the Schur trace and a separate enumeration of all 256 outcomes. Total risks are $133/120$ versus $71/64$, ratio $1064/1065$. Strict improvement can be very small.

## A5. What an inexpensive residual observer actually estimates

For one complex pair let $z$ be clean and $t$ observed. Offline, fix a unit derotation $d_0$. Treat the pair as two real coordinates sharing one real gain. Set $u=d_0t, p=\mathbb E|z|^2, h=\operatorname{Re}\mathbb E[\bar z u]/p, q=\mathbb E|u-hz|^2$. For nonzero powers, real orthogonality gives
$$
 c_{\rm obs}=d_0\frac{hp}{h^2p+q}
 =d_0\operatorname{Re}(\bar d_0 c_{\rm blind}),\qquad
 c_{\rm blind}=\frac{\mathbb E[z\bar t]}{\mathbb E|t|^2}.
$$
These expressions hold for empirical averages too. The excess paired loss of the constrained optimum over the free complex optimum on the **same distribution** is exactly
$$
 \mathbb E|t|^2\,\operatorname{Im}(\bar d_0 c_{\rm blind})^2 .
$$
The blind pair adapter spans the observer. A held-out win can come from better estimation with limited data. It cannot be promised by the law. At inference one complex multiplication takes four multiplies and two adds per pair, no dense correction. More generally a precomputed $D+UV^\top$ map costs $d+r(2d-1)+d(2r-1)+d=4rd+d-r$ operations for $r\ge1$ under the dot convention. Exactness at that cost needs the actual optimal map to have such structure. Dense inverses generally lack it.

**Where the model breaks.** With $R(x)=x/s,\ s^2=\|x\|^2/d+\epsilon$, its Jacobian is $I/s-xx^\top/(ds^3)$. Radial sensitivity is $\epsilon/s^3$ and becomes zero at $\epsilon=0$. Rounding is many-to-one and correlated with input. A fixed weight error is linear on its input, while the input-dependent normalization and activation quantizer are nonlinear. Even the linear stack $R_2B_2R_1B_1$ generally differs from $R_2R_1B_2B_1$ when rotations and mixing fail to commute. An evicted cache entry cannot be identified from a retained projection on a nontrivial nullspace without extra information. The experiment estimates a current-layer clean target from a parallel distorted trajectory using paired calibration. The product of injected phases is a prior on the effective phase. The benchmark measures its failure as well as its utility. A Poisson intensities likelihood for Richardson–Lucy, a dynamical prior for a Kalman filter, or a specific missing-cache observation law would each require separate assumptions.
