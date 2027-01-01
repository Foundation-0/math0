# The limit of a bound using only consecutive layer sizes

Let $x_0,\ldots,x_k$ be nonnegative integers, $x_0>0$, with sum at most $N$, and $S_i=\sum_{j=0}^i x_j$. Define
$$
C_k=\sup_{N,x}\min_{0\le i<k}\frac{k^2 x_i x_{i+1}}{2 S_i(2N-S_i)}.
$$

This is the best coefficient for a universal choice of layer when the two inputs are the layer product and the difference of the squared orders. In this notation the Lean scalar theorem proves $C_k\le5/4$. The following obstruction is specific to that scalar step.

**Proposition.** $C_k\to\pi^2/8$.

For the upper bound, let $\theta=\pi/(2k)$ and $\alpha_i=\arccos(1-S_i/N)$, with $\alpha_{-1}=0$. The algebra in the first section of [the distance argument](Uniform.md) gives
$$
\frac{x_ix_{i+1}}{S_i(2N-S_i)}\le
\sin^2\left(\frac{\alpha_{i+1}-\alpha_{i-1}}2\right).
$$
If every ratio on the left exceeded $\sin^2\theta$, summing the angle increments at $i=k-1,k-3,\ldots$ would give $\alpha_k>\pi/2$. Thus $C_k\le(k^2/2)\sin^2\theta$.

For the lower bound, first use real masses of total one. Take $h=\lceil\sqrt k\rceil$, $t=\pi/(2(k+h))$ and $S_i=1-\cos((i+h)t)$ for $0\le i\le k$. Let $x_0=S_0$ and $x_i=S_i-S_{i-1}$ for $i\ge1$. Then
$$
\frac{x_i x_{i+1}}{S_i(2-S_i)}
\ge 4\sin^2(t/2)\left(1-\frac{\sin^2(t/2)}{\sin^2((i+h)t)}\right).
$$
Indeed the consecutive cosine differences are $2\sin(t/2)\sin((i+h\pm1/2)t)$. For $i=0$ the first difference is at most $x_0$. The parenthesis tends to one uniformly because its subtracted term is bounded by $\pi^2/(16h^2)$, using $\sin(ht)\ge2ht/\pi$. Also $kt\to\pi/2$. For fixed $k$, approximate the positive masses by positive rational masses of sum one and clear denominators. The finite minimum is continuous there, and the ratios are homogeneous. This proves the matching lower limit.

There is already a finite obstruction on $C_{2k+1}$ itself. At any root of the unit cycle, $S_i=2i+1$ and the boundary has exactly two edges for every $0\le i<k$. Even using that exact count in place of the layer product, the orientation average charges one edge. The squared-order budget at the conjectured rate is $S_i(2N-S_i)/N^2<1$ because $S_i<N=2k+1$. The remaining path actually costs zero, which the general squared-order bound fails to capture. Neither obstruction is a counterexample to the conjecture.
