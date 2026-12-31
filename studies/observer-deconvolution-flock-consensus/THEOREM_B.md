# Theorem B · Which graph turns accelerate consensus?

**Result.** Write $m=\lambda_2(L)$, $M=\lambda_{\max}(L)$, $s=\sqrt{m/M}$. With the centered update below, continuous critical damping of the slowest mode gives a worst disagreement root radius $1/(1+s)$. Optimal one-step diffusion gives $(1-s^2)/(1+s^2)$. The wave recurrence has the better asymptotic factor exactly when **$m/M<3-2\sqrt 2$**. The same degree and vertex count can occur on either side. Time per round, initial conditions and the stop test still matter.

**Law 4 · N0.** [Ballerini et al.](https://pubmed.ncbi.nlm.nih.gov/18227508/) motivate a neighborhood of roughly six to seven birds. [Attanasi et al.](https://www.nature.com/articles/nphys3035) measured propagation during collective turns. [Cavagna, Del Castello, Giardina et al.](https://arxiv.org/abs/1403.1202v2) developed the inertial spin model. The transfer studied here freezes the neighbors, imposes symmetry, linearizes a transverse angle and drops the forcing. A topological neighbor count alone implies neither regularity nor expansion. [Later flock measurements](https://arxiv.org/abs/2505.19665) also caution against equating a propagating turn with the equilibrium fluctuation spectrum.

The optimization predecessors include [Polyak's multistep iteration](https://www.sciencedirect.com/science/article/pii/0041555364901375), [Nesterov acceleration and its comparison with heavy ball](https://arxiv.org/abs/1408.3595) and [accelerated distributed gossip](https://proceedings.mlr.press/v70/scaman17a.html). The rate mechanism is classical. The explicit protocol comparison below is a local deduction. No priority claim is made.

## 1. Continuous modes and the critical condition

Let $L=kI-A$ on a fixed connected simple undirected $k$-regular graph, $P_\perp=I-\mathbf1\mathbf1^\top/N$, $J>0,\gamma>0$. Apply the equations independently to each channel. The graph quadratic form is $\sum_{\{i,j\}\in E}(x_i-x_j)^2$, so the constant space is exactly the kernel. Set the initial mean velocity to zero to preserve the original average. Otherwise the mean shifts asymptotically by $\overline{v(0)}/\gamma$.

Orthogonal diagonalization splits $\left(\begin{smallmatrix}0&I\\-JL&-\gamma I\end{smallmatrix}\right)$ into blocks $\left(\begin{smallmatrix}0&1\\-J\lambda&-\gamma\end{smallmatrix}\right)$. Each contributes both roots, counted algebraically,

$$
 r_\pm={-\gamma\pm\sqrt{\gamma^2-4J\lambda}\over2},
 \qquad
 \omega_\pm=-i\gamma/2\pm\sqrt{J\lambda-\gamma^2/4}
 \quad (e^{-i\omega t}).
$$

The constant block gives $0,-\gamma$. A repeated root has a Jordan term $t e^{-\gamma t/2}$. The continuous energy satisfies

$$
 E=(\|\dot x\|^2+Jx^\top Lx)/2,\qquad
 \dot E=\dot x^\top(\ddot x+JLx)=-\gamma\|\dot x\|^2.
$$

On disagreement, $2E\ge Jm\|P_\perp x\|^2$. The smallest exponential decay rate over that space is

$$
 b(\gamma)=\begin{cases}
 \gamma/2 & \gamma\le 2\sqrt{Jm},\\
 2Jm/(\gamma+\sqrt{\gamma^2-4Jm})&\gamma>2\sqrt{Jm}.
 \end{cases}
$$

The first branch increases and the second decreases, giving the unique maximizer $\gamma^*=2\sqrt{Jm}$. For zero initial velocity the slow mode at equality is $(1+\sqrt{Jm}\,t)e^{-\sqrt{Jm}\,t}$. Every mode with $\lambda>m$ still oscillates. Real roots for **all** modes require $\gamma\ge 2\sqrt{JM}$. Arbitrary initial velocity or cancellation between modes can still cause coordinate overshoot. For $\gamma=0$ energy is conserved and a turn need never settle.

Heat flow $\dot x=-DLx$, $D>0$, has $\omega=-iD\lambda$. For a comparison in the same time units, $b(\gamma)>Dm$ holds exactly when
$$
 2Dm<\gamma<J/D+Dm .
$$
Indeed shifting both roots by $Dm$ makes the linear and constant coefficients $\gamma-2Dm,\ J\lambda-\gamma Dm+D^2m^2$. Both must be positive for every disagreement mode. A comparison of exponents alone gives no finite-time ordering at a prescribed tolerance.

## 2. Exact spectra and finite-size crossover

* On $C_N$, $\lambda_j=2-\zeta_N^j-\zeta_N^{-j}=4\sin^2(\pi j/N)$, where $\zeta_n=e^{2\pi i/n}$. Translation by one multiplies the Fourier character by $\zeta_N^j$, proving the formula in a cyclotomic field.
* On $T=\prod_{i=1}^p C_{n_i}$, $n_i\ge3$, the $k=2p$ coordinate Laplacians commute on product characters. Sum $4\sin^2(\pi j_i/n_i)$ over coordinates. Hence $m=4\sin^2(\pi/\max_i n_i)$ and $M=\sum_i4\sin^2(\pi\lfloor n_i/2\rfloor/n_i)$. A periodic grid with other generators $S=-S$ has symbol $\sum_{u\in S}(1-\cos(q\cdot u))$ by the same proof.
* On the additive group $\mathbf F_2^4$ label vertices by four-bit integers. Use XOR offsets $S_6=\{1,2,3,4,8,12\}$ or $S_7=S_6\cup\{5\}$. Each graph is simple and connected since the generators contain a basis. The Walsh character $(-1)^{a\cdot v}$ gives adjacency eigenvalue $\sum_{u\in S_k}(-1)^{a\cdot u}$. Each two-bit block contributes 3 if its frequency vanishes and −1 otherwise. Offset 5 adds one more sign, positive when the low bits of the two frequency blocks agree. Counting all 16 frequencies gives the table. Superscripts record multiplicity.

| Degree | Adjacency spectrum | Laplacian spectrum | $(m,M)$ |
|---|---|---|---|
| 6 | $6^1,2^6,(-2)^9$ | $0^1,4^6,8^9$ | $4,8$ |
| 7 | $7^1,3^2,1^4,(-1)^5,(-3)^4$ | $0^1,4^2,6^4,8^5,10^4$ | $4,10$ |

Substitution into $r_\pm$ gives the complete wave spectrum for each graph. Both Cayley examples satisfy the Ramanujan bound since the squared nontrivial adjacency eigenvalues are at most $4(k-1)$. These are finite witnesses. For an infinite family at either degree, start with $K_{k,k}$ and at every stage take the first signing in lexicographic edge order whose signed adjacency spectrum lies in $[-2\sqrt{k-1},2\sqrt{k-1}]$. Existence at each step follows from the [Marcus–Spielman–Srivastava two-lift theorem](https://annals.math.princeton.edu/2015/182-1/p07) and bipartite symmetry. The selection is computable by exhaustive search and exact real-root comparison.

Lift each positive edge within sheets and each negative edge across sheets. Equal sheet vectors see the old adjacency, opposite sheet vectors see the signed adjacency. The spectrum is their multiset union, so the new wave roots follow recursively from the signed characteristic polynomials. The trivial $k$ stays simple and $m\ge k-2\sqrt{k-1}>0,\ M=2k$. This construction need not preserve the Cayley property. It supplies family bounds independently of any numerical benchmark graph.

On a unit grid the symbol at small wavenumber is $\|q\|^2+O(\|q\|^4)$. At zero damping the long-wave speed is $\sqrt J$. For fixed positive damping and $q\to0$ the slow root instead approaches $-J\|q\|^2/\gamma+O(\|q\|^4)$. The exact boundary between oscillatory and nonoscillatory slow modes is $4Jm=\gamma^2$. On equal sides $n$ with $N=n^p$, this gives

$$
 n_c=\frac{\pi}{\arcsin(\gamma/(4\sqrt J))},\qquad N_c=n_c^p,
 \qquad 0<\gamma\le 4\sqrt J\sin(\pi/3).
$$

The slow mode oscillates for $3\le n<n_c$, is critical at integral equality and is overdamped above. Larger damping overdamps every allowed **slow** mode. Together with the heat comparison, this specifies separate criteria for propagation and relaxation.

**Obstruction to $N^*(k,\gamma)$.** At $N=16$ choose two copies of $K_8$ for degree 7 or two copies of $K_8$ minus a perfect matching for degree 6. Delete a surviving edge in each copy and connect corresponding endpoints across copies. The result is connected and regular. A vector equal to $+1$ and $-1$ on the two halves gives $m\le8/16=1/2$. At $J=1,\gamma=2$ the slow mode is overdamped, while each same-size Cayley example above is underdamped. Also $M\ge k$ by the trace, hence $m/M\le1/12$ here versus at least $2/5$ above. This reverses the tuned discrete ordering below too. No degree-only universal latency crossover exists.

## 3. Stable synchronous iterations

One matrix-vector multiplication by $L$ represents one neighbor exchange. For $x_{t+1}=(I-\tau L)x_t$, the maximum disagreement multiplier in absolute value is minimized by equating the magnitudes at $m,M$ with opposite signs. Thus $\tau=2/(M+m)$ and
$$
 \rho_D=(1-s^2)/(1+s^2),\qquad 1-\rho_D=2s^2/(1+s^2).
$$
This is optimal among constant scalar steps, allowing signed weights. A probability averaging matrix would additionally require $\tau k\le1$.

With $a=\gamma h/2,\ z=Jh^2\lambda$, the centered recurrence is

$$
 (1+a)x_{t+1}=(2I-Jh^2L)x_t-(1-a)x_{t-1},\qquad x_{-1}=x_0 .
$$

The average stays fixed by induction. The modal polynomial is $p(r)=(1+a)r^2-(2-z)r+1-a$, with discriminant $4(a^2-z+z^2/4)$. Stability on disagreement is equivalent to $a>0,\ 0<Jh^2M<4$ for positive $h,J$. Indeed $r=(1+w)/(1-w)$ maps the left half-plane to the disk and gives the polynomial $(4-z)w^2+4aw+z$. At $z=4$ a root is $-1$. The exact discrete double-root boundary for a mode is $\gamma^2=4J\lambda-J^2h^2\lambda^2$.

Define $v_{t+1/2}=(x_{t+1}-x_t)/h,\ u_{t+1/2}=(x_{t+1}+x_t)/2$ and

$$
 E_{t+1/2}=\tfrac12\|v_{t+1/2}\|^2+\tfrac J2 x_{t+1}^\top Lx_t
 =\tfrac12 v_{t+1/2}^\top(I-Jh^2L/4)v_{t+1/2}
 +\tfrac J2 u_{t+1/2}^\top Lu_{t+1/2}.
$$

This controls velocity and midpoint disagreement in the stable range. Multiplying the difference equation by $(x_{t+1}-x_{t-1})/2$ and using symmetry gives
$$
 E_{t+1/2}-E_{t-1/2}
 =-\gamma h\left\|(v_{t+1/2}+v_{t-1/2})/2\right\|^2 .
$$

**Settling certificate.** For the experiment $J=1,\ h=1/\sqrt M$, set $y_t=P_\perp x_t,\ \Delta=y_t-y_{t-1},\ u=(y_t+y_{t-1})/2$. Then
$$
 F_t=2E_{t-1/2}=M\|\Delta\|^2+y_t^\top L y_{t-1}
 \ \ge\ (3M/4)\|\Delta\|^2+m\|u\|^2 .
$$
Thus $\|y_t\|^2\le2\|u\|^2+\|\Delta\|^2/2\le2F_t/m$. Once $F_t\le m\epsilon^2\|y_0\|^2/2$, every later round remains in tolerance in exact arithmetic. Floating-point roundoff in the mean or spectral estimates lies outside this guarantee.

**Exact latency bounds for the centered choice.** Take $h=1/\sqrt{JM}$. Now $z\in[s^2,1]$. For arbitrary $a>0$ write $d=a^2-s^2+s^4/4$. The worst root radius is

$$
 \rho(a)=
 \begin{cases}
 \sqrt{(1-a)/(1+a)}&d<0,\\
 (1-s^2/2+\sqrt d)/(1+a)&d\ge0.
 \end{cases}
$$

Indeed the discriminant decreases with $z$, the larger real root is positive and decreasing wherever real, and complex pairs share one modulus. At continuous $\gamma^*$, $a=s$, gap roots are $R=1/(1+s)$ and $Q=1-s$. Thus $1-\rho(s)=s/(1+s)$, compared with $\Theta(s^2)$ for diffusion. Cross multiplication yields $R<\rho_D$ exactly when $1-2s-s^2>0$, proving the opening threshold.

To control transients let $f_t(z)$ denote the multiplier from zero initial velocity. For roots $p,q$ at that mode,

$$
 f_t=\tfrac12(p^t+q^t)+\frac{s-z/2}{1+s}\frac{p^t-q^t}{p-q}.
$$

This follows from $f_0=1,\ f_1=1-z/(1+s)$ and the recurrence, with the derivative at equal roots. For $z\le2s$ the divided difference has magnitude at most $tR^{t-1}$ by factoring the powers. For $z>2s$, $z-z^2/4-s^2>z-z^2/2\ge z/2$, so the second term has magnitude at most $\sqrt{z/2}R^t$ using the complex root separation. At the gap, $f_t=R^t+(1/s-1)(R^t-Q^t)$. Consequently

$$
 R^t\le\|f_t(Jh^2L)P_\perp\|_2\le(2+st)R^t .
$$

For $0<\epsilon\le1/2$ and $s\to0$, worst-case relative Euclidean disagreement settles in $\Theta(s^{-1}\log(1/\epsilon))$ steps since $\log(1+s)\ge s/2$ and the polynomial prefactor is absorbed by weakening the exponent to $st/4$. Diffusion has norm $\rho_D^t$, giving $\Theta(s^{-2}\log(1/\epsilon))$. For the complete graph $s=1$, diffusion reaches consensus in one step. The centered update contracts by $1/2$ each round there.

On equal $p$-tori this means linear versus quadratic in side length at fixed tolerance, including $N^{1/3}$ versus $N^{2/3}$ for cubic grids. On bounded-degree expanders both factors stay bounded away from 1. [Cheeger's inequalities](https://www.cs.yale.edu/homes/spielman/561/lect11-18.pdf) give $\Phi^2/2\le m/k\le2\Phi$ for conductance $\Phi$. The proven square-root improvement is in the spectral ratio. Conductance need not saturate either inequality.

For a localized unit impulse, requiring every entry within $\epsilon/N$ of the final $1/N$ forces at least the source eccentricity in rounds, since a degree-$t$ polynomial cannot reach past distance $t$. A bounded-degree ball contains at most $1+k\sum_{j=0}^{t-1}(k-1)^j$ vertices. The norm bounds with tolerance $\epsilon/N$ therefore give $\Theta(\log N)$ rounds **for both** on fixed-degree expanders at fixed $\epsilon<1$. Global relative Euclidean error to the initial disagreement permits weaker accuracy at each node.

## 4. Which optimization and compute operators transfer?

The centered update is exactly Polyak heavy ball on $x^\top Lx/2$, with step $\alpha=Jh^2/(1+a)$ and momentum $\beta=(1-a)/(1+a)$. The classical quadratic tuning
$$
 \alpha=\frac4{(\sqrt M+\sqrt m)^2},\quad
 \beta=b^2,\quad b=\frac{1-s}{1+s}
$$
corresponds to $Jh^2=4/(M+m),\ a=2s/(1+s^2)$. The trace $1+\beta-\alpha\lambda$ varies from $2b$ to $-2b$, and the determinant is $b^2$. Thus the root radius is $b$, with $1-b=2s/(1+s)$. Repeated endpoint roots admit polynomial transients. This is a separate tuning from continuous critical damping.

For Nesterov's constant lookahead form $x_{t+1}=(I-L/M)[(1+b)x_t-bx_{t-1}]$, the modal determinant is $b(1-\lambda/M)$. It varies across distinct eigenvalues whenever $b>0$, ruling out a fixed mode-preserving conjugacy to scalar-friction heavy ball. Its discriminant is $4(1-\lambda/M)(s^2-\lambda/M)/(1+s)^2$, so its worst radius is $1-s$. It admits **operator-valued momentum** $b(I-L/M)$. Sharing a rate order gives no exact scalar-friction isomorphism.

Three boundaries matter for distributed inference.

1. **Quantized averaging.** On a two-node edge let each sender round to the nearest integer. For $x=(1/4,-1/4)$ and zero velocity the force $L\,\mathrm{round}(x)$ vanishes forever. The undisturbed contraction fails even though the mean is preserved. Error feedback, finer scales or stochastic updates require separate bounds.
2. **Asynchrony.** One-sided sequential updates with local weight $1/2$ send $(0,1)$ first to $(1/2,1)$, then to $(1/2,3/4)$. The mean moves from $1/2$ to $5/8$. Even symmetric one-round stale force $x_{t+1}=x_t-\tau Lx_{t-1}$ has modal polynomial $r^2-r+\tau\lambda$. At $\tau\lambda=3/2$ its roots have modulus $\sqrt{3/2}>1$ while the fresh one-step factor is $-1/2$.
3. **Target semantics.** Multiplying a consensus mean by $N$ approximates a sum, with the local absolute error multiplied by $N$. A top-one MoE decision from averaged logits is certified if every score is within $\delta$ and the exact first-to-second margin exceeds $2\delta$, by the triangle inequality. Capacity constraints add coupling. For speculative acceptance, any nonzero error in an acceptance probability can reverse the decision for a shared uniform draw between the two values. Exact verification or a certified fallback remains necessary. These formulas provide no hardware AllReduce timing, routing-quality guarantee or exact speculative decoder.

**A floor for the specific asynchronous stress test.** A symmetric edge update transfers $\mathrm{round}(127(x_i-x_j))/254$ from $i$ to $j$. Starting from a unit impulse, every coordinate stays in $(1/254)\mathbb Z$ and total mass stays one, in exact arithmetic. Write $254=qN+r,\ 0\le r<N$. Among integer counts totaling 254, two counts differing by at least two can be moved one closer to each other to reduce squared deviation. The best configuration has $r$ counts of $q+1$ and all others $q$. Thus at every round
$$
 \frac{\|x-\mathbf1/N\|_2^2}{\|x_0-\mathbf1/N\|_2^2}
 \ge \frac{r(N-r)}{254^2(N-1)} .
$$
This exceeds $10^{-8}$ for all four sizes. Pairwise conservation alone cannot meet the registered amplitude tolerance even given unlimited sweeps. This lower bound applies to the difference quantizer and initialization specified here.
