# Which way does the film run, and what can a loop remember?

Film a drop of dye spreading in water. A camera can tell light blue from dark blue. It cannot tell which way each molecule is moving. In an ideal isolated model, reverse every molecular velocity at the end of the film. The last picture still looks the same, yet the dye can now collect back into a drop. Missing velocities explain why a picture alone cannot predict what comes next.

The initial drop is a separate condition.

A clock falling through a black hole's horizon keeps ticking. A gas in a sealed box can finish mixing while the clock beside it keeps ticking too. One question concerns the comparison of clocks. The other concerns what changes can still drive a process.

Now give a memory cell a small push. A turn carries the push along. Shrinking the stored vector removes part of the push. It also removes exactly the same fraction of any useful signal in those two coordinates. **The design question is which differences the machine must keep distinguishable, for how many steps, and after which errors.**

[Lean proofs](../../lean/Math0/TimeQuotientMetriplectic.lean) and [rational checks](verify_time_quotient_metriplectic.py).

## 1. Why a time direction needs more than lost information

**Start with the dynamics.** Let $U_s$ be a complete Hamiltonian flow on an invariant region in canonical phase space. For $H\in C^2$ and $X_H=(H_p,-H_q)$,

$$
\operatorname{div} X_H=\sum_i(H_{q_i p_i}-H_{p_i q_i})=0,\qquad
\frac{d}{ds}\det DU_s=(\operatorname{div}X_H)\circ U_s\,\det DU_s=0.
$$

The initial determinant is one. Hence Liouville volume $\mu$ is preserved. Transport of a density gives $\rho_s=\rho_0\circ U_{-s}$, so the fine Gibbs entropy $-k_B\int\rho_s\log\rho_s\,d\mu$ is constant whenever defined. A positive-volume cloud cannot shrink to smaller volume under this flow.

This derivation uses [Hamilton's equations and Liouville's theorem](https://www.damtp.cam.ac.uk/user/tong/dynamics/dynhtml/S4.html). Volume preservation, invertibility and physical time reversal are three separate hypotheses.

**What did the camera discard?** Choose a measurable observation $\Pi:X\to Y$ with cells $C_y=\Pi^{-1}(y)$ of positive finite measure. Set $S_B(y)=k_B\log(\mu(C_y)/\mu_0)$ for a fixed reference volume. This is a [Boltzmann cell entropy](https://arxiv.org/abs/cond-mat/0304251). A trajectory can enter a larger cell while its transported cloud retains exactly its old volume.

For any nonempty target space $Z$, a target $F:X\to Z$ can be recovered as $g\circ\Pi$ exactly when $F$ is constant on each fiber. Necessity follows by substitution. Sufficiency follows by taking the common value and choosing any default off the image.

This is [Math0.FiberUnidentifiability, `factorization` and `twoPoint`](https://github.com/Foundation-0/math0/blob/6d22b434d444638474b9ad62f3a242ebe36e6916/lean/Math0/FiberUnidentifiability.lean#L25-L38). For two real answers on one fiber, the triangle inequality forces some error at least half their separation.

* Taking $F=\mathrm{id}$ rules out a decoder precisely when $\Pi$ is non-injective. Nevertheless $\Pi\circ U^{-1}\circ U=\Pi$ for **every** observation.

* Taking $F=\Pi\circ U$ tests whether the next picture depends only on the current one. A non-injective observation can pass this test. Reversibility of a closed macro step additionally requires closure for the inverse on the image.

* Taking $F$ to be the sign of the next entropy change tests whether a snapshot determines an arrow.

**Why can't coarse observation alone choose the arrow?** Suppose $\Theta^2=I$, $\Theta U_s\Theta=U_{-s}$ and $\Theta$ preserves volume. Momentum reversal works for a momentum-even Hamiltonian. Reverse external time-odd controls too if the model requires it. For $U=U_s$,

$$
x\longrightarrow Ux
\quad\longleftrightarrow\quad
\Theta Ux\longrightarrow U\Theta Ux=\Theta x .
$$

If $S=S_B\circ\Pi$ is even under $\Theta$, the two increments are negatives. Thus $S(Ux)\ge S(x)$ **for all** $x$ implies equality everywhere. Evenness of the entire picture is unnecessary for this conclusion. If velocities are recorded, reverse their signs when comparing movies. Lean proves this obstruction in `reverse_edge` and `loschmidt`, beyond the inverse identity in `quotient_roundtrip`.

For time-even cells, normalize a finite Liouville measure invariant under both $U$ and $\Theta$. Then $x\mapsto\Theta U^k x$ pairs entire observed words of length $k+1$ with their reversals at equal probability. In particular, writing $P_s(a,b)=\mu(C_a\cap U_s^{-1}C_b)/\mu(C_a)$,

$$
\mu(C_a)P_s(a,b)=\mu(C_b)P_s(b,a).
$$

This is a two-time identity. No Markov assumption entered. A transition from a small cell can be much likelier **conditional on its start** than the reverse conditioned on the large cell. Also, for any small set $D$, $\Pr[U_s x\in D\mid x\in C_b]\le\mu(D)/\mu(C_b)$. This bound says nothing about how quickly a small preparation spreads.

**Exact control.** On $\mathbb Z/6$, add one, reverse by $x\mapsto-x$ and observe `ABCCCB` at indices $0,\ldots,5$. Cell sizes along $0,1,2$ are $1,2,3$. Along $4,5,0$ they are $3,2,1$. States 1 and 5 both show B and give opposite next signs. The same dynamics viewed through parity has an invertible two-state update. From rare state 0, sizes increase in both time directions for two steps.

The verifier checks all starting points through one period.

**What breaks the tie?** A low-entropy past boundary (the [Past Hypothesis](https://plato.stanford.edu/archives/spr2026/entries/time-thermo/)), a typicality measure on that preparation, and dynamics that actually disperse the preparation over the times of interest can support a statistical arrow. Conditioning only on a rare present cell in a reversible equilibrium ensemble treats both sides alike.

Identity dynamics never disperse. A low-entropy boundary alone cannot guarantee monotonicity. Driving, reservoirs or resetting each cell to a fresh distribution insert extra assumptions. A reversible process with an asymmetric ensemble need not have a reversible observed path law.

**Why do some coarse models have an entropy theorem?** On a finite partition let $P$ replace a density by its mean on each cell, and $U_*\rho=\rho\circ U^{-1}$. Jensen's inequality for $-u\log u$ gives $S_G(P\rho)\ge S_G(\rho)$, with equality for a density already constant on each cell. Consequently the *reset dynamics* $\rho_{n+1}=P U_*\rho_n$ has nondecreasing Gibbs entropy.

A camera that only reads $P U_*^n\rho_0$ never feeds the erased correlations back into the dynamics as fresh cell averages. In general $P U_*^n\ne(P U_*)^n$. In the six-state example start at 0. The exact two-step state is 2 in C, whereas resetting after the first step redistributes over 1 and 5, so the next observations split between C and A.

Both forward and backward reset protocols increase entropy weakly in their own direction of application.

**Scope of “time as a quotient shadow.”** $s\mapsto\Pi U_s x$ assumes an ordered parameter already. It can hide information and support a coarse record of change. Neither the parameter, its units, nor its preferred orientation follows from non-injectivity. The proof stops at the impossibility of an everywhere-strict arrow under the stated symmetries. The origin of the boundary condition remains open.

## 2. Which zero occurs at a horizon, and which at equilibrium?

Use units $G_{\rm Newton}=c_{\rm light}=1$, signature $(-,+,+,+)$, $r_s=2M$ and $f=1-r_s/r$. Outside Schwarzschild,

$$
ds^2=-f\,dt^2+f^{-1}dr^2+r^2d\Omega^2,\qquad
\frac{d\tau_{\rm static}}{dt}=N=\sqrt{f}.
$$

Here the shift is zero and $t$ is normalized at infinity. The **rate** tends to zero for hovering clocks as $r\downarrow r_s$. The derivative $dN/dr=r_s/(2r^2\sqrt f)$ diverges, and even $dN/d\ell=r_s/(2r^2)$ for outward proper distance $d\ell=dr/\sqrt f$ has a positive limit. No static timelike clock exists at the horizon. The distant clock itself runs normally.

Light from the approach is increasingly delayed and redshifted. In a general slicing $g_{00}=-N^2+h_{ij}\beta^i\beta^j$ with shift $\beta$, so $\sqrt{-g_{00}}$ need not be the lapse.

**Crossing proof.** For a radial geodesic falling from rest at infinity, energy per unit mass $f\dot t=1$ and normalization give $\dot r=-\sqrt{r_s/r}$, with dots in proper time. From finite $r_0>r_s$,

$$
\Delta\tau=\frac{2(r_0^{3/2}-r_s^{3/2})}{3\sqrt{r_s}},\qquad
\frac{dt}{dr}=-\frac{\sqrt{r/r_s}}{f}.
$$

The second expression has a logarithmically divergent integral at the horizon. Set $dv=dt+dr/f$. Then $ds^2=-f\,dv^2+2\,dv\,dr+r^2d\Omega^2$, whose radial block has determinant $-1$, and $\dot v=1/(1+\sqrt{r_s/r})\to1/2$. The worldline crosses with $\dot r=-1$. For $r_s=1,r_0=4$, the duration is $14/3$. The rational checks verify timelike normalization on both sides.

A second control is ingoing Painlevé–Gullstrand time $dT=dt+\sqrt{r_s/r}\,dr/f$. The metric becomes $-dT^2+(dr+\sqrt{r_s/r}\,dT)^2+r^2d\Omega^2$ with lapse one at the same horizon. The causal horizon survives the coordinate change. See [Tong, Black Holes](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S6.html).

**Equilibrium proof.** Let $\mathcal C$ be a smooth manifold of states obeying the conserved constraints. At an interior entropy maximum, differentiating along every two-sided allowed curve gives $d(S|_{\mathcal C})=0$. This covector is zero in every regular state chart and its gradient is zero for every positive definite metric on $\mathcal C$.

The ambient differential can be a nonzero combination of constraint differentials, e.g. $\partial S/\partial E=1/T$. Stationarity alone does not certify a maximum. Boundaries require one-sided conditions.

If $\dot y=K\,dS$ with symmetric positive semidefinite mobility on the allowed states, $\dot S=dS(K\,dS)\ge0$. Zero production here means the force is in the kernel. To infer zero force from this equation alone requires positive definiteness on the allowed directions. In relativistic equilibrium with a nondissipative entropy current, $\nabla_\mu s^\mu=0$ is a spacetime scalar in **all frames**.

This does not require all coordinate gradients of local entropy density or temperature to vanish. Indeed [Tolman equilibrium](https://arxiv.org/abs/1803.04106) permits $T_{\rm local}\sqrt f=\mathrm{constant}$ in a static exterior. A boost can change the components of a current while preserving its divergence.

**Independence witness.** Couple the geometry only as a test background to a small internal exchange system with $S(u,v)=u+v-(u-v)^2$ at fixed $u+v$. Its derivative along $(1,-1)$ is $-4(u-v)$. At $u=v$ the ambient derivative is $(1,1)$. Choose $u-v=0$ or $1/3$ independently at $r=4r_s$ or at the crossing. All four pairs of zero/nonzero tests occur, using the exterior limit of $N$ at crossing.

No static material at the horizon is assumed. This proves logical separation in the test model. In a hypothetical heat death, exhaustion of accessible free-energy differences could end sustained dissipative record-making. Proper time would still be defined along timelike worldlines. Whether our universe reaches such a state is a separate cosmological question.

## 3. What still oscillates when nothing returns?

**A damped wave can keep oscillating.** Attenuation in a medium, coupling to a detector and radiation reaction can remove energy from the observed subsystem. A moving source also changes its location between successive turns. A proof requiring exact recurrence would miss all these cases. Absorption depends on the coupling. A nondissipative medium or an ideal observation need not damp a mode.

There is no privileged absolute 3D frame.

### 3.1 Remove common drift, then ask about internal motion

At one Newtonian time, translations act by $(q_1,q_2)\mapsto(q_1+a,q_2+a)$. The difference $r=q_1-q_2$ is invariant and complete for this quotient. Equal differences imply the same displacement of both points. For positive masses, writing $Q=(m_1q_1+m_2q_2)/(m_1+m_2)$, the representative with $Q=0$ is $(m_2r,-m_1r)/(m_1+m_2)$. Use relative velocity too for a dynamical state.

Common boosts cancel, and a fixed spatial rotation rotates the difference while preserving norms, angles and return tests.

For $Q(s)=Vs\,e_3$ and $r(s)=a(\cos\omega s,\sin\omega s,0)$, each trajectory is a helix for $V\omega\ne0$. After $P=2\pi/|\omega|$ both have moved $VP\,e_3$, while $(r,\dot r)$ has returned. The verifier's masses 1 and 2 move four units in four quarter-turns. This quotient removes a specified symmetry. If an external field depends on $Q$, the projected state may have no closed law.

A time-dependent rotating frame can remove a visible angle but changes the equations. Generic curved spacetimes need not admit global translations or a canonical center of mass.

A radiating binary can lose separation while accumulating phase even in relative variables. In the weak-field circular approximation $E_{\rm orb}=-G M\mu/(2r)$ for total mass $M$ and reduced mass $\mu$. Positive outgoing power gives $\dot E_{\rm orb}<0$, hence $\dot r<0$, while $\dot\phi\simeq\sqrt{GM/r^3}>0$.

Compare [LIGO and Virgo's derivation](https://dcc.ligo.org/public/0126/P1600161/016/BBHBasicsANDPFullAuth.pdf#page=10). This example makes no global two-dimensional representation claim for GR.

### 3.2 The sharp continuous linear obstruction

[The closed-path result](../../lean/Math0/PureGradientFlow.lean) forces a nonincreasing energy to be constant along a closed chain. To infer rest needs a **strict** loss condition off equilibrium. For $\dot x=-\nabla V$ one has $\dot V=-\|\nabla V\|^2$, so integrating over a period gives rest. That argument alone leaves damped motion undecided.

Fix an autonomous finite-dimensional real linear flow $\dot x=-Gx$, $G=G^\top$. The spectral theorem gives an orthonormal basis and coordinates $y_i(s)=e^{-\lambda_i s}y_i(0)$ with real $\lambda_i$. Each coordinate retains its sign or is identically zero. Every direction decays exactly when $G$ is positive definite. Reality alone needs only symmetry.

For any nonzero trajectory even $x(s)\cdot x(u)=\sum_i e^{-\lambda_i(s+u)}y_i(0)^2>0$. All pairs of full-state vectors thus make angles strictly below a right angle. In two dimensions even a half-turn about zero is impossible. In the eigenbasis with both components nonzero, the slope is a fixed number times $e^{-(\lambda_2-\lambda_1)s}$.

For $G=\left(\begin{smallmatrix}a&b\\b&d\end{smallmatrix}\right)$, the characteristic discriminant of either sign is

$$
\Delta=(a+d)^2-4(ad-b^2)=(a-d)^2+4b^2\ge0.
$$

Thus **no intrinsic sinusoidal mode, damped focus or decaying spiral** occurs even for a short interval of this flow. This also holds in a fixed positive definite metric. The generator $-KH$ with $K>0$ symmetric and $H=H^\top$ is similar to $-K^{1/2}HK^{1/2}$. Reality of the spectrum survives arbitrary fixed similarities. Matrix symmetry itself is basis-dependent.

Lean proves `gradient_discriminant` and `gradient_real_spectrum`, the latter for every finite index set.

**How far does that extend to a measurement?** A fixed scalar linear readout is a real exponential sum. With $n$ distinct active rates it has at most $n-1$ distinct zeros unless identically zero. Divide by one exponential, differentiate to remove its constant term and apply Rolle's theorem inductively.

It cannot equal a nontrivial damped sinusoid on any open interval, since both functions are analytic and the latter has infinitely many zeros. But even $G=\operatorname{diag}(1,2,3)$ and $x(0)=(1,1,1)$ give the readout
$y=z(z-1/4)(z-1/2)$ for $z=e^{-s}$. At $z=1,1/3,1/8$ it is $3/8,-1/216,3/512$. Taking $z\prod_{i=1}^{n-1}(z-a_i)$ with distinct $a_i\in(0,1)$ attains the bound.

A few lobes in a trace are insufficient evidence for a complex mode.

**Even an autonomous smooth nonlinear gradient can spiral.** In polar coordinates put $u=\theta+\log r$, $f(u)=1+\tfrac12\sin u$, $V=\exp[-f(u)/r]$ for $r>0$ and $V(0)=0$. Periodicity makes it single-valued. Each Cartesian derivative away from zero is bounded near zero by some power of $1/r$ times $e^{-1/(2r)}$, so the extension is smooth and flat.

For the Euclidean negative gradient, $\dot r=-V_r$ and $\dot\theta=-V_\theta/r^2$. On $u=0$ modulo $2\pi$,

$$
\dot r=-V/(2r^2),\qquad \dot\theta=V/(2r^3),\qquad \dot u=0 .
$$

Thus $\theta=-\log r$ winds unboundedly as $r\downarrow0$ over duration $\int_0^{r_0}2r^2e^{1/r}dr=\infty$. This identifies the role of linearity. Even discrete gradient descent on $V=x^2/2$ alternates and decays for a step size between 1 and 2.

### 3.3 When the skew term is necessary and when it suffices

In a fixed orthonormal basis every real matrix has a unique symmetric plus skew decomposition. A nonreal eigenvalue forces nonzero skew. For $J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$ and $M=-\alpha I+\omega J$,

$$
\Delta=-4\omega^2,\qquad \lambda_\pm=-\alpha\pm i\omega,\qquad
e^{sM}=e^{-\alpha s}(\cos(\omega s)I+\sin(\omega s)J).
$$

Every nonzero trajectory spirals inward exactly when $\alpha>0$ and $\omega\ne0$. With $\omega\ne0$, zero damping gives circles and negative damping gives outward spirals. With $\omega=0$ motion is radial, including rest when $\alpha=0$. There are **two different gains**,

$$
\|Mx\|^2=(\alpha^2+\omega^2)\|x\|^2,\qquad
\frac{d}{ds}\|x\|^2=-2\alpha\|x\|^2.
$$

The bare matrix strictly contracts nonzero vectors iff $\alpha^2+\omega^2<1$ in the chosen time units. At $\alpha=\omega=1$ it doubles squared length, yet the flow contracts for every positive duration. For $M=-G+\omega J$ with the general symmetric $G$ above, complex modes instead require $4\omega^2>(a-d)^2+4b^2$, with decay when $a+d>0$. At $(a,b,d,\omega)=(1,0,4,1)$ the discriminant is 5.

These are `generator_strict_iff`, `flow_strict` and `anisotropic_threshold`.

For a damped wave mode $\ddot q+2\beta\dot q+\Omega^2 q=0$, the state $(\Omega q,\dot q)$ has generator $-\Omega J-\operatorname{diag}(0,2\beta)$. Energy falls at rate $-2\beta\dot q^2$ while the mode rings for $0<\beta<\Omega$. This covers a lossy wave without an exact return. The skew term in a linear representation need not itself define a symplectic structure in general dimensions.

Neither an arbitrary observed wave nor the nonlinear Einstein equations are thereby identified with this constant matrix.

## 4. The exact spin operator and a recurrent implementation

### 4.1 One spin, then a closed thermodynamic extension

For $\|m\|=1$ in $\mathbb R^3$, put $C_mv=m\times v$ and $P_m=I-mm^\top$. The scalar triple product gives $C_m^\top=-C_m$ and the vector triple product gives $C_m^2=-P_m$. For an autonomous field $H=-g=-\nabla F(m)$, the explicit Landau–Lifshitz form of LLG with effective coefficients is

$$
\dot m=-\gamma C_m H-\alpha C_m^2 H
      =-\gamma C_m H+\alpha P_m H
      =(\gamma C_m-\alpha P_m)g .
$$

Both terms are tangent. $P_m=P_m^\top=P_m^2$ and $\dot F=-\alpha\|P_mg\|^2\le0$ for $\alpha\ge0$. Precession can persist at zero damping. An arbitrary learned field need not be integrable as $-\nabla F$. Lean's `llg_split`, `llg_tangent` and `llg_energy` prove the algebra separately from the assumption about $F$.

This is the [spin Poisson and double-bracket decomposition](https://arxiv.org/pdf/1812.06634#page=33), often called metriplectic in the one-energy sense.

For [strict GENERIC](https://arxiv.org/pdf/1609.05765#page=19) require a Poisson operator $\mathcal J$, a symmetric positive semidefinite operator $\mathcal M$, total energy $\mathcal E$, entropy $\mathcal S$, and the degeneracies $\mathcal J\,d\mathcal S=\mathcal M\,d\mathcal E=0$. The spin energy above generally decreases. A concrete reservoir closes the balance.

In units with bath temperature one, append $b\in\mathbb R$ and set

$$
\mathcal E=F+b,\quad \mathcal S=b,\quad
\mathcal J=\operatorname{diag}(\gamma C_m,0),\quad
D(v,s)=P_m(v-sg),\quad \mathcal M=\alpha D^\top D .
$$

For constant $\gamma$ the spin bracket is the signed Lie–Poisson bracket from the cross product. Its Jacobi identity follows from the cyclic triple-product identity, and $\|m\|^2$ is a Casimir so the bracket restricts to $S^2$. The independent bath coordinate commutes with everything in this bracket. Now $D(g,1)=0$ and $\mathcal J(0,1)=0$. Multiplication gives

$$
\mathcal J\,d\mathcal E+\mathcal M\,d\mathcal S
=(\gamma C_mg-\alpha P_mg,\ \alpha\|P_mg\|^2).
$$

Total energy is constant and bath entropy increases weakly. The verifier checks both degeneracies and the balance. This is an explicit mathematical extension, with no inference of a physical bath inside a neural network.

On $S^{d-1}$ the projector still works and $P_m A P_m$ is tangent and skew for any $A^\top=-A$. One must supply $A$ and check any claimed Poisson properties. The ordinary three-vector cross product supplies neither a canonical turn on every sphere nor a complex structure on an odd-dimensional tangent space. The recurrent implementation uses a **product of two-spheres**, one per spin.

### 4.2 Which operator actually runs?

The archived recurrent spin implementation uses a spinor lift and a Hopf map. For one fixed nonzero field away from cutoffs, $u=\mathrm{lift}(-\widehat H)$, $P_-=uu^*$, $P_+=I-P_-$ and

$$
y=h\alpha\|H\|,\quad \phi=h\gamma\|H\|,\qquad
I-(1-e^{-y+i\phi})P_-=P_++e^{-y+i\phi}P_- .
$$

Choose an oriented frame with $\widehat H=e_3$. The two components are $(\psi_+,\psi_-)$. The ratio $z=\psi_-/\psi_+=(m_x+i m_y)/(1+m_z)$ obeys **exactly** $z'=e^{-y+i\phi}z$. Equivalently the continuous spin equation gives $\dot z=(-\alpha+i\gamma)\|H\|z$. Common spinor rescaling cancels. The antipode lies outside this chart and is fixed, unstable for positive damping.

The formulas identify $c=e^{-y}$ and $t=\tan(\phi/2)$ except at odd multiples of $\pi$, where the rotation is $-I$. The reference evaluates exponentials and trigonometric functions. Rational $t$ selects a subfamily. Taking $t=\phi/2$ instead gives the midpoint precession approximation.

The default configuration has 64 spins, width 192, two blocks and $h=1/2$. The split block uses $\alpha=\mathrm{softplus}(\mathrm{raw})+0.05$, zero $\gamma$ in A and $2\tanh(\mathrm{linear}/2)$ in B. The one-sided delta bank feeds A. The spin factors scan **tokens**. The outer loop recomputes fields, mixes and projects states, and restarts the scan. Hard stores introduce additional error.

Neither a fixed axis nor a Lipschitz constant below one for the outer loop follows.

The fixed-point loss `fp_loss` averages squared chord distances per Bloch triple between outer refinements $K-1,K$. To see what such a penalty measures on **one** frozen step, write $z'=c e^{i\theta}z$. Direct subtraction and the Hopf map give

$$
|z'-z|^2=\left((1-c)^2+\frac{4ct^2}{1+t^2}\right)|z|^2,\qquad
\|m(z')-m(z)\|^2=\frac{4|z'-z|^2}{(1+|z|^2)(1+c^2|z|^2)}.
$$

Thus an ordinary residual charges intentional phase motion. A residual relative to $e^{i\theta}z$ removes that angular charge. This supplies a control for a declared rotation. The outer residual involves the entire refinement. The chart-to-sphere factor also explains why plane contraction need not be uniform in the spherical metric.

## 5. Quantization kicks versus phase memory

### 5.1 Exact planar theorem

Take $t\in\mathbb R$, $0<c\le1$, $J$ as above and the Euclidean norm. Set

$$
R=R(t)=(I-tJ)^{-1}(I+tJ)=
\frac1{1+t^2}\begin{pmatrix}1-t^2&-2t\\2t&1-t^2\end{pmatrix},\qquad T=cR .
$$

Here $t$ is a half-angle parameter, separate from clock time. From $(1-t^2)^2+4t^2=(1+t^2)^2$ we get $R^\top R=I$, $\det R=1$, $R^{-1}=R(-t)$ and $T^\top JT=c^2J$. This is symplectic at $c=1$ and conformally symplectic otherwise. The adjective “metriplectic” below describes a split turn and decay. No assertion of discrete closed-system GENERIC follows from the factorization alone.

In complex coordinates $R$ multiplies by $e^{i\theta}$ with $\theta=2\arctan t$. The eigenvalues of $T$ are $c e^{\pm i\theta}$. Thus $T^k=c^kR^k$ and

$$
\|T^k e\|=c^k\|e\|,\qquad \arg(T^k e)=\arg e+k\theta\pmod{2\pi}\quad(e\ne0).
$$

For rational $t,c$ every entry and squared norm on rational vectors is rational. The angle need not be rational. For $t=1/2$ the first column of $R$ is $(3/5,4/5)$. The continuous isotropic flow at duration $h$ matches $c=e^{-h\alpha}$ and $\theta=h\omega$ modulo a full turn. The alternative $c=(1+\alpha_{\rm step})^{-1}$ is a discrete damping parametrization.

Let $e_{n+1}=Te_n+\delta_n$, $\|\delta_n\|\le\epsilon$, with the perturbation **after** the step. Unroll and apply the triangle inequality,

$$
e_k=T^k e_0+\sum_{j=0}^{k-1}c^jR^j\delta_{k-1-j},\qquad
\|e_k\|\le c^k\|e_0\|+\epsilon S_k,\qquad
S_k=\sum_{j=0}^{k-1}c^j .
$$

Telescoping gives $(1-c)S_k=1-c^k<1$. For $0<c<1$, $\limsup_k\|e_k\|\le\epsilon/(1-c)$. From zero initial error this bound holds at every step. With arbitrary initial error the transient term matters. To attain the finite bound $\epsilon S_k$ take $\delta_n=R^{n+1}v$, $\|v\|=\epsilon$, and $e_0=0$. Then $e_k=S_kR^kv$. For a nonzero initial error point $v$ in the same direction as $e_0$.

No independence assumption entered.

| Step | One isolated kick and useful amplitude after $k$ more steps | Phase of clean state | Worst repeated error from zero |
|---|---|---|---|
| $c=1$ | 100% retained, 0% kick removal | Exact relative phase, known turn undoable | $k\epsilon$ attained. Two kicks $v,-Rv$ cancel. |
| $t=0$, $0<c<1$ | Fraction $c^k$ retained, tends to zero | Zero angular transport, initial direction preserved | $\epsilon(1-c^k)/(1-c)$ |
| $t\ne0$, $0<c<1$ | The same $c^k$ retention and recovery $1-c^k$ | Nonzero one-step turn, possibly a whole return after several steps | Same sharp bound, limiting envelope $\epsilon/(1-c)$ |

The common endpoint $c=1,t=0$ is identity. Recovery can be arbitrarily slow as $c\uparrow1$. A requested isolated residual fraction $\eta\in(0,1)$ at step $k>0$ requires $c\le\eta^{1/k}$. Clean phase transport says nothing about the phase of a nearly erased noisy vector. For any $c>0$ the exact finite-step map is invertible. Norm retention, retrievability in noise and task accuracy are different measurements.

Nearest rounding to an unclipped square mesh of width $h$ gives $\epsilon=h/\sqrt2$. State-dependent errors still satisfy the bound. On that mesh, $t=0,c=3/4$ maps $(h,0)$ right back to itself after rounding. Bounded error need not vanish. With clipping or changed weights, bound the actual local discrepancy separately.

If independent zero-mean kicks of common second moment $\sigma^2$ replace worst-case kicks, the zero-start mean squared error is $\sigma^2\sum_{j<k}c^{2j}$. Correlated errors add signed cross terms.

Lean proves the real angle, powers, decay, sharp adversarial envelope and cancellation in `phase_angle` through `cancelling_pair`. `turn_many` and `residual_split` also apply over $\mathbb Q$. The checker separately replays the implicit Cayley equation, signed area, inverse, repeated grid rounding and aligned kicks through 32 steps.

### 5.2 Invert the question. Can the old symbol still be read?

Suppose the only observation is the complete final vector, $T,k$ are known, and hidden perturbations are arbitrary members of the closed $\epsilon$-ball at every step. From a codeword $x$ the reachable set is **exactly** the closed ball with center $T^k x$ and radius $\epsilon S_k$. One inclusion follows above. For $k>0$ and a requested offset $w$ in the ball choose $\delta_{k-1-j}=R^{-j}w/S_k$.

Each is allowed and their transported sum is $w$.

For two symbols initially separated by $d$, perfect worst-case decoding is possible precisely when

$$
\boxed{c^k d>2\epsilon S_k\quad\Longleftrightarrow\quad
d>2\epsilon\sum_{i=1}^k c^{-i}.}
$$

Disjoint balls permit nearest-center decoding. At contact or overlap the midpoint has two possible origins, exactly the fiber obstruction of §1. It remains a rational witness for rational inputs. The criterion extends to a finite codebook by minimum separation. For a specific deterministic codec the ball may be an overestimate, so disjointness remains sufficient while necessity can fail.

With $\epsilon=1/32$ and $k=4$ the required input separations are strictly above $15/8$, $175/324$ and $1/4$ for $c=1/2,3/4,1$ respectively. For fixed positive $\epsilon,k$ the threshold strictly improves towards $c=1$. **Damping helps absolute cleanup but cannot improve this worst-case memory criterion on the same plane.**

Lean's `common_retention` shows equality of signal and single-kick attenuation. The full ball argument is a paper proof with rational midpoint replays.

Changing only $t$ cannot improve this isotropic bound either. In coordinates $u_n=R^{-n}x_n$ the clean update is scalar shrinkage. An empirical advantage from rotation must involve a readout, input timing, structured disturbances, nonlinear coupling or a quantizer with preferred axes. This is a useful null experiment.

### 5.3 A precise interior optimum and its budget window

Charge $A>0$ times the sharp infinite-horizon kick gain and $B>0$ times the **excess one-step inverse gain** $1/c-1$ for restoring amplitude. With both costs expressed in common units,

$$
L_0(c)=\frac A{1-c}+B\frac{1-c}{c},\qquad L(c)=L_0(c)+B=\frac A{1-c}+\frac Bc,\quad 0<c<1 .
$$

The second price is a design choice. It can reflect the cost of amplification. The actual fraction lost after $k$ steps is $1-c^k$. Write $p=\sqrt A$, $q=\sqrt B$. Common denominators give

$$
L(c)-(p+q)^2=\frac{(cp-(1-c)q)^2}{c(1-c)}\ge0,\qquad
c_*=\frac q{p+q},\quad \alpha_{\rm step,*}=\frac pq .
$$

Equality forces exactly $c=c_*$. Also $L'=A/(1-c)^2-B/c^2$ changes sign there from negative to positive. Both endpoint limits are infinite. The minimum of $L_0$ is $A+2\sqrt{AB}$. Positive rational $p,q$ suffice for a rational optimizer. General rational weights can have an irrational optimum over the reals.

For $p=1,q=3$, $(c_*,L_*,L_{0,*})=(3/4,16,7)$. The exact identity

$$
c(1-c)(L-20)=20(c-1/2)(c-9/10)
$$

gives the weak budget interval $[1/2,9/10]$ and the strict open interval. In general $r=(1-c)/c$ maps the domain bijectively onto $r>0$ and $L=A+B+A/r+Br$. This is the [scale-reversal window](SCALE_REVERSAL_DUALITY.md#21-exact-window-on-the-positive-half-line) with both exponents one and a budget shift. A strict window exists iff the budget exceeds $(p+q)^2$. Intersect with the implemented grid.

Lean proves `loss_excess` through `real_optimum`, including the rational window. Neither the proxy nor its optimum is a theorem about network depth or held-out accuracy.

## 6. Experiments for recurrent updates

**Use the gradient where the target is a fixed answer.** For a quadratic refinement energy $V_a(x)=\tfrac12(x-x_a)^\top G(x-x_a)$ with $G\succeq\mu I$ and $\mu>0$, symmetric gradient flow reduces distance to $x_a$ by at least the fraction $1-e^{-\mu s}$. This is a useful denoising or consistency step when the target is held by an anchor.

It also erases past differences along every positive-curvature direction. Splitting a state into slow memory coordinates and fast residual coordinates would let the gains differ. It helps only if the signal and error actually separate. This is the reason to test distinct roles for A and B below.

If $F_a$ is a contraction with factor $\rho<1$ on a complete invariant state space for fixed input $a$, its fixed point $x_*$ is unique and
$\|x-x_*\|\le\|x-F_a(x)\|/(1-\rho)$ by the triangle inequality. This gives a stopping rule. A small residual without a gain bound can coexist with a large error, e.g. $F_a(x)=(1-\delta)x$ for tiny $\delta>0$.

In a tied recurrence $x_{j+1}=Tx_j+Ba$ the fixed point is $(I-T)^{-1}Ba$ for $c<1$. Repeated access to the anchor can preserve input information while initial-state differences decay. Early-state gradients through this linear plane also shrink by $c^k$, since the adjoint has the same singular values.

This distinguishes [equilibrium inference](https://arxiv.org/abs/1909.01377) from the finite-depth phase and memory role of [linear recurrent units](https://arxiv.org/abs/2303.06349).

An archived experiment used a single $0.01$ radian tangent kick at refinement 4. The measured recovery $1-\mathrm{RMS}_8/\mathrm{RMS}_4$ was 98.95%, 97.30% and 98.38% at seeds 101, 202 and 303 with bounded LLG, a two-sided input bank and unit fixed-point loss weight.

Absolute bits-per-byte drift from depth 6 to 8 fell on all three seeds against the same bank without that loss. Repeated-label correct counts were 70 versus 78 of 768, respectively. This supports local recovery from one kick. Recall improvement, repeated-kick recovery and transfer to the one-sided bank remain open.

The archived report states SHA-256 `fa1c3207fda9c0e06b2c4cc316178fe46d5392043ea641c4c8e5b91fedb7a442`. The archived data hash to `fa1c3207fda9c0e06b2c4cc413178fe46d5392043ea641c4c8e5b91fedb7a442`, which matches the data receipt. The measurements agree to rounding. Byte identity with the cited record remains unresolved.

### Proposed experiment for a rotation and damping layer

The grid, margins and resource budget define a proposed experiment. First test the exact operator, then the learned block, then the two application transfers.

1. **Fixed-plane calibration.** On one GPU replay $k=1,4,7,16,32$, $t=0,\pm1/2,1$, $c=1/2,3/4,9/10,1$ on 24 feature pairs. Use the rational verifier's unit vector, mesh $1/64$, $\epsilon=1/32$, single, aligned and alternating kicks. Use separate runs for injected kicks and actual nearest rounding.

   Compare FP64 and FP32 with the rational targets before any training, requiring absolute error at most $10^{-11}$ and $10^{-4}$ respectively for unrounded unit-scale trajectories. For rounded trajectories score the measured local perturbations, rounding ties and clipping separately. A bound violation beyond the arithmetic tolerance stops the port.

   Test nearest-center decoding at 1/2, 1 and 3/2 times the contact threshold with the midpoint construction. Recompute in co-rotating coordinates, rotating the readout, forcing and quantizer grid together. Any residual improvement there calls for an implementation check.

2. **Matched recurrent spin fixture.** The reduced training fixture below differs from the 813,700-parameter CPU reference. One block, 16 spins, width 48, two heads, key width 8, feed-forward layer with 32 spins, 39,346 allocated parameters. Seeds 101/202/303 with paired initial weights, training batches and evaluation examples.

   Train FP32 for 48 AdamW updates per arm, learning rate 0.003, betas (0.9, 0.99), decay 0.01, depth 6, length 24, eight examples per task per update. Average byte prediction and key recall cross-entropies equally. Use the prior WikiText-2 raw revision `b08601e04326c79dfdd32d625aee71d232d685c3` and train/test prefixes 131072/65536 bytes.

   Use all three recall buckets and 256 test queries per bucket and seed. Preserve the harness's held-out window and query generator. Hash inputs and weights. No test fitting.

3. **Ablation.** Keep the one-sided delta bank and split A unchanged. In split B only, replace the per-token eigenvalue $e^{-y+i\phi}$ by $c e^{2i\arctan t}$ about the same predicted axis, using identity on a zero field. Fix $(c,t)$ in $\{3/4,1\}\times\{0,1/2\}$, then add $(1/2,1/2),(9/10,1/2)$ and a sign-alternating $t=(-1)^j/2,c=3/4$ by token index $j$.

   Keep the same projections allocated and executed. Log inactive degrees of freedom. Compare within this fixed grid first. Include native learned bounded LLG with and without `fp_loss` as references and the old two-sided pair for reproduction only. Main fixed arms use weight one on the outer residual. Add three controls to the proposed $(3/4,1/2)$ arm.

   Change one thing at a time by dropping the penalty, shuffling training targets or drawing uniform targets. For the frozen-plane calibration compare ordinary and rotation-compensated residuals with the same turn. Do not assign the token angle to an outer refinement.

4. **Readouts and falsifiers.** Score depths 4, 6, 8 and 16. Record clean bits per byte, absolute 6→8 drift, recall by bucket, isolated tangent recovery, state RMS against each arm's own clean run after **every** quantized refinement, KL divergence between clean and quantized output probabilities, signed angular error and amplitude separately. In the frozen-plane test use $x_0=(3/5,4/5)$.

   Score first-coordinate mean squared error (MSE) at lags 1–8 against $(3/4)^j[R(1/2)^j x_0]_1$ and norm MSE against $(3/4)^j$. These synthetic targets test the implementation of phase, independently of the recall task. Replay FP32, row W8A8 and row Q1.15 with hard inference stores. Check prefix invariance by suffix mutation at cuts 1, 6, 15, 16, 17, 23 and batch-companion swaps.

   Include a planted future read and current-token sensitivity. Hard rounding can zero all gradients. Any prefix change, nonfinite output or undetected planted read blocks promotion.

5. **Predeclared decision.** Primary candidate $(3/4,1/2)$ must beat $(1,1/2)$ on repeated W8A8 depth-8 state RMS and $(3/4,0)$ on W8A8 depth-8 repeated-label recall on **each** seed. Require clean depth-6 bits per byte within +0.01 and clean depth-6 repeated-label accuracy at most one percentage point below native one-sided bounded LLG with `fp_loss`, both per seed.

   Require the same recovery and recall directions pooled under Q1.15 and strictly lower first-coordinate MSE than the alternating control in the FP32 calibration. A tie misses a strict gate. Log all arms, including misses, elapsed time, tokens/s, peak memory, joules and per-seed differences. If any gate fails, withhold the architecture claim. Even a pass supports only this pilot.

**Weight-quantization transfer.** Use the prior signed-error fixtures and controls, seeds 101/202/303, 256 calibration and 512 held-out pairs per seed. Compare weights from the original codec decoded to BF16 against original weights on the same inputs. Pair neighboring output features.

For two successive projected outputs $u_0,u_1$ score the coded recurrence $T\widehat u_0+\widehat u_1$ against the fixed clean target $T_{\rm ref}u_0+u_1$, with $T_{\rm ref}=(3/4)R(1/2)$. Fit $T$ on the calibration pairs from the §6 grid by output MSE. Apply magnitude and spectral controls to the same pairs and target.

Also log the error relative to each arm's own clean recurrence to separate codec effects from changing the task. In the frozen plane record $\delta_j=\widehat x_{j+1}-T\widehat x_j-b_j$ for known common input $b_j$. For a learned map use $\widehat F_j(\widehat x_j)-F_j(\widehat x_j)$ and measure clean propagation separately.

Record clipping, signal–error inner products and lagged cross terms between transported errors. Compare actual held-out output MSE against no damping, zero rotation, magnitude-only fit, calibration sign scramble and spectral fit. Freeze choices on calibration. Require a strict win over the best control in each anti-aligned and mixed seed cell.

Repeat with $T_{\rm ref}$ replaced by its transpose and by $3I/4$ to expose a preferred sign built into the target. A win only on the planted rotation establishes no native codec advantage. The earlier scalar cross-aware fit won 0/6 against the full controls.

**Diffusion transfer.** Use the archived 500-million-parameter diffusion checkpoint to test a hidden-state correction on open positions only. At each of eight model evaluations form the fresh layer-12 proposal $b_j$ and use $h_{j+1}=b_j+T(h_j-b_j)$ on adjacent feature pairs, initializing $h_0=b_0$. Reset committed positions. Read the same old state for all sites and commit simultaneously.

Compare $(3/4,1/2)$, $(3/4,0)$, $(1,1/2)$ and the original $T=0$ on 32 fixed held-out 64-token windows per seed with identical masks, noise draws, schedules and evaluation counts. Use official WikiText-2 test text, tokenize in order with the checkpoint tokenizer and sample window starts with the three fixture seeds.

Initially mask the last 32 tokens and commit four highest-confidence open tokens per evaluation, breaking ties by ascending index. Recompute all deep keys and values. Score W8A8 versus full uncached FP32 on common teacher-forced states by mean open-token KL and separately compare free-run token accuracy, latency and energy.

Require lower KL than all three controls with no accuracy reduction on each seed before further work. The theorem applies to deviations about a **common** proposal sequence. State-dependent denoising adds a forcing difference $(I-T)\Delta b_j$. No reverse-diffusion convergence or sampling-law guarantee follows.

## 7. Assumptions, controls and falsifiers

A robust loop would have to retain useful phase while settling unwanted motion, distinguish terminal recall from drift, and distinguish a temporal signal from a choice of axes. Each row gives a separate test for one of those assumptions.

| Retained assumption to peel | T1 · isolate prototype or selection | T2 · change representation and match a control | T3 · invert the task | T4 · proof or open boundary |
|---|---|---|---|---|
| A movie's blur fixes its time direction | Select a low-volume start, then remove that selection | Same permutation, color cells versus parity | Reverse the endpoint and ask for the opposite increment | §1 pairs edges and words. Universal monotonicity forces constancy for an even observable. The preparation remains an input. |
| Vanishing clock rate implies exhausted work | Hovering selects an increasingly accelerated observer | Change slicing at the same horizon, hold the internal system fixed | Cross in proper time, then vary the allowed exchange at fixed radius | §2 gives a regular crossing and all four zero tests. No cosmological prediction follows. |
| No repeated position rules out a cycle | Add common drift to a circular orbit | Remove the center motion, preserve the relative state | Lift the same relative path with any common translation | §3.1 proves completeness for translations. Radiation still changes the relative path. |
| Every oscillating trace needs skew | Separate scalar readout from the full state | Diagonalize, change metric, compare symmetric and anisotropic controls | Specify zeros of the readout or request a nonreal mode | §3.2 attains the zero bound. §3.3 gives the exact linear threshold. The smooth spiral defeats a universal nonlinear extension. |
| A spin update certifies a whole network | Freeze one field and remove stores | Compare Bloch coordinates, spinor ratio and the opposite pole | Restore the lost energy with a reservoir, then restore state dependence | §4 proves the closed extension under field integrability. Outer contraction remains unproved. |
| Recovery implies useful recall | Isolate a kick, then inject every step | Rotate into a moving basis, compare aligned and cancelling errors | Give both symbols the same final observation | §5.2 supplies the exact contact threshold. A codec and a trained readout need their own test. |
| Intermediate damping must win | Separate the chosen price from the observed score | Replace $c$ by odds, compare with the decoding threshold | Fix a budget, solve for every admissible setting | §5.3 gives the complete interval for the stated model. §6 holds empirical decisions for matched experiments. |

The checks exposed a distinction between the rate and gradient, a change of input bank and a hash mismatch. The exact transfers use the closure relation $\Pi U=f\Pi$ where it exists, the relative-position quotient, the fixed-field spin chart or the odds substitution. Gravitational redshift, entropy production and prediction loss each have their own equations.

### Novelty and evidence

| Level | Claim | Scope and prior work |
|---|---|---|
| N0 | Liouville, Loschmidt, proper time, constrained equilibrium, real spectrum and double-bracket damping | Classical results and their scoped derivations in sections 1–4. No foundational time theory. |
| N0 | Complex recurrent modes, geometric disturbance gain, scalar optimization | Linear systems, linear recurrent units, equilibrium models and the scale-reversal window already supply the mechanisms. |
| N1 candidate relative to this brief, priority held at N0 | Explicit six-state comparison, nonlinear counterexample, finite decoding contact paired with the frozen-step residual calculation and matched controls | Local repairs and test design. No exhaustive full-text comparison across neighboring fields or research priority claim. |
| N0 evidence, empirical question open | Earlier GPU results and proposed transfers | Prior records inspected, no new model replay. No N2, speedup, quantization advantage or universal optimum claimed. |

**Verification scope.** The 54 named Lean statements hold within their signatures. The spacetime calculation, nonlinear spiral, reservoir construction, reachable-set proof and ML analysis are paper derivations. The Python oracle is exact on the enumerated fixtures only, including the rational clock and exchange controls. It checks 14,379 conditions. Prior GPU data are source evidence.

The proposed experiments remain unrun and would give sampled evidence.

### Reproduce the checks

The [replay commands](README.md#reproduce-the-checks) build the integrated module, audit its axioms and compare verifier output across interpreter modes.
