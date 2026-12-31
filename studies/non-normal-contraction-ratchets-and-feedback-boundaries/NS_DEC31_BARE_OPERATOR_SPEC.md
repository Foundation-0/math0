# Retracing, transmission and return

## Bare operator specification for the December 31 source set

**The transferable result is a separation of tests.** A reversible excursion can carry a small component whose return cancels a large output. Removing that component can produce large one-pass gain. A second mechanism uses large internal gain to cancel a particular *measured* output.

Sustaining either mechanism across levels requires a separate estimate uniform in the last level. The five papers supply different parts of this argument.

| Paper | Stage A, what is supplied | Stage B, what must be reproduced |
|---|---|---|
| I | Imposed closed motion and small initial field | Encode, change coordinates, filter, undo. Bound the surviving component and the error after undoing. |
| II | Moving exterior layer | Mix two fast inputs into a slow output, then solve both directions of the coupling on the same history. |
| III | Prepared layer with prescribed incidents | Calibrate once, freeze the setting, sense with delay, amplify, mix with a reference and subtract in an integrated readout. |
| IV | One unforced initial state | Close the inputs, estimate the sensitive coordinates from delayed readings, renew the error bounds on every finite prefix. |
| V | One launch across parameters and a family of repeating limits | Generate signed parameter polynomials. Compare aligned and shifted histories to recover a common return up to phase and rotation. |

### Scope and source key

Stage A reports what the staged texts state. The source key uses bare Roman numerals for the five Navier-Stokes papers. Stage B contains identities, deductions and explicitly delimited models. No independent verification of the full analytic proofs or formal build is claimed. In particular the whole-space breakdown statement below is **Paper IV's theorem**. None of the matrix arguments proves it.

Line numbers refer to the staged files below `https://github.com/openai/math/tree/main/preprints/`. Each key selects a unique file by its prefix. The labels in parentheses are searchable in the source. Symbols such as $T,G,\tau$ are local to each calculation.

| Key | File pattern |
|---|---|
| I through V | `Robust-blowup-in-unforced-3D-Navier-Stokes-<Roman numeral>-*/build/main.tex` |
| Vacuum | `Vacuum-gravitational-collapse-I-*/build/main.tex` |
| Curve | `The-arithmetic-tensor-curve-*/guide/guide.tex` |
| Gravity | `Universal-computation-and-algorithmic-randomness-in-Newtonian-gravity-*/build/main.tex` |
| Borrow, Atlas | the borrowed-register and operator-atlas studies |

For a source-level formal cross-check, under `https://github.com/openai/math/tree/main/lean/ComparatorChallenges/` the `NavierStokes` targets with suffixes `VorticityPreparation.lean` 173-183, `StableBlowup.lean` 232-249, `ViscosityPreparation.lean` 200-228 and `PrescribedBlowup.lean` 226-267 have `sorry` placeholders.

The same holds in `NavierStokes.lean` 237-260, `NavierStokesAlternating.lean` 239-241 and `NavierStokesVelocity.lean` 1232-1270.

Separate declarations with proof terms occur under `OAI/MathematicalPhysics/NavierStokes/` in `WholeSpace/VorticityPreparation.lean` 31, `WholeSpace/StableFirstSingularities.lean` 27, `ViscosityControl/ControlProof.lean` 313, `WholeSpace/JointFirstSingularities.lean` 72 and `ReturningProfiles/StableReturningProfiles.lean` 24.

Reading those declarations does not certify their dependencies. The comparator file NavierStokesVelocity.lean also has a placeholder inside a definition at line 454, outside the four Clay statements. The separate static dependency audit reports 3,237 staged modules and 505 additional modules for the Clay proof.

These counts are a source inventory only. The whole-space construction uses I-IV. V addresses additional control and return questions. The periodic alternatives have separate formal developments beyond these five texts.

## Stage A. What each paper actually supplies

### I. Preparation by an imposed retracing motion

**One schedule for a family.** Let $\mathbb P$ be the divergence-free projection and $Z$ the fields supported on a compact set $K\subset U\Subset B$ with norm $\|e^{\rho|D|^\sigma}p\|_{H^{m+1}}$, $m\ge3$, $\rho\ge0$, $0<\sigma<1$.

For concentric $B\Subset B^+$ the paper fixes a 15-dimensional space of smooth solenoidal controls compactly supported in $B^+$, harmonic polynomial gradients of potential degree at most three on $B$.

Given a bounded ball in $Z$, compact positive viscosity interval, integers $l,J\ge0$, tolerances $\epsilon,d>0$ and any sufficiently small prescribed $T>0$, choose one retracing control of excursion $<d$ and a finite-rank linear seed $L$ into smooth compactly supported solenoidal fields in $U$ with $\|L\|_{Z\to H^l}<\epsilon$.

For $u(0)=Lp$ the terminal map $p\mapsto u(T)$ approximates $\mathbb P p$ to $<\epsilon$ through $J$ target derivatives in the corresponding order-$m$ norm, uniformly in targets and viscosity. Only the imposed motion retraces. Its extension can generate a shell force depending on the solution and viscosity. (I 127-153, 204-258, `thm:main`.)

**The explicit cancellation.** For $F_\pm$ inverse volume-preserving maps put $Q_F a=\mathbb P(DF)^t(a\circ F)$ on one-forms. Pullback preserves gradients, so $Q_F\mathbb P=Q_F$ and $Q_{F_-}Q_{F_+}=I$ on solenoidal inputs. The outward particle map is $F_-$, hence the first operator is $Q_{F_+}$. On the translation core, the maps shift by $\pm r(\cos kz,\sin kz)$ transversely. Use

$$
 r=k^{-1/4},\qquad \lambda=(kr^2)^{-1}=k^{-1/2},\qquad
 k^{-1}\ll\sqrt{t_k}\ll(kr)^{-1},\qquad t_k=k^{-7/4}.
$$

For a seed $\lambda a$ with local transverse curl $\lambda\psi$, the mean axial term before projection is $\psi/2+O(r)$ for **both** signs. The mean-zero term has size $O(\lambda r)$ after removal of a gradient. Its return has leading value $-\mathbb P(\psi\,dz)$ since $kr\,\lambda r=1$.

The pause erases that term, preserves the first half and leaves the seed to generate the other half. For disjoint boxes, $p=\sum_j\psi_j e_j$, $X=L^2\cap L^4$ with sum norm and ordinary unforced solution map $S_t^\nu$, the result is

$$
 Q_{F_-}S_{t_k}^\nu Q_{F_+}(\lambda a)
 =\mathbb P p+O_X(k^{-1/8}).
$$

The two return costs are $(k\sqrt{t_k})^{-1}$ for oscillations and $kr\sqrt{t_k}$ for the nonlinear correction. Both equal $k^{-1/8}$ uniformly on compact positive viscosity intervals. This is the fast-displacement calculation preceding implementation by smooth pulses. (I 839-865, 887-903, 936-953, 1007-1112, `prop:boxes`.)

**The separate layer construction.** In the local periodic model with a truncated velocity kernel, use transported graph coordinates and compare displacement and vorticity together. The input hierarchy fixes derivative orders, $G=n^g$, $\Omega=G^{10}$, then $\kappa$ with $\Omega^C\ll\kappa^{1/1000}$ for the required fixed powers, then the comparison exponent $K_f$ and amplitude exponent.

Choose successively small $\eta_s,\eta,\theta_T,\epsilon,\delta,\delta_s$ and finally large $K$ in $V=n^K$, with viscosity $V^{-2}$. The cell scale is $h=V^{-2/3}V^\eta$ up to the stated geometric factors. Release at $R_p=h^{-1}$, wind to $S_c=h^{-3/2}$, then pass decreasing depths

$$
 R_g=V^{3/5},\quad R_b=V^{1/10},\quad R_s=V^{\delta_s},\quad R_f=n^{K_f}.
$$

At $R_s$ the ideal comparison starts. For the specified carriers, envelopes and incident bounds the initial velocity and vorticity suprema are at most $V^{-4/3},V^{-2/3}$. The common harmonic pulse count, inverse slot lengths and potential coefficients are bounded by fixed powers of $G$.

The initial impulse rule is affine in the envelopes. At $R_f$ the normed error in $(R^3\theta,R^3\partial_X\theta,\partial_Z\theta,c_H,R^3c_z)$ is $\le V^{-c}$ for some $c>0$, also through one variation. Horizontal bands have half-width $\kappa^{99/100}$ about sums of input frequencies, remainder $e^{-G^2}$. (I 357-457, `intro:quant`, 23146-23153, 27854-27931, `ascent:inputs`.)

In the model allowing trimming and reweighting, alternating motions and smoothing approximate $W\mapsto\ell_N(W)e_N$ with $\ell_N(e_N)=1$. Copy, bounded linear combination and multiplication of bounded readings cost $O(V^{-c})$ in accuracy under the packet hypotheses.

The sign-restoring polynomial is $(3s-s^3)/2$. Starting within radius $r$ of the sign array, with per-round error $\varepsilon\le r/4$, the distance after $j$ rounds is at most $2^{-j}r+2\varepsilon+O(V^{-c})$. (I 558-620, `intro:bits`.)

### II. A remote source and a two-way matching problem

**Fixed balls.** On finitely many pairwise disjoint closed balls in $\mathbb R^3$, arbitrary smooth histories $\nabla h_i$ with $h_i$ harmonic on neighborhoods are realized exactly on $[0,1]$ by smooth forced Euler flow of uniformly finite energy.

Vorticity and force stay in a common compact set outside the balls. For any fixed integer $k\ge0$ and $\epsilon>0$, $\max_{j\le k}\sup_t\|\partial_t^j f(t)\|_{H^k}<\epsilon$. Initial data and force are both chosen. Energy and support diameter may grow as tolerance shrinks.

A smooth translation turning on after a rest interval obstructs zero force in general by particle trajectory analyticity. (II 79-122, `th:balls`.)

**Generation and scales.** Two short waves yield $2\cos\theta\cos(\theta+z+\phi)=\cos(z+\phi)+\cos(2\theta+z+\phi)$. The long component crosses the bore, with sign set by phase. In radius-one units $K=T^{14/100}$, $A=T^{-43/100}$ give $TA^2/K=1$.

Varying speed labels focuses phases. A localized pressure mode with leading operator $1-\partial_x^2-2\operatorname{sech}^2 x$ has null vector $\operatorname{sech}x$. One tunes solvability and corrects on a complement. In terminal units choose $1\gg e\gg d_0\gg b\gg g\gg d_d>0$ and then $T=n^\beta$ with $\beta$ sufficiently small after the fixed losses.

In parent units the aperture radius is $c_* n^{-1+d}$, $R_c=n^d$. A single layer can prescribe a finite harmonic jet in its moving frame to any fixed inverse power of $n$, with coarse cost exponents independent of precision and jet degree. (II 124-182, `th:simple`, 300-319, 335-393, 39086-39175.)

**Matching.** The child units of length, time and speed are $n^{-1},n^{-2},n$. With regular jet $H$, exterior multipoles $J$, emissions $D,E$ and coordinate transfers $\mathbb T,\mathbb S$, solve

$$
 H=D+\mathbb T H,\qquad J=E+\mathbb S J
$$

to $O(n^{-A})$ in the specified finite coefficient norms for any fixed $A>0$. The rule for choosing motions precedes the solution. Its arguments must be the actual observations of the combined trial $b^{(0)}+\tau b^{(1)}$, $0\le\tau\le n^{-C}$.

Incidents are fixed in the first variation. Substitution into the nonlinear equation adds quadratic terms in $\tau$. A child dipole costs $n^{-2}$ in parent units and a parent-time derivative costs $n^2$. The final exterior truncation controls values globally, with higher derivative statements on buffered windows. (II 395-460, `th:match-intro`, 39019-39084, `th:A19`.)

### III. A large internal response and a small transmitted primitive

The chamber is a modified viscous equation on a large three-torus with prescribed incident velocity and truncated Biot-Savart law. With $E=(1-n^{-2})^{-1}$, $s=n^2(t-1)$, the interval $1\le t\le E$ becomes $0\le s\le E$. Direct transfer is $(Th)(s,x)=n^{-1}h(t,o(t)+x/n)$.

The incident coefficients of $h,j$ use parent velocity units at radii $R_c,R_c/n$ respectively. The emitted $B_{\rm in}$ uses child units and $B_{\rm out}$ parent units. For retained coefficients use

$$
 \|b\|_{\rm pr}=\sup_{0\le u\le w\le E}\left|\int_u^w b(s)\,ds\right|
$$

with maximum coefficient norm. Fix finite degrees, $b>0$ as accuracy exponent and a finite-dimensional normed signal space of smooth histories supported compactly in $(0,1)$. For large $n$ choose a chamber, reference, viscosity $V^{-2}$ and linear launch perturbation $f_\beta$.

For all unit-budget $\beta$ and measurable unit-budget regular and exterior incidents $h,j$ zero before time one, with $h(t,p(t))=0$ to fix translation, use initial change $\alpha f_\beta$ and incident change $\alpha(h+j)$. For all sufficiently small $|\alpha|$,

$$
 \|\alpha Th+\Delta B_{\rm in}-\alpha\beta\|_{\rm pr}\le n^{-b}|\alpha|.
$$

The child's own $j$ is excluded from this reading. For $\beta=0$ the launch is fixed and response causal. Outside pulses of total parent duration $\le n^{-b-2}$, $|\Delta B_{\rm out}|\le C_n|\alpha|$, sharpened to $|\alpha|(C_n\int_1^t|j(v)|\,dv+n^{-b})$ for $h=\beta=0$.

A switched strain gives a normalized jump $M/n^2$ in the direct linear term, so any continuous correction leaves at least half the jump in uniform error. (III 102-238, `th:experiment`.)

**Source of gain.** In the sharp-transition model after common phase removal, the principal generator is proportional to

$$
 -i\begin{pmatrix}1-bk&-E_k\\E_k&-(1-bk)\end{pmatrix},
 \qquad E_k=\sqrt{a_1a_2}e^{-k}.
$$

Here $b$ is a shear parameter. Squaring yields $(E_k^2-(1-bk)^2)I$, giving opposite real rates inside $|1-bk|<E_k$. In design, solve backward in one growing direction from an exit condition and forward on the complement. In operation, propagate the full variation forward at fixed launch.

A strain perturbation feeds the growing wave. Its product with a reference wave gives a signed response with $l^2\tau^2e^\Lambda=1$, $l=\alpha_2/K_J$, $\tau=l^{-1}e^{-\Lambda/2}$. At leading order one pair realizes $S_+(t)\int^t S_-(s):M(s)\,ds$ with positive observation-to-action delay, planar restrictions and a trace evolution constraint.

Pressure couples separated sites via fourth derivatives of the Newton potential. The local repeated response is controlled by a small square. (III 363-405, 427-512, `eq:rank-one-intro`, 21072-21085.)

Geometry and earlier control costs precede $S$, then $P_q=S^{1.075}$, $G_q=S^{1.09}$, $G=S^{1.1}$, then slice frequency $\kappa$, fine wavelength ratios and common scale, comparison depth $R_f$, gain $e^\Lambda=n^A$ and finally $V$.

The gain seed $\tau$ and the earlier circle stress coefficient are distinct. For a past average $\operatorname{LP}$ the designed law bounds the primitive of $(I-\operatorname{LP})Th$. Tags have total duration $\le\mathcal F^{-.99}$ and amplitude $\le\mathcal F^{.6}$ at this design stage. (III 1191-1295, `prop:allocation`, 1780-1841, `th:N1`.)

**Two other conclusions.** Given $m$ independent finite vector measures on $(0,1)$ acting on the retained readings, choose the chamber for that list. The readings then admit exact local control by an $m$-dimensional affine variation of initial vorticity with smooth selection.

The incident field, viscosity, moving ball and weights remain fixed during variation (III 251-267). For the separately specified viscously prepared data, including launch bands and collar tails, the exact solution agrees with the nominal velocity through one spatial derivative and vorticity in sup norm to $O(V^{-a})$, $a>0$.

The specified first variations off pulses satisfy $\dot B_{\rm in}=\beta-\operatorname{LP}(Th)+O(\epsilon+V^{-a})$. Calibration differentiates a different experiment. (III 240-361, `th:exact`, `th:prepared-intro`.)

### IV. Closing the loop with one initial state

**Source theorem.** For every $\nu>0$ and integer $N\ge0$ the text gives a smooth compactly supported solenoidal center on $\mathbb R^3$ with vanishing moments through order $N$. On open balls about it in $H^3_\sigma$ and $L^\infty_\sigma$ the unforced strong and bounded mild solutions, respectively, have finite maximal lifespan and exactly one first singular site. Uniformly,

$$
 0<m\le T\le M,\quad |z|\le C,\qquad
 |u(t,x)|\le C\left(1+\frac1{\sqrt{T-t}+|x-z|}\right).
$$

The time and site are Hölder in the uniform norm and $\|u(t)\|_\infty\asymp(T-t)^{-1/2}$ near $T$. The Kato mild $L^3_\sigma$ ball has the same center, Hölder dependence in $L^3$ and an extra $Ct^{-1/2}$ term. On the $H^3_\sigma$ ball weak $L^3$ stays bounded while $\|u(t)\|_{L^{3,q}}^q\asymp\log(1/(T-t))$ near $T$ for $1\le q<\infty$. (IV 53-88, `th:main`, 207-222, `cor:log`, 1103-1110, `cor:kato`.)

**Why one launch can suffice.** The inputs in I-III must now be generated internally. First prescribe the sensitive array $x$ independently of the computed $Xk$ and open the actuator $u$. Invert the rest, including the exterior return.

The delayed observation must detect the *computed* sensitive part for every combination of clamped inputs and actuations. A rotating shear scans deformation. Two readings of a decaying mode at fixed viscosity resolve the remaining dilation.

Packets carry readings, settings and past corrections. The installed law changes the dynamics, so the observation test is repeated on the installed system. The paper's scalar illustration is

$$
 x_{i+1}=Ax_i+b_i+f_{i+1},\quad y_i=x_{i-1},\quad
 b_i=-A(Ay_i+b_{i-1})\quad\Longrightarrow\quad x_{i+1}=Af_i+f_{i+1}.
$$

The actual theorem includes residuals, memory and immediate returns. (IV 300-459, 3107-3164, `th:GL`.)

On the calibrated reference, exact chamber solves have supply mismatches $\le V^{-K}$ for any prescribed final exponent $K$. Open the controller at this array and take the linearized response $(k,y)$ with zero residuals. For each test $(x,u)$ supported in the site interval $[-m_1,0]$ with $\sup_i\max(|x_i|_W,|u_i|_U)\le1$, the installed observation implication is

$$
 |y_1|\le\tau V^{-20}\ \Longrightarrow\ |Xk_0|_W\le n^{-\alpha}.
$$

Closing $x=Xk$ and the feedback gives a bounded linear inverse independent of the stopping time and transfer count. The physical comparison preloads finitely many older layers, reassigns core curl discrepancy before the unstable passage and renews both ordinary and protected-region error bounds.

Only the comparison changes at cuts. The common setting uses $\Lambda=A\log n$, $V=n^p$, $\tau=V^{-k_\tau}$ in IV's notation, with powers, prescribed jet and cutoff degrees, horizons, clock depth and preload fixed before sufficiently large dyadic $n$.

Two internal expansion orders in III grow with $n$ according to rules and costs per factor chosen in advance. It works for every finite prefix on one smooth neighborhood at $\nu_0=V^{-2}$. (IV 461-492, 15469-15509, `th:GC`, 20016-20067, `th:GZ`, `slot:choices`.)

**Passage to finite time.** For $n>2$ the physical bounds, allowing drift from the reference, include

$$
 \frac1{2n}\le\frac{\ell_{i+1}}{\ell_i}\le\frac2n,\qquad
 \tfrac12\ell_i^2\le s_{i+1}-s_i\le2\ell_i^2,\qquad
 |x_{i+1}-x_i|\le P\ell_i.
$$

Velocity on each covering region is bounded by $P/\ell_i$ in its units, and each completed epoch has a phase with $\|\nabla v\|_\infty\ge1/(P\ell_i^2)$. Continuation excludes a finite-prefix stop. The geometric tails give $T-s_i\asymp\ell_i^2$, $|z-x_i|\le P\ell_i/(1-2/n)$.

The gradient bound rules out smooth continuation across the limit. Energy and dissipation costs for an order-one scaled profile are of orders $\ell_i,\nu\ell_i$.

The parabolic scale changes preserve viscosity. Separately $u(t,x)\mapsto\lambda u(\lambda t,x)$, $\lambda=\nu/\nu_0$, changes viscosity, and approximation, smoothing and compactness give the open balls. (IV 142-156, 265-298, 692-712, 1053-1070, 1194-1293, `def:TR`, `th:TR`.)

### V. Common control and return up to rotation

**Regular preparation.** For $c=1/\nu\in(0,C]$, compact metric parameter space $Q$, $k\ge4$ integral and continuous $w:[0,C]\times Q\to H^k_\sigma$ with $w(0,b)=0$, fix $\epsilon>0$ and any sufficiently small physical time $\delta>0$.

Smooth solenoidal data $a_b$ with common compact support, continuous in $b$ in every Sobolev norm and independent of $c$, give regular evolution through $\delta$ and uniform $H^k$ error $<\epsilon$ to $w(c,b)$. The sequence $2^{-j}\|\Delta_j a_b\|_\infty$ can be arbitrarily small in $\ell^{2,h}$ for fixed $2<h\le\infty$, with any finite moment cancellations.

Vanishing $\ell^2$ cost precludes arbitrarily accurate nonzero targets even with observation time free. (V 93-157, `th:control`, `prop:size`.)

In diffusion time $s=t/c$ an amplitude-$N$, frequency-$N$ wave lasts order $N^{-2}$ and writes a leading $-(c/4)\mathbb P\operatorname{div}(d^2 e\otimes e)$. Three orthogonal unit polarizations of amplitudes $A+B,A-B,A-B$ yield after squaring and dividing by four the tensor $AB\,ee^t+(A-B)^2 I/4$.

The second term is invisible after projected divergence. Faster waves prepare slower ones, raising odd polynomial degrees $d\mapsto 2d+1$. Odd extension and polynomial approximation supply density at the zero endpoint. Heat alone forces the same short-time limit at two viscosities by the semigroup law. (V 440-491.)

**Return.** For viscosity one put $\ell=e^{-s}$, $W(s)=\ell v(-\ell^2/2,\ell\,\cdot)$ for a nonzero ancient mild solution $v$ continuous into $L^4_\sigma(\mathbb R^3)$. A returning profile requires $W(s+D)=R\cdot W(s)$ for all $s$, some $D>0$ and $R\in SO(3)$.

Tracking about $(T,z)$ means global $L^4$ error $O(e^{-\alpha s})$ between $\ell u(T-\ell^2/2,z+\ell\,\cdot)$ and a pose $Q\cdot W(s+\theta)$, $Q\in O(3)$. In selected cascades two histories, aligned at shifts zero or one, differ by $O(e^{-\kappa i})$ in the specified frame quantities and shell velocities.

Shifted self-comparison yields summable increments. Unshifted comparison gives common limiting ratio $\mu$ and rotation $R$, hence $D=-\log\mu$, $s_i=s_*+iD+O(e^{-\kappa i})$ and $U_i=U_*R^i+O(e^{-\kappa i})$. Fixed tolerances alone would allow persistent offsets.

At viscosity $\nu$ use the viscosity-one definition on $f/\nu$ since $u_\nu(t;f)=\nu S_{\nu t}(f/\nu)$ for the unit-viscosity flow $S$. In particular the conversion from $V^{-2}$ sends a history $h$ to $V^2 h(V^2t,x)$ and the corresponding profile to $V W(s-\log V,y/V)$ (V 3289-3302). (V 231-263, 2916-2967, `thm:lock`, 2999-3031, 3114-3126.)

After undoing the rotation, count algebraically $N_+$ return eigenvalues of modulus $>1$ and $N$ of modulus $\ge1$. For pose dimension $b$ put $q=N-4-b$. The paper constructs countably infinitely many moving classes with $b=4,N_+=4,N=8,q=0$, disjoint nonempty open $H^3_\sigma$ basins at every fixed positive viscosity and a sequence with unbounded minimum pose norm.

The four expanding directions are time and site, the other four nondecaying directions are pose. Fixing all eight settings gives codimension eight. (V 265-307, `thm:rank`.)

**What can be prescribed.** (V 76-82, 182-210, 328-344, 374-428, `th:events`, `th:raypose`, `thm:schedule`, `thm:topology`.)

- On a nonempty compact positive viscosity set, continuous settings $(D,Z)$ with $D>0$ can be approximated with $|T-D|^{1/2}+|z-Z|<\epsilon$ uniformly on an open $H^3_\sigma$ ball. The match is exact at its smooth compact center on a prescribed finite subset. One can require global regularity on a disjoint closed viscosity set bounded away from zero.

- Since $u_1(t,\alpha f)=\alpha u_{1/\alpha}(\alpha t,f)$, finitely many distinct positive amplitudes can independently have global regularity or an exact time, site and pose in any $q=0$ class at one smooth compact generator. Classes and outcomes persist nearby while settings may move.

- A prescribed class assignment on compact nonempty $K\subset(0,\infty)$ has a common open ball iff it is locally constant and each $q=0$. Continuous settings can then be approximated uniformly, exactly on a finite subset at the center.

  The settings map is a homotopy equivalence, with basin of type $\prod_j C(K_j,P_j)$ for the constant-class pieces and pose spaces. Its image is full for finite $K$, dense and meagre for infinite $K$.

- For finite $K$, a single smooth compactly supported solenoidal datum can realize the triples exactly even for arbitrary returning classes. If any assigned $q>0$, the set realizing the classes is meagre even when the triples are free. (V 6839-6852, `schedule:all`.)

## Stage B. Operators without the physical interpretation

### The five operations in common notation

Let $p$ be a request, $a$ a setting chosen in advance, $h,j$ the two incoming histories, $b$ memory and $y$ a reading. The following is an abstract interface. Each row needs its own error bound.

| Step | Input and output | Required test |
|---|---|---|
| I | $p\mapsto Lp\mapsto U^{-1}DU Lp$ | A small code produces the requested projection with error measured after decoding. |
| II | $(h,j)\mapsto (D_a(h,j)+Th,E_a(h,j)+Sj)$ | Both components agree with the next requested histories under the same setting. Here $D_a$ denotes emission. |
| III | Disturbance $d\mapsto Td+C_a d$ at fixed $a$ | The maximum integrated residual on any subinterval is small. |
| IV | $(h,j,b,x,u)\mapsto(h',j',b',y)$ | Set $x=Xh$, feed delayed readings and past actions into $u$, and bound the inverse on every finite prefix. |
| V | Aligned outputs $z_i$ compared with $z_{i+1}$ and with another run at $i$ | Exponentially small successive differences give a limit by summing the tail. Agreement between runs makes the limit common. |

### Seam 1. A return defect, an observation defect and a gain test

**Return.** On a normed space take invertible bounded linear $U$ with bounded inverse and a bounded linear filter $D$. Put $R=U^{-1}DU$. Direct multiplication gives

$$
 R-I=U^{-1}(D-I)U,\qquad R-D=U^{-1}[D,U],\qquad [D,U]=DU-UD.
$$

The first tests restoration. The second compares with filtering the original coordinates. For contractive $D$, commutation precludes gain. Noncommutation alone allows a norm below one. In fixed coordinates $R^m=U^{-1}D^mU$ so powers are bounded by $\|U^{-1}\|\|U\|$ and similarity preserves the spectrum.

**Deduction from I, one-pass lower bound.** Take $U=Q_{F_+}$ on solenoidal $L^2$, $D=e^{\nu t_k\Delta}$ and fixed smooth box data with $\mathbb P p\ne0$. By I 1085-1111 the replacement of the intervening nonlinear map by $D$ costs $O(k^{-1/8})$ after return. Thus

$$
 \|R(\lambda a)-\mathbb P p\|_2=O(k^{-1/8}),\qquad
 \|D(\lambda a)\|_2\le k^{-1/2}\|a\|_2.
$$

The triangle inequality gives, for all sufficiently large $k$ uniformly on the compact positive viscosity interval,

$$
 \min(\|R\|_{2\to2},\|U^{-1}[D,U]\|_{2\to2})
 \ \ge\ \frac{\|\mathbb P p\|_2}{2\|a\|_2}\sqrt k .
$$

This isolates genuine gain in a family of linear conjugates. The coordinate change depends on $k$. The identity at $D=I$ describes pure imposed transport. Setting the viscosity to zero in the full nonlinear evolution still leaves self-interaction.

**How long the linear gain lasts.** A stronger deduction uses a single box with a fixed distinguished axis $z$. Write $H_t=e^{\nu t\Delta}$, $R_k=U^{-1}H_{t_k}U$ and $t=m t_k$ for an integer $m\ge1$. For fixed box data the following estimates hold uniformly in $k,m$ for large $k$ and viscosity in a fixed compact positive interval,

$$
\begin{aligned}
 \|R_k^m(\lambda a)-\mathbb P(\psi\,dz)\|_2
 &\le C\left(k^{-1/4}+t+\frac{1+t^{-1/2}}{k}\right),\\
 \|R_k^m(\lambda a)\|_2 &\le C t^{-3/4}\qquad(t\ge1).
\end{aligned}
$$

Consequently the **same input** has error $O(k^{-1/8})$ for every $1\le m\le k^{13/8}$. For a nonzero projected target, the output to input norm ratio stays at least $c\sqrt k$ through $m\le c_0 k^{7/4}$ for sufficiently small fixed $c_0>0$.

If $m/k^{7/4}\to\infty$ the output on this scaled input tends to zero. These bounds measure the duration of a transient, with no claim of a sharp cutoff constant or repeated multiplication by $\sqrt k$.

*Proof.* Intermediate changes of coordinates cancel, so $R_k^m=U^{-1}H_tU$. Before projection write the first displacement as $M_h+M_z\,dz+W(x,kz)$ as in I 936-953. The smooth compactly supported fields $M_h/\lambda,M_z$ have uniformly bounded derivatives of every fixed order, and the mean-zero oscillation $W$ has the same bounds after division by $\lambda r$ with phase independent.

By I 1007-1026 returning the mean alone costs error $O(r)$. The periodic primitive estimate of I 1093-1111 at general $t$ bounds the returned oscillation by $C(1+t^{-1/2})/k$.

For the change in the mean, put $F=F_-=I+f$. The vertical term incurs no derivative factor since $z\circ F=z$. For any smooth vector $v$ in $H^1$,

$$
 F^*v=v+(I+Df)^t(v\circ F-v)+\nabla(f\cdot v)-(Dv)^t f .
$$

The volume-preserving path from $I$ to $F$ in I 887-903 has speed bounded by a constant over duration $r$. Integration along this path gives $\|v\circ F-v\|_2\le Cr\|\nabla v\|_2$. The projection kills the displayed gradient. Since $\|f\|_\infty\le Cr$, $\|Df\|_\infty\le C(1+kr)$ and $\lambda kr^2=1$, it follows that

$$
 \|Q_F(\lambda v)\|_2\le C\|v\|_{H^1}.
$$

Apply this with $v=(H_t-I)(M_h/\lambda)$, whose $H^1$ norm is $O(t)$ by integrating the heat equation. The vertical difference is also $O(t)$ in $L^2$. This proves the first estimate using $Q_F\mathbb P=Q_F$ and commutation of heat with projection.

For $t\ge1$ the heat kernel has $L^2$ norm $O(t^{-3/4})$. Convolve with $M_h/\lambda$, its first derivatives and $M_z$, all uniformly bounded in $L^1$, then apply the same return estimates. For $W(x,kz)$ use its $L^1$ bound $C\lambda r$ and the crude return cost $C(1+kr)$.

Their product stays bounded, proving the second estimate.

The bound also holds simultaneously on any fixed finite-dimensional space of smooth $\psi$ supported in the inner box, using the same cutoffs and linear seeds of I 868-886. Indeed $\mathbb P(\psi\,dz)=0$ implies zero transverse derivatives by taking curl, hence $\psi=0$ by compact support.

The seed map is injective by its prescribed curl. Compactness of the unit sphere in the seed norm gives a positive minimum target norm and uniform constants. Thus arbitrarily many fixed independent input directions can share this gain window, with constants depending on the chosen space.

**NO_FORCED_LINK** to iteration of the nonlinear solution map or the changing scales of IV.

**Finite metric test.** For $0<D=D^*\le I$ put $H=(UU^*)^{-1}$. Substituting $y=Ux$ shows $\|R\|_2>1$ iff $DHD-H$ has a positive direction. For $U=\left(\begin{smallmatrix}1&s\\0&1\end{smallmatrix}\right)$, $D=\operatorname{diag}(r,t)$ the off-diagonal entry of $R$ is $s(r-t)$. The diagonal and determinant tests on $I-R^*R$ give

$$
 \|R\|_2>1\quad\Longleftrightarrow\quad
 s^2(r-t)^2>(1-r^2)(1-t^2).
$$

For $r=3/5,t=1/5$ and $s=1$, the left side is $4/25$ versus $384/625$. At $s=3$ it is $36/25$. Normality of $U$ alone fails as a null test. The symmetric positive matrix $U=\left(\begin{smallmatrix}2&1\\1&1\end{smallmatrix}\right)$ with $D=\operatorname{diag}(1,1/2)$ sends $e_1$ under $R$ to $(3/2,-1)$.

Scalar damping, scaled unitaries or $[D,UU^*]=0$ preclude gain. A common rescaling of $r,t$ preserves their ratio and changes the gain.

**When reorientation changes the spectral test.** For a planar rotation $J_\theta$, $J_\theta R$ has determinant $rt$ and trace $(r+t)\cos\theta+s(r-t)\sin\theta$. With $0<rt\le1$, spectral radius exceeds one iff the absolute trace exceeds $1+rt$.

Indeed complex conjugate roots have modulus $\sqrt{rt}$ and a real root outside $[-1,1]$ makes the characteristic polynomial negative at one endpoint. Maximizing absolute trace and squaring recovers exactly the preceding gain inequality.

More generally, for any real square $R$ of dimension $d\ge2$,

$$
 \max_{J\in SO(d)}\rho(JR)=\|R\|_2 .
$$

The norm gives the upper bound. Choose a rotation taking a top left singular vector to its paired right singular vector. The latter then has eigenvalue $\|R\|_2$ under $JR$. A freely chosen rotation is an additional operation. Paper II does not give this freedom for an arbitrary state.

**What an adjoint pass buys, and why it requires another operation.** The alternating transport calculation in the companion report extends to the single box above. Work on solenoidal $L^2(\mathbb R^3)$ with $F=F_+$, $U=Q_F$, $H=H_{m t_k}$ and $B=U^{-1}HU=R_k^m$. Using $U^{-*}=(U^{-1})^*$ as the second transport gives

$$
 (U^{-*})^{-1}H U^{-*}\, B=B^*B.
$$

The pair is the identity at zero diffusion. For each fixed $d\ge1$ there are $c_d,\epsilon_d>0$ such that for sufficiently large $k$ and $1\le m\le\epsilon_d k^{7/4}$, the pair has at least $d$ eigenvalues counted with multiplicity above $c_d k>1$. The constants can be chosen uniformly on the compact positive viscosity interval. Each individual pass is still similar to a contraction.

Indeed, for each fixed positive time, $B-H=U^{-1}[H,U]$ is compact. For a bounded box $E$ containing the displacement, write $\chi=1_E$ and $U-I=\mathbb P\chi(F^*-I)\chi$ on the solenoidal space, where $F^*$ denotes pullback. Both $\chi H$ and $H\chi$ on the full space have square-integrable kernels, since the heat kernel is in $L^2$ and $E$ has finite volume.

Heat commutes with $\mathbb P$, so both products in the commutator with $U-I$ are compact. Thus $B^*B=H^2+K$ with $K$ compact. Its spectral subspace above any $\gamma>1$ is finite-dimensional, since an orthonormal sequence there would have $\langle Kx_j,x_j\rangle\ge\gamma-1$ despite $Kx_j\to0$.

On a fixed $d$-dimensional seed space the transient bound gives $\|Bx\|_2^2\ge 2c_d k\|x\|_2^2$ after decreasing $c_d$. The spectral subspace above $c_d k$ must have dimension at least $d$, or some nonzero seed would be perpendicular to it.

**Obstruction.** No nonidentity smooth compactly supported volume-preserving displacement $F$ in three dimensions admits $U^{-*}=Q_G$ for another such displacement $G$. Change variables in the pairing with $Q_{F^{-1}}$ to get

$$
 (U^{-*}v)(x)=DF(x)^{-1}v(F(x)).
$$

This field is solenoidal by testing against gradients. If it equaled $Q_Gv$ for all smooth compactly supported solenoidal $v$, taking curl would remove the projection on the right. At a fixed $x$ put $J=DF(x)$ and $y=F(x)$. Use $v$ supported arbitrarily close to $y$, equal there to $a(b\cdot(z-y))$ for any $a\perp b$.

Such a test is the curl of a cutoff times $c(b\cdot(z-y))^2/2$ with $b\times c=a$ for $b\ne0$. If $G(x)\ne y$, the right curl vanishes while the left is $(J^t b)\times(J^{-1}a)$, nonzero for nonzero $a,b$ by orthogonality. Hence $G=F$.

Equality of curls now requires

$$
 (J^t b)\times\big((J^{-1}-J^t)a\big)=0\quad\text{for every }b\perp a.
$$

Two independent choices of $b$ force $(J^{-1}-J^t)a=0$. Thus $DF$ is everywhere orthogonal. Length preservation by $F$ and its inverse makes $F$ a Euclidean isometry, hence the identity because it fixes an exterior open set. **NO_FORCED_LINK** to realizing this adjoint transport by another closed displacement of I.

The obstruction concerns exact equality of transports. It leaves open approximation on selected modes and other ways to obtain growth.

**Observation.** Atlas 15-28 defines $G(\pi x,\pi y)-\pi F(x,y)$ for a binary operation. Use its unary specialization $\delta_\pi(U,G)=G\pi-\pi U$ for a surjection $\pi:X\to Y$ with additive target. Some $G$ gives zero iff $\pi U$ is constant on every fiber, by defining $G$ from representatives.

A section can still fail to commute. For a linear section $s$ of a linear quotient set $Q=s\pi$, $G=\pi Us$ and $L_U=Us-sG$. Then

$$
 QU-UQ=-s\delta_\pi(U,G)-L_U\pi,\qquad \pi L_U=0.
$$

This identity follows by adding and subtracting $sG\pi$. The two terms land in complementary subspaces. With linear $U$ this is the ordinary commutator. For affine $U(x)=Ax+b$ it is a pointwise difference, and $U^{-1}QUx-Qx=A^{-1}(QUx-UQx)$.

For invertible $D$ the choice $\pi=D$ as a map onto the same finite space and $G=U$ gives $-\delta_\pi=[D,U]$ but has singleton fibers. An injective smoothing map need not have a bounded inverse onto the whole space. A many-to-one observation is extra structure.

**Borrowed information.** In Borrow 11-31 and 95, a single reversible step on a borrowed block is $U(X)=zX+v$ with $z$ a unit. The gate accumulates a weighted sample in a separate target. With the borrowed block left intact, reversing translation and scaling restores it for every initial pattern. Insert a lossy operation $Q$ before undoing. The exact damage is

$$
 U^{-1}QU(X)-X=z^{-1}(Q(U(X))-U(X)).
$$

For the reported four-element-field example use binary labels and XOR addition. Take $X=2$, $z=v=1$, clear the low bit, then undo. The successive labels are $2\to3\to2\to3$ while the root remains $1$. With $\pi$ the high bit, $s$ zero-fill and $G$ the identity, $\delta_\pi=0$ and the section error accounts for the failure.

Even $U=I$ and $Q\ne I$ can damage the register with zero commutator. A collision of *complete live states* from two required originals prevents any deterministic restoration of both.

**NO_FORCED_LINK.** Equality of the return diagram is exact. Equivalence of bit damage, nonzero quotient defect, nonzero commutator, and norm gain is false. Bit erasure merges states, positive finite damping can remain invertible, and restoration of a codeword neighborhood intentionally discards information. The Atlas section carry has its own cocycle law. The defect definition alone imposes no cocycle identity.

### Seam 2. Sensitivity at a fixed setting

**Two derivatives.** If a calibrated residual satisfies $F(x,a(x))=0$ near a design point, then $F_x+F_a a'=0$. The fixed-setting response is $F_x$, which can be large even when the calibrated derivative vanishes. III 433-444 and Vacuum 2130-2140 both use this distinction. In the latter the auxiliary coefficient $O=I(g)+\xi$ vanishes on the periodic solution, while fixing $\xi$ retains $DI(g)$.

**Vacuum source boundary.** Vacuum 229-306 (`thm:main`) states that for every sufficiently large finite $r$ some finite $j$ and a nonempty relatively open set of smooth vacuum constraint data on $\mathbb R^3$ in $(h-\delta,k)\in H^j_{1/2}\times H^{j-1}_{3/2}$ have an empty black region and unbounded signed curvature along incomplete geodesics visible in every direction up to a finite last cut.

They admit a $C^r$ extension across the horizon, smooth crossing away from one generator, and continuum many conformally inequivalent maximal smooth vacuum extensions.

Companion II-IV supply geometric evolution, focusing and fixed-input stabilization. This paper has to regenerate the incoming profile.

**Finite modes and feedback.** Vacuum 2077-2149 (`lem:ranktest`) and 5151-5175 augment the state by repeated returns, isolate slow modes in a spectral gap, and require both observation and control. A delay error $\delta T$ yields phase error of magnitude $|\omega\delta T|$.

The phase at the focus changes the low-frequency response. Individual sites can use negative gains, and their response scales as the fourth power of incident amplitude (Vacuum I 2118-2122, 5155-5158). A pair of same-sign sites can produce either sign of transfer.

In aligned axes the separation kernel is $6\cos(4\varphi)/|b|^4$, whose sign reverses under a $\pi/4$ rotation of the nonzero separation (Vacuum IV 495-515). Vacuum IV 119-139 gives the balance $a=K^{-1/4}$, power of order $a^2=K^{-1/2}$, delay-sensitive output of order $a^4$ and derivative of order $K a^4=1$.

This matches III's order-one derivative at small baseline output by a different mechanism. At a stable station the quoted zero-input estimate is $\|\delta a(nP)\|_{X^j}\le C e^{-\alpha^9\kappa nP}\|\delta a(0)\|_{X^{j+1/10}}$ in the stated range $s+2\le j\le s+5B$.

This includes a loss of one tenth of a derivative (Vacuum I 5166-5171).

For a complex $d$-dimensional transition $A$, sensor $C$, and actuator $B$, no right eigenvector invisible to $C$ and no left eigenvector annihilating $B$ give

$$
 \bigcap_{i<d}\ker(CA^i)=0,\qquad \sum_{i<d}A^i\operatorname{im}B=\mathbb C^d
 \qquad (0\le i<d).
$$

Indeed the kernel intersection and the annihilator of the span are invariant by Cayley-Hamilton. A nonzero invariant space would supply the forbidden eigenvector. For a controller $u=-K\hat x$ with observer $\hat x'=A\hat x+Bu+L(Cx-C\hat x)$ and plant $x'=Ax+Bu$, the discrete update in $(x,x-\hat x)$ is block upper triangular with diagonal $A-BK,A-LC$.

Both must be Schur for internal exponential stability. Delays require an augmented state or a history estimate.

**NO_FORCED_LINK.** The shared operations are delayed sensing, signed mixing and differentiation with settings held fixed. The finite modes that need damping in Vacuum play a different role from the unstable amplifier in III. A stable return, a small transmitted primitive and small internal states are separate specifications. Neither a rank test nor the presence of an unstable block certifies a learned recurrence.

## Exact transfers and tests, in order of practical value

The following deductions are offered with proofs and failure tests. They carry no claim of historical priority.

### 1. Certify the sensor needed by the installed law

For a finite-dimensional real normed input space $W$, observations $Y:W\to Z$, desired scalar functional $X:W\to\mathbb R$ and noise radius $\eta>0$, all maps linear, one has

$$
 \boxed{\ \sup_{\|w\|\le1,\ \|Yw\|\le\eta}|Xw|
   =\min_{c\in Z^*}\big(\|X-cY\|_*+\eta\|c\|_*\big).\ }
$$

Here $Z$ is a finite-dimensional normed space. On the graph $(w,Yw)$ give the product the norm $\max(\|w\|,\|z\|/\eta)$. The left side is the norm of the functional returning $Xw$. Extend it by Hahn-Banach without increasing its norm.

Every extension has the form $a w+c z$, $a=X-cY$, with dual norm $\|a\|_*+\eta\|c\|_*$. Conversely every such pair gives an extension. This proves attainment and equality. For data $Yw+e$ with $\|e\|\le\eta$, the right side minimizes the worst linear error by duality.

Even a nonlinear decoder sees the same zero reading for $w$ and $-w$ whenever $\|Yw\|\le\eta$, so it cannot improve the bound. For a vector target with maximum norm, solve independently per coordinate and take the maximum. For $\eta=0$ exact recoverability reduces to $\ker Y\subseteq\ker X$ by factorization through the image.

This turns the finite version of IV's implication into an optimal linear decoder under adversarial observation noise. If installation changes $(X,Y)$ by $(\Delta X,\Delta Y)$ the same decoder costs at most an additional $\|\Delta X\|+\|c\|_*\|\Delta Y\|$.

A test on individual directions can miss $(1,-1)$ for $Y=(1,1),X=(1,-1)$. This is a concrete test for a recurrent implementation using its actual joint histories. It does not supply IV's full inverse or nonlinear renewal.

### 2. Measure transmission in the correct norm

Let $\mu$ be a probability on nonnegative delays and $Pa(t)=\int a(t-h)\,d\mu(h)$. For bounded measurable scalar inputs on the whole real line, the sharp worst error on any interval $[u,u+L]$ is

$$
 \sup_{\|a\|_\infty\le1}\left|\int_u^{u+L}(I-P)a(t)\,dt\right|
 =2\int\min(h,L)\,d\mu(h).
$$

For each delay the two equal-length intervals differ on two pieces of length $\min(h,L)$. The single input $a(t)=-1$ before $u$ and $+1$ thereafter attains all the bounds simultaneously. Taking the supremum over lengths gives twice the first moment, possibly infinite.

This generalizes III 80-89 for a positive normalized average. Signed weights require a separate norm calculation. A mass error alone makes the unrestricted primitive unbounded on constant input.

For a discrete model $v_{i+1}=Mv_i+Bd_i,\ y_i=Cv_i+Fd_i$ with $I-M$ invertible, put $H=C(I-M)^{-1}$. Then

$$
 \sum_{i=p}^{q-1} y_i=H(v_p-v_q)+(F+HB)\sum_{i=p}^{q-1}d_i .
$$

Sum the update after multiplying by $H$. With $M$ Schur and bounded inputs, uniform interval-sum bounds for all bounded inputs hold iff $F+HB=0$, by testing constant inputs for necessity. A small nonzero steady response fails this unrestricted test. The finite-window tolerance in III has different quantifiers.

### 3. Permit large intermediate gain while bounding returns

For bounded linear operators on a common Banach space, suppose $H=(I-R)^{-1}$ exists, $T=HS$ and $\|T^2\|\le q<1$. Then

$$
 (I-R-S)^{-1}=(I+T)(I-T^2)^{-1}H,\qquad
 \|(I-R-S)^{-1}\|\le\frac{(1+\|T\|)\|H\|}{1-q}.
$$

Factor $I-R-S=(I-R)(I-T)$ and sum even powers. If $SHS=0$ the inverse is exactly $H+HSH$. This makes two separate estimates comparable. III 504-512 controls a small square. Vacuum 2686-2721 obtains a row bound $1/4$ only after alignment, and $S_{\rm send}H_R S_{\rm send}=0$ by temporal support with a **truncated** $H_R$. Its inverse formula there is modulo negligible errors.

A second exact comparison concerns error correction. The two scalar rules in I 612-619 and Vacuum 2521-2533 are

$$
 p(s)=(3s-s^3)/2\quad(s=\pm1),\qquad
 \Phi(z)=(4|z|^4-|z|^{16})/3\quad(z=0,1).
$$

Each fixes its two symbols with zero real derivative. Taylor's theorem gives local error $\le C|e|^2$ near either symbol. This yields a contracting neighborhood for sufficiently small perturbations. Vacuum 17903-17917, 17932 first aligns four terminal spectra. A flat scalar polynomial alone gives no estimate on off-alignment errors.

For a changing sequence of maps the needed bound is on consecutive products. For example $A=2e_1e_2^t$ and $B=2e_2e_1^t$ square to zero, yet $(BA)^m=4^m e_2e_2^t$ for $m\ge1$. If $\|A_i\|\le M$ and $\|A_{i+1}A_i\|\le q<1$ for every $i$, pairing adjacent factors instead gives a bound $\max(1,M)q^{\lfloor m/2\rfloor}$ for any product of $m$ consecutive transitions.

This is a direct check for time-varying recurrent systems.

## Seam 3. What transfers from the other families

### 4. Compare observations on the same source before discarding coordinates

**Curve construction.** For a number field $F$ the guide fixes an admissible Euclidean tensor price, additive under tensor products at fixed sites and monotone under separate maps. From arithmetic bundles with compatible evaluations, it uses double commutants, auxiliary factors, inversion of reindexings and identification in the diagonal closure.

Real translations on positions $Y$ commute with compact $K_F$. The quotient is $\mathcal C_F=[K_F\backslash Y]$ with motions $Z_F=\mathbb R\times K_F$. At a finite place an arithmetic Frobenius lift $z_v=(\log q_v,h_v)$ fixes a marked position by compensating the time translation. (Curve 205-251, 623-637.)

For centered unitary cuspidal $\pi$ of $\mathrm{GL}_n$, $n\ge2$, a cusp-weighted cycle of lattice modifications, compared with its conjugate, has a normalized intersection tending to the squared Petersson norm. The point of a common source is to obtain **one** nonzero continuous $m$ as the place varies.

Translating slot $i$ inserts a matrix into one factor of alternating volume. With right translations $R_i$ and Satake matrix $A_v$ the guide uses

$$
 \sum_i R_i(z_v)m=\operatorname{tr}(A_v)m,\qquad
 \prod_i(1+uR_i(z_v))m=\det(I+uA_v)m .
$$

The first is imposed at all conjugate positions over almost all degree-one places. For the polynomial test one position over one unramified finite place suffices. The guide obtains the trace law for all motions and states reciprocity using $V_\pi^\vee$ with geometric reciprocity normalization.

The elementary insertion identity follows by expanding $\det[B(I+uA)]$ row by row. That computation alone cannot produce $m$. (Curve 632-650, 759-822. Curve VII.A 298-321 gives compatible surjective products for disjoint subwords under its hypotheses.

VII.B 262-295 specifies the two comparison orders.)

**Absolute shtukas and motives.** A partial Frobenius moving one leg of a function-field shtuka is the guide's comparison for moving one lattice modification. A local comparison with the proposed analytic stack over the integers remains open in the guide (253-260, 583-586, 776-783).

Curve XVI.B 501-533 (`density:comparison`) states for its simultaneous systems that a *rational* Betti map comes from a map of systems iff it intertwines the Galois actions at one prime, via Zariski closure. One prime here means an entire action.

A single Frobenius reading cannot replace it. Curve XXIX 376-421 (`intro:shared`) preserves full period matrices and actions on selected geometric systems supplying at least $1-O(d^{-3})$ of the mixed coordinates in a chosen exhaustion.

Agreement on every system has a separate growth test.

**NO_FORCED_LINK.** Independently movable slots and an equivariant return are shared algebraic patterns. This gives neither an identification with absolute shtukas nor a motivic interpretation of V's rotation. A near-full fraction in a specified exhaustion is no assertion of equality everywhere.

**A metric test missed by alternating volume.** For the finite $R=U^{-1}DU$ above, $\det(I+uR)=\det(I+uD)$ and every power trace agrees. Yet for $u>0$,

$$
 \det(I+uR^*R)\ \ge\ \det(I+uD^2),
$$

with equality iff $[D,UU^*]=0$. To see this, unitarily triangularize $R$ to $T$ with diagonal $r_i$. By Cauchy-Binet the coefficient of $u^j$ on the left sums squared moduli of **all** $j$-minors of $T$. The principal ones alone give the coefficient on the right.

Every strictly upper entry contributes already at $j=1$. Equality forces diagonal $T$, hence self-adjoint $R$ since $r_i$ are real. Multiplying $R=R^*$ on the left by $U$ and right by $U^*$ gives exactly the commutation condition.

This statistic detects departure from normality. Gain still needs the largest singular value test. A scaled-down nonnormal matrix can have all singular values below one.

**Sharp digit recovery with unknown offsets.** Curve XI 406-446 gives a concrete observation scheme for extension classes. Under a shared change of origin affine fixed points shift together. Measurements have the form $Y_i-v_i U$.

Several measurements on one axis eliminate $Y_i$ and selected rows of fixed-point differences recover $U$ via a matrix congruent to the identity modulo the maximal ideal. Here is an exact finite version with an explicit loss of precision.

Take $R_w=\mathbb Z/p^w$ for a prime $p$, integers $w,d\ge1$, unknown column $u\in R_w^d$, arbitrary offsets $y_i$ and known matrices $V_{ij}$. Observe $y_i-V_{ij}u$ for every $j$, including base index zero. Stack $M=(V_{ij}-V_{i0})_{i,j}$. Let $PMQ$ be Smith diagonal with exponents $e_1\le\cdots\le e_d$ in $[0,w]$, using $e=w$ for a zero or missing pivot, and $P,Q$ invertible. The diagonal gives three conclusions.

- The observation fiber in $u$ has $p^{\sum_i e_i}$ elements for every consistent transcript.

- The sharp guaranteed precision of the full $u$ is $w-e_d$ base-$p$ digits. Full recovery is equivalent to full column rank modulo $p$.

- A linear target $Xu$ is exactly determined iff column $i$ of $XQ$ is divisible by $p^{e_i}$ for every $i$.

Subtract the base readings. An ambiguity $\Delta u$ is exactly an element of $\ker M$, since one can adjust each offset by $V_{i0}\Delta u$. In coordinates $Q^{-1}\Delta u$ the $i$th entry is arbitrary in $p^{w-e_i}R_w$. Counting and testing each generator prove all three claims, since invertible coordinate changes preserve the filtration by powers of $p$.

For a single difference $M=[2]$ modulo eight, $u$ and $u+4$ coincide in the observations. Exactly two bits and the whole target $2u$ survive. The result extends columnwise to matrix unknowns.

This is the same kernel criterion as the noiseless sensor test, with additional arithmetic information. It does not imply integral lifting from separate finite tests. Curve XXV 414-435 (`intro:packet`) states that a continuous $O$-linear functional $B\to O/\varpi^s$ of the specified profinite module lifts $r$ more orders iff it kills $B[\varpi^r]$.

Without bounded torsion, separate finite lifts may fail to give an integral lift.

### 5. Separate a reversible cell update from a universal output law

Use Gravity I-V for the files beginning `Sharp-phase-volume-`, `Symplectic-approximation-`, `Tidal-observation-`, `Universal-computation-` and `Newtonian-explosions-`, respectively. Gravity IV is the computation paper.

**The reversible part of a measured update.** Gravity II 98-126 (`thm:finite`) approximates prescribed symplectic embeddings of finitely many disjoint closed balls in $\mathbb R^{2d}$ with disjoint images in $C^k$ by one charted common positive iterate of a regularized three-body return, at fixed negative energy, $d=2,3$, with arbitrarily small nonzero angular momentum.

The branch, chart and iterate may depend on tolerance. Gravity III 110-156 (`thm:summary`), under its separation, orientation and budget hypotheses for $N\ge d+2$, gives the ideal action

$$
 (b,k,\xi)\mapsto(b,\pi_{\mathcal A(b)}(k),\xi).
$$

For fixed settings and large dyadic $L$ the cell index on the success set is exact. Base and offset errors and total flux loss on the stated regular levels are $O(L^{-P})$ for prescribed $P>0$. In the ideal action the inverse evaluates the same readout and uses the inverse permutation.

In a perturbed realization the same proof works for the **index** when the readout stays constant, for example if the base error is smaller than the distance to a decision boundary and inversion succeeds. Tiny base error without this margin can flip a bit.

Gravity III 3898-3911 (`CB:query`) gives $(x,b,0)\mapsto(x,b\oplus f(x),0)$ for queries returning a bit within the stated budgets. The circuit is a permutation on all strings, but the specified behavior requires clean scratch. It says nothing about recovering an arbitrary original scratch string.

Borrow requires that stronger guarantee. The continuous coordinates are not certified to return bit for bit. The preservation claim is for section flux on the success set.

The tidal readout itself has an instructive blind spot. For known site count $p_o$ with distinct nonzero projected inverted nodes, moments and first derivatives at orders $2$ through $2p_o+1$ recover the planar sources up to permutation.

In space, even adding second derivatives for orders $2\le m\le p_o+1$ with linearly independent position and velocity at each site leaves independent reflections across the plane (Gravity III 408-432, `CI:prony`). Thus a target varying under the ambiguity cannot be computed from those observations alone.

There are $2^s$ distinct reflected choices up to permutation when exactly $s$ of the paths have a nonzero normal position or velocity. Each other path is fixed by reflection. Distinct projected nodes label the sites.

**A determinant counts lost digits but need not give the worst precision.** Gravity III 437-464 factors the moment matrix $H_{ij}=M_{2+i+j}(0)$ as $V\operatorname{diag}(w_i b_i^2)V^t$ with $V_{ji}=b_i^j$. Its determinant is $\prod_i w_i b_i^2\prod_{i<j}(b_j-b_i)^2$. To test the linear solve over a finite ring, take an odd prime $p$, $k\ge1$, $w>2k$, two nodes $1,1+p^k$ and weights $1,b$. Then

$$
 H_{ij}=1+b(1+p^k)^{2+i+j}\quad(0\le i,j<2),\qquad
 \det H=b(1+p^k)^2 p^{2k}.
$$

For $b=1$, an entry is a unit so the Smith exponents are $(0,2k)$. For $b=p^k-1$, every entry vanishes modulo $p^k$ so the exponents are $(k,k)$ by the same determinant valuation. Both systems $Hu=y\bmod p^w$ have $p^{2k}$ solutions for consistent $y$, but guarantee respectively $w-2k$ and $w-k$ digits of the full unknown by the preceding digit test.

**NO_FORCED_LINK** to the precision of nonlinear root recovery or to a real measurement error. This comparison holds for the linear system at fixed $H$.

**One reading.** Gravity IV 121-159, 188-212 (`1:output`, `1:omega`) fixes positive masses in dimension two or three, unit total mass and gravitational constant, oracle $R$ for mass ratios, an $R$-computable launch law on phase space with strictly positive continuous density, and positive $R$-computable time $t$.

On $T_+\le t$ there is no output. Otherwise read any one Cartesian position or velocity coordinate $z$ of any body. For $|z|<4$ output the empty word. In band $2^{2^j}\le |z|<2^{2^{j+1}}$, $j\ge1$, output word number $\nu_2(j)$ in zero-based length-lexicographic order.

For two through five bodies the output is almost sure and the law computable in total variation relative to $R$. For six or more the unconditional weights equal $\sum_{p:U^R(p)=w}2^{-|p|}$ for an experiment-dependent universal prefix-free machine.

Survival equals $\Omega_U^R$, Martin-Löf random relative to $R$, with $R\oplus\Omega_U^R\equiv_T R'$. This concerns the law of a reading. It does not pair each launch with a program.

**A sufficient test uses a bound on mass still unseen.** A fast binary can miss a meeting when a program halts in the right output band. In the varying-$Z$ setting for $N\ge6$ with the prescribed finite readings, Gravity IV 1512-1546 (`3:signals`) supplies disjoint launch sets in a common compact region.

They have phase volume at least $c2^{-|p|}$ per halting program, with first magnitude $>2^s$ for a stage-$s$ halt. The positive density minimum converts this to probability. For the reference universal weights $M$, experimental weights $P$ and their specified increasing approximations, one obtains, wordwise after adjusting $c$,

$$
 P\ge cM,\qquad P-P_m\ge c(M-M_m).
$$

The second inequality follows because all later sets lie beyond the cutoff. Under the two displayed inequalities, with $P_m$ uniformly lower semicomputable, $M_m$ the computable reference stages and total mass of $P$ below one, choose dyadic $h=2^{-l}<\min(c,1-\sum P)$.

Then $P-hM=\sup_m(P_m-hM_m)$ is uniformly lower semicomputable. Reserve a prefix of length $l$ for the reference machine and allocate the residual weights elsewhere. (Gravity IV 428-470, 493-504, 1445-1502, `3:reserve` and `3:transfer`.)

**Why the converse fails.** The deficit comparison is sufficient for the chosen pair of approximations. Universality alone need not imply it for arbitrary approximations. For example, take $P=M$ and $P_m(y)=M(y)$ for $|y|\le m$ and zero otherwise.

These approximants are uniformly lower semicomputable. A word of length at most $m$ with a later program still to be enumerated has zero left deficit and positive right deficit. Such a word exists for a universal simulation with infinitely many programs for one output and finite enumeration stages.

Gravity V 165-183 illustrates the distinction for six equal masses with independent standard Gaussian data in space at time one. Each bounded rational detector box has a computable limiting probability. There is no algorithm sizing such a window to capture the surviving mass within $2^{-k}$ for arbitrary $k$. If there were, approximating that finite reading to the same tolerance would compute survival.

**NO_FORCED_LINK.** Approximate gates, a universal local map, positive-measure breakdown, or pointwise domination of word probabilities alone do not supply the remaining-mass bound. In particular, adding mass to raise one scaled universal weight to a computable rational can preserve domination while destroying the universal law.

The six-body threshold concerns this observation experiment. No threshold transfers to the fluid construction or a recurrent network.

## Which impossibility claims should be reopened?

The following are tests of proposed blanket exclusions. No historical claim about a particular abandoned project is needed.

| Exclusion to revisit | What breaks the argument | What still rules out the stronger claim | First discriminating test |
|---|---|---|---|
| Dissipation can only reduce the output | The filter acts in different coordinates from the output norm. I yields the $\sqrt k$ lower bound for a window of powers in the linear model. | A common contractive metric for all factors prevents repeated growth in that metric. Fixed conjugation of one contraction is power bounded. | Measure the return on a fixed target and compare it with both identity and untransported damping. |
| A growing internal mode always worsens stability | III uses the derivative at frozen launch to oppose the measured disturbance. Vacuum IV separates small power from order-one sensitivity. | An invisible or unactuated unstable eigenmode defeats full internal stabilization by linear output feedback. Causal continuous emission cannot cancel an arbitrary jump pointwise. | Check the installed observation bound, internal return spectrum and interval sums separately. |
| Disjoint regions cannot steer or compute | II mixes fast signals before sending a low mode. Gravity III uses measurements to select a reversible permutation. | Exact exterior control on fixed balls in II allows forcing. A reversible permutation cannot merge two complete states, and zero scratch does not authorize arbitrary borrowed data. | Remove the mixing term, scramble the phase, and test a readout-ambiguous pair of inputs. |
| A missing classical base curve forbids independent modifications over the integers | The Curve series supplies a candidate with independently movable factors, common section comparisons and simultaneous equations. | The local analytic comparison remains open. Equality of traces cannot see an extension with fixed diagonal blocks, since powers of a triangular block matrix retain those diagonal powers. | Test fixed-point differences and integral lifting alongside trace data. |

## Expanded source check and research priorities

The staged collection contains 56 manuscripts including the guide. The five main papers above received a theorem-level extraction. For the other series the table records the scope of the abstract survey, with targeted theorem checks in the text and below. Curve numerals select `The-arithmetic-tensor-curve-*/<numeral>/paper.tex`. Vacuum numerals select `Vacuum-gravitational-collapse-<numeral>-*/build/main.tex`.

| Source group | What to retain when transferring an argument |
|---|---|
| Curve I-IV | Separate positions and symmetries, normalized spectral evolution, and signed determinant readouts. |
| Curve V-X including VII.A, VII.B, X.A | Check local parameters and simultaneous section maps. A group splitting need not preserve the marked returns. |
| Curve XI-XV including XV.A-B | Distinguish extension detection, dimension, pairing and integral determinant data. Scalar counts lose pairings and choices of orientation. |
| Curve XVI-XVIII including XVI.A-D | Keep the rational simultaneous realization, support condition and prime of evaluation explicit. |
| Curve XIX-XXIV | Separate transfer operators, spectral counting and local parameter tests. XXIV reduces a general transfer question to two assertions for split $E_8$ left open there. |
| Curve XXV-XXIX including XXVI.A | Track torsion, cochain maps, level dependence and price dependence. The exceptional-type conclusions in XXVI.A carry explicit hypotheses. |
| Vacuum II-III | Distinguish completeness measured through a last cut from focusing and averaged shear along rays. |
| Vacuum IV-VI | Separate fixed-input decay, convergence after alignment, and exterior visibility. VI 137-147 varies a late wave while holding the near-singularity geometry fixed. |
| Gravity I-V | Separate phase volume, approximation, measured permutations, output laws and limiting detector mass. I and V distinguish finite-time explosion from complete superlinear escape. |

Two additional comparisons sharpen the priorities.

1. **Test a local return before claiming a whole-system realization.** Vacuum IV 206-255 (`main:control`) permits any real homogeneous quadratic $Q$ and Hurwitz matrix $A$ in dimension $d$.

At fixed inflow the expanding region has at $\sigma=0$ a semisimple unit multiplier of multiplicity $d$, remaining spectrum strictly inside the unit circle, and on the continued spectral space linear return $I+\sigma A$ with projected quadratic coefficient $Q$.

The collapsing region has linear decay from $X^{s+3}$ to $X^{s+2}$ at fixed incoming profile and frame rates, paying the derivative loss once. The finite calculation gives the sharp range for this matrix block alone,

$$
 0<\sigma<\min_{\lambda\in\operatorname{spec}A}\frac{-2\operatorname{Re}\lambda}{|\lambda|^2},
$$

by expanding $|1+\sigma\lambda|^2<1$. The paper guarantees a small-parameter family. It does not assert an invariant nonlinear subsystem or this entire range for the other modes.

2. **Test convergence modulo the actual freedoms.** Vacuum V 218-255 (`thm:basins`) gives, for sufficiently large $J$ and exponents selected in subintervals of an open $I_J\subset(2,\infty)$, a basin with exponential convergence after rescaling and alignment in spacetime $H^J$ on translated unit windows.

Its emitter law is $A\rho^{-\nu}(F(\log\rho+B)+O(\rho^\epsilon))$ with common sign-changing periodic $F$ and exponent, variable amplitude and shift. The exact common operation with V is comparison of shifted, normalized histories.

**NO_FORCED_LINK** between the underlying equations, norm choices, physical exponents, or global visibility conclusions.

For a first implementation in finite memory, the most informative sequence is to recover the desired output from joint histories at the final setting, verify the interval-sum identity under bounded disturbances, then bound repeated returns including hidden directions.

For a finite ring use the digit test before rounding. For the reserved-prefix argument, verify the remaining-mass inequality for the chosen approximations. Passing one test leaves the others open.
