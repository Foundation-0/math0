# What survives retracing?

A shear can turn pure damping into transient Euclidean growth. A growing mode can also help reduce the disturbance observed elsewhere. These effects have different thresholds. We compute both and connect them by a specified readout.

| Result | Decisive quantity | What can fail |
|---|---|---|
| A. Retracing | A singular value, with an explicit viscosity optimum | Noncommutation alone does not imply growth. |
| B. Feedback | Two strict root bounds and an output gain | A quiet output can hide instability or gain at another frequency. |
| C. Composition | The part of a shear response that reaches the feedback port | Even perfect restoration of eigenvalues can preserve an erroneous projection. |

Vectors are columns. Norms are Euclidean unless qualified. Matrices are real unless a coefficient ring is specified. We allow $0<D\le I$ and call the damping strictly contractive when $D<I$.

## What the source arguments supply

References use the [upstream preprints](https://github.com/openai/math/tree/main/preprints/) and line numbers in each volume's `build/main.tex`.

* **Vorticity preparation I**, lines 127-156 and 1007-1092. Immediate reversal cancels a projected mean against an oscillatory contribution. A viscous pause damps the oscillation. The disjoint-box proposition uses nonlinear evolution between projected pullbacks. Heat flow enters its error estimate. A diagonal matrix below models selective damping only.

* **Harmonic fields II**, lines 82-110. The local-flow theorem prescribes harmonic gradients on disjoint closed balls by a finite-energy Euler evolution with arbitrarily small exterior forcing in specified norms. The graph below retains independent interior gradient control through exterior values.

* **Pressure feedback III**, lines 70-96 and 169-238. Wave phase helps determine the sign of a pressure response. The cancellation estimate concerns integrals over subintervals in a modified viscous problem. It allows rapid changes. We therefore distinguish a constant-input test, an interval test and a pointwise obstruction.

The [source analysis](NS_DEC31_BARE_OPERATOR_SPEC.md) treats the larger constructions. The proofs here stand on finite matrix identities. They imply no existence, singularity or stability result for the fluid equations.

## A. Exact gain from a retraced excursion

### A1. The metric test

Let $U$ be invertible, $D=D^T$ and $R=U^{-1}DU$. Put $H=U^{-T}U^{-1}$ and $E=U^{-1}[D,U]$, with $[D,U]=DU-UD$. Then

$$
R=D+E,\qquad I-R^TR=U^T(H-DHD)U.
$$

Consequently $\|R\|_2>1$ **if and only if** $H-DHD$ has a strictly negative direction. Equivalently some unit $v$ satisfies

$$
2\langle Dv,Ev\rangle+\|Ev\|^2 > \langle v,(I-D^2)v\rangle .
$$

Both identities follow by multiplication. The inequality expands $\|Rv\|^2>1$. The commutator supplies an excess over the damped baseline. The directional loss sets the threshold. At $D_0=I$ reversal is exact. For $n\ge1$, $R^n=U^{-1}D^nU$ and $\rho(R)=\rho(D)\le1$. Under strict damping every trajectory tends to zero. In the norm $\|Uv\|$ each step is contractive even when its Euclidean gain is large.

If $D$ commutes with $UU^T$, it commutes with $H$ and $H-DHD=H(I-D^2)\succeq0$. This includes scaled orthogonal transport and uniform damping. Normality of $U$ is insufficient. With $U=\left(\begin{smallmatrix}2&1\\1&1\end{smallmatrix}\right)$ and $D=\operatorname{diag}(3/4,1/4)$, the transport is symmetric positive definite and $Re_1=(5/4,-1)^T$.

Conversely an orthogonal swap with unequal damping has a nonzero commutator and no gain. Normality of $R$ itself precludes gain by the spectral theorem.

For $D_\nu=\exp(-\nu\Lambda)$, $\Lambda=\Lambda^T\succeq0$, put $K=U^{-1}\Lambda U$. There exists a positive viscosity with gain exactly when $K+K^T$ has a negative direction. Indeed the derivative of $\|e^{-\nu K}v\|^2$ is $-w^T(K+K^T)w$ with $w=e^{-\nu K}v$.

Test at zero in a negative direction, or integrate when the symmetric part is positive semidefinite. A lone product $e^{-\nu\Lambda}e^S$ starts at $e^S$. Retracing requires the inverse transport as well.

### A2. Two modes and the damping window

For $U=\left(\begin{smallmatrix}1&s\\0&1\end{smallmatrix}\right)$, $D=\operatorname{diag}(r,t)$ with $0<r,t\le1$, both passes have the form

$$
R D^j=\begin{pmatrix}A&B\\0&C\end{pmatrix},
\quad (A,B,C)=(r^{j+1},s(r-t)t^j,t^{j+1}),\quad j=0,1 .
$$

With $T=A^2+B^2+C^2$ the squared gain and strict test are

$$
G_j^2=\frac{T+\sqrt{T^2-4A^2C^2}}2,\qquad
G_j>1\ \Longleftrightarrow\ B^2>(1-A^2)(1-C^2).
$$

The first formula solves the Gram characteristic equation. Its roots have product $A^2C^2\le1$, so the larger exceeds one exactly when the polynomial at one is negative. Equality gives norm one. At $r=3/5,t=5/13$ the exact one-pass boundary is $|s|=24/7$.

Write $\eta=r/t$ and $W=1+\eta^2+s^2(\eta-1)^2$. Then

$$
G_0=tF,\qquad F=\sqrt{\frac{W+\sqrt{W^2-4\eta^2}}2}.
$$

At fixed ratio and shear the exact window is $1/F<t\le\min(1,1/\eta)$. The largest feasible $t$ maximizes gain. Halving both entries at $(s,r,t)=(3,3/5,1/5)$ turns gain off at unchanged ratio. Neither a numerical optimum in viscosity nor absolute gain follows from the ratio alone.

Both triangular passes have spectral radius at most one. For general transport, the second damping can change this. In real dimension two let $M=RD$, $\delta=\det M=(\det D)^2\le1$. Then $\rho(M)>1$ iff $|\operatorname{tr} M|>1+\delta$.

Complex conjugate roots have modulus $\sqrt{\delta}$. For real roots the characteristic polynomial must be negative at $1$ or $-1$ to put a root strictly outside, since their product is positive and at most one. With $U=\left(\begin{smallmatrix}5&2\\2&1\end{smallmatrix}\right)$ and $D=\operatorname{diag}(3/4,1/4)$, $\det(I-M)=-151/256$.

In any dimension the second-pass norm test is a negative direction of $I-DR^TRD$.

For $D=\operatorname{diag}(r,t)$ and $\det U=1$, put $b=U_{12}U_{21}$. Multiplication gives $\operatorname{tr}(RD)=r^2+t^2+b(r-t)^2$. When $b\ge0$ and $r\ne t$ the spectral test reduces to

$$
 b>\frac{(1-r^2)(1-t^2)}{(r-t)^2}
 =\frac{\sinh(\alpha\nu)\sinh(\beta\nu)}
 {\sinh^2((\beta-\alpha)\nu/2)}
$$

under the exponential rates below. The same threshold applies to $s^2$ for the **norm** of a single shear retrace. For $b<0$ one must retain the absolute trace test.

The commutation condition in A1 suffices to rule out gain of $RD$ as well. It is unnecessary even for that conclusion at **every** diagonal damping. Take $U=\left(\begin{smallmatrix}0&1\\-1&1\end{smallmatrix}\right)$. Then $UU^T$ has off-diagonal entry one and $RD$ has both diagonal entries $rt$, upper entry $t(r-t)$ and lower entry zero.

Here $t|r-t|\le |r-t|\le 1-rt$ because $(1-rt)^2-(r-t)^2=(1-r^2)(1-t^2)\ge0$. Thus the norm test always fails to give strict gain.

### A3. The optimal exponential pause

Take $r=e^{-\alpha\nu}$, $t=e^{-\beta\nu}$, $0<\alpha<\beta$, and define

$$
x=(\beta-\alpha)\nu/2,\qquad p=(\alpha+\beta)/(\beta-\alpha),\qquad h=\sqrt{1+s^2}.
$$

For the single pass one may also interchange the rates. Dividing $R$ by $\sqrt{rt}$ gives determinant one and squared Frobenius norm $2+4h^2\sinh^2 x$. Its singular values are reciprocal, so

$$
\log G_0=\operatorname{arsinh}(h\sinh x)-p x.
$$

The derivative is $h\cosh x/\sqrt{1+h^2\sinh^2 x}-p$. The first term decreases from $h$ to $1$ for $h>1$ and is constant for $h=1$. If $h\le p$ the maximum is one at zero. Otherwise there is a unique strict maximum and a single open interval of gain

$$
w_*=\frac{h^2-p^2}{h^2(p^2-1)},\quad
\nu_*=\frac{2\operatorname{arsinh}\sqrt{w_*}}{\beta-\alpha},\quad
G_*=\frac{\sqrt{1+h^2 w_*}+h\sqrt{w_*}}
 {(\sqrt{1+w_*}+\sqrt{w_*})^p},\qquad 0<\nu<\nu_c .
$$

Here $\nu_c=2x_c/(\beta-\alpha)$ where $x_c$ is the unique positive solution of $\sinh(px_c)=h\sinh x_c$. Existence follows from the negative limiting slope. For $(\alpha,\beta,s)=(1,3,3)$ the peak has $\sinh^2\nu_*=1/5$, $G_*=(3\sqrt3+\sqrt2)/5$, and the endpoint has $\sinh^2\nu_c=3/2$.

Equal rates give scalar damping. If the slower rate is zero and the other positive, $p=1$ and $s\ne0$ gives increasing one-pass gain with supremum $h$ at infinite pause. For $s=0$ in this case the gain stays one.

### A4. The second damping changes the optimum

Keep $0<\alpha<\beta$. Substitution in A2 and cancellation of the common exponential factors gives the following exact test for $RD$ at $\nu>0$,

$$
 s^2>e^{(\beta-\alpha)\nu}\,
 \frac{\sinh(2\alpha\nu)\sinh(2\beta\nu)}
 {\sinh^2((\beta-\alpha)\nu/2)} .
$$

The right side tends to $16\alpha\beta/(\beta-\alpha)^2$ as $\nu\downarrow0$. To locate the maximum, put $z=e^{(\beta-\alpha)\nu}-1$, $u=1+z$, $k=s^2$ and

$$
A=(z+2)^2+k,\quad B=(z^2+2z+2)^2+kz^2,\quad N=(z+2)(z^2+2z+2)+k .
$$

The determinant-one normalization $RD/(rt)$ has diagonals $u,u^{-1}$ and upper entry $sz/u$. Its squared Frobenius norm is $2+z^2A/u^2$. Hence

$$
\log G_1=\operatorname{arsinh}\frac{z\sqrt A}{2u}-p\log u,\qquad
\frac{d\log G_1}{d\log u}=\frac N{\sqrt{AB}}-p .
$$

The sign is that of

$$
P=N^2-p^2 AB=k[4+k+4z-(4+k)z^2-6z^3-2z^4]-(p^2-1)AB.
$$

Every coefficient from degree two up is negative. The constant is $(4+k)(k-4(p^2-1))$ and the linear coefficient is $4k-(p^2-1)(48+8k)$. If $k\le4(p^2-1)$, the latter is negative and gain decreases for positive $z$. Otherwise $P$ is strictly concave on the positive ray, starts positive and tends to $-\infty$.

Its unique positive zero $z_*$ gives the exact optimum $\nu_*=\log(1+z_*)/(\beta-\alpha)$ and the displayed gain evaluated there. The gain window ends at the unique subsequent crossing of one since $RD\to0$. At rates $(1,3)$, $s=4$, substitution brackets $z_*$ strictly between $1/16$ and $1/8$.

**Reversing the two rates can delay the onset of gain.** For $r=e^{-\beta\nu},t=e^{-\alpha\nu}$ the normalized upper entry becomes $-sz$. In the formulas for $A,B$ replace $k$ by $ku^2$, and in $N$ replace it by $ku^3$. These substitutions follow from $N=A+uzA'/2$. Write $W=N/\sqrt{AB}$ with the new polynomials, so the logarithmic derivative is $W-p$. Assume $k>0$, since zero shear gives pure damping.

The function $W$ has exactly one maximum on the positive ray. To see this, the sign of $W'$ is that of $[2N'AB-N(AB)']/(2k)$. Expanding in ascending powers of $z$ gives the coefficients

$$
\begin{aligned}
 &4(4+k),\quad 52+12k-k^2,\quad 48-6k^2,\quad -8-40k-15k^2,\\
 &-40-62k-20k^2,\quad -27-42k-15k^2,\quad -8-14k-6k^2,\quad -(1+k)^2 .
\end{aligned}
$$

There is one sign change, since a nonpositive linear coefficient forces a negative quadratic coefficient. Dividing by the highest power with positive coefficient gives a strictly decreasing function on $z>0$ with opposite signs at the ends. Thus $W$ rises from $\sqrt{4+k}/2$ and then falls to one.

For $p>1$ there is strict gain iff the falling branch contains a root $z_*$ of $W=p$ at which $G_1>1$. Indeed only this root can be a positive local maximum and $G_1$ tends to zero. Find it from $N^2-p^2AB=0$ and use the same formulas for viscosity and gain as above.

If the test fails the maximum is one at zero, possibly tied. Otherwise the gain set is a single interval ending at the crossing after the maximum. Its left endpoint is zero if $W(0)\ge p$ and is the earlier positive crossing of one if $W(0)<p$.

In the latter case a local minimum precedes the maximum. For instance with $(\alpha,\beta,s)=(1,9,4/3)$, $k=16/9<4(p^2-1)=9/4$. The forward order never gains. In reverse order, substituting $e^{-\nu}=99/100,9/10,4/5$ in A2 gives norms below, above and below one, respectively.

If $\alpha=0<\beta$ and $k>0$, both orders gain at every finite positive pause by A2. In forward order the same polynomial $P$ at $p=1$ has one positive zero by the same sign test and gives the strict maximum. In reverse order $W>1$ at finite $z$, so the gain increases to $\sqrt{1+k}$ by taking $r\to0,t=1$. With zero shear and one undamped mode the norm stays one.

### A5. An exact register identity and its limits

Uncomputation must specify the intended endpoint. For invertible $D$ over a ring, the compensated trace is

$$
D^{-1}U^{-1}DU-I=D^{-1}U^{-1}[D,U].
$$

On a promised input set with borrowed-word readout $J$, bit restoration is equivalent to the right side vanishing **after applying the linear readout $J$ on that set**. On the full module with all coordinates read, it is equivalent to commutation. Without compensation even a scalar $D\ne I$ changes the endpoint. A lossy middle operation may have no inverse.

Take $r=3/5,t=1/5$ as in A2. Reduce the coefficients modulo $2^w$ by inverting odd denominators. Both diagonal entries are units, so every operation is a permutation of the two words. Forward shear, scaling, inverse shear and inverse scaling give

$$
(a,b)\longmapsto(a+(2s/3)b,b).
$$

For integer $s$ the first word returns for all inputs iff $2^w\mid2s$, by testing $b=1$. At width three, $s=1$ fails restoration without real gain, $s=3$ fails with gain, and $s=4$ restores despite gain. The same commutator controls displacement. There is no order-preserving passage of a real norm inequality to a residue ring.

The borrowed-register example also has a different failure mode. On two bits, toggling the low bit sends $2$ to $3$. Clearing it before untoggling returns $3$. Once full live states collide, deterministic continuation cannot restore both.

For a quotient $\pi$, an update $F$ descends exactly when $\pi F$ is constant on each fibre, as in the operator atlas. For an additive target and a chosen update $G$ downstairs, the unary version of the atlas defect is $G\pi-\pi F$.

Taking $\pi=U$, $F=G=D$ recovers $[D,U]$ for this invertible change of coordinates. A many-to-one quotient has no such automatic inverse. **NO_FORCED_LINK** from arbitrary rounding to strict fluid gain.

## B. Harmonic transfer and feedback from a growing mode

### B1. Two independently addressable regions

Consider an undirected weighted graph. Each of two arms has three interior vertices $C_i,F_i,G_i$ and a grounded vertex. Join them in this order with conductance three on every edge. Two shared exterior vertices have potentials $l,r$.

Connect them to $C_1$ with conductances $(2,1)$ and to $C_2$ with $(1,2)$. The unweighted graph balls of radius one about $F_1,F_2$ are disjoint. All six interior vertices obey the zero weighted Laplacian equation.

Use vertex names also for potentials. The last two equations on each arm force $(C_i,F_i,G_i)=(3d_i,2d_i,d_i)$, where $d_i=C_i-F_i$. The first equations now give

$$
\binom{d_1}{d_2}=\frac1{12}\begin{pmatrix}2&1\\1&2\end{pmatrix}\binom l r ,
\qquad
\binom l r=\begin{pmatrix}8&-4\\-4&8\end{pmatrix}\binom{d_1}{d_2}.
$$

This proves existence, uniqueness and independent prescription at every time. Keeping boundary values and replacing the interior by this solution is an idempotent linear projection. Reading interior drops after that projection is a nonlocal transfer.

In general independent prescription is equivalent to full row rank of the boundary-to-drop matrix. Giving both arms contacts $(3/2,3/2)$ makes its rows equal, despite the same disjoint interiors.

### B2. A sharp stability and transmission threshold

A two-dimensional hidden block has unforced matrix $\operatorname{diag}(a,1/a)$, $a>1$. At each tick set $(l,r)=4(x+z,x-z)$ using its current modes $(x,z)$. The resulting drops $x\pm z/3$ have mean $x$. The scalar target $y$ receives a multiple of this mean. With input $d$ and real parameters $g,c$, take

$$
x'=ax+y+cd,\qquad z'=z/a,\qquad y'=qy+d-gx,\qquad 0\le q<1.
$$

The term $-gx$ uses only the observed drops. The return from $y$ to $x$ closes the loop. The decoupled $z$ mode allows distinct fields in the two regions. Set

$$
M=\begin{pmatrix}a&1\\-g&q\end{pmatrix},\quad
L=(a-1)(1-q),\quad V=1-aq .
$$


**Internal stability holds exactly for $L<g<V$.** Indeed the characteristic polynomial of $M$ is $P(\lambda)=(\lambda-a)(\lambda-q)+g$. Its roots lie inside the unit disk iff $P(1)>0$, $P(-1)>0$ and $\det M<1$. For conjugate roots this tests squared modulus.

For real roots the two signs exclude straddling either endpoint, and the product bound excludes both lying beyond the same endpoint. Now $P(1)=g-L$, $P(-1)=P(1)+2(a+q)$ and $\det M=aq+g$. At the lower boundary one root is $1$. At the upper boundary the product is $1$.

The interval is nonempty exactly when $a+q<2$.

**For $c=0$, stable constant-input suppression holds exactly for $2L<g<V$.** With feedback removed, $y'=qy+d$ gives the open output gain $1/(1-q)$ even though the hidden block is unstable. This is the baseline for this fixed channel.

Solve $(I-M)(x,y)^T=(0,d)^T$ to get $y/d=-(a-1)/(g-L)$ in the stable loop. Comparing magnitudes gives the stated condition. For $a+q<2$ the infimum over stable gains is $(a-1)/(2-a-q)$, approached at $g\uparrow V$. It cannot be attained by an internally stable loop.

At $a=5/4$, $q=1/4$, $g=1/2$, the range for stability is $(3/16,11/16)$ and improvement starts strictly above $3/8$. The response is $-4/5$ versus $4/3$. For a unit step from rest, $y_3=1+q+q^2-g$ gives $13/16$, versus $21/16$ open and $29/16$ with reversed sign.

For negative $g$, $P(1)<0$ ensures a root larger than one. With $c=0$ a positive step from rest then drives $x$ and $y$ unboundedly. The states stay nonnegative, $x$ grows at least geometrically once positive and $y'\ge |g|x$.

There is a frequency cost. On the unit circle the transfer with $c=0$ is

$$
H(\lambda)=\frac{\lambda-a}{(\lambda-a)(\lambda-q)+g}.
$$

Its magnitude beats the open channel precisely when $g+2\operatorname{Re}((\lambda-a)(\lambda-q))>0$ for stable $g$. This follows by comparing squared denominators. At $\lambda=i$ the test would require $g>2V$, impossible under stability. Even the successful loop amplifies some oscillations.

### B3. Exact cancellation of the bulk of an interval sum

An additional input path can cancel the accumulated constant component. For $u=(x,y)^T$ and $\ell=(g,a-1)$ direct substitution gives

$$
\ell(u_{n+1}-u_n)=(g-L)y_n+(gc+a-1)d_n .
$$

In the stable range choose $c=-(a-1)/g$. Then for every $m<n$,

$$
\sum_{j=m}^{n-1}y_j=\frac{\ell(u_n-u_m)}{g-L}.
$$

For any other $c$, a constant unit input gives a nonzero limiting output by the same identity, so a horizon-independent bound on sums for all bounded inputs is impossible. Stability suffices for the chosen $c$ because $\sum_{j\ge0}\|M^j\|<\infty$ by the finite Jordan expansion.

For the numerical parameters of B2 take $c=-1/2$, input vector $b=(c,1)^T$, and

$$
P_0=\begin{pmatrix}1/2&1/2\\1/2&1\end{pmatrix},\quad
M^TP_0M=(13/16)P_0,\quad b^TP_0 b=\ell P_0^{-1}\ell^T=5/8 .
$$

The metric is positive definite by its principal minors. Since $\sqrt{13/16}<10/11$, zero initial state and $|d_j|\le1$ give $\|u_n\|_{P_0}\le11\sqrt{5/8}$. Dual Cauchy-Schwarz bounds every absolute interval sum by $2\cdot11(5/8)/(5/16)=44$.

The open unit step has sums growing without bound. Thus worst-case interval averages on length $N$ are at most $44/N$ in this loop, while the open unit step tends to $4/3$. The first sample is still $y_1=d_0$. This discrete bound supplies neither uniform pointwise attenuation nor the arbitrarily small primitive error of Paper III.

**A cost at other frequencies survives any choice of $c$.** Divide the stable target transfer by the open one. For $|\lambda|=1$ the ratio is

$$
F(\lambda)=\frac{(\lambda-a-gc)(\lambda-q)}{P(\lambda)}
=1-gc\,\lambda^{-1}-g(1+ac)\lambda^{-2}+\cdots .
$$

The series converges absolutely by stability. Orthogonality of the powers on the unit circle gives

$$
\max_{|\lambda|=1}|F(\lambda)|^2
\ \ge\ 1+g^2\big(c^2+(1+ac)^2\big)
\ \ge\ 1+\frac{g^2}{1+a^2}>1 .
$$

The first bound keeps only three terms of the mean squared magnitude. The second completes the square in $c$. Thus even exact cancellation of the constant component comes with an amplified frequency.

## C. A joint design theorem and exact transfer tests

### C1. How much of the ratchet must reach the target?

Route the mean drop $x$ through $R_\nu(0,x)^T$ and subtract $\kappa>0$ times its **first** component from the target update. Keep $c=0$, $s>0$, $0<\alpha<\beta$. The only term reaching this port is the first component of $E(0,x)^T$. It gives

$$
g(\nu)=\kappa s(e^{-\alpha\nu}-e^{-\beta\nu}),\qquad
\nu_b=\frac{\log(\beta/\alpha)}{\beta-\alpha}.
$$

There exists a viscosity with **all three** of one-pass norm gain, internal stability and strict constant-input suppression iff

$$
h>p\quad\text{and}\quad
\min\{V,g(\min\{\nu_b,\nu_c\})\}>2L ,
$$

where the second test is used only when the first holds. Indeed A3 restricts viscosity to $(0,\nu_c)$. Differentiation shows $g$ increases from zero up to $\nu_b$ and decreases thereafter. Its supremum on this interval is the displayed value of $g$, even if the right endpoint is excluded. Continuity reaches every positive value strictly below that supremum. B2 requires exactly $2L<g<V$, proving both directions.

For $(\alpha,\beta,s,\kappa)=(1,3,3,4/9)$ and $e^{-\nu}=1/2$, $R$ has upper entry $9/8$ so the input $e_2$ alone expands. The port delivers $g=1/2$ to the stable example above. Changing the readout scale can cross either stability boundary at fixed $R$. The viscosity maximizing full gain need not maximize the port.

### C2. Recurrent implementations

Write the active update as $u'=Mu+bd$ with output $e_2^Tu$. Every invertible $S$ gives the identical scalar history under $(SMS^{-1},Sb,e_2^TS^{-1})$ with initial state $Su_0$, by induction. The engine checks a nonorthogonal $S=\left(\begin{smallmatrix}2&1\\1&1\end{smallmatrix}\right)$ and the graph implementation on signed input histories.

A larger realization with a surjection $J$ satisfying $JA=MJ$, $JB=b$ and output $e_2^TJ$ likewise inherits the observed result. In a basis adapted to $\ker J$, block triangularity shows that internal stability additionally requires $A|_{\ker J}$ to be stable.

Appending an unobserved scalar doubling mode disproves inference of internal stability from outputs alone. **NO_FORCED_LINK** to learned weights, finite-precision implementations, inference accuracy or throughput.

### C3. Scalar restoration can leave a full shear intact

Vorticity preparation I, lines 584-620, uses a scalar sign correction $(3s-s^3)/2$ in a model with packet trimming and weighting. In the coordinate $t=(s+1)/2$ its ideal rule is $f(t)=3t^2-2t^3$. Vacuum collapse I, lines 2521-2533, describes a rule with absolute powers whose restriction to the real line is $h(t)=(4t^4-t^{16})/3$. We use their real polynomials only.

For either $F=f,h$, $F(0)=0,F(1)=1,F'(0)=F'(1)=0$. Thus $F(t)^2-F(t)$ is divisible by $(t^2-t)^2$ over the rationals with odd denominators, by the two double roots and monic division. Substituting any square matrix $A$ modulo $2^w$, if $A^2-A$ has entries divisible by $2^j$, the updated defect has entries divisible by $2^{2j}$.

Starting with idempotence modulo two, any sequence of $m$ such updates with $2^m\ge w$ yields an exact idempotent modulo $2^w$.

Yet at a real idempotent $P$ the matrix derivative is

$$
DF_P(H)=PH(I-P)+(I-P)HP.
$$

Indeed split into image and kernel of $P$. Differentiating $P^n$ inserts $H$ in every possible position. The two diagonal blocks have coefficients $F'(1),F'(0)$, and each off-diagonal block has coefficient $F(1)-F(0)=1$. A tilted image or kernel can survive the correction.

In particular $U^{-1}\operatorname{diag}(1,0)U=\left(\begin{smallmatrix}1&s\\0&0\end{smallmatrix}\right)$ is fixed exactly by both rules and has norm $\sqrt{1+s^2}$. This is a singular limiting projection, outside the strictly positive damping assumption in A.

The proof transfers a polynomial identity. It supplies no matrix-valued physical gate.

### C4. When a change of frame turns gain into sustained growth

Let $Q_\theta$ rotate the plane anticlockwise. A fixed shear loop with strict damping decays under repetition. With a new frame at each step, the repeated operator is $Q_\theta R$, with determinant $rt$ and trace $(r+t)\cos\theta+s(r-t)\sin\theta$. By A2 the exact spectral threshold is

$$
\rho(Q_\theta R)>1\quad\Longleftrightarrow\quad
|(r+t)\cos\theta+s(r-t)\sin\theta|>1+rt.
$$

Maximizing the left side of the inequality in absolute trace, squaring and subtracting $(1+rt)^2$ gives precisely $s^2(r-t)^2-(1-r^2)(1-t^2)$. At $(r,t,s)=(3/5,1/5,3)$ a quarter turn gives characteristic polynomial $\lambda^2-(6/5)\lambda+3/25$ and radius $(3+\sqrt6)/5>1$.

More generally, for any real square $R$ of dimension at least two,

$$
\max_{Q\in SO(d)}\rho(QR)=\|R\|_2.
$$

The upper bound is submultiplicativity and orthogonality. For $R\ne0$, take a unit maximizing vector $v$ and rotate $Rv/\|R\|_2$ to $v$. This makes $v$ an eigenvector with eigenvalue $\|R\|_2$. The zero case is immediate. This proves existence of a switching rule given full access to rotations. It supplies no such freedom in a fluid cascade.

A fixed switch $Q$ leaves $Q$ itself at zero viscosity. To retain **exact inviscid cancellation** while converting transient into spectral growth, alternate the transports $U$ and $U^{-T}$ with the same symmetric damping. The latter retrace is $U^TDU^{-T}=R^T$.

A complete pair is therefore $R^TR$, with radius $\|R\|_2^2$ and zero-viscosity value $I$. This equals the upper bound on spectral radius for any pair of factors each having norm at most $\|R\|_2$. In the shear example the second transport is a lower shear of opposite sign.

It is obtained by conjugating the first transport by a quarter turn, while keeping $D$ fixed in the original axes. The construction requires a choice of the second transport.

## Open doors and surviving obstructions

| Proposed exclusion | What reopens it | Boundary that survives |
|---|---|---|
| Damping must shrink every observed perturbation | A1-A4 give the threshold and the best pause. C4 tests aligned repetition. | A fixed conjugate has unchanged eigenvalues. Isotropic loss cannot supply shear gain. Random noise requires its own law. |
| An unstable internal mode can only worsen transmission | B2 gives an open range of gains with smaller constant response. | A wrong sign destabilizes. A quarter-frequency input exposes the cost. Even a small error in B3's input coefficient leaves a term proportional to the input sum. |
| Disjoint interiors prevent steering | B1 inverts the exterior-to-gradient map. | With equal contacts there is only one output direction. External control is a resource. |
| A flat scalar rule fixes any implementation error | C3 gives exact precision doubling for an idempotence residual. | The wrong projection can be an exact fixed point. |
| Trace and lattice position suffice to predict gain | The calculation below distinguishes operators with identical data. | An inner product or equivalent metric information is still required. |
| Volume preservation rules out a dissipative observed channel | A symplectic lift realizes the channel in projection. | It pays for loss by expansion in the conjugate variables. |

**Arithmetic observations.** The arithmetic tensor curve guide, lines 776-804, compares translating lattice modifications with moving legs by partial Frobenius. Volume VII, `paper.tex` lines 445-460, extracts $\det(I+vR)$ by action on the alternating volume tensor.

VII.A, lines 2709-2717, uses integral row and column changes preserving Smith invariants. For our rational pair $R_s$ with $(r,t)=(3/5,1/5)$, the determinant polynomial is $1+4v/5+3v^2/25$ for every shear. For integral $s$ even the cleared matrices $5R_s$ are integrally equivalent to $\operatorname{diag}(3,1)$, since the shear and its inverse are integral unimodular.

Yet

$$
\det(I-R_s^TR_s)=(384-100s^2)/625
$$

changes sign between $s=1$ and $s=3$. These observations cannot determine Euclidean gain. The guide's geometric operations make the blanket exclusion of lattice-based constructions untenable for the objects it describes. **NO_FORCED_LINK** from these two measurements to an identification with shtukas, a category of motives or a fullness theorem.

**Newtonian returns.** The map $(q,p)\mapsto(Rq,R^{-T}p)$ preserves the canonical symplectic form since $R^TR^{-T}=I$. Thus any invertible two-mode example is an admissible target on one ball for *Symplectic approximation and scattering in the Newtonian three-body problem*, lines 98-115, in dimension two with fixed positive masses and negative energy.

That theorem gives an approximating iterated return in a chart to prescribed finite differentiability and tolerance. Exact projection to $Rq$ holds for the target. Under strict damping the bare matrix on a canonical pair, even extended by identity spectators, has determinant below one and cannot itself be symplectic.

Separately, *Tidal observation and steering*, lines 3898-3911, specifies an XOR query with clean scratch. A permutation that flips a second scratch bit when the first is one fixes the clean slice. It can still corrupt arbitrary borrowed data.

A5 imposes a stronger requirement on scratch restoration.

**Next tests.** In a proposed recurrent device measure the returned cross-coordinate and loop delay separately. Check the stability interval before the output norm, test a quarter-frequency disturbance and vary the input path around $gc=1-a$.

For a proposed arithmetic readout, supply a metric and test whether it distinguishes the two integral frames. For a physical return, identify which variables carry the inverse transpose. These tests can disprove the corresponding transfers without fitting a full nonlinear model.

## Reproducibility

The [primary engine](ns_ratchet_and_feedback_engine.py) checks exact finite instances. Derivatives, all-parameter inequalities and the cited analytic results are outside the scope of enumeration. The [why-peel](RECURSIVE_WHY_PEEL_RATCHET.md) records the decisive controls.

The [receipt](STUDY_RECEIPT.md) records which programs have passed replay and the [manifest](SHA256SUMS.txt) pins their files. The separate [independent program](verify_ns_ratchet_independent.py) and [audit](NS_RATCHET_INDEPENDENT_AUDIT.md) document the falsification checks.
