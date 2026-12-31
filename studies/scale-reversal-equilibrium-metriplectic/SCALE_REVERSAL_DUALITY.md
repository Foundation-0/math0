# When a change of scale reverses a result

## A guide for the reader

Imagine a device that costs **one divided by its size** to keep steady and **its size** to carry. At sizes ½, 1 and 2 the totals are 2½, 2 and 2½. With a budget of 2¼ it works in the middle. With a budget of 2 it never comes in **under** budget. A smooth change in the costs can open or close a whole range of usable sizes.

Now subtract the budget from the cost. In this example the cost falls steadily to its minimum and then rises steadily. A positive answer at both ends and a negative answer in the middle give exactly two changes of sign. This explains why a three-term force model and a two-cost sizing problem can have the same answer. The force model may allow only part of the range.

The device might also come only in certain sizes. Either restriction can remove a crossing.

A different question is **when an improvement stops**. In one error calculation below, increasing a setting helps until ⅓. The error then rises, but it still beats the starting value all the way to 1. On another test, a stored number first becomes ambiguous at steps larger than 2. A reader that uses all the available information keeps beating the old score until 3⅕.

Finally, a camera can record one dot at a time while the growing collection of dots shows stripes. Recording the path changes what can interfere. Connecting dots around a circle changes how a curve is drawn. Waiting for a moving object to settle changes its state. These three operations have different tests. The most useful question is **what can still be recovered after each operation?**

## 1. Stage A to Stage B

Stage A fixes the input, what is varied, the output, the comparator and the domain before any interpretation. Stage B asks for a map between those objects and checks which conclusions survive. Here `EXACT_ISOMORPHISM` means a bijective change of the **stated** objects preserving the declared observable, possibly by undoing a known positive multiplier.

`EXACT_REDUCTION` allows loss of information or restriction to a subdomain. `STRUCTURAL_ANALOGY_ONLY` carries no threshold across domains.

| Stage A observation | Stage B operator | What transfers |
|---|---|---|
| A1 · signed response vs radius | Ordered linear combination of positive functions, with zeros counted on an open interval | `EXACT_ISOMORPHISM` of sign problems for three powers and a thresholded two-term cost. Exponentials and rational kernels use restricted intervals below. |
| A2 · gain helps then hurts | Sign of a derivative, or separately the sign of a loss difference | `EXACT_REDUCTION` to an affine sign test for the specified quadratic risk |
| A2 · a damped system first grows | Norm of a matrix power and its forward difference, in a fixed metric | The forward difference reduces to an affine sign test. The evolution is a separate operator. |
| A2 · finite resolution | Map to a code and side information, then a decision under a specified loss | `EXACT_REDUCTION` to constant decisions on fibers. The loss crossover depends on the decision rule. |
| B · corners disappear at both ends | Sublevel set of a positive sum, then intersection with accessible scales | Exact conditional theorem. Shape, material response and token utility need separate constitutive or statistical evidence. |
| C1 · periodic object, integer frequencies | Character group, invertible Fourier representation, sampling and reconstruction | Fourier series give a unitary isomorphism. Restriction of characters gives a quotient. |
| C2 · path record, loss of fringes | PSD blocks, projectors and a classical record | Exact shared two-by-two feasibility inequality with a uniform update. Discarding the record is many-to-one. |
| C3 · isolated modes or final states | Compact resolvent or the long-time limit of a flow | Distinct mechanisms even within C3. Neither operation measures a path. |

**Conventions.** A reversal is a strict change of sign. A quadratic tangency counts twice for multiplicity and zero times for reversal. A positive multiplier preserves the zero set but can change the derivative. A “sharp” scale below means $\Phi<1$ after dividing by a declared positive tolerance. The specified energy alone supplies no such tolerance. The terms *well* and *binding* are separated in §3.4.

## 2. B first, since it also solves the three-term problem

### 2.1 Exact window on the positive half-line

Let $x=R/\ell_{\mathrm{micro}}$, $L=\ell_{\mathrm{macro}}/\ell_{\mathrm{micro}}$, $n=p+q$, with all inputs positive, and write

$$
U=c_1x^{-p},\qquad W=c_2(x/L)^q,\qquad \Phi=U+W.
$$

For $s=\log x$, $\Phi_s=-pU+qW$, $\Phi_{ss}=p^2U+q^2W>0$ and

$$
(\log\Phi)_{ss}=\frac{n^2UW}{(U+W)^2}>0.
$$

Thus the log of the energy is strictly convex **in log scale**. In ordinary radius the same statement need not hold. Both tails of $\Phi$ diverge. Applying weighted AM–GM to $nU/q,nW/p$ with weights $q/n,p/n$ gives

$$
\Phi^n\ \ge\ \frac{n^n}{q^q p^p} U^q W^p
=\frac{n^n c_1^q c_2^p}{q^q p^p L^{pq}}.
$$

Equality forces $pU=qW$, which has exactly one solution. Consequently

$$
\boxed{R_{\mathrm{sharp}}=\ell_{\mathrm{micro}}
 \left(\frac{p c_1 L^q}{q c_2}\right)^{1/n}},\qquad
\boxed{\Phi_{\min}=\left(\frac{n^n c_1^q c_2^p}{q^q p^p L^{pq}}\right)^{1/n}}.
$$

The whole sharp set is one bounded open interval iff

$$
\boxed{L>\Theta=\left(\frac{n^n c_1^q c_2^p}{q^q p^p}\right)^{1/(pq)}}.
$$

Continuity and strict monotonicity on each side prove the two-boundary claim. At equality the level set has one point and the strict sublevel set is empty. Below threshold even weak sharpness fails. For $\Phi<\tau$ use $\Theta_\tau=\Theta\,\tau^{-n/(pq)}$. If physical access is restricted, intersect the open interval with that domain. Even $L>1$ is an extra physical convention unless the constants force it.

For $p=q=d$, the test is $4c_1c_2<L^d$. For $(1,2)$ it is $27c_1^2c_2<4L^2$. In units $t=R/R_{\mathrm{sharp}}$,

$$
\frac{\Phi}{\Phi_{\min}}=f(t)=\frac{q t^{-p}+p t^q}{n}.
$$

In the equal-exponent case $f(t)-1=(t^d-1)^2/(2t^d)$, and for $(1,2)$ it is $(t-1)^2(t+2)/(3t)$. These are global nonnegative remainders. If $q=0$, the sum instead decreases to a constant and there is no large-scale return. If $p=0$ the small-scale barrier disappears.

### 2.2 What survives on discrete scales

Take any geometric grid $R_j=R_0 h^j$, $h>1$, $j\in\mathbb Z$. Let $u=R_j/R_{\mathrm{sharp}}\in(1/h,1]$ for the lower neighbor. Only that point and the next one can minimize the restricted objective. The **exact test on the given grid** is

$$
\Phi_{\min}\min\{f(u),f(hu)\}<1 .
$$

The first branch decreases, the second increases. Their lower envelope is largest where they tie,

$$
u_0^n=\frac{q(1-h^{-p})}{p(h^q-1)},\qquad
W_h=f(u_0),\qquad
L>\Theta W_h^{n/(pq)}\quad\Longleftrightarrow\quad
\text{every grid offset admits a sharp point}.
$$

The tie lies strictly between $1/h$ and 1 by the endpoint inequalities. The offset attaining it proves sharp necessity, including the strict endpoint. This is a worst-case over offsets at fixed $L$. A grid with a minimum or maximum available size requires clipping the two neighbors or checking the nearest feasible endpoint.

### 2.3 A quantized ML test with an exact answer

Take a scalar activation uniform on $[0,1]$, approximate it by the midpoint of one of $m$ equal cells, and charge $\lambda>0$ per **level** for a lookup table. The squared error integrates to $m\int_{-1/(2m)}^{1/(2m)}v^2\,dv=1/(12m^2)$. In fact, any interval cell of width $w$ costs at least $w^3/12$, attained at its midpoint.

Nearest-neighbor reassignment to sorted real codepoints produces intervals, and convexity gives $\sum w_i^3\ge 1/m^2$. Thus this distortion is optimal for the stated scalar source.

$$
J(m)=\frac1{12m^2}+\lambda m,\qquad m_0=(6\lambda)^{-1/3},\qquad J_{\min}^3=9\lambda^2/16.
$$

The positive-real relaxation of $J/\tau$ is an `EXACT_ISOMORPHISM` with B at $(p,q)=(2,1)$, $L=1$, $c_1=1/(12\tau)$, $c_2=\lambda/\tau$. Feasible codebooks restrict the domain. Equivalently $J(m+1)-J(m)=\lambda-(2m+1)/(12m^2(m+1)^2)$, and $J(2m)-J(m)=\lambda m-1/(16m^2)$. For powers of two with $m_0\ge1$, §2.2 gives $u_0^3=3/8$ and the sharp worst cost multiplier $7/3^{5/3}$.

| Design | Exact calculation | Conclusion |
|---|---|---|
| $\lambda=1/48$, budget $1/13$ | $J(1)=5/48$, $J(2)=1/16$, $J(3)=31/432$, $J(m)\ge m/48$ | Only 2 and 3 levels work, only 2 on the dyadic grid. |
| $\lambda=1/162$, budget $150/5184$ | $m_0=3$, and $5184(J(2),J(3),J(4))=(172,144,155)$ | An integer optimum works. **Every** dyadic choice fails by monotonicity away from 3. |
| Same source, $\lambda=0$ | $1/(12m^2)$ strictly decreases | No upper barrier. Charging per bit would instead add $\lambda\log_2m$. |

The two costs can restrict the feasible level counts to an intermediate range. For the second budget the continuous solution and every allowed bit width give opposite feasibility answers. Every finite codebook remains discrete. A byte tokenizer and a chunk tokenizer can both be exactly invertible on strings.

For a bijective recoding of whole messages, the pushforward of the true message distribution preserves entropy by reindexing the sum. An interior optimum in prediction error needs a limit on context, model class, computation or data. Tokenization and unconstrained architecture claims are `STRUCTURAL_ANALOGY_ONLY`. No training curve was inferred from the scalar example.

### 2.4 Physical order of magnitude and its limits

A surface stress $\gamma$ on curvature scale $R$ gives a stress scale $\gamma/R$. Integrating $dP/dr=-G\rho(4\pi\rho r^3/3)/r^2$ for a uniform sphere gives $P(0)-P(R)=2\pi G\rho^2R^2/3$. Dividing stress scales by an effective yield stress $\sigma_Y$ suggests $p=1,q=2$ with

$$
\ell_{\mathrm{cap}}=\gamma/\sigma_Y,\qquad
\ell_{\mathrm{grav}}=\sqrt{\sigma_Y/(G\rho^2)}.
$$

Both are lengths. The addition of the terms, effective strength and geometry factors are model assumptions. Hydrostatic compression alone does not measure deviatoric yielding. A particle localized on scale $R$ has a kinetic energy scale $\hbar^2/(2mR^2)$. Dividing by a fixed energy gives a possible $p=2$ term. Adding energy directly to pressure would be dimensionally wrong.

Use the illustrative rocky-body $\rho=2500\,\mathrm{kg\,m^{-3}}$, $\sigma_Y=10^7\,\mathrm{Pa}$ from [Lineweaver and Norman, model inputs](https://arxiv.org/pdf/1004.1091#page=6) and $G\simeq6.67430\,10^{-11}$ in SI [from NIST](https://physics.nist.gov/cuu/pdf/wall_2022.pdf).

Take a nominal $\gamma=1\,\mathrm{N/m}$, motivated only by the scale of [mineral fracture surface energies](https://agupubs.onlinelibrary.wiley.com/doi/10.1029/2003JB002582). Solid surface stress can differ from surface free energy [through strain dependence](https://www.nature.com/articles/s41467-018-03346-1).

With $c_1=c_2=1$ the results are $\ell_{\mathrm{cap}}=10^{-7}$ m, $\ell_{\mathrm{grav}}\simeq1.55\,10^5$ m, $L\simeq1.55\,10^{12}$ versus $\Theta=\sqrt{27}/2$. This estimate of the “potato radius” is of the same order as the [rough 200–300 km transition in the cited sample](https://arxiv.org/abs/1004.1091).

The model minimum is at $(\gamma/(2G\rho^2))^{1/3}\simeq10.6$ m with $\Phi_{\min}\simeq1.41\,10^{-8}$. The cancellation of $\sigma_Y$ in this optimizer follows from using one strength at both ends. Multiplying that strength by 10 divides the cap length by 10, multiplies the gravity length by $\sqrt{10}$ and leaves this optimizer fixed.

These are scale checks, with no evidence for a preferred size of actual angular rocks. The 100 nm estimate is already far above an atomic spacing.

Extrapolating one bulk strength down to molecules is uncontrolled. [Orientation-dependent olivine interfaces](https://ejm.copernicus.org/articles/33/249/2021/) allow faceting, and rotation, thermal history, porosity and relaxation time affect large-body shapes. A smooth sphere at either end is an additional physical hypothesis.

## 3. A1. Ordered competition

### 3.1 Which sums actually have a variation bound?

Work in fixed positive reference units for radius. Combine duplicate rates or exponents, delete zeros and exclude the identically zero sum. Order terms by strictly **decreasing** exponent or rate. Let $S(c)$ count neighboring sign changes after deletion, $Z$ count roots with multiplicities on $r>0$, and $V$ count actual reversals. For each ordered family below, using a single kernel type throughout,

$$
V(F)\le Z(F)\le S(c)\le m-1 .
$$

Common smooth strictly positive factors do not change this count. For powers $(r/\ell_j)^{-\alpha_j}$ absorb $\ell_j^{\alpha_j}$ into $c_j$. Scales alone with a common exponent give just one effective term. In exponentials take $\lambda_j=1/\ell_j$ and allow a final zero rate.

**Proof by cutting at one sign change.** For $F(s)=\sum c_j e^{-\lambda_j s}$ on any open interval choose $\mu$ strictly between the rates at a sign change. Differentiate $e^{\mu s}F$. After division by $e^{\mu s}$ the coefficients become $c_j(\mu-\lambda_j)$. Exactly one sign change disappears.

Rolle's theorem, including a loss of one in multiplicity at a repeated zero, gives $Z(F)\le1+Z((e^{\mu s}F)')$. Induct on $S$, starting with the strictly one-signed case. The argument works on any finite collection of roots. Use $s=\log r$ for powers and $s=r$ for exponentials.

This is the generalized [Descartes sign rule](https://www.cambridge.org/core/journals/mathematical-gazette/article/abs/counting-zeros-of-generalised-polynomials-descartes-rule-of-signs-and-laguerres-extensions/CCA0F4742F4040DE65C7378D337DE475).

For $K_\lambda=(1+\lambda r)^{-\nu}$ with the **same** $\nu>0$ throughout, differentiate $(1+\mu r)^\nu F$. The result is
$$
\nu(1+\mu r)^{\nu-1}\sum_j c_j(\mu-\lambda_j)(1+\lambda_j r)^{-\nu-1}.
$$
Simultaneous induction over all $\nu>0$ gives the identical bound. In particular $[0/1]$ Padé kernels have $\nu=1$. This proof needs no small-$r$ approximation.

**Total positivity check.** For samples at increasing coordinates and columns ordered as above, every square evaluation minor is nonzero by the root bound applied to that subfamily. Its sign is continuous on the connected ordered sample region. Coalescing the nodes in increasing order gives the Wronskian sign by Taylor expansion and a positive Vandermonde in the sample offsets.

After factoring positive row and column factors the derivative columns are powers of $-\lambda_j$ for exponentials and of $-\lambda_j/(1+\lambda_j r)$ for the rational-power family. Both lists increase, so the remaining Vandermonde is positive. Powers inherit this from increasing $\log r$. Thus these ordered kernels are strictly totally positive. Changing column order changes the minor signs.

Sharpness holds for each family. Prescribe $m-1$ distinct positive radii and take a nonzero null vector of the $(m-1)\times m$ evaluation matrix. The bound forces every coefficient nonzero, signs alternating, every prescribed zero simple and no further roots.

**Scope failure.** Arbitrary $\phi_j$ lack this property. Even two positive decreasing kernels give $r^{-1}-3e^{-r}$, positive near zero and infinity and negative at 1 since $e<3$. Equivalently $e^r/r$ has minimum $e$ there. Mixing a power with an exponential already beats the alleged one-flip bound. A positive common $1/r$ on *every* Yukawa term, including a zero-rate Coulomb term, is harmless.

### 3.2 Two terms

For $A K_\alpha-B K_\beta$, $A,B>0$, $\alpha>\beta$, solve $K_\alpha/K_\beta=B/A$. Strict decrease plus membership in the **open range** is necessary and sufficient. Interchanging signs reverses the direction.

| Kernel | Existence on $r>0$ | Unique radius |
|---|---|---|
| $r^{-\alpha}$ | Always | $(A/B)^{1/(\alpha-\beta)}$ |
| $e^{-\alpha r}$ or $e^{-\alpha r}/r$ | $A>B$ | $\log(A/B)/(\alpha-\beta)$ |
| $1/(1+\alpha r)$ | $\beta/\alpha<B/A<1$ | $(A-B)/(B\alpha-A\beta)$ |

Same signs never reverse. For example $e^{-2r}-2e^{-r}<0$ everywhere despite opposite signs. An endpoint zero at $r=0$ gives no positive crossover.

### 3.3 Three terms and the exact fold

Take $F=A K_\alpha-B K_\beta+C K_\gamma$, $\alpha>\beta>\gamma$, $A,B,C>0$. Divide by $K_\beta$ and write $F/K_\beta=H-B$. For powers take $x=r$, for exponentials $x=e^r$ in fixed units. Write $p=\alpha-\beta$, $q=\beta-\gamma$. Then

$$
H=A x^{-p}+C x^q,\quad x_0=(pA/(qC))^{1/(p+q)},\quad
B_c=\left(\frac{(p+q)^{p+q}A^q C^p}{q^q p^p}\right)^{1/(p+q)} .
$$

Section 2 applied to $H/B$ proves all cases. Conversely multiplying a thresholded cost by any chosen middle kernel recovers the signed response. The isomorphism keeps that factor and the allowed interval explicit.

* **Powers** have the full range $0<x<\infty$. There are two simple positive roots and the sign pattern $+,-,+$ iff $B>B_c$. At equality a single double root touches zero. Below it $F>0$.

* **Exponentials** have $1<x<\infty$. There are two such roots iff $pA>qC$ **and** $B_c<B<A+C$. If $x_0\le1$ there is no interior well. When $x_0>1$, $B=A+C$ moves one root to the excluded endpoint. Larger $B$ leaves only the outer crossing. For rates $(3,2,1)$ and $(A,C)=(4,1)$ the double-reversal range is $4<B<5$.

* **Equal gaps** $p=q=d$ give $C t^2-Bt+A$ after multiplying by $t=x^d$. For $B^2>4AC$ the two roots are $(B\pm\sqrt{B^2-4AC})/(2C)$, both positive. The exponential case also needs both $t>1$. Completion of the square decides equality and absence. For $(A,C)=(1,1)$ and $B=5/2$, the power test at $d=1$ has roots $1/2,2$.

At the interior critical point $s_0=\log x_0$ one has $H=B_c$, $H_s=0$, $H_{ss}=pq B_c>0$ and $\partial_B(H-B)=-1$. Thus $F=F'=0$ there, with nonzero second radius derivative and transverse parameter derivative. Taylor expansion gives

$$
s_\pm=s_0\pm\sqrt{2(B-B_c)/(pq B_c)}+O(B-B_c)
$$

as $B\downarrow B_c$ from above. This is a fold of the zero set. It becomes a saddle-node of equilibria if the scalar vector field is specified, for example $\dot r=F(r)$.

**Padé case with both endpoints finite.** Set $K_\lambda=(1+\lambda r)^{-1}$, $t=(1+\alpha r)/(1+\gamma r)$, $u=(\beta-\gamma)/(\alpha-\gamma)$ and $v=1-u$. Since $1+\beta r=u(1+\alpha r)+v(1+\gamma r)$,

$$
H=Au+Cv+\frac{Av}{t}+Cu\,t,\qquad
1<t<\alpha/\gamma,\qquad t_0=\sqrt{Av/(Cu)} .
$$

The right endpoint is infinite for $\gamma=0$. This is the same threshold problem with a **shifted level**. There are two reversals iff $t_0$ is interior and

$$
Au+Cv+2\sqrt{ACuv}<B<\min\{A+C,\ \beta(A/\alpha+C/\gamma)\},
$$

with infinite second upper bound when $\gamma=0$. At the lower equality with interior $t_0$ the roots coalesce. With rates $(3,2,1)$ and $(A,C)=(8,2)$ the interval is $(9,28/3)$. The positive-denominator numerator is $(1-r)^2-(B-9)(1+3r)(1+r)$. At $B=91/10$ its roots are $3/7,3$. At 9 they merge at 1. At $89/10$ there is no well. A Padé certificate proves a statement about that rational family.

It does not approximate a root count for the exponential at all radii.

### 3.4 Yukawa forces, potential depth and physical scope

If $U_\lambda=e^{-\lambda r}/r$ is a **potential**, its outward force is $-U_\lambda'=k_\lambda/r^2$, $k_\lambda=(1+\lambda r)e^{-\lambda r}$. This extra factor changes the threshold. With $G=\sum c_j k_{\lambda_j}$, the identity $G'/r=-\sum c_j\lambda_j^2e^{-\lambda_j r}$ proves the variation bound too. When all rates are positive, $G$ tends to zero at infinity.

After its last zero a nonzero excursion returning toward zero forces one extra critical point, so $Z(G)\le Z(G')$. There are only finitely many zeros by the derivative bound and Rolle. With a final constant term, ordinary Rolle allows one extra root if removing that term removed a sign change.

If the two last signs coincide, $G'$ immediately after the last root has the sign of the constant while its eventual sign is opposite, restoring the extra critical point. The constant alone is trivial.

For $\alpha>\beta\ge0$, $k_\alpha/k_\beta$ decreases strictly from 1 to 0 by differentiating its logarithm. The two-force crossover therefore exists exactly when $A>B$. For three rates $\alpha>\beta>\gamma\ge0$ use $H=(A k_\alpha+C k_\gamma)/k_\beta$. Direct differentiation shows $\operatorname{sign}H'=\operatorname{sign}(C-A D(r))$ where

$$
D(r)=\frac{(\alpha-\beta)(\alpha+\beta+\alpha\beta r)}
{(\beta-\gamma)(\beta+\gamma+\beta\gamma r)}e^{-(\alpha-\gamma)r}.
$$

Indeed $(\log D)'=-(\alpha-\gamma)[1-\beta^2/((\alpha+\beta+\alpha\beta r)(\beta+\gamma+\beta\gamma r))]<0$. Since $H(0)=A+C$ and $H(\infty)=\infty$, an interior minimum exists iff

$$
A(\alpha^2-\beta^2)>C(\beta^2-\gamma^2).
$$

In that case the unique solution $D(r_0)=C/A$ defines the exact threshold implicitly. The full two-reversal condition is $H(r_0)<B<A+C$, with a double root at the lower equality since $D'(r_0)<0$. For $\gamma=0$ the unscreened term models repulsion of like charges. This is one scalar model of a charged pair.

The [nucleon potential literature](https://arxiv.org/abs/nucl-th/0611096) and [partial-wave discussion](https://nuclearstructure.github.io/PHY981/doc/pub/forces/html/forces.html) motivate the signs only. A Coulomb tail is not common to all nucleon pairs.

**Binding check.** Two simple zeros with the outward force pattern $+,-,+$ yield an inner potential minimum and an outer maximum. Compare the minimum separately with $U(\infty)$. For instance

$$
F=\frac{A-Br+Cr^2}{r^4},\qquad U=\frac{A/3-Br/2+Cr^2}{r^3},\qquad F=-U',\quad U(\infty)=0 .
$$

Completing the two squares gives two force reversals iff $B^2>4AC$, and a negative potential somewhere iff $B^2>16AC/3$. With $A=C=1$, $B=9/4$ separates them. A negative interval of a potential is also insufficient by itself to certify a quantum bound state in three dimensions. One needs a Hamiltonian and a spectral test.

For example, on $\mathbb R^3$ the Sobolev inequality $\|\psi\|_6^2\le S\|\nabla\psi\|_2^2$ and Hölder imply $-\Delta+U\ge0$ in form sense if $S\|U_-\|_{3/2}\le1$, even with a nonempty shallow negative region. See [Nam, Functional Analysis II, ch. 6](https://www.math.lmu.de/~nam/LectureNotesFA1718.pdf#page=94) for this small-potential obstruction.

## 4. A2. Three distinct ways for a score to reverse

### 4.1 Shrinkage and the choice of zero

For $A,B>0$, $a\ge0$, write

$$
R(a)=\frac{Aa^2+B}{(1+a)^2},\quad R'(a)=\frac{2(Aa-B)}{(1+a)^3},\quad
R(a)-\frac{AB}{A+B}=\frac{(Aa-B)^2}{(A+B)(1+a)^2}.
$$

The unique minimum is at $a_*=B/A$. The signed excess over **no damping** is

$$
R(a)-R(0)=\frac{a[(A-B)a-2B]}{(1+a)^2}.
$$

Only $A>B$ gives a second finite zero, $2B/(A-B)$. With $A=3,B=1$, the derivative changes sign at $1/3$, the minimum is $3/4$, and the baseline is crossed at 1. The risk itself is never negative.

For a general perturbation fix the score, evaluation distribution and comparator $R_0$. A continuous $G(\epsilon)=R(\epsilon)-R_0$ with opposite endpoint signs has a zero. Strict monotonicity suffices for uniqueness. At an isolated finite-order zero in the interior, Taylor's theorem gives reversal iff the first nonzero derivative has odd order.

For a rational function with strictly positive denominator apply this to the cleared numerator. A jump can skip zero entirely, and $G=(\epsilon-1)^2$ touches without reversing. No universal threshold follows from the word “perturbation.”

**Local transfer.** For decoded signal $S+E$ and gain $1/(1+a)$, expansion in the scoring inner product gives $A=\mathbb E\|S\|^2$, $B=\mathbb E\|E\|^2$, $C=-\mathbb E\langle S,E\rangle$ and numerator $Aa^2+2Ca+B$. The derivative numerator becomes $2[(A-C)a-(B-C)]$. Under $C<\min(A,B)$ the optimum is $(B-C)/(A-C)$. For $S=1,E=-1/2$, $C=1/2>B=1/4$, so the constrained optimum is 0.

Using $B/A$ gives $9/25$ instead of $1/4$. Dropping the cross moment requires a hypothesis.

### 4.2 A stable non-normal system with an exact peak and Kreiss threshold

Use the induced maximum-row-sum norm for real $\gamma$, with $0<r<1$, $g=|\gamma|\ge0$, $d=1-r$. All entries may be rational.

$$
A(\gamma)=\begin{pmatrix}r&\gamma\\0&r\end{pmatrix},\qquad
A^k=\begin{pmatrix}r^k&k\gamma r^{k-1}\\0&r^k\end{pmatrix}.
$$

The off-diagonal nilpotent squares to zero. For $g>0$ the two Gram products differ, but both eigenvalues of $A$ are $r$. Put $M_k=\|A^k\|_\infty=r^{k-1}(r+kg)$ for $k\ge0$. The formula also describes one trajectory with initial vector $(1,\operatorname{sgn}\gamma)$ when $\gamma\ne0$. Then

$$
M_{k+1}-M_k=r^{k-1}[r(g-d)-kdg],\qquad M_k\longrightarrow0 .
$$

Growth above one occurs iff $g>d$. In that case write $z_*=r(g-d)/(dg)$. The earliest maximizing index is $k_*=\lceil z_*\rceil$. There is a second maximum at $k_*+1$ exactly when $z_*$ is integral. For $g=d$, 0 and 1 tie. For $g<d$ the norm decreases from step zero.

For the [discrete Kreiss constant](https://pure.mpg.de/rest/items/item_3136318_6/component/file_3275651/content?download=true) use the same norm. At fixed $|z|>1$ the smallest $|z-r|$ occurs on the positive real axis. The triangular inverse gives

$$
K_\infty=\sup_{|z|>1}(|z|-1)\|(zI-A)^{-1}\|_\infty
=\sup_{t>0}\frac{t(t+d+g)}{(t+d)^2}
=\begin{cases}1&g\le d,\\ (g+d)^2/(4gd)&g>d.\end{cases}
$$

In the first case the gap to 1 is $[d^2+(d-g)t]/(t+d)^2$ and tends to zero. In the second the gap to the supremum is $[(g-d)t-d(g+d)]^2/[4gd(t+d)^2]$. The maximizing $t=|z|-1$ is $d(g+d)/(g-d)$. The resolvent series gives $K_\infty\le\sup_k M_k$ by summing the geometric majorant.

At $r=2/3,\gamma=1$ the first norms are $1,5/3,16/9,44/27,112/81$. The peak is $16/9$ at 2 and $K_\infty=4/3$ at $z=5/3$. For $\gamma=2/3$ steps 1 and 2 tie. For $\gamma=1/4$ there is no growth despite non-normality and identical eigenvalues. Conjugating by a diagonal scaling changes $\gamma$ while preserving the spectrum. A declared norm is essential.

**Euclidean countercheck.** In the 2-norm some power exceeds 1 iff the first does, by submultiplicativity. The determinant of $I-A^*A$ is $(1-r^2)^2-g^2$, and its first diagonal is positive, giving the threshold $g>1-r^2$. For the scaled resolvent on the maximizing real ray, the diagonal magnitude is $t/(t+d)$ and the off-diagonal magnitude is $tg/(t+d)^2$.

The same determinant test gives growth iff $g>2d+d^2/t$ for that $t$. The real ray suffices by entrywise absolute domination and the scaled inverse tends to $I$ on that ray as $t\to\infty$. Thus $K_2>1$ iff $g>2d$. At $r=2/3,g=3/5$ there is transient growth yet $K_2=1$. Coincidence of the two thresholds in the first calculation is metric-specific.

### 4.3 Dither, collisions and an optimal-decoder control

Let $X\in\{0,2\}$ with $\Pr(X=2)=1/3$. Compare with $X/2$, whose bias is $-1/3$ and MSE $1/3$. The earlier predictor and the new encoder both have access to $X$. With $\Delta>0$ and the cost of side information excluded, use a shared independent uniform offset $U\in[0,\Delta)$, observe $(U,K)$ where $K=\lfloor(X+U)/\Delta\rfloor$, and decode by $\widehat X=\Delta(K+1/2)-U$. Assume no clipping.

Conditional on $X$, reduction of $X+U$ modulo $\Delta$ preserves uniform measure. Thus the error is uniform on a centered interval of length $\Delta$, up to endpoints. This is [subtractive dither](https://web.stanford.edu/class/ee269/Lecture_dithering.pdf).

$$
\mathbb E[\widehat X-X\mid X]=0,\qquad
\mathbb E(\widehat X-X)^2-1/3=(\Delta^2-4)/12 .
$$

Here $\Delta_*=2$. Below it bias is removed and MSE improves. Above it the variance dominates even though bias stays zero. The extra variance cannot improve the expectation of a convex loss around an already exact prediction, by Jensen. No generic “escape from curvature” is needed or proved.

For a fixed offset the inputs collide iff $0\le U<\Delta-2$. This has probability $(1-2/\Delta)_+$, zero even at equality. The **step at first ambiguity** is a boundary of 2, while the **worst absolute reconstruction radius** of a collided fiber is 1. Any common prediction $y$ obeys $2\le|y|+|2-y|$ and the midpoint attains 1.

Given collision, the posterior is the prior, so the conditional mean $2/3$ incurs variance $8/9$. Off the collision set exact decoding is possible. The best MSE from the **same** observation is therefore

$$
R_{\mathrm{Bayes}}=\frac89(1-2/\Delta)_+ .
$$

It crosses $1/3$ at $16/5$. At $\Delta=5/2$ the midpoint-code MSE is $25/48$, the best MSE is $8/45$, and the baseline lies between them. This also identifies the tuning in the coincidence. For separation $s$ and baseline MSE $b$, midpoint-code risk crosses at $\sqrt{12b}$ and collision starts above $s$. They coincide iff $b=s^2/12$.

This is the factorization and two-point result and weighted fiber minimum applied to each offset, then integrated. The committed `Math0.FiberUnidentifiability` is available at [revision 6d22b43](https://github.com/Foundation-0/math0/blob/6d22b434d444638474b9ad62f3a242ebe36e6916/lean/Math0/FiberUnidentifiability.lean). Its finite-fiber theorem does not by itself integrate over a continuous random seed.

### 4.4 A check against an existing architecture trace

Read the archived, natively rescaled scores as exact rationals. The source file matched its recorded digest. On a 1,530-token evaluation of the WikiText-2 dataset, $10^4$ times the seven successive perplexity differences are

$$
(-6121,-2108,-1254,19523,1835,17199,-6510).
$$

Step 4 minimizes this trace. Steps 6, 7 and 8 give $12.8179,14.5378,13.8868$, a strict interior **maximum** on those three points. This excludes any exact model of these reported scores by B under an increasing reparameterization of depth, even allowing increasing transformations of the score.

The archived clamped schedule has three negative differences followed by four positive ones, compatible with a single minimum but insufficient to identify the formula. This is a check of an archived, finite experiment. No retraining, population estimate, causal attribution or bit-width sweep is claimed.

## 5. C1. Fourier duality, polygons and sampling

Identify $S^1=\mathbb R/(2\pi\mathbb Z)$. A continuous character lifts along $\mathbb R\to S^1$ to $e^{ia\theta}$, since a continuous lifted angle with value zero at zero is additive (its additive defect is continuous and in $2\pi\mathbb Z$). Periodicity forces $a\in\mathbb Z$. Distinct characters have uniform distance 2, giving the discrete compact-open topology on the dual.

Conversely a character of discrete $\mathbb Z$ is determined by the arbitrary unit complex image of 1. Convergence on finite subsets is exactly convergence of that image. This proves the [Pontryagin dual pair](https://metaphor.ethz.ch/x/2026/hs/401-3225-00L/ex/Pontrjagin_Dual.pdf) directly. Finite groups can be both compact and discrete.

With normalized Haar measure the characters are orthonormal. Trigonometric polynomials separate points, contain constants and are conjugation-closed, hence are dense in continuous functions by Stone–Weierstrass and dense in $L^2$. Therefore Fourier coefficients give a unitary isomorphism $L^2(S^1)\to\ell^2(\mathbb Z)$. Integer **indices** coexist with continuous complex **values**. There is no loss of information.

**Geometry.** The local [regular polygon specification](https://github.com/Foundation-0/continuum/blob/1f61088aae6cfa7eff5ad767bc5c8119c0cea06d/packages/pi-packing-covering-dichotomy/PiDichotomy/Polytopes.lean#L47-L59) records the angles $2\pi/N,\pi/N$. The following limit and spectral calculation are derived here.

For the inscribed regular $N$-gon, $N\ge3$, the vertex set is at Hausdorff distance $2\sin(\pi/(2N))$ from the unit circle by the midpoint angle. The polygon **boundary** is at distance $1-\cos(\pi/N)$ by the chord midpoint and the bound along each radial ray. Both distances vanish, at different rates. Each straight edge already contains a continuum.

A countable union of vertices can be dense while missing uncountably many points. Closure or a specified limiting metric matters.

**Sampling.** At $\theta_j=2\pi j/N$, restriction of characters is the quotient $k\mapsto k\bmod N$. For the continuous representative $f$ of an absolutely convergent Fourier series, finite geometric summation gives

$$
d_k=\frac1N\sum_{j=0}^{N-1}f(\theta_j)e^{-ik\theta_j}
=\sum_{\ell\in\mathbb Z}\widehat f_{k+\ell N}.
$$

For arbitrary $L^2$ classes point samples are not defined. For $N=2M+1$ the samples reconstruct the exact band $|k|\le M$ **if** the signal is bandlimited there, or if the orthogonal projection $P_M f$ is applied before sampling. Then the DFT of the samples equals the retained coefficients, with

$$
\|f-P_M f\|_2^2=\sum_{|k|>M}|\widehat f_k|^2\longrightarrow0 .
$$

This gives the precise increasing-bandwidth construction. Sampling alone aliases, for example modes 1 and 5 at $N=4$. There is no raw-sampling identity with truncation.

**Connecting the samples.** Periodic linear interpolation $I_N f$ uses translated hats $\max(1-|\theta|/(2\pi/N),0)$ on the circle. Each hat is a normalized convolution of two boxes. Its $k$th Fourier coefficient is $N^{-1}\operatorname{sinc}^2(\pi k/N)$ where $\operatorname{sinc}v=\sin(v)/v$ with value 1 at zero. Thus

$$
\widehat{I_N f}_k=\operatorname{sinc}^2(\pi k/N)\,d_k.
$$

For $f(\theta)=e^{i\theta}$, only the residue $1\bmod N$ survives, with **infinitely many** nonzero harmonics. The trigonometric interpolant already equals the circle, while linear interpolation gives the polygon. This [triangular interpolation response](https://www.dsprelated.com/freebooks/pasp/Linear_Interpolation_Resampling.html) identifies exactly where the proposed equivalence fails.

The two limits can agree without their finite operators agreeing.

## 6. C2. Which-path information, coherence and a quotient

### 6.1 What a single path matrix proves

Write
$$
M=\begin{pmatrix}p&z\\\bar z&q\end{pmatrix},\qquad
M\succeq0\iff p,q\ge0,\quad |z|^2\le pq .
$$
For $p>0$, complete the form as $p|u+zv/p|^2+(q-|z|^2/p)|v|^2$. For $p=0$, testing arbitrary multiples of the first coordinate forces $z=0$. This covers complex phases, including rank deficiency.

Normalize $p+q=1$. Measuring after a balanced recombiner with adjustable phase gives probability $(1+2\Re(e^{i\theta}z))/2$ for one port. Thus the maximum-minus-minimum divided by their sum is $\mathcal V=2|z|$. Prior predictability is $\mathcal P=|p-q|$. The [Greenberger–Yasin](https://www.sciencedirect.com/science/article/pii/0375960188901144) form is exactly

$$
1-\mathcal P^2-\mathcal V^2=4\det M\ge0.
$$

Equality holds for a rank-one state. This calculation alone gives no value for which-path information held in a separate detector.

### 6.2 Actual detector distinguishability

For a finite-dimensional marker, take a joint path-marker state

$$
\Omega=\begin{pmatrix}A&C\\C^*&B\end{pmatrix}\succeq0,\quad
\operatorname{tr}(A+B)=1,\qquad
\mathcal D=\|A-B\|_1,\quad \mathcal V=2|\operatorname{tr} C|.
$$

The diagonal blocks include the priors. For a detector effect $0\le E\le I$ guessing path 0, success is $\operatorname{tr} B+\operatorname{tr}(E(A-B))$. Diagonalizing $A-B$ shows the maximum is $(1+\mathcal D)/2$, attained by its positive spectral projector. Use that projector and its complement as $E_+,E_-$. Each gives a two-by-two block

$$
M_i=\begin{pmatrix}p_i&z_i\\\bar z_i&q_i\end{pmatrix}
=\begin{pmatrix}\operatorname{tr}E_i A&\operatorname{tr}E_i C\\
\operatorname{tr}E_i C^*&\operatorname{tr}E_i B\end{pmatrix}\succeq0 .
$$

Indeed its form on a path vector $w$ is $\operatorname{tr}[(ww^*\otimes E_i)\Omega]\ge0$. Put $v_i=(|p_i-q_i|,2\Re z_i,2\Im z_i)$. The previous determinant gives $\|v_i\|_2\le p_i+q_i$, and the choice of projectors gives $\sum_i|p_i-q_i|=\mathcal D$. The triangle inequality proves the full [Englert bound](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.77.2154),

$$
\boxed{\mathcal D^2+\mathcal V^2=\|v_++v_-\|_2^2\le
\left(\sum_i(p_i+q_i)\right)^2=1}.
$$

Equality requires every nonzero block to have determinant zero and the corresponding vectors to point along the same ray. The argument uses one state and one ensemble throughout.

For the path-controlled isometry $|i\rangle\mapsto|i\rangle\otimes|d_i\rangle$ with pure markers, choose coordinates on the marker span (extended if needed) so that $d_0=(1,0)$ and $d_1=(\sqrt t,\sqrt{1-t})$, with $t=|\langle d_0,d_1\rangle|^2$. The contrast $p d_0 d_0^*-q d_1 d_1^*$ has trace $p-q$ and determinant $-pq(1-t)$. Its eigenvalues have opposite weak signs, hence $\mathcal D^2=1-4pqt$.

An input path coherence $z$ becomes a coherence of magnitude $|z|\sqrt t$, giving slack $4t(pq-|z|^2)$. The rational tests start with $(p,q,z)=(4/5,1/5,(6+8i)/25)$ and use $t=\eta^2$.

| $\eta$ | $\mathcal P^2$ | $\mathcal V^2$ | $\mathcal D^2$ for accessible pure markers | $\det M$ after marking |
|---|---|---|---|---|
| 1 | $9/25$ | $16/25$ | $9/25$ | 0 |
| $3/5$ | $9/25$ | $144/625$ | $481/625$ | $64/625$ |
| 0 | $9/25$ | 0 | 1 | $4/25$ |

**Matched mixed-state control.** As in the [continuum two-path model](https://github.com/Foundation-0/continuum/blob/1f61088aae6cfa7eff5ad767bc5c8119c0cea06d/expedition-double-slit-continuum/double_slit_continuum_observer.py#L249-L292), start with a balanced coherent path and marker $\operatorname{diag}((1+h)/2,(1-h)/2)$, $0\le h\le1$.

Rotate the marker only on path 1 by a real rotation with cosine $c$ and sine $s$. Multiplication gives $\mathcal V=|c|$ and $\mathcal D=h|s|$ (the difference of conditional marker states has eigenvalues $\pm h|s|$). Here $h$ is polarization, with purity $(1+h^2)/2$. At $c=0$, $h=0$ and $h=1$ give the same reduced $I/2$ but distinguishabilities 0 and 1.

Thus fringe loss alone cannot identify a path record.

### 6.3 Pinching, outcomes and the lost target

For $P_i=|i\rangle\langle i|$ the **instrument** returns label $i\in\{0,1\}$ with probability $\operatorname{tr}(P_i M)$ and subnormalized branch $P_i M P_i$. Divide by the probability only on a positive-probability branch. Forgetting the result gives the channel

$$
\Pi(M)=\sum_iP_i M P_i=\operatorname{diag}(p,q),\qquad
\Pi^2=\Pi,\qquad \|M-\Pi M\|_F^2=2|z|^2 .
$$

Coherence is strictly reduced iff $z\ne0$. A path-diagonal input is fixed. The labels are discrete by construction, and the space of probability distributions remains continuous. For $0\le\eta\le1$, $\eta M+(1-\eta)\Pi M$ preserves the diagonals and multiplies $z$ by $\eta$. This reduced channel does not specify who has access to its environment.

Single detection events can [accumulate into fringes](https://iopscience.iop.org/article/10.1088/1367-2630/15/3/033018) without any which-path readout.

Precisely, $M\sim N$ iff their diagonals agree. The induced map from the equivalence classes onto diagonal states is a bijection. A statistic factors through $\Pi$ iff it is constant on these fibers. For $p=q=1/2,z=\pm1/2$, the two pure states have identical pinched images and $\langle \sigma_x\rangle=\pm1$. The scalar worst error is at least 1 and the zero decoder attains it.

Populations remain exactly recoverable. This is the same **recovery problem** as §4.3 for a two-point fiber, up to shifting the target by 1. For known $\eta>0$ attenuating coherence still gives an injective map on exact states, with inverse error amplification $1/\eta$ on that component. This inverse on the image is algebraic and generally fails positivity on the full state space.

At zero the forward map becomes noninjective. This distinguishes poor conditioning from outright loss.

**Exact intersection of C1 and C2.** There is a second, narrower transfer. Let $U_\theta=\operatorname{diag}(1,e^{i\theta})$ and $Z=U_\pi$. Conjugation leaves the diagonals fixed and multiplies the off-diagonal entries by $e^{\mp i\theta}$. Thus

$$
\Pi M=\frac1{2\pi}\int_0^{2\pi}U_\theta M U_\theta^*\,d\theta
      =\tfrac12(M+ZMZ^*).
$$

Pinching is precisely projection onto the zero Fourier mode of this matrix-valued orbit. The two-angle average works because the only charges are $0,\pm1$. Replace $e^{i\theta}$ by $e^{2i\theta}$ and the continuous average still pinches, while the same two angles now return $M$ by aliasing. Randomly applying $I$ or $Z$ can implement the reduced channel without producing any informative path label.

The channel identity does not identify the instrument.

### 6.4 Exact scope of the uniform update

Consider a **uniform** contraction-preserving update. For unit $u,v$ in input and output spaces both of dimension at least 2, define $H_w(s)=I-(1-s)ww^*$. For $0\le a,b\le1,c\ge0$ set
$$
N=H_v(a)M H_u(b)+c\,vu^*,\qquad
x=1-a^2,\quad y=1-b^2,\quad S=\begin{pmatrix}x&c\\c&y\end{pmatrix}.
$$
Then $\|N\|_2\le1$ for **every** $\|M\|_2\le1$ iff $S\succeq0$, equivalently $c^2\le xy$.

* Necessity follows in bases starting with $u,v$ by taking a two-coordinate swap, extended by zero. The resulting block is $\left(\begin{smallmatrix}c&a\\b&0\end{smallmatrix}\right)$ and $\det(I-N^*N)=xy-c^2$ on this block.

* For sufficiency factor $N=[H_v(a),\sqrt{x}v]\,\operatorname{diag}(M,\lambda)\,\begin{bmatrix}H_u(b)\\\sqrt y\,u^*\end{bmatrix}$ with $\lambda=c/\sqrt{xy}$ for $xy>0$ and 0 otherwise. The row times its adjoint and the adjoint column times the column are identities. This proves the norm bound.

  For a balanced corner $ab=1-g,c=g$ the slack is $-(a-b)^2$, forcing $a=b=\sqrt{1-g}$, which is the balanced update in exact arithmetic with unit directions.

For $T=x+y>0$ normalize $S/T$ to a path state. The **exact gap** is

$$
1-\left(\frac{x-y}{T}\right)^2-\left(\frac{2c}{T}\right)^2
=\frac{4(xy-c^2)}{T^2}.
$$

At $T=0$ feasibility forces $c=0$ and there is no normalized state. Keeping $T$, signed imbalance and nonnegative off-diagonal makes the map invertible on its image. In particular on the $T=1$ slice this is an `EXACT_ISOMORPHISM` with real path states having nonnegative coherence.

Conversely any feasible nonnegative pair $(\mathcal D,\mathcal V)$ can be **encoded** on this slice by $x=(1+\mathcal D)/2$, $y=(1-\mathcal D)/2$, $c=\mathcal V/2$, $a=\sqrt{1-x}$, $b=\sqrt{1-y}$. Encoding detector contrast as a new diagonal imbalance does not recover the original joint state. The write and the measurement channel are `STRUCTURAL_ANALOGY_ONLY` as physical operations.

For the equivalent three-by-three correlation test use entries $a,b,ab+c$ above the diagonal in row order. Its Schur complement at the first diagonal 1 is $S$. Using raw third entry $c$ would instead test $(c-ab)^2\le xy$. For example $a=b=4/5$, raw third entry 0 passes the putative $c^2$ test yet gives a negative determinant. The distinction between a residual and a raw correlation matters.

## 7. C3. Two ways to get isolated answers from continuous objects

### 7.1 Eigenvalues require an operator and a domain

On $(0,L)$ the Dirichlet problem $-u''=\lambda u$, $u(0)=u(L)=0$ has no nonzero solution for $\lambda\le0$ by integration by parts. For positive $\lambda$ the left boundary selects $\sin(\sqrt\lambda\,x)$ and the right forces $\sqrt\lambda\,L=j\pi$ for $j=1,2,\ldots$. The spectrum is discrete while amplitudes remain arbitrary scalars.

More generally, on a smooth bounded domain the Dirichlet resolvent $(-\Delta_D+I)^{-1}$ maps $L^2$ boundedly to $H_0^1$ by the energy estimate and back compactly into $L^2$ by Rellich compactness. The compact self-adjoint spectral theorem gives finite multiplicities and no finite accumulation of the Laplacian eigenvalues.

Compare [Nam's notes on compact resolvent and boundary conditions](https://www.mathematik.uni-muenchen.de/~nam/LectureNotesFA2021.pdf#page=96). A compact **boundary alone** is insufficient. On the exterior of a ball, a unit $L^2$ test bump translated arbitrarily far away has bounded graph norm and can have disjoint supports from all previous bumps. This contradicts compactness of the resolvent.

In fact for any $\xi$, normalized cutoffs of $e^{i\xi\cdot x}$ on disjoint balls with radii tending to infinity give error $O(1/R)$ for $-\Delta-|\xi|^2$ and hence essential spectrum.

On the circle with periodic domain, Fourier series intertwine $-\partial_\theta^2$ with multiplication by $k^2$. This is an exact C1–C3 connection **for this operator**. A second example relates uniform grid sampling and finite differences. At mesh $h=2\pi/N$ the periodic stencil $(2u_j-u_{j-1}-u_{j+1})/h^2$ has multiplier $4\sin^2(kh/2)/h^2$ on sampled mode $k$. For fixed $k$ this tends to $k^2$.

At $k=N/2$ for even $N$ its ratio to $k^2$ stays $4/\pi^2$. Sampling followed by the stencil and differentiating followed by sampling do not generally commute. Even on compact $S^1$, multiplication by $\cos\theta$ on $L^2$ has continuous spectrum $[-1,1]$ (arbitrarily localized approximate eigenvectors, level sets of measure zero).

### 7.2 Attractors require a dynamical hypothesis

One global strict Lipschitz contraction on a nonempty complete metric space has exactly one fixed point. For finitely many **distinct** stable states, allow separate invariant basins or local contraction. For example the smooth flow $\dot x=x-x^3$ has equilibria $-1,0,1$ and

$$
x(t)=\frac{x_0}{\sqrt{x_0^2+(1-x_0^2)e^{-2t}}},\qquad t\ge0.
$$

Direct differentiation verifies the equation. Positive and negative starts tend to $+1$ and $-1$ respectively, while zero stays fixed and is unstable. The intervals $[3/4,5/4]$ and $[-5/4,-3/4]$ are invariant by the endpoint signs. There $1-3x^2\le-11/16$, so the mean value theorem bounds pair distances by $e^{-11t/16}$ times their initial distances. The limiting label is discontinuous at zero.

Every finite-time map is continuous. Rounding at a finite step is a different operation.

**Fixed-field spin dynamics.** take $\dot s=\alpha B(n-(n\cdot s)s)+\omega(n\times s)$ on the unit sphere with $n$ north, $\alpha B>0$. In polar coordinates $\dot\theta=-\alpha B\sin\theta$, $\dot\phi=\omega$, so in $z=\tan(\theta/2)e^{i\phi}$ a step of length $h>0$ is $z\mapsto r e^{ih\omega}z$ with $r=e^{-\alpha Bh}$. The inverse chart gives chord distance $2|z-w|/\sqrt{(1+|z|^2)(1+|w|^2)}$.

The squared radial factor $(1+t)/(1+r^2t)$ increases with $t$. Thus on $|z|\le R$, $R>0$, two distinct rim points attain the exact chord gain

$$
Q_R=\frac{r(1+R^2)}{1+r^2R^2},\qquad Q_R<1\iff rR^2<1.
$$

At $r=1/2$ and $R^2=1,2,4$, the gains are $4/5,1,5/4$. The north and south poles are both fixed. Every point except south approaches north. Thus boundedness, attraction and uniform contraction are three separate claims. The cap height cutoff $(1-R^2)/(1+R^2)$ gives the same inequality.

The archived bounded spin update uses factors that depend on the state and on what is read from it. Its fixed-point loss measures successive residuals, and its three-seed experiment recorded finite kick recovery. These measurements cannot certify a global bound on the learned Jacobian.

A sufficient next test is an invariant cap with a uniform frozen-state gain $q$ and a parameter-dependence contribution bounded by $L_{\mathrm{field}}L_{\mathrm{update}}$ in the same metric. Splitting the difference by freezing the field at one input proves contraction when their sum is below 1, provided all other state paths are included.

## 8. Anti-smuggling audit and recursive why-peel

### Separating examples

| Proposed implication | Counterexample and surviving conclusion |
|---|---|
| A implies B | $r^{-2}-r^{-1}$ reverses once. No second boundary exists. |
| B implies A without a comparator | $x+x^{-1}$ is strictly positive. The **level difference** can reverse twice. |
| Stable spectrum determines transient gain | Same $r=2/3$, different $g$ in §4.2, or the same matrix in two norms. Only the chosen norm answers the gain question. |
| B implies a discrete state space or C2 | A real-valued cost on all $x>0$ already gives B. No observation or even state evolution has been supplied. |
| C1 requires C2 or convergence to C3 attractors | Fourier representation of a rigid circle rotation is invertible and preserves distances. No path information disappears and no pair of distinct orbits coalesces. |
| C2 requires compact-to-discrete duality or A | On the two-state system pinching is already noninjective. Under $z\mapsto e^{-t}z$ visibility only decreases. The state space contains a continuum of fixed diagonal states. |
| C3 requires a path projection | The Dirichlet interval has discrete modes without a detector. The cubic flow selects basins without an eigenvalue measurement. |
| A quotient always destroys the desired answer | Phase pinching preserves diagonal populations exactly. At a code collision the constant target is also exactly recoverable. |
| Discrete outcomes require coherence loss in a state | A random label independent of a state can be generated by branches $M\mapsto M/2,M/2$. Summing them is the identity. |

These examples deny implications between mechanisms. A system can support several simultaneously. For example the same circle supports an invertible transform, a discrete Laplacian spectrum and a noninjective sampling map.

### Invert the expectation before naming a cause

1. **Expected one transition.** Holding the quantizer fixed and replacing its decoder moves the error crossover from 2 to $16/5$. Holding the risk fixed and comparing the slope with the change from baseline gives the distinct thresholds $1/3$ and 1. The intervention identifies which zero was being measured.

2. **Expected that adding resolution only helps.** Removing the codebook charge restores monotone improvement. Adding the charge and imposing a dyadic grid can remove a feasible solution. The two effects are distinct and separately testable.

3. **Expected that a smooth polygon limit is a bandwidth limit.** Reconstruct the very same samples twice. A trigonometric interpolator returns the circle from the first harmonic. Joining the samples linearly creates infinitely many harmonics.

4. **Expected missing fringes to identify a detector.** Keep the final path state fixed and change the marker polarization. The available information spans both extremes. What distinguishes the models is a joint measurement.

### Controls and stopping tests

| Question | T1 · selection or prototype | T2 · representation | T3 · invert the task | T4 · stopping certificate |
|---|---|---|---|---|
| Why can the sign return? | We selected alternating coefficients. Matched positive weights remove every flip. | Divide by the middle kernel. Check the image of the radius axis. | Given a desired negative interval, which depth and endpoints permit it? | §3 gives the lower fold and both endpoint tests. Mixed shapes violate the bound already at two terms. |
| Why does one scale look best? | The threshold and units were chosen. A physical window needs a measured criterion. | In log scale the slope balances two positive contributions. | Demand a feasible point for **every** grid offset. | AM–GM attains its bound and the adjacent-grid tie attains the worst loss. One-sided and below-threshold controls fail globally. |
| Why can a stable system grow? | The norm changes under a basis rescaling. | The nilpotent term produces $kr^{k-1}$ while the eigenvalue gives $r^k$. | Keep the spectrum, shrink the coupling or change the norm. | The exact forward difference and two resolvent tests decide the claimed thresholds. |
| Why can lower precision help? | A biased comparator or poorly chosen decoder can move the answer. | Split the risk into moment terms or conditional variance plus decoder excess. | Give the decoder all permitted side information and optimize it. | The midpoint and posterior mean witness the worst-loss and MSE floors. Neither supplies a universal bit-width law. |
| Why is there a discrete label? | Frequencies, samples, clicks and eventual states were pooled by language. | Inspect the inverse, kernel, spectrum or basin map respectively. | Reconstruct a phase, a frequency, a population or a pre-limit state. | Character orthogonality, explicit alias pairs, the PSD determinant and contraction on specified intervals decide different questions. |

The frequency of the selection effect in the first column cannot be estimated from these deliberately chosen examples. The controls test the stated assumptions through mathematical results and finite replays.

## 9. Novelty and follow-up tests

| Classification | Result and prior-art boundary |
|---|---|
| `N0` | Ordered Descartes bounds and [total positivity](https://encyclopediaofmath.org/index.php?title=Total_positivity), AM–GM and [posynomial optimization](https://stanford.edu/~boyd/cvxbook/bv_cvxslides.pdf#page=135), Jordan powers and resolvent bounds, [quantization and dither](https://www.3dcompression.com/-gray/q.pdf), Fourier and spectral theory, detector complementarity and contraction are established mathematics. |
| `N0` local reuse | Fiber recovery, the signed cross moment, the uniform uniform update condition, fixed-field cap and continuum marker example are prior local results cited at the point of use. |
| `N1` candidates relative to this task, retained at `N0` for priority | The explicit endpoint comparison across three kernels, the $2$ versus $16/5$ matched observation, the grid penalty with a missed dyadic window, the metric control and the paired exact/Lean artifacts are local derivations or tests. Related [power-of-two policies in inventory optimization](https://www.mit.edu/~dbertsim/papers/OperationsManagement/Multistage%20Lot%20Sizing%20Problems%20via%20Randomized%20Rounding.pdf) make a priority claim particularly unsafe. No exhaustive full-text novelty clearance or N2 claim. |
| `NOT_SHOWN` | A universal law of physical rounding, an architecture-independent optimum, a new binding theory, and any inference that compactness, decoherence and attraction are one mechanism. |

### Tests that could rule out the proposed transfers

1. **Kernel robustness.** Perturb a rate or add one measured noncommon prefactor. Does a certified Wronskian sign persist on the entire physical interval? Compare the predicted log-root separation with its square-root coefficient as the attraction is varied. Reject a transfer if the derivative or domain test fails.

2. **Shape measurements.** Fix a measurable angularity statistic and tolerance before inspecting a size series. Vary material strength while holding surface stress and density fixed. Does the minimizing size stay constant as §2.4 predicts? Include an anisotropic faceted crystal and a rapidly rotating body as controls.

3. **Resolution sweep.** Record collision probabilities, posterior variance, actual decoder excess, memory and held-out score separately. Freeze the baseline. Test dyadic and intervening levels at equal charged cost. For a positive baseline MSE, a separated crossing is predicted whenever $12b\ne s^2$ in the two-point model.

4. **Recurrence.** Estimate a common metric, bound all state-dependent terms and test forward differences on held-out initial conditions. Compare with a normal matrix of the same spectrum. A single expanding chord in the claimed invariant set rejects its proposed strict contraction factor.

5. **Observation.** Hold the reduced path matrix fixed. Ask which further marker observables distinguish the two preparations in §6.2. Separately, sample mode $N+1$ and compare raw, projected and piecewise-linear reconstruction. Require exact predictions for both positive and negative controls before proposing a shared operator.

## 10. Evidence and replay

The [Python verifier](verify_scale_reversal_duality.py) uses integers and fractions, including squared magnitudes for complex entries. It computes roots, signs, coefficients, cell integrals, powers, inverse matrices and determinants before emitting one canonical JSON line. The embedded digest covers the canonical certificate object. The output hash covers the complete line, including its newline.

For each of $(1,1),(1,2),(2,2),(2,1),(1,3)$ the verifier sets $t=W/U$ and divides polynomials exactly to prove

$$
p^p q^q(1+t)^{p+q}-(p+q)^{p+q}t^p=(p-qt)^2 H(t).
$$

The quotients in order are $1$, $4+t$, $4+24t+4t^2$, $1+4t$, $27+14t+3t^2$. Every coefficient is positive. Multiplication by $U^{p+q}$ leaves $U^q W^p$ independent of radius, proving the global lower bound. For $c_1=q2^p/n,c_2=p2^q/n$ the threshold is 4. The fixtures $L=4h^n$ have $x_*=2h^q$, $\Phi_{\min}=h^{-pq}$ at $h=3/4,1,5/4$.

In particular for $(1,2)$ and $L=27/16$, every radius has cost at least $16/9$. No search grid is needed to exclude a sharp scale.

The [Lean development](../../lean/Math0/ScaleReversalDuality.lean) has 40 named theorems. The first 10 cover positive roots, equal integer exponents including 1 and 2, weighted $(1,2)$, attainment, both sharpness equivalences and the $q=0$ obstruction.

The next 9 handle two powers with arbitrary positive real gap, positive controls, a quadratic discriminant with the complete sign table and shrinkage. The last 21 use the full Hermitian form in real coordinates.

They include the determinant characterization, prior contrast, pure marker eigenvalue calculation, the mixed two-block bound, partial dephasing, branches, strict and idempotent pinching, its fibers and uniform update residual inequality. The analytic reductions to those statements, including the detector spectral projections and the uniform operator-ball proof, are given above.

The file does not import project-specific proof modules.

**Source verification.** Python 3.14.8 passed the three requested isolated modes and the combined optimized warnings-as-errors mode, with empty stderr. An independent syntax-tree check found no floating-point literals or bare assertions. Instrumenting binary and augmented operations preserved stdout and saw 882 successful Boolean checks with no floating-point or complex-machine results.

In temporary copies, 23 selected substitutions each exited 1 through an explicit failure in normal and optimized runs. For example, changing the sign of the imaginary square, replacing detector contrast by prior contrast, reversing the peak rounding, or changing the shifted polynomial coefficient each failed. Coverage is targeted. These tests do not establish exhaustive mutation resistance.

The [replay commands](README.md#reproduce-the-checks) build the integrated module, audit its axioms and compare verifier output across interpreter modes.

The archived ML comparison, local provenance checks and SI estimates are separate from this offline run. The proofs above cover the general parameter ranges. Exact finite checks certify their declared witnesses and polynomial identities. Neither finite tests nor the local proof file assert a universal empirical law.
