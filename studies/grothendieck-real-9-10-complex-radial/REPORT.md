# Exact lower bounds for complex and real Grothendieck constants

30 December 2026. CPU only. All displayed strict lower endpoints are rounded down.

## Findings

The two historical global targets are exceeded. **Neither global result is a current record.** The two genuine finite-rank lower-bound improvements are real orders 9 and 10, headlined below. The complex orders 3 through 6 improve the shifted-projection baseline but lie strictly below the transferred Heilman–Jones–Malavolta Theorem 7.1 bounds (arXiv:2609.25462), so they are not improvements on the cited literature.

For complex orders 3 through 6 a second certificate bounds the best possible result of the radial weight proof within $3\cdot10^{-7}$ of the achieved ratio, even with arbitrarily many additional harmonic levels.

| Field and order | Certified strict lower bound | Comparison, rounded down | Transferred HJM Thm 7.1 (arXiv:2609.25462) | Status |
|---|---:|---:|---:|---|
| Complex 2 | 1.175443971182049 | 1.1865620518149 exact-value preprint | 1.160778349648 | BELOW_KNOWN against the exact value; above the transferred bound |
| Complex 3 | 1.219319986792389 | 1.2107736425518 shifted | 1.229010158722 | IMPROVES_SHIFTED_BELOW_HJM_TRANSFER |
| Complex 4 | 1.251721606631756 | 1.2412578785619 shifted | 1.266782489288 | IMPROVES_SHIFTED_BELOW_HJM_TRANSFER |
| Complex 5 | 1.271720640068918 | 1.2599873287394 shifted | 1.290830638180 | IMPROVES_SHIFTED_BELOW_HJM_TRANSFER |
| Complex 6 | 1.285285111635076 | 1.2726535967372 shifted | 1.307503140526 | IMPROVES_SHIFTED_BELOW_HJM_TRANSFER |
| Real 9 | 1.645078777822548 | 1.6404747180257 critical cubic | n/a | IMPROVED_FINITE_RANK |
| Real 10 | 1.657152619501032 | 1.6526752105220 critical cubic | n/a | IMPROVED_FINITE_RANK |
| Complex global | 1.355846325973233 | 1.3380703572834 Davie | n/a | Historical improvement, BELOW_KNOWN against 1.4 |
| Real global | 1.696629879162431 | 1.6769566742155 Davie–Reeds | n/a | Historical improvement, BELOW_KNOWN against 1.773 |

The two genuine finite-rank improvements are real orders 9 and 10. $K_G^{\mathbb R}(9)>1.645078777822548$ against the critical cubic $1.6404747180257$ and the Gaussian transfer $1.625708498$; $K_G^{\mathbb R}(10)>1.657152619501032$ against the critical cubic $1.6526752105220$ and the Gaussian transfer $1.639133323$.

They extend the prior finite-rank series at orders 4 through 8 (`Foundation-0/math0#502`) to orders 9 and 10. The order-two game still improves the historical shifted value 1.1525940310166 and the transferred order-two bound 1.160778349648. A failed comparison here only describes the specific certificate. The rigorous method-wide ceilings are stated separately in §C4. I assign no STRICT_NEW_RECORD label.

A literature search cannot establish exhaustive priority. The qualifiers also distinguish improving an explicit numerical endpoint from proving the existence of a strict improvement.

### Prior work and scope of the comparison

* [Bene and Vértesi, Theorems 1 and 2, §§5.1 and 5.11](https://hexagonmath.org/pdf/2612.04502v1) report the exact complex order-two value, nonattainment by finite matrices, and the order-three comparison. I check their scalar root and give the short upper bound below. I do not replay their long proof of the matching lower bound. The number $4/\pi$ is a global projection benchmark.

  It exceeds even the order-two upper bound.

* [König, On the complex Grothendieck constant in the n-dimensional case](https://www.cambridge.org/core/books/abs/geometry-of-banach-spaces/on-the-complex-grothendieck-constant-in-the-ndimensional-case/0901989A2772945B84C5973E67F3CCC6) is the Strobl proceedings chapter, printed in 1991 according to Cambridge.

  The [first-page abstract](https://static.cambridge.org/content/id/urn%3Acambridge.org%3Aid%3Abook%3A9780511662317/resource/name/firstPage-9780511662317c15_p181-198_CBO.jpg) states the coarse range $1.152<K_G^{\mathbb C}(2)<1.216$.

  [Pisier, §4](https://webusers.imj-prg.fr/~gilles.pisier/grothendieck.UNCUT.pdf) and [MathWorld, equations 11–13](https://mathworld.wolfram.com/GrothendiecksConstant.html) give rounded comparisons. I had access to the first page and secondary accounts only. The exact comparisons used here are the independently defined shifted-projection and inverse-function calculations in §§B1–B3.

  In particular I do not interpret the historical rounded 1.1526 or 1.2157 as a certified outward endpoint. For orders 5 and 6 the baseline is explicitly an extrapolation of the shifted formula.

* [Friedland, Lim and Zhang, §1(v)](https://arxiv.org/pdf/1711.10595) give both Davie optimizations. The classic Davie and Reeds manuscripts are cited as unpublished. [Heilman, §1.3](https://arxiv.org/pdf/2603.22616) gives the real parameters. The expression 1.67696 rounds the real benchmark **up**. [Heilman, Jones and Malavolta, equations 2.5–2.6](https://arxiv.org/pdf/2609.25462) give the Haagerup equation.

  The Haagerup formula evaluates to approximately 1.4049091327.

* Heilman, Jones and Malavolta, Theorem 7.1 (arXiv:2609.25462, cited above) bound $\|P_{1,0}-(37/50)P_{2,1}\|_{\infty\to1}<2857/4000$ on Gaussian $\mathbb C^n$ for every $n\ge1$.

  Transferring with the field $F=Z/\|Z\|$ and $m=\Gamma(n+1/2)/\Gamma(n)$ gives $K_G^{\mathbb C}(n)>(4000/2857)(m^2/n)(1-37/(200(n+1)))$, which evaluates to 1.160778349648, 1.229010158722, 1.266782489288, 1.290830638180 and 1.307503140526 at $n=2$ through $6$. The complex order 3 through 6 certificates improve the shifted-projection baseline but lie strictly below these transferred bounds.

* [Guo, Fang and Lu, Theorems 1.1 and 5.2](https://arxiv.org/pdf/2609.07000) use a common radial weight, complex Hermite projections and a matching dual pair. Their reported interval for their restricted optimum is $(1.35584631827168,1.35584697425050)$. Our degree-21 result clears their lower endpoint by over $7.7\cdot10^{-9}$.

  The criteria differ, especially in retention of the negative linear term on the difference response. Their upper endpoint is specific to their criterion. [Heilman, Jones and Malavolta](https://arxiv.org/abs/2609.25462) already report $K_G^{\mathbb C}>1.4$. [Galatan, p. 1](https://hexagonmath.org/pdf/2612.04292v1) reports a separate Lean development giving $1.402258124<K_G^{\mathbb C}\le1.4043353147$.

* [Bene and Vértesi, Theorem 1 and Table 1](https://hexagonmath.org/pdf/2612.03114v1) give the critical cubic values and list older order-9 and order-10 estimates of 1.572212046 and 1.582338051. They already prove strict improvability.

  The real finite proof here extends the prior finite-rank meridian proof (`Foundation-0/math0#502`), itself based on that work and [Marseille Team Maths](https://hexagonmath.org/pdf/2612.01243v1). The [Fishburn–Reeds construction](https://www.researchgate.net/scientific-contributions/J-A-Reeds-2133189651) concerns a real matrix with 20 settings and real vector dimension five.

  Dimension ratios such as the planar denominator in [Briët's thesis, Chapter 2](https://ir.cwi.nl/pub/18996/18996D.pdf) must be distinguished from unrestricted complex coefficients.

* [Saha et al., Part II](https://arxiv.org/pdf/2608.11158) prove $6\pi/11$ and use a related one-coordinate Hermite argument with a stronger fiber estimate. [Heilman, Jones and Malavolta](https://arxiv.org/abs/2610.10477) prove at least 1.773. These already suffice to rule out a global record here. No claim depends on determining the very latest global endpoint.

These external statements are comparisons. None is assumed in proving the nine lower bounds. The proofs below include the analytic reductions. The verifier certifies the finite arithmetic and does not formalize the analysis.

## A. From operators to finite games

Use the inner product linear in its first argument. For a bounded self-adjoint operator $T$ on probability $L^2$ write $B(f,g)=\langle Tf,g\rangle$. The change $f\mapsto e^{i\theta}f$ converts the absolute optimum to a real-part optimum. For $h=(f+g)/2$, $k=(f-g)/2$,

$$
\operatorname{Re}B(f,g)=B(h,h)-B(k,k),\qquad
|h|^2+|k|^2=(|f|^2+|g|^2)/2.
$$

This holds for unrelated measurable responses, with no symmetry constraint. Unit disks suffice. Any disk-valued function is an average of two phase functions pointwise, using the two endpoints of a chord with that midpoint. In the real case an independent uniform threshold gives the analogous average of signs. Average the two players independently. The same argument with unit vectors works for balls.

For a finite partition $(D_i)$ take $M_{ij}=B(1_{D_i},1_{D_j})$. Constant-on-cell responses give exactly the matrix game. A measurable unit-vector field into a fixed finite dimension is approximated uniformly by choosing a finite net on the sphere and partitioning by nearest net point, breaking ties by index. The score error tends to zero by Cauchy–Schwarz and the operator norm, summed over coordinates.

Thus a scalar upper bound $U$ and a vector score $Q$ give $K_G(d)\ge Q/U$. Strict decimals below this ratio are attainable with finite matrices. If desired one may also approximate finitely many coefficients by rationals in both parts, as both optima change by at most the sum of the entry errors.

For a standard real or circular complex Gaussian $Z$ in $n$ coordinates and a multiplier fixing linear functions, the field $Z/\|Z\|$ has score tending to one if the operator norms are uniformly bounded. Its squared $L^2$ distance to $Z/\sqrt n$ is at most $\mathbb E(1-\|Z\|^2/n)^2$, equal to $2/n$ or $1/n$ by independent second and fourth moments. The linear field has squared norm one.

Cauchy–Schwarz proves convergence. A multiplier with linear eigenvalue $1-\lambda$ similarly gives limiting score $1-\lambda$. Take the finite partition for each fixed $n$ before taking the supremum over $n$.

## B. Historical constants

### B1. Complex shifted projection and its sharp obstruction

Let $P$ project onto complex coordinate functions, either on the sphere in $\mathbb C^d$ or on a standard complex Gaussian space. Put $m=d$ or $1$ respectively. By unitary invariance align $Ph$ with the first coordinate $z$. For $s=|z|$, the survival law is $(1-s^2)^{d-1}$ on $[0,1]$ or $\exp(-s^2)$ on the half-line.

Indeed, standard complex Gaussian squared moduli are independent unit exponentials by polar integration. The normalized vector is uniform by rotations. Conditioning on the sum of the other exponentials gives the spherical survival law by their product Laplace transform. In both cases $mE s^2=1$.

For a threshold $r>0$ let $p=\min(s/r,1)$, $A=Ep^2$, $b=E(sp)$, $\lambda=mrb/2$. Integrating the survival function yields

$$
 A=\frac{1-(1-r^2)^d}{dr^2}\quad(0<r<1),\qquad
 A=\frac{1-e^{-r^2}}{r^2}\quad(\text{Gaussian}),\qquad
 b=rA+\int_r^\infty \Pr(s>v)\,dv.
$$

Use $T=P-\lambda I$ and phases. By §A, dropping $-\|Pk\|^2$, the score is at most $\lambda+m(E s|h|)^2-2\lambda E|h|^2$. Cauchy–Schwarz with weight $sp$ bounds the last two terms by

$$
 E[(mbs/p-2\lambda)|h|^2]\le mb^2-2\lambda A.
$$

The coefficient is zero below $r$ and nonnegative above it, where $p=1$. Equality is possible. Take $h=\operatorname{phase}(z)p$ and $k=i\operatorname{phase}(z)\sqrt{1-p^2}\,\sigma(s)$, where $\sigma$ changes from $1$ to $-1$ at a median for the atomless measure $s\sqrt{1-p^2}\,d\Pr$. Thus $Pk=0$ by angular symmetry and cancellation, and $h\pm k$ are both phases.

Choose $2A-mb^2=1$. The left side starts above one by strict Cauchy–Schwarz and decreases through one. Its derivative is $(2mrb-4)E[s^2 1_{s<r}]/r^3<0$, since $rb\le Es^2$. At the far endpoint it is $1/d$ or zero. The scalar norm is exactly $(1-\lambda)mb^2$. The coordinate field on the sphere or the Gaussian limit now gives $1/(mb^2)$. With this same pair of phases, every shift $0\le t<1$ gives score $(1-t)mb^2$.

Hence no such shift can improve the ratio for this vector test. In fact for $t\le1/2$ the operator norm is $1-t$ and for $t>1/2$ the norm is $t$, already attained in absolute value by constant phases. This proves a sharp barrier for the entire shifted family. The Gaussian case is Davie's $\theta(r)=rb/2$ and $g(r)=b^2+\theta(r)(1-2A)$. Setting the shift to zero gives the global benchmark $4/\pi$.

### B2. Real shifted projection

Let $P$ project onto the linear Gaussian functions. With signs, $h,k$ have disjoint supports and take values in $\{0,\pm1\}$. For fixed disagreement probability, the greatest possible first moment of $h$ along its own pole comes from placing agreement at the largest $|Z_1|$ and choosing its sign. This follows by subtracting the threshold from the objective, since the compared masses agree.

The value is attained with $k=1$ on the disagreement strip, which gives $Pk=0$. Write

$$
 \mu=\sqrt{2/\pi},\quad p(x)=\mu\int_0^x e^{-t^2/2}dt,\quad
 g(x)=\mu^2e^{-x^2},\quad R(x)=x\sqrt{g(x)}.
$$

The exact scalar norm for $P-\lambda I$ is the supremum of $g(x)+\lambda(2p(x)-1)$, by integration of $|Z_1|$ outside the strip. Its derivative in $x$ is $2p'(x)(\lambda-R(x))$. The equation $2p(x)+g(x)=1$ has a unique root since the derivative of the left side is $2p'(x)(1-R(x))>0$ and the endpoint values straddle one. At this root $x_*$ take $\lambda=R(x_*)$.

Since $R$ increases to $x=1$ then decreases, the maximum occurs at $x_*$ or infinity. The verifier checks $\lambda<1/2$ and $\lambda<(1-\lambda)g(x_*)$ using the upper bound $x_{\rm hi}\mu_{\rm hi}$ on $\lambda$. Thus the value at infinity loses. The ratio is $1/g(x_*)$. Testing $x_*$ at any other shift again gives the obstruction of §B1.

### B3. Reproducible numerical enclosures

Every interval in the table is rational. REPRODUCED_BENCHMARK denotes evaluation of a specified formula. For the upper bounds the numerical verification is distinct from reproving the classical upper-bound theorems.

| Formula | Lower endpoint | Upper endpoint |
|---|---:|---:|
| Davie complex | 1.3380703572834 | 1.3380703572835 |
| Davie–Reeds real | 1.6769566742155 | 1.6769566742156 |
| Haagerup | 1.4049091327357 | 1.4049091327358 |
| Krivine | 1.7822139781913 | 1.7822139781914 |
| Fishburn–Reeds $10/7$ | 1.4285714285714 | 1.4285714285715 |
| $4/\pi$ | 1.2732395447351 | 1.2732395447352 |
| Shifted 2 | 1.1525940310166 | 1.1525940310167 |
| Shifted 3 | 1.2107736425518 | 1.2107736425519 |
| Shifted 4 | 1.2412578785619 | 1.2412578785620 |
| Shifted 5 | 1.2599873287394 | 1.2599873287395 |
| Shifted 6 | 1.2726535967372 | 1.2726535967373 |
| Inverse comparison 2 | 1.2157821496465 | 1.2157821496466 |
| Inverse comparison 3 | 1.2744614262652 | 1.2744614262653 |
| Bene–Vértesi complex 2 | 1.1865620518149 | 1.1865620518150 |
| Critical cubic 9 | 1.6404747180257 | 1.6404747180258 |
| Critical cubic 10 | 1.6526752105220 | 1.6526752105221 |

For each root the integer in `ROOTS` is its center in units of $10^{-15}$, with five units each way. Endpoints have opposite certified signs. The decreasing $b$ and $g$ then give the brackets for the shifted ratios. Gaussian integrals near zero use 26 terms of the integrated alternating series, with error at most the first omitted term.

The full half-line integral $\int_0^\infty e^{-t^2}dt=\sqrt\pi/2$ follows by squaring and using planar polar coordinates. Integer square root traps $\sqrt x$ between $j/M$ and $(j+1)/M$ by checking both squares. Machin's identity follows by doubling the angle $\arctan(1/5)$ twice and subtracting $\arctan(1/239)$, which gives tangent one in the first quadrant. Use 28 alternating terms plus the next-term enclosure.

Krivine's logarithm is $2\operatorname{atanh}(\sqrt2-1)$ by the logarithm formula. Integrate the geometric series through exponent 79 and bound the tail by $2t^{81}/(81(1-t^2))$.

For Haagerup set

$$
 H(x)=x\sum_{j\ge0}\frac{\binom{2j}{j}^2}{16^j(j+1)}x^{2j},\qquad h(x)=\pi H(x)/4 .
$$

Expanding $(1-x^2\sin^2 t)^{-1/2}$ and integrating against $x\cos^2t$ on $[0,\pi/2]$ gives $h$ by the elementary sine integral recurrence. The equation $2H(x)=1+x$ has a strictly increasing residual, and the comparison is $8/(\pi(1+x))$. The coefficient ratio is $(2j+1)^2/(4(j+1)(j+2))$.

For $H(ut)$ with $0\le t\le1$ use 256 terms, each floored at scale $10^{34}$, and a uniform error of 256 units plus the next term at $t=1$ divided by $1-u^2$, rounded up.

For clarity the two reconstructed finite inverse comparisons evaluate $1/h(u)$ at a bracketed solution of

$$
 2dE[s\,h^{-1}(s h(u))]-u=1.
$$

This is twice the coordinate coefficient minus the value at one for the inverse profile. Only this numerical reconstruction is claimed. By integrating the inverse as the length of $0\le y\le u$ with $H(y)\le sH(u)$ and expanding the spherical density, the expectation multiplied by $d$ is

$$
 2d(d-1)u\sum_{j=0}^{d-2}\frac{(-1)^j\binom{d-2}j}{3+2j}
 \left(1-\int_0^1 [H(ut)/H(u)]^{3+2j}dt\right).
$$

To integrate power $p$, convolve the nonnegative integer coefficient list $p$ times. Divide coefficient $i$ by $2i+p+1$ with downward rounding and allow one unit per coefficient. If the scaled value at 1 lies between $D$ and $D+e$, the missing integral is at most $(D+e)^p-D^p$ by coefficientwise positivity. Divide with the opposite endpoint for each bound.

Monotonicity of $h$ encloses the value at any root in the certified bracket.

For the order-two comparison use $\arcsin\sqrt q=(1+2q)\sqrt{q(1-q)}$. The left minus right has derivative $q(4q-2)/\sqrt{q(1-q)}$ on $(1/2,1)$, positive there. Evaluate $\pi/2-\arctan\sqrt{(1-q)/q}$ by 64 alternating terms plus the next term. For a direct upper bound following Bene and Vértesi §5.1, take a uniform complex pole $w$, $z=\langle u,w\rangle$, $a=\sqrt q|z|$, $b=\sqrt{1-a^2}$, $H_\pm=(a\pm b)/\sqrt2$.

Assign $\operatorname{phase}(z)(H_+\pm iH_-)$ on opposite sides and randomly swap. Both have unit modulus. Averaging the swap leaves two cross terms between $\sqrt q z$ and $\operatorname{phase}(z)b$. By averaging rotations fixing the other vector, each cross term contributes $E(ab)\langle u,v\rangle$. Integrating at uniform $|z|^2$ by $\sqrt q|z|=\sin t$ gives

$$
 2E(ab)=\frac{\arcsin\sqrt q-(1-2q)\sqrt{q(1-q)}}{2q}=2\sqrt{q(1-q)}.
$$

Thus the reciprocal bounds every matrix from above by averaging the phase score.

For Fishburn–Reeds use the 20 rows $e_i\pm e_j$ for $i>j$ of a matrix $V$ in dimension five. The game $3VV^\top-4I$ scores 400 on $V/\sqrt2$ since $V^\top V=8I$. Given the first signs $s$, the second optimum is $\sum_i|3(VV^\top s)_i-4s_i|$. The verifier traverses all $2^{20}$ inputs, evaluating the sum only when $V^\top s$ is nonnegative and decreasing.

Signed coordinate permutations carry the 20 row lines to themselves up to signs, preserving the objective and allowing each vector to be put in this chamber. The maximum is 280. The critical real cubic comparison is the quotient in Part E at $s=\delta=0$ before the grid, namely $3(d+1)(3d+7)/(4d(d+2)(2d+3)\mu_d^2)$.

## C. Continuous complex certificates

### C1. The invariant subspaces and the two independent responses

Write $V_{p,q}$ for the span of monomials of holomorphic and antiholomorphic degrees $(p-j,q-j)$ for $0\le j\le\min(p,q)$. Work in probability $L^2$ on the sphere or on a standard complex Gaussian space. Negative indices mean the zero space. Define

$$
 \mathcal H_{p,q}=V_{p,q}\ominus V_{p-1,q-1},\qquad
 Q_\ell=\operatorname{proj}_{\mathcal H_{\ell+1,\ell}}.
$$

Unitary coordinate changes preserve both spaces and the measure, hence commute with these projections. Different charges $p-q$ are orthogonal by simultaneous scalar rotation. Within a charge the spaces are orthogonal by nesting. Each $Q_\ell$ has charge one, so rotation by $\theta$ on its range acts as $e^{i\theta}$. In particular $Q_0=P$.

We never restrict the input functions to polynomial, equivariant or finitely many phase values.

The certificate defines

$$
 T=(1+\lambda)P-\sum_{\ell=1}^{K}a_\ell Q_\ell-\lambda I.
$$

The integers in each row of the verifier's complex parameter table divided by $10^{13}$ give $(\lambda,a_1,\ldots,a_K)$ in that order. They are checked against the corresponding file. This operator fixes the coordinate functions, so the sphere vector field has score one. In Gaussian space use §A, since these operators have uniformly bounded norms by orthogonality.

Align $Ph$ with the first coordinate, with arbitrary pole for zero. Put $x=|z_1|^2$ and choose a positive radial step function $w(x)>\lambda$. For $h$ we can replace $P$ by the projection onto $z_1$ without changing its score. For $k$ we keep the entire negative linear term. We will prove

$$
 B(h,h)\le E w|h|^2,\qquad -B(k,k)\le E w|k|^2.
$$

It follows from §A that the full continuous $S^1$ optimum is at most $Ew$. The proof even works on the larger pointwise domain $|h|^2+|k|^2\le1$ after the pole alignment. No phase mesh appears anywhere in this bound.

To separate variables write the first coordinate as $\sqrt x e^{i\phi}$. In the sphere case the rest is $\sqrt{1-x}\,u$ with $u$ uniform on the lower sphere. In the Gaussian case take $u$ to be the remaining independent Gaussian vector. The angle and $u$ are independent of each other and $x$ by invariance. The law $d\nu(x)$ is $(d-1)(1-x)^{d-2}dx$ or $e^{-x}dx$ by §B1.

For a unit vector $Y$ in the transverse $\mathcal H_{i,j}$ and charge-one total degree define

$$
 b=|1-i+j|,\quad m=\max(i-1,j),\quad
 E_{ij}=e^{i(1-i+j)\phi}Y(u),\quad
 R_{ij}=x^{b/2}\begin{cases}(1-x)^{(i+j)/2}&\text{sphere},\\1&\text{Gaussian}.\end{cases}
$$

In $V_{\ell+1,\ell}$ the part in this sector consists exactly of $E_{ij}R_{ij}$ times polynomials of degree at most $\ell-m$, empty if negative. To see this, split each monomial into first and transverse coordinates and decompose its transverse polynomial by the nested spaces. In the spherical setting any extra matched transverse degrees give powers of $1-x$.

The first coordinate gives the required angular frequency and any extra pairs give powers of $x$. The least holomorphic and antiholomorphic degrees required are $i+(1-i+j)_+=m+1$ and $j+(i-j-1)_+=m$. Conversely a transverse spherical element can be made homogeneous by inserting powers of the transverse squared norm, which is one on its unit sphere.

Multiplying this lift by the least angular monomial and any admissible power of $x$ realizes the sector. In the Gaussian setting lower transverse terms are already allowed, and the same first-coordinate construction works without a lift. Orthogonality of transverse elements and angular frequencies persists under any radial weight.

For transverse complex dimension one on the sphere, $\mathcal H_{i,j}=0$ if $ij>0$ since $u\bar u=1$. These are the only omissions needed. Testing an empty sector in any other case is harmless.

Consequently $Q_\ell$ in one such sector has one basis function $E_{ij}R_{ij}p_{\ell-m}(x)$ per transverse basis vector. The polynomials are the orthogonal sequence for $R_{ij}^2d\nu$. In code they are

$$
 p_s(x)=\sum_{h=0}^s(-1)^{s-h}\binom{s+A}h\binom{s+b}{s-h}x^h(1-x)^{s-h},
 \qquad A=d-2+i+j,
$$

or, in Gaussian space, $\sum_{h=0}^s(-1)^h\binom{s+b}{s-h}x^h/h!$. These are shifted Jacobi and generalized Laguerre polynomials. The verifier checks every needed inner product directly, using $\int_0^1 x^r dx=1/(r+1)$ and $\int_0^\infty x^r e^{-x}dx=r!$ by parts. Positive norms and orthogonality with the previous polynomials prove the asserted basis property by dimension.

No completeness theorem for infinitely many polynomials is needed.

### C2. A finite matrix test for each sign

Let $u_\ell=E_{ij}R_{ij}p_{\ell-m}$, $n_\ell=\|u_\ell\|_2^2$. For sign $\sigma=+1$ use $D=w+\lambda$ and the coefficients $t_0=1+\lambda$ in sector $(0,0)$ only, zero in other sectors, and $t_\ell=-a_\ell$ for $\ell>0$. For sign $-1$ use $D=w-\lambda$, $t_0=-(1+\lambda)$ everywhere that level zero occurs and $t_\ell=a_\ell$ otherwise. Ignore levels below $m$. The required test on arbitrary inputs $f$ is

$$
 \sum_{\ell=m}^K t_\ell |\langle f,u_\ell\rangle|^2/n_\ell \le E D |f|^2.
$$

For a given vector of moments $v$, the least possible weighted squared norm is $v^*G^{-1}v$, with

$$
 G_{\ell r}=\int R_{ij}^2 p_{\ell-m}p_{r-m}\,D^{-1}d\nu.
$$

Indeed project $\sqrt D f$ onto the span of $u_\ell/\sqrt D$. Solving the Gram system gives that squared norm, and any perpendicular component adds a nonnegative term. The Gram matrices are real positive definite by independence. The projection spaces used for different angular or transverse basis vectors are mutually orthogonal, so the costs sum to at most the full norm by Pythagoras.

The verifier forms a rational symmetric $H\succeq G$. Inversion reverses the order, as follows by conjugating by $G^{-1/2}$ and diagonalizing. The two checks

$$
 H\succ0,\qquad H-H\,\mathrm{diag}(t_\ell/n_\ell)\,H\succ0
$$

therefore suffice by congruence. The stored pivots are floors in units $10^{-32}$ after exact elimination. All are strictly positive. The sign of each $t_\ell$ is retained throughout. In particular the order-two data include both signs. The finite orders have 14, 56, 56, 56 and 56 sectors respectively. The main Gaussian test covers 132 sectors. Each has both signs checked.

### C3. Radial integration with rigorous tails

There are $N=2048$ equally spaced cuts in radius up to 1 for the sphere cases, $N=16384$ for the main Gaussian case and $1024$ for each Gaussian probe. For the Gaussian case the finite cuts are at $9i/N$, $i=0,\ldots,N-1$, and **the last shell extends to infinity**. Weight integers divide by $10^{13}$. The start of a shell in $x$ is the square of its radial cut.

For $j\le2K+1$ let $T_j(x)=\int_x^{\rm end}t^j d\nu(t)$. The recurrences are

$$
\begin{aligned}
 T_0&=(1-x)^{d-1},&
 (j+d-1)T_j&=jT_{j-1}+(d-1)x^j(1-x)^{d-1},\\
 T_0&=e^{-x},&
 T_j&=jT_{j-1}+x^j e^{-x}.
\end{aligned}
$$

They follow by integrating the derivative of $t^j(1-t)^{d-1}$ or $t^j e^{-t}$. Both vanish at the far endpoint. The degree limit follows from $b+i+j=2m+1$. The Gaussian moments need no larger order.

For $0\le x\le81$, evaluate $e^{-x/128}$ by terms 0 through 96 at scale $10^{135}$. Flooring positive term magnitudes recursively loses at most $k$ units at step $k$ since $x/(128k)<1$. The omitted alternating tail is less than one unit since $97!>10^{135}$. The sum error is below 5000 units. Square seven times rounding the lower and upper sides outwards. The recurrence then uses floors and ceilings separately.

This also supplies the exponentials for Part B and Part D.

Tail pairs are rounded out at scale $10^{70}$. For intervals $[a,b]$ and $[c,e]$ at consecutive boundaries use $[\max(0,a-e),b-c]$. Sum the constant shell weights times the mass enclosures to obtain the two integers in the cost field, with denominator $10^{83}$. Their upper endpoint $U$ certifies $Ew\le U$. For the two sets of inverse-weight moments divide by $w\pm\lambda$ with directed rounding on every shell.

For a polynomial $\sum c_jx^j$ integrate against the lower moments as a nominal value and allow the sum of absolute coefficients times interval widths. Let $A$ be the nominal symmetric matrix and $\Delta$ these entrywise errors. Take $H=A+\operatorname{diag}(\Delta\mathbf 1)$. For a complex vector $v$ the bound $2|v_i v_j|\le|v_i|^2+|v_j|^2$ proves $H\succeq G$.

### Search results

A CPU search used trial step weights, cutting planes from violated eigenvectors and constrained optimization over spline coefficients. Candidate generation used numerical linear algebra. The exported rational tables are the only inputs to the proof. The rows below are separately checked, so the observed improvements do not rely on a floating-point comparison. Search parameters were reoptimized at each degree.

No degree optimum is inferred.

| Largest Gaussian total degree | Shift $\lambda$ | Strict certified quotient | File |
|---:|---:|---:|---|
| 3 | 0.0650000000000 | 1.355244405294961 | cert_probes.json.gz |
| 5 | 0.0516543296507 | 1.355778759570374 | cert_probes.json.gz |
| 9 | 0.0279239305754 | 1.355828703985966 | cert_probes.json.gz |
| 21 | 0.0113504553489 | 1.355846325973233 | cert_complex_gaussian.json.gz |

All finite complex games use $K=6$, total degree 13. All shifts, multipliers, weights and polynomial checks are included in the files. The order-two row is signed. A scalar upper bound for the continuous game is obtained by rounding each indicated $U$ upwards.

| Order | Upper bound on $U$ | Shift $\lambda$ |
|---:|---:|---:|
| 2 | 0.850742378638754 | 0.0179249421443 |
| 3 | 0.820129261253772 | 0.0073473682482 |
| 4 | 0.798899687200327 | 0.0059315154397 |
| 5 | 0.786336219207551 | 0.0071109301483 |
| 6 | 0.778037488295379 | 0.0080924111580 |
| Gaussian 21 | 0.737546712222121 | 0.0113504553489 |

### C4. A dual obstruction in finite complex dimension

Define $L_d$ to be the supremum of $1/Ew$ certified by the two weighted quadratic inequalities of §C1, the first for every $h$ with $Ph$ along the pole and the second for every $k$. Allow arbitrary real signed harmonic multipliers with finitely many nonzero corrections, linear eigenvalue one and a constant scalar shift.

The test here even permits bounded spectral multipliers with infinitely many levels if these same inequalities hold. The following NEGATIVE_BARRIER concerns this method. It gives no upper bound for $K_G^{\mathbb C}(d)$.

| $d$ | Strict lower bound on $L_d$ | Certified upper bound | Bernstein leaves |
|---:|---:|---:|---:|
| 3 | 1.219319986792389 | 1.219320120 | 4 |
| 4 | 1.251721606631756 | 1.251721780 | 4 |
| 5 | 1.271720640068918 | 1.271720860 | 6 |
| 6 | 1.285285111635076 | 1.285285390 | 8 |

Each certified ceiling lies strictly below the transferred Heilman–Jones–Malavolta Theorem 7.1 lower bound at the same order (1.229010158722, 1.266782489288, 1.290830638180 and 1.307503140526 for $d=3,4,5,6$). Single-radial-weight multipliers cannot match Theorem 7.1 at orders 3 through 6 even with arbitrarily many harmonic levels, because the proved ceiling of the method already sits below the known lower bound.

For $d\ge3$ there is a transverse unit element of type $(2,1)$, obtained by normalizing $u_1^2\bar u_2$. Independent phase rotations prove its orthogonality to linear functions. Take $h$ in sector $(0,0)$ with **normalized** basis coefficients $1,v_1,\ldots,v_{56}$ and $k$ in sector $(2,1)$ with coefficients $v_1,\ldots,v_{56}$ starting at level 1. Here each $v_i$ is the stored barrier integer divided by $10^{24}$.

By orthogonality, $B(h,h)-B(k,k)=1$ for every such multiplier. Their combined conditional squared norm given $x$ is

$$
 F(x)=x Y(x)^2+(1-x)^3 X(x)^2,
$$

where $Y$ uses shifted Jacobi parameters $(d-2,1)$ and $X$ uses $(d+1,0)$, each polynomial divided by its corresponding norm. Hence $1\le E(wF)\le (\max F) Ew$. The step uses $w\ge0$ almost everywhere, which is automatic in $\mathcal L_d$: radial functions of $|z_1|$ are orthogonal to every charge-one level, so the two weighted inequalities force $w\ge|\lambda|$ almost everywhere.

This argument transfers the matching-coefficient idea of Guo, Fang and Lu to finite Jacobi sectors. These test functions need not obey the pointwise phase constraint, which is precisely why the obstruction is limited to quadratic domination. The transverse sector vanishes for $d=2$.

For parameters $(a,b)$ and degree $j$, the squared norm used is

$$
 \frac{(d-1)(j+a)!(j+b)!}{(2j+a+b+1)j!(j+a+b)!}.
$$

Indeed the binomial formula in §C1 equals $(-1)^j$ times the $j$th derivative of $x^{j+b}(1-x)^{j+a}$ divided by $j! x^b(1-x)^a$, by Leibniz. Integrating against the polynomial by parts $j$ times annihilates lower degrees, with all boundary terms zero. The leading coefficient is $\binom{2j+a+b}j$ by convolution. The residual beta integral is $(j+b)!(j+a)!/(2j+a+b+1)!$ by repeated integration by parts.

This proves the formula.

The verifier represents $Y,X$ in the homogeneous basis $x^i(1-x)^{n-i}$ at degrees 56 and 55. Degree elevation multiplies by powers of $x+(1-x)$. For each term the multiplier is approximated at scale $R=10^{120}$ with at most two integer units of error by square-root bracketing and flooring, since $|v_j|\le1$.

The sum of the absolute original polynomial coefficients times two bounds the resulting scaled pointwise error $e$. For the integer approximation with coefficient absolute sum $S$, allow $(2S+e)e$ units in the square at scale $R^2$. Add these two allowances. The degree-113 residual of the claimed cap minus $F$ is checked in Bernstein form after this subtraction.

This proves the ceilings on the entire interval, endpoints included.

### C5. Explicit rational finite complex games

Let $z=\langle x,y\rangle$ for sphere points. The projection onto level $\ell$ has kernel $z p_\ell(|z|^2)p_\ell(1)/n_\ell$ using sector $(0,0)$. At the first pole only the transverse constants survive evaluation because all positive transverse degrees have a factor $(1-|z|^2)^{(i+j)/2}$. The formula follows there from the orthogonal expansion and at every point by unitary invariance.

Sum the coefficients $1+\lambda,-a_1,\ldots,-a_K$ to form the polynomial kernel $J(z)=\sum c_j z|z|^{2j}$ of $T+\lambda I$. In particular $\sum c_j E|z_1|^{2j+2}=1+\lambda$ by its action on coordinates, checked separately. Set $H=\sum|c_j|$ and $L=\sum(2j+1)|c_j|$. They bound the kernel and its Lipschitz constant on the disk by telescoping product factors.

Use the real polar recursion of §E1 in $2d$ real coordinates, grouping successive coordinates into complex pairs. Here take **exact unrounded** $r,u$ at midpoints of $N=10^{40}$ equal cells at each level, uniform signs and weights proportional to the rational midpoint densities $f_j$. Write $X_i$ for the resulting rational unit vectors and $p_i$ for the normalized product probabilities. Both lists are identical.

The rational complex matrix is

$$
 M_{ij}=p_i p_j J(\langle X_j,X_i\rangle)-\lambda p_i\,1_{i=j}.
$$

This specifies each entry of a game of order $2(2N)^{2d-1}$ without allocating it. Use $X_i$ on both sides. The operator convention in §A explains the reversed arguments of $J$.

For independent polar variables the $L^1$ distance between the exact joint density and the normalized step density is at most $V=\sum_{j=2}^{2d}4j\,2^j/N$. Indeed $|f_j'|\le2j$ by the product rule and $\int f_j\ge2^{-j}$ by restricting to $[0,1/2]$. Normalizing costs at most twice the unnormalized error divided by the exact mass. Telescope the product.

Replacing the angles by their midpoints moves any inner product by at most $D=4(2d-1)/N$ since each polar derivative has norm at most two and the subsequent maps are contractions on the old vector. This gives an error

$$
 E=(2H+\lambda)V+LD
$$

for arbitrary phases lifted constantly to the polar cells. Here the two independent kernel inputs cost $2HV$ and the diagonal costs $\lambda V$. The real polar representation is one-to-one off a union of measure-zero boundaries, so all lifted strategies are allowed. The vector score loses at most $E+HD$ by the extra inner product. The certified quotient is exactly $(1-E-HD)/(U+E)$ in the grid field of each file.

The verifier requires $E<10^{-20}$. The size makes this an explicit existence construction of limited practical use.

For an independent asymmetric check, use first-coordinate monomials $(1,z,z|z|^2,z^2)$ with coefficients $(1+i,2-i,1+2i,-1+2i)$ and $(2-i,-1+3i,1-i,1+i)$ divided by 16. The triangle inequality puts both in the disk. The verifier integrates the kernel bilinearly and checks both real and imaginary polarizations against the spectral formula.

For the direct integral the two unmatched angular powers force $j+1$ and $j$ copies of the first coordinate in the two factors of a degree $2k+1$ kernel term. On the remaining coordinates the normalized angular moment is $1/\binom{d-2+k-j}{k-j}$ from the survival law, including value one for transverse dimension one. The remaining radial integrals are polynomial moments.

For the spectral calculation, the projection of $z|z|^2$ onto $z$ has coefficient $2/(d+1)$ and the residual has level 1. The constant and $z^2$ have different charges and see only the shift. This check detects polarity and conjugation errors independently of the main domination argument.

## D. A real degree-five Gaussian test

This section gives a self-contained weaker alternative to the global records, with a nonzero fifth-degree term and a short two-by-two matrix proof for the disagreement contribution. Use orthogonal projections $P_j$ onto real Gaussian polynomials of degree at most $j$ perpendicular to lower degrees. Orthogonal changes of coordinates preserve the nested spaces. Consider

$$
 T=P_1-aP_3-bP_5,\qquad a=89/200,\quad b=1/100000.
$$

The one-variable monic Hermite polynomials are $H_j=(-1)^j e^{s^2/2}(d/ds)^j e^{-s^2/2}$. Integrating by parts $j$ times gives orthogonality to lower degrees and squared norm $j!$. Products of these polynomials span the corresponding degree spaces by their leading monomials and are orthogonal by independence. Thus $H_1=s$, $H_2=s^2-1$, $H_3=s^3-3s$ and $H_5=s^5-10s^3+15s$ give the required axial tests.

With real signs use §A and choose the first coordinate $S$ so $P_1h=\mu(1-X)S$, $\mu=\sqrt{2/\pi}$. This is possible with $0\le X\le1$ since $E|S|=\mu$. The variables $h,k$ are ternary and $h^2+k^2=1$. Hence $E|S|k^2\le\mu X$ since $S h\le |S|h^2$.

### D1. A one-dimensional disagreement bound

For any ternary function $u$ of $S$ set $\beta=E|S|u^2$. We prove

$$
 \sum_{j=0}^3 (E[u H_j])^2/j!\le C\mu\beta,\qquad C=16/5 .
$$

Put $s=|S|$ with probability density $\mu e^{-s^2/2}$ on $s>0$, and write $e,o$ for the even and odd halves $(u(s)\pm u(-s))/2$. In this subsection expectation on the positive half-line uses that density. For $As+B(s^3-3s)$ use Cauchy–Schwarz with weight $s$. The inverse-weight integral of the squared polynomial is $\mu(A^2-2AB+5B^2)$ by substituting $t=s^2/2$.

The verifier checks it is at most $(4/3)\mu(A^2+6B^2)$ by a two-by-two positive semidefinite test. Taking the supremum over dual directions gives the odd contribution at most $(4/3)\mu E s o^2$.

Put $\eta=(4/3)/C$ and $J=e^2+(1-\eta)o^2$. For the even contribution test $F=A+B(s^2-1)$, with squared Gaussian norm $A^2+2B^2$. On $s\le4/3$ use $M=\max(|A-B|,|A+(2r-1)B|)$ with $r=8/9$. The near-interval mass $m=E[|e|1_{s\le4/3}]$ satisfies

$$
 m^2\le \frac{2\mu}{1-\eta^2/4}\ E[sJ1_{s\le4/3}].
$$

Indeed let $I_1,I_2$ indicate $|e|\ge1/2$ and $|e|=1$ within this interval. Then $|e|1_{s\le4/3}=(I_1+I_2)/2$ and $J1_{s\le4/3}\ge[(1-\eta/2)I_1+(1+\eta/2)I_2]/2$ by the ternary possibilities. Each $m_j=EI_j$ satisfies $E s I_j\ge m_j^2/(2\mu)$ by filling from zero with density at most $\mu$. Apply weighted Cauchy–Schwarz to $m_1+m_2$.

For $s>4/3$ use $e^2\le J$ and Cauchy–Schwarz with weight $s$. The inverse-weight squared polynomial integral divided by $\mu$ is

$$
 U(A-B)^2+e^{-r}(2AB+2rB^2),\qquad U=\int_r^\infty \frac{e^{-t}}{2t}\,dt.
$$

Bound $U$ by taking the left endpoint of $1/(2t)$ on 512 intervals of width $1/64$ and on the remaining tail, integrating the exponential with outward enclosures. This gives $U\le27/200$. Combining the two interval estimates by Cauchy–Schwarz gives $(E eF)^2$ at most $\mu E sJ$ times

$$
 \frac{2M^2}{1-\eta^2/4}+\frac{27}{200}(A-B)^2+e^{-r}(2AB+2rB^2).
$$

The four matrices checked in the real Gaussian routine correspond to both choices of $M^2$ and both enclosing endpoints for the exponential, since the mixed term may have either sign. Each bounds this quadratic by $C(A^2+2B^2)$. Taking the supremum gives the even term at most $C\mu E sJ$. Adding the odd estimate proves the claim.

For fixed transverse Gaussian coordinates apply this inequality to $u=k$. By the product basis, $\|P_3 k\|^2$ is the sum over $j=0,\ldots,3$ of the squared norms of the transverse projections of $E_S[k H_j]/\sqrt{j!}$ onto degree $3-j$. Dropping the projections only increases the result. Thus $\|P_3 k\|^2\le C\mu^2X$.

### D2. Keeping the fifth-degree term

Write $D=1-a/6$ and $g=10^{-7}$. In units $\mu^2$, the linear and cubic contribution to the score is bounded above by

$$
 F_1(X)=(1-X)^2+aCX-\frac a6(1-3X)_+^2,\qquad
 F_2(X)=(1-a)(1-X)^2+a\pi/2.
$$

For $F_1$, $E[H_3(S)\operatorname{sign}(S)]=-\mu$ and $E|S|(1-\operatorname{sign}(S)h)=\mu X$. Since $s^2-3\ge-3$, $E H_3 h\le-\mu+3\mu X$. Use this axial component, §D1 and discard $-\|P_1k\|^2$. For $F_2$ use $\|P_3 k\|^2\le1-\|h\|^2\le1-\mu^2(1-X)^2$.

On $1/2000\le X\le19/50$ check $F_1+b\pi/2\le D-g$, splitting at $1/3$. Above $19/50$ check the same with $F_2$. The term $b\pi/2$ covers the fifth level by $\|P_5 k\|\le1$. All are exact quadratic tests. On $0\le X\le1/2000$ check $F_1\le D$. Here

$$
 E H_5 h/\mu\ge 3-15X-56e^{-5}.
$$

Indeed the sign moment divided by $\mu$ is $8-20+15=3$. Charge 15 times the first moment deficit and bound the excess by $2\int_5^\infty (4t^2-20t)e^{-t}dt=56e^{-5}$ from $t=s^2/2$. The disagreement probability is at most $\mu\sqrt{2X}$ since its first absolute moment is at most $\mu X$ and the absolute-coordinate density is at most $\mu$. Thus $\|P_5 k\|^2/\mu^2\le\sqrt{\pi X}$. The verifier checks

$$
 b\left(\frac{(3-15/2000-56e^{-5})^2}{120}-\sqrt{\pi/2000}\right)\ge g
$$

with a positive lower bound before squaring. This proves the score bound $\mu^2(D-g)$ and hence $K_G^{\mathbb R}\ge\pi/(2(D-g))$ by §A. The fifth-degree term provides a strict improvement in this proof over the same value of $a$ with $b=0$, where the aligned hemisphere signs attain $\mu^2D$ by the one-coordinate expansion.

## E. Real orders 9 and 10

The following sections adapt the prior finite-rank meridian proof, including its audited tail direction, to these two orders. The quantities in this part are local to the real sphere. In the two files the parameters outside the rows are in units of $10^{-9}$. The common partition has $x_0=0.19$, $z_0=0.16$, split $0.27$. The two rows in units of $10^{-3}$ are $(1740,200,900,180,43)$ and $(1640,30,900,300,90)$.

The second support bound is tightened from 0.100 in the order-8 calculation to 0.090.

## E1. Explicit finite games

Write $N=2048$ and $L=W=10^{14}$. An index is

$$
i=(\sigma_1,(i_2,\sigma_2),\ldots,(i_d,\sigma_d)),\qquad
0\le i_j<N,\quad \sigma_j\in\{-1,1\}.
$$

The two players have identical lists, with independently chosen responses. At level $j$ use $x\in[0,1]$ and set

$$
r(x)=\frac{1-x^2}{1+x^2},\qquad u(x)=\frac{2x}{1+x^2},\qquad
f_j(x)=\frac{r(x)^{j-2}}{1+x^2}.
$$

For $x=l/(2N)$, the stored entries are $r_l=\lfloor Lr(x)\rfloor$, $u_l=\lfloor Lu(x)\rfloor$ and $w_{jl}=\lfloor Wf_j(x)\rfloor$. The code regenerates them from integers. Start with $X_1=(\sigma_1)$ and at each level replace

$$
X_{j-1}\longmapsto X_j=(r_l X_{j-1},\;\sigma_j u_l L^{j-2}).
$$

For the vector strategy use $l=2i_j+1$. These are the explicit $U_i=V_i$. Since $r_l^2+u_l^2\le L^2$ at every node, induction proves the norm bound $R=L^{d-1}$ for every vector in both lists and for every fine node below.

For the matrix, expand $i$ into nodes $\lambda$ by independently taking $l=2i_j,2i_j+1,2i_j+2$ with integer factors $w_{jl},4w_{jl},w_{jl}$ respectively. Let $w_\lambda$ be their product and $X_\lambda$ the vector from the same recursion. For $c=c_1/c_0$ in lowest terms define

$$
M_{ij}=\sum_{\lambda\in i,\,\nu\in j} w_\lambda w_\nu
\big[c_0 R^4 (X_\lambda\cdot X_\nu)-c_1(X_\lambda\cdot X_\nu)^3\big].
$$

All entries are integers. Denote $T=\sum_\lambda w_\lambda$ over the full list, counting each occurrence at shared endpoints, and $D=c_0 R^6T^2$. Thus $M/D$ is the normalized product average of $t-ct^3$ on vectors divided by $R$, grouped by cells. The sign witness is exactly $a_i=b_i=\sigma_d$.

### Exact summation

The functions `entry` and `vector` give random access. At level $j$ the new dot product is $r_l r_{l'}$ times the old one plus $\sigma_j\sigma'_j u_l u_{l'}L^{2(j-2)}$. Expand its powers $h=0,1,2,3$ by the binomial theorem. A term using old power $p$ has the factor $\binom hp L^{2(j-2)(h-p)}$ and one copy on each side of the bin sum of $w r^p u^{h-p}$, with the Simpson multipliers included.

In the sum over signs, even $h-p$ contributes a factor four and odd $h-p$ vanishes. For the final-sign witness these roles reverse at the last level.

For the numerator, multiply the expansion by the coarse dot product. Its first term uses the old numerator and two extra midpoint $r$ factors. Its second uses the old unsigned sum, $L^{2(j-2)}$ and two signed midpoint $u$ factors. This proves the recursion in `contraction` directly from $M,U,V$. With $Q=\sum M_{ij}U_i\cdot V_j$, the stored bound is $Q/(R^2 B)$ for the integer $B$ below.

A second exact summation, `coordinate_check`, expands in Cartesian coordinates instead. In each linear sum paired with $U_a$, only the monomial $X_a$ survives the independent axis signs. In a cubic sum the surviving monomials are $X_a X_b^2$, with multiplicity three for $a\ne b$ and one for $a=b$. For the sign score only $a=d$ survives, with the coarse coordinate replaced by its sign.

The code squares the factored one-player moment sums and checks agreement on both full games.

The argument permits vectors in the unit ball by separate linearity in every vector, or by expressing each as a convex combination of unit vectors.

## E2. The dual inequality and transfer to this grid

Write $m_j(a)=\mathbb E[a(x)x^{\otimes j}]$ for first and third moments. Use either the sphere probability measure or the fine grid probability $w_\lambda/T$ with $x=X_\lambda/R$. A grid response is constant over the fine nodes belonging to each index. With $p=(a+b)/2$, $v=(a-b)/2$ and $\xi=1/100000$, use the cut functional

$$
\mathcal C=\|m_1(p)\|^2-c\|m_3(p)\|^2
 -(1-\xi)\|m_1(v)\|^2+c\|m_3(v)\|^2.
$$

On the grid the identity

$$
\mathcal C- a^\top M b/D
=\xi\|m_1(v)\|^2
$$

has, per coordinate of $(m_1(a),m_1(b))$, PSD matrix $\frac{\xi}{4}\begin{pmatrix}1&-1\\-1&1\end{pmatrix}$. The verifier checks its factorization, including the zero pivot. What follows certifies the single cut $\mathcal C\le U_*+E_{\rm grid}$ for every signing. Its multiplier is one. The two linear self terms and the cross term have nonnegative coefficients $\xi/4,\xi/4,1-\xi/2$ summing to one.

### Transfer error

A uniform direction in dimension $j$ is obtained from a uniform direction in dimension $j-1$ by the unrounded polar recursion, a uniform sign, and density proportional to $f_j$. This follows from $\theta=2\arctan x$, $r=\cos\theta$, $u=\sin\theta$ and surface element proportional to $r^{j-2}d\theta$. Lift arbitrary grid signs to constant responses on the corresponding polar cells.

At endpoints each neighboring cell uses its own value when applying quadrature.

Fix all but one polar coordinate in a pair of directions. The dot product has form $A+B r+C u$, where the fixed part comes from the outer coordinates. It has magnitude at most one. Also $B^2+C^2\le1$ by orthogonal projection, since the two changing directions span an orthogonal pair with both lengths at most one. Derivatives of positive order $k$ have magnitude at most $2k!$, using $r+iu=2/(1-ix)-1$.

The same derivative bound holds for $1/(1+x^2)=(1+r)/2$. These estimates also apply with other polar factors already rounded, by the norm bounds.

By multiplying the derivative bounds divided by the corresponding factorials (the Leibniz rule), for a product of $p$ such factors the fourth derivative is bounded by

$$
D_4(p)=24[z^4]\left(\frac{1+z}{1-z}\right)^p.
$$

Apply this with $p=j-1+h$ for the density times the $h$th power of the dot product, and $p=j-1$ for the density alone. The three-node rule integrates every cubic exactly. Taylor expansion at the midpoint bounds the difference of integral and rule by $D_4(p)/(720N^4)$ after summing all cells.

Indeed the average fourth powers of displacement in one cell for the integral and the rule are $1/(80N^4)$ and $1/(48N^4)$, and the Taylor divisor is 24.

Let $m_j^{\rm grid}=\sum_{i=0}^{N-1}(w_{j,2i}+4w_{j,2i+1}+w_{j,2i+2})/(6NW)$. Both the numerator and mass lose at most $1/W$ from weight rounding. For the normalized error divide the sum of both errors by $m_j^{\rm grid}$, since the continuous conditional average has magnitude at most one. Rounding the two coordinates changes a dot power by at most $2h/L$.

Telescope over the two input lists, one polar coordinate at a time. Thus

$$
E_h=2\sum_{j=2}^d\left[
\frac{(D_4(j-1+h)+D_4(j-1))/(720N^4)+2/W}{m_j^{\rm grid}}+\frac{2h}{L}\right],
\qquad E_{\rm grid}=E_1+cE_3.
$$

The same bound works for the self terms with two independently sampled arguments. Even if a cell occurs on both sides, the quadrature is applied separately in each integration variable. This is why the linear coefficients summing to one matter. Given the sphere inequality $\mathcal C\le U_*$ proved next, the integer certificate uses

$$
B=\left\lceil D(U_*+E_{\rm grid})\right\rceil .
$$

## E3. Sphere inequality

Throughout this part $n=d-1$, $e=1/n$, and $\mu=\mathbb E|x_d|$ for a uniform point on $S^{d-1}$. Use

$$
S=(n+6)/2-s,\qquad c=\frac{(n+2)(n+4)}{6S},
\qquad
L_c=\mu^2\left(1-\frac{(3d+1)c}{(d+1)^2}\right).
$$

In particular the identity vector field has continuous score $E(t^2-ct^4)=(1-3c/(d+2))/d$ by the coordinate moments below. Here $s>0$ increases $c$ beyond the critical cubic coefficient. We prove $G=S(L_c-\mathcal C)/\mu^2\ge -\delta$. In the code $U_*$ is the upper rational evaluation of $L_c+\mu^2\delta/S$, using `mu_bounds`. It follows from $\mu_1=1$, $\mu_2=2/\pi$ and $\mu_d=(d-2)\mu_{d-2}/(d-1)$.

The recurrence follows by integrating the polar density, using integration by parts for the normalization integral. The verifier encloses $\pi$ by the alternating arctangent series and $\pi=16\arctan(1/5)-4\arctan(1/239)$.

| $d$ | $c$ | $s$ | $\delta$ | $\varepsilon$ | Tail starts at $X$ |
|---:|---:|---:|---:|---:|---:|
| 9 | 20000/6921 | 0.079 | 0.0037168 | 0.38 | 0.56 |
| 10 | 178750/55689 | 0.0748 | 0.0035832 | 0.38 | 0.60 |

### Pole, deficits and projections

Only odd parts of $a,b$ affect the moments. Taking these parts preserves the range $[-1,1]$, and $|p|+|v|\le1$. Choose the last axis along $m_1(p)$, arbitrarily if zero. In the northern hemisphere write $x=(r w,u)$ with $r=\sqrt{1-u^2}$, $w\in S^{n-1}$. Expectation $E$ there uses uniform angular probability and $d\kappa=n\mu r^{n-2}du$ on $[0,1]$. For antipodally even quantities this is the full average. Put

$$
U=1-p,\quad X=E[uU]/\mu,\quad Z=nE[u^3U]/\mu,\quad
T=E[ur^2ww^\top U],\quad
\rho=n\|T-\operatorname{tr}(T)I/n\|_F/\mu .
$$

Then $|v|\le U$, $0\le eZ\le X\le1$, $\operatorname{tr}T=\mu(X-eZ)$ and $|m_1(p)|=\mu(1-X)$. The all-vertical component of $m_3(p)$ is $\mu(2/(n+2)-eZ)$. For the hemisphere sign $a=b=\operatorname{sign}u$, the nonzero third moments are the all-vertical one $2\mu/(n+2)$ and the permutations of $\mu/(n+2)$ with two equal horizontal indices and one vertical index. This gives $L_c$.

Use $\pi_j$ for orthogonal harmonic projections on an angular sphere. On $S^{m-1}$ the operators with kernels $1,t,t^2,t^3$, $t=x\cdot y$, are

$$
\pi_0,\quad \pi_1/m,\quad
\pi_0/m+2\pi_2/[m(m+2)],\quad
3\pi_1/[m(m+2)]+6\pi_3/[m(m+2)(m+4)].
$$

For completeness, integrating a product of $2k$ coordinates gives the sum over pairings of Kronecker deltas divided by $m(m+2)\cdots(m+2k-2)$. This follows by taking moments of a standard Gaussian and separating radius and direction. Gaussian integration by parts pairs one coordinate with each of the remaining coordinates of equal index.

Integration by parts in the radial density proportional to $r^{m-1}e^{-r^2/2}$ gives the successive even-moment ratios $m,m+2,\ldots$. Odd moments vanish. `projector_check` uses that pairing recursion to verify the four self-adjoint kernels multiply as pairwise orthogonal projections and recover the stated powers. Thus Bessel's inequality applies without assumptions on higher harmonic components.

### Tail

On five consecutive points of a regular decagon the alternating vector annihilates restrictions of linear and cubic harmonics, by geometric summation at frequencies $\pm1,\pm3$. For any five numbers in $[-1,1]$, their squared projection onto its orthogonal complement is at most $24/5$. Convexity reduces this to 32 sign cases, checked directly.

If $H=(\pi_1+\pi_3)f$ for $|f|\le1$, apply Cauchy–Schwarz to the five sampled values of $f,H$ and average over uniform rotations. This gives $\|H\|_2^2=\langle f,H\rangle\le\sqrt{24/25}\|H\|_2$.

Write $\alpha=(1-3c/(d+2))/d$, $\beta=6c/[d(d+2)(d+4)]$. Since $\alpha\ge\beta>0$ and $\alpha\ge\xi/d$, discard the nonpositive first-degree contribution of $v$ and third-degree contribution of $p$. By the parallelogram identity on the projections of $a,b$,

$$
\mathcal C\le (24/25)\beta+(\alpha-\beta)d\mu^2(1-X)^2.
$$

`check_tail` compares this decreasing expression at the listed endpoint (using $\mu_{\rm hi}^2$) to a rational lower enclosure (using $\mu_{\rm lo}^2$) of $L_c+\mu^2\delta/S$.

### A common inequality for the other ranges

Set $A=(1+4e)/3$, $B_0=(1+2e)(1+4e)$, $C=(1+3e)B_0/6$ and $V=S(1-\xi)$. Use $B_0$ here to distinguish a scalar from the integer local bound. For opposite horizontal directions let $v_\pm=v(\pm rw,u)$, $O=(v_+-v_-)/2$, $F=(v_++v_-)/2$, $J_0=\max(|O|,|F|)=(|v_+|+|v_-|)/2$. In particular $|O|+|F|\le1$. With angular average denoted by brackets, define

$$
t=\sqrt n\,u/r,\qquad g=(1+et^2)^{-n/2-2},\qquad
W_j(w)=\int_0^\infty t^j g(t)
\begin{cases}O,&j=0,2,\\ F,&j=1,3\end{cases}dt .
$$

The measure identities $g\,dt=\sqrt n\,r^{n+1}du$, $tg\,dt=ur^2d\kappa/\mu$ and $t^3g\,dt=nu^3d\kappa/\mu$ give the budgets

$$
Y=\int tg J_0\,dt,\quad \bar Y=\langle Y\rangle\le X-eZ,\qquad
\left\langle\int t^3gJ_0\,dt\right\rangle\le Z.
$$

For a symmetric matrix $K$ write $K[f,h]=K_{11}\|f\|_2^2+2K_{12}\langle fh\rangle+K_{22}\|h\|_2^2$. Define

$$
K=\operatorname{diag}((n+4)/2,B_0/2)-V(1,e)^\top(1,e),\quad
J=\operatorname{diag}(nB_0/2,B_0/6)-V(1,e)^\top(1,e).
$$

Then

$$
\begin{aligned}
G&\ge (2-2s)X+(4e+s)X^2+(A-B_0X)Z+CZ^2+B_0\rho^2/2-\mathcal W,\\
\mathcal W&=\|\pi_3 W_0\|^2+K[\pi_1W_0,\pi_1W_2]
 +(1+4e)\|\pi_2W_1\|^2+J[\pi_0W_1,\pi_0W_3].
\end{aligned} \tag{1}
$$

To verify (1), keep the all-vertical and three single-vertical blocks of $m_3(p)$ in the positive squared norm in $G$. Writing $m=1-X$ and $r_3=2/(n+2)-eZ$, this retains at least $r_3^2+3e(m-r_3)^2+3e^2\rho^2$ after division by $\mu^2$. The four blocks of $m_3(v)/\mu$ in increasing number of vertical indices are

$$
\sqrt n\langle w^{\otimes3}W_0\rangle,\quad
\langle w^{\otimes2}W_1\rangle,\quad
\langle wW_2\rangle/\sqrt n,\quad e\langle W_3\rangle.
$$

Their multiplicities are $1,3,3,1$. The first moment has components $\sqrt n\langle w(W_0+eW_2)\rangle$ and $\langle W_1+eW_3\rangle$ after the same normalization. Apply the angular projection identities above. `check_moments` checks the expansions as quadratic identities by evaluation on a unisolvent six-point set.

Two reusable bounds are

$$
|\langle W_3\rangle|\le Z,\qquad
\|\pi_1W_2\|^2\le Z(X-eZ+\sqrt{1-e}\,\rho). \tag{2}
$$

For the latter, take $b=E[u^2rwv]$ and a unit direction $a_0$. Weighted Cauchy–Schwarz gives $|a_0\cdot b|^2\le\mu e Z\,a_0^\top T a_0$. The traceless part of $a_0a_0^\top$ has Frobenius norm $\sqrt{1-e}$. Apply the trace bound to $T$ and use $\|\pi_1W_2\|^2=n^2|b|^2/\mu^2$.

Whenever $\mathcal W$ is bounded by a main term plus $\lambda\|\pi_1W_2\|^2+\tau Z^2$ with nonnegative multipliers, (2) and completing the $\rho$ square replace $B_0$ in the mixed term by $B_0+\lambda$ and $C$ by

$$
C'=C+e\lambda-\tau-(1-e)\lambda^2/(2B_0). \tag{3}
$$

## E4. Controlling small deficits

This section covers $0\le X\le0.19$, $0\le Z\le0.16$.

### A bound on two opposite meridians

Use $I(f)=\int_0^1 ur^n f\,du$ and $J_1(f)=\int_0^1r^{n+1}f\,du$. For $0\le f\le1$, set $a_0=(n+4)/3$, $b_0=1/(n+2)$. Then

$$
J_1(f)\le \psi(I(f)),\qquad \psi(q)=\sqrt{2q-a_0q^2},\quad 0\le q\le b_0.
$$

Indeed, at fixed $I$, an initial interval maximizes $J_1$ since the weight ratio $r/u$ decreases. On an interval ending at $u$, $I=(1-r^{n+2})/(n+2)$. The derivative of $2I-a_0I^2-J_1^2$ is $2r^{n+1}\chi$ with $\chi=u(1-a_0 I)/r-J_1$. Writing the derivative in $u$ in terms of $r$,

$$
r^3\chi'=1-\frac{a_0}{n+2}-\frac{a_0(n+1)}{n+2}r^{n+2}+(a_0-1)r^{n+4}.
$$

It vanishes at $r=1$ and has derivative $-a_0(n+1)r^{n+1}(1-r^2)$ in $r$. Thus $\chi'\ge0$ in $u$ and $\chi(0)=0$, proving the bound.

Let $q_1=I(v_+^++v_-^+)$ and $q_2=I(v_+^-+v_-^-)$, where superscripts denote positive and negative parts. Write $j=(q_1+q_2)/2$, $l=(q_1-q_2)/2$. Then $Y=nj$, $W_1=nl$, and $W_0=\sqrt n\, J_1(O)$. Since $|z-z'|\le\min(z+z',2-z-z')$ for $z,z'\in[0,1]$ and $\psi$ increases,

$$
2|J_1(O)|\le\sum_{i=1}^2\psi(\min(q_i,2b_0-q_i)).
$$

We claim

$$
W_0^2+(1+4e)W_1^2\le 2Y-\varepsilon Y^2. \tag{4}
$$

If $q_1>b_0$, reflecting it to $2b_0-q_1$ leaves the upper bound on $|J_1(O)|$ unchanged. The expression $3a_0l^2+\varepsilon n j^2-2j$ increases by $(q_1-b_0)[2-3a_0(b_0-q_2)-\varepsilon n(b_0+q_2)]$, nonnegative by the two endpoint checks in `pole_cut`. The same holds with indices exchanged. At most one needs reflection since $j\le b_0$.

Now suppose both $q_i\le b_0$ and $j>0$, and put $z=|l|/j$. Squaring the last estimate and using $\sqrt{(2-a_0q_1)(2-a_0q_2)}\le2-a_0j$ yields

$$
J_1(O)^2\le 2j-a_0j^2-\tfrac12a_0l^2-j(1-\sqrt{1-z^2})(1-a_0j/2).
$$

Since $j(1+z)\le b_0$, it suffices for (4) that

$$
a_0-\varepsilon n-\tfrac52 a_0 z^2+
\big[(n+2)(1+z)-a_0/2\big]\,(1-\sqrt{1-z^2})\ge0.
$$

The verifier checks the sign before squaring, then the polynomial inequality on $[0,1]$. The case $j=0$ is immediate. A second useful consequence, by $1-\sqrt{1-z^2}\ge z^2/2+z^4/8$, is

$$
W_0^2\le Y\left[2-AY-(1/2+AY/4)z^2-(1-AY/2)z^4/8\right] \tag{5}
$$

for the unreflected range $q_i\le b_0$.

### The small-deficit polynomial

Choose the least $\lambda,\tau$ making $\operatorname{diag}(1,\lambda)-K$ and $\operatorname{diag}(1+4e,\tau)-J$ PSD by the one-step Schur complements. The verifier checks both by exact LDL. Orthogonality, (4) and Jensen bound the main term of $\mathcal W$ by $2\bar Y-\varepsilon\bar Y^2$. Put $D_0=X-eZ$ and $j_0=D_0-\bar Y\ge0$. For $a=\varepsilon$ the resulting lower bound is

$$
\begin{aligned}
G&\ge P_a(X,Z)+[2-a(D_0+\bar Y)]j_0,\\
P_a(X,Z)&=(4e+s)X^2-2sX+a(X-eZ)^2
 +Z[A+2e-(B_0+\lambda)X+C'Z]. \tag{6}
\end{aligned}
$$

`local` checks $C'\le0$ and concavity of $P_a$ in $Z$.

For $0.1\le X\le0.19$ it suffices to test $P_\varepsilon+\delta$ at $Z=0.16$ and $Z=X^2/(1+2eX)$. Dropping the $j_0$ term in (6) uses $2-\varepsilon(D_0+\bar Y)\ge0$, which holds trivially since $\varepsilon=0.38$ and $D_0+\bar Y\le0.38$. To see why the second endpoint works, the measure $u|v|d\kappa/\mu$ averaged over $w$ and pushed forward by $u^2$ has density at most $n/2$.

Its mass dominates $\bar Y$, so filling from zero gives $Z\ge\bar Y^2$. Below that second endpoint $\sqrt Z\le X-eZ$. Substitute $\sqrt Z$ for $\bar Y$ in the increasing function $2\bar Y-\varepsilon\bar Y^2$. The resulting lower bound decreases up to the endpoint since its derivative is at most $A+2e+\varepsilon-1/\sqrt Z\le0$. At the endpoint using $X-eZ$ only weakens the bound.

Concavity covers the remaining interval.

### A sharper estimate for $X\le0.1$

In this region (6) holds with $a=A$. First, for $Y\le Y_c=2/(11A)$ there is no reflection since $2Y_c\le n/(n+2)$. In (5), $1/2+AY/4\ge3AY$, which absorbs $(1+4e)W_1^2$. For $Y>Y_c$ use (4) and

$$
\varepsilon Y^2\ge A(2\bar Y Y-\bar Y^2).
$$

This follows from $\bar Y\le0.1$ and the check $\varepsilon\ge A(2r_0-r_0^2)$ at $r_0=0.1/Y_c\le1$. Averaging the tangent in both regions proves the claimed replacement.

Set $\phi(x)=x^2+(1-2e)x^3/3$. We have $Z\ge\phi(X-j_0)$. Indeed, for the measure just used let its mass be $m$ and its first moment times $n$ be $Z_v$. Its density at $z=u^2$ is at most $(n/2)(1-z)^{(n-2)/2}$. Filling this density from zero minimizes the moment. The derivative of the minimum $Z_v$ in the mass is $n[1-(1-m)^{2/n}]\ge2m+(1-2e)m^2$, by Taylor expansion with nonnegative remainder.

Thus $Z_v\ge\phi(m)$ and $m=\bar Y+eZ_v$. Increasing $Z_v$ to $Z$ preserves the inequality because $e\phi'(1)\le1$ and $\bar Y+eZ=X-j_0\le1$.

If $Z<\phi(X)$, then $\phi(X)-Z\le\phi'(X)j_0$. Since $\partial_Z P_A\le A+2e$ on the region, the retained term in (6) covers the difference by $2-2A/10\ge(A+2e)\phi'(1/10)$. It now suffices to check $P_A+\delta$ at $\phi(X)$ and $0.16$. Both are univariate polynomial tests.

## E5. Intermediate range by a two-variable dual

This covers $X\le0.19$ with $Z\ge0.16$ and all $X$ between $0.19$ and the tail threshold. In `dual.rows`, entries are $1000$ times $(P,H-e,k,\theta,h_*)$. The first row applies up to $X=0.27$ and the second from there to the tail.

### Even and odd components

With measure $tg(1+et^2)dt$, the Gram matrix of $1/(1+et^2)$ and $t^2/(1+et^2)$ is

$$
G_e=\begin{pmatrix}1/(1+4e)&2/B_0\\ 2/B_0&8/B_0\end{pmatrix}.
$$

Substitute $1/(1+et^2)$ in the three integrals, or start with the first entry and use the ratios $2n/(n+2)$ and $4$. By Bessel's inequality and $G_e^{-1}-J\succeq0$, the constant angular component costs at most the integral of the squared angular mean of $F$ against this measure. For the second-degree component, use Cauchy–Schwarz with $(1+4e)(G_e)_{11}=1$.

By orthogonality the two even terms in $\mathcal W$ together are bounded by

$$
\left\langle \int tg(1+et^2)F^2\,dt\right\rangle .
$$

For the odd part the verifier chooses $\lambda\ge0$ by the Schur complement so that

$$
\begin{pmatrix}1+k\theta^2&-k\theta\\-k\theta&k+\lambda\end{pmatrix}-K\succeq0.
$$

Orthogonality gives the main odd term $\langle W_0^2+k(W_2-\theta W_0)^2\rangle$, with residual $\lambda\|\pi_1W_2\|^2$. Use (3) with $\tau=0$.

### Meridian support certificate

For every meridian it suffices to prove

$$
W_0^2+k(W_2-\theta W_0)^2+
\int g\,[D_t F^2-C_tJ_0]dt\le h_*,
\qquad D_t=t(1+et^2),\quad C_t=t(P+Ht^2). \tag{7}
$$

By the two budgets, this bounds the combined main terms by $h_*+P(X-eZ)+HZ$.

Reverse the sign of $O$ if needed and put $y=W_0/\sqrt n\ge0$, $z=k(W_2-\theta W_0)/\sqrt n$. Then $y\le1$ and $|z|\le2$ since $\int g\,dt\le\sqrt n$, $\int t^2g\,dt=\frac{n}{n+1}\int g\,dt$ by integration by parts, and $k,\theta\in[0,1]$. For a rectangle with center $(y_0,z_0)$ and half-widths $a_y,a_z$, put

$$
L_t=2\sqrt n\,[y_0+z_0(t^2-\theta)].
$$

Expanding both squares at the center upper bounds the left side of (7) by

$$
\int g\max\left(0, |L_t|-C_t, (|L_t|-C_t)/2+D_t/4\right)dt
 + n(a_y^2+a_z^2/k-y_0^2-z_0^2/k). \tag{8}
$$

Indeed, after linearization maximize $L_t O+D_t F^2-C_t\max(|O|,|F|)$ subject to $|O|+|F|\le1$. On either triangle cut by $|O|=|F|$ in the first quadrant of absolute values the objective with the better sign is convex. The vertices are $(0,0),(1,0),(0,1),(1/2,1/2)$. The third value $D_t-C_t$ is nonpositive. This gives a pointwise valid cut, even for fractional responses.

### Certifying the integral in (8)

Return to $r=(1-x^2)/(1+x^2)$, $u=2x/(1+x^2)$ on $[0,1]$ with $t=\sqrt n\,u/r$. Including the Jacobian, the integrand is the maximum of zero and the four functions

$$
\frac{2n r^{n-1}}{1+x^2}\left\{V_\pm,\quad V_\pm/2+u(r^2+u^2)/4\right\},
\quad
V_\pm=\pm 2r[y_0r^2+z_0(nu^2-\theta r^2)]-u(Pr^2+nHu^2).
$$

All samples are rational. Each smooth function is a sum of products of $m=n+3$ bounded factors with first and second derivatives bounded by 2 and 6 respectively. The latter follows directly from the angle $2\arctan x$, whose first two derivatives have absolute values at most 2. Thus an absolute second-derivative bound is

$$
M_2=2n(4m^2+2m)(2|y_0-z_0\theta|+2n|z_0|+P+nH+1).
$$

On each mesh interval, bound **each** function by linear interpolation between its endpoints plus $M_2(x-l)(r'-x)/2$ for interval $[l,r']$. The interpolant of endpoint maxima dominates every one of these interpolants. This also controls switches of the maximizing vertex. The integrated allowance is $M_2/(12\cdot1536^2)$ for the uniform mesh.

Four precomputed coefficients are floored at scale $10^{10}$, with extra allowance $5/10^{10}$ using $|y_0|+|z_0|\le3$. The code evaluates the scaled maximum by integers and adds the two allowances exactly.

The two prefix codes in each certificate recursively cover $[0,1]\times[-2,2]$ by bisecting the longer side. A one requires both children. A zero requires (8) to be at most $h_*$. The complete covers contain 36 + 34 leaves for order 9 and 47 + 40 leaves for order 10. A missing or trailing node fails verification.

### Closing the estimate

It remains to verify nonnegativity of

$$
(4e+s)X^2+(2-2s-P)X+\delta-h_*+
[A+Pe-H-(B_0+\lambda)X]Z+C'Z^2.
$$

Here $C'>0$. Minimize in $Z$ over $[0.16,\infty)$ for the first part $X\le0.19$, and over $[0,\infty)$ for the rest. The minimizing point is the larger of the left endpoint and an affine function of $X$. `middle_quad` splits at their crossing and checks both univariate quadratics. This completes the coverage and the proof of the sphere bound used in §E2.

## F. Replay and audit

All files needed for verification are in this directory. Python 3.10 or later suffices. The verifier imports only gzip, json, Fraction and isqrt. No network, solver or numerical package is used in replay. The proof data are lists and objects with integer leaves. Duplicate keys, nonintegral literals, booleans and nonfinite values are rejected. A fraction pair records the numerator and positive denominator.

No file hash is used in a mathematical acceptance test.

```bash
sha256sum -c SHA256SUMS
python3 -I -B verify_complex_grothendieck.py
python3 -I -O -B verify_complex_grothendieck.py
python3 -I -B -W error verify_complex_grothendieck.py
python3 -I -B -W error audit_mutations.py
```

The optional [parity script](run_parity.sh) repeats the three primary runs, checks empty stderr and compares the files. It accepts an optional output directory argument (`sh run_parity.sh OUT_DIR`), so it also runs from a read-only copy of the study. All three exited successfully with empty stderr and byte-identical stdout.

[Plain](r4_plain.txt), [optimized](r4_optimized.txt) and [warnings](r4_warnings.txt) each have SHA-256

```text
a1622132e686243c7b1c4ea063327b762aab7ca010f84ef309e34eee5d8bf9ad
```

### Certificate map

| Files | Contents and exact reported value |
|---|---|
| [Benchmarks](cert_benchmarks.json.gz) | Brackets from §B. Both integer endpoints divide by the recorded scale. |
| Complex [2](cert_complex_2.json.gz), [3](cert_complex_3.json.gz), [4](cert_complex_4.json.gz), [5](cert_complex_5.json.gz), [6](cert_complex_6.json.gz) | The top-level `ratio` equals `grid.ratio`. Each file contains the full shell table, sign-dependent moments and pivots, multipliers, zonal coefficients and finite error budget. The barrier list for orders 3–6 supplies the matched Jacobi coefficients. |
| [Complex Gaussian](cert_complex_gaussian.json.gz) and [three probes](cert_probes.json.gz) | The main `ratio` and each probe row's `ratio` are $10^{83}$ divided by the upper cost integer. |
| [Real Gaussian](cert_real_gaussian.json.gz) | The `ratio` uses the lower enclosure for $\pi$ in §D2. The two-by-two pivots, tail bound and all parameters are recomputed. |
| Real [9](cert_real_9.json.gz), [10](cert_real_10.json.gz) | The exact integers are in `result`, including `ratio` equal to $Q/(R^2 B)$. The grid tables, kernel, witness, lower and upper tail quantities, semidefinite factors and complete covers are checked. |

The numerical quotients in the findings table each enclose the certified rational **from below**. The next unit in the last place gives an upper endpoint for that rational. The real game sign witnesses reach more than 0.997194150205 and 0.997290782530 of the certified upper bounds. The verifier also expands all entries of a 32-row real test game and compares two ways of computing the scores.

### How positivity and completeness are checked

For a polynomial on a rational interval, substitute an affine variable $t\in[0,1]$. In degree $m$ the Bernstein coefficient at $i$ of $\sum_k a_k t^k$ is $\sum_{k\le i}a_k\binom ik/\binom mk$. This follows by inserting $(t+(1-t))^{m-k}$ in each monomial. The Bernstein basis functions are nonnegative and sum to one. Nonnegative coefficients suffice. When needed, check both halves.

The integer version in §C4 clears the binomial denominators by multiplying by $m!$, then performs de Casteljau averaging at $1/2$ with a common power of two cleared. Repeated averaging follows by expanding the binomial basis on each half. An unresolved leaf is an error. For a symmetric matrix, a positive diagonal pivot permits completing the square and subtracting its outer product divided by that pivot.

A zero pivot requires the entire residual column to vanish, since otherwise a two-coordinate restriction is indefinite. These facts prove the sufficiency of the exact LDL checks.

### Negative controls

[The audit](audit_mutations.py) instruments true division and power in the verifier's syntax tree and requires exact operands and an exact Fraction or integer result on every call, so no float can appear from a negative variable exponent. It rejects floating and complex literals, in-place true division, bare assertions and imports outside the whitelist. Integer floors and ceilings are intentional directed roundings.

The successful baseline executed **124 of 124** true-division sites, returning **256,781** exact Fractions, and **142 of 142** power sites, returning **4,612,681** exact integer or Fraction results. The standalone [audit transcript](audit_results.txt) also records the mutation pass.

| Mutation family | Rejected | Survived |
|---|---:|---:|
| Complex parameters | 36 | 0 |
| Complex weights and tails | 54 | 0 |
| Phase sectors and PSD | 30 | 0 |
| Zonal transfer | 30 | 0 |
| Asymmetric continuous test | 5 | 0 |
| Changes requiring new shell sums | 4 | 0 |
| Finite radial ceilings | 16 | 0 |
| Harmonic polarity | 2 | 0 |
| Real parameters | 36 | 0 |
| Real grids and values | 20 | 0 |
| Real tails and covers | 22 | 0 |
| Benchmark endpoints | 43 | 0 |
| Wrong root signs | 9 | 0 |
| Real Gaussian records | 10 | 0 |
| Real Gaussian inequalities | 6 | 0 |
| Gaussian search cases | 15 | 0 |
| Source changes to inequalities, signs and enclosures | 10 | 0 |
| PSD failure modes | 5 | 0 |
| Malformed JSON and invalid leaf types | 11 | 0 |
| Inequality probes bypassing all tables | 22 | 0 |
| **Total** | **386** | **0** |

The suite tests both whole records and individual mathematical checks. Of the 386 rejections, 299 are table or record consistency kills and 87 are mathematical-inequality kills, reported separately in the transcript. The 22 inequality probes bypass every table and record comparison and call the low-level checking routines directly on corrupted values, so only a mathematical check can reject them.

It reuses pure subcalculations on identical arguments during mutation replay. For source mutations it first exercises the positive baseline. A separate observation of the actual tail-call arguments distinguishes a lower from an upper enclosure even when both would pass with slack. Only explicit rejection by ValueError counts as a kill.

The suite says nothing about the fraction of all possible errors that would be detected. Review of the analytic arguments remains important, especially the two independent complex responses and the interpretation of the method ceilings.
