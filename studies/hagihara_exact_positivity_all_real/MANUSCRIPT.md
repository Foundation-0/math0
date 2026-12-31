# The exact positivity range of Hagihara's sequence

Hagihara's Example 3.7 defines a polynomial sequence whose coefficients are positive, but whose values at negative arguments can have either sign. A contour on which the defining Laurent polynomial is real gives a positive moment representation down to the threshold. Below it, the generating function forces both strict signs to recur.

## Theorem

For $n\geq0$ and $t\in\mathbb R$, let

$$
f_n(t)=\sum_{k=0}^{\lfloor n/2\rfloor}t^k
       \binom{2n-k}{n+k}\binom nk,
\qquad
p(t)=(1+t)^3-27t^2.
$$

Let $\alpha$ be the unique negative root of $p$. Then $f_n(t)>0$ for every $n\geq0$ if and only if $t\geq\alpha$. For $\alpha\leq t<0$ the sequence consists of moments of a positive measure supported on a compact interval in $(0,\infty)$. For every $t<\alpha$, infinitely many terms are strictly positive and infinitely many are strictly negative.

The threshold satisfies the exact bounds

$$
-\frac{150644251426155}{10^{15}}<\alpha<
-\frac{150644251426154}{10^{15}}.
$$

Substitution using integer arithmetic gives opposite signs at these bounds. On $t\leq 0$, $p'(t)=3t^2-48t+3>0$. Also $p(-1/2)=-53/8$ and $p(0)=1$, so the threshold lies in $(-1/2,0)$. The cubic has three real roots. The other two lie in $(0,1)$ and $(1,24)$, since $p(1)=-19$ and $p(24)=73$.

## Constant terms

Write $\operatorname{CT}_w$ for the coefficient of $w^0$ in a Laurent polynomial, and put

$$
\lambda(w)=w^{-1}+2+(1+t)w+tw^2,
\qquad
\phi(w)=w\lambda(w)=(1+w)(1+w+tw^2).
$$

The binomial theorem gives

$$
\phi(w)^n=\sum_{k=0}^n\binom nk t^k w^{2k}(1+w)^{2n-k}.
$$

The coefficient of $w^n$ in each summand contains $\binom{2n-k}{n-2k}$, which vanishes for $2k>n$ and equals $\binom{2n-k}{n+k}$ otherwise. Thus $f_n(t)=[w^n]\phi(w)^n=\operatorname{CT}_w\lambda(w)^n$, including $n=0$.

## The positive contour

Fix $\alpha<t<0$. For $-1\leq c\leq1$, set

$$
G_t(r,c)=(1+t)r^2+2tcr^3,\qquad
r_*=-\frac{1+t}{3t}>0.
$$

At $c=1$, the function $G_t$ increases on $[0,r_*]$ and its value at $r_*$ is $(1+t)^3/(27t^2)>1$. For any $c\leq1$, $G_t(r_*,c)\geq G_t(r_*,1)$. On $0<r<r_*$ its derivative is $2rB_0$, where

$$
B_0=1+t+3tcr\geq 1+t+3tr>0.
$$

There is therefore a unique root $r=r_t(c)$ of $G_t(r,c)=1$ in $(0,r_*)$, and it is the first positive root. At this root $B_0>0$, so implicit differentiation makes $r_t$ smooth on the closed interval, with local smooth extensions at the endpoints.

Let $w=r_t(\cos\theta)e^{i\theta}$, $0\leq\theta\leq2\pi$, and abbreviate $c=\cos\theta$, $r=r_t(c)$. If $D=G_t(r,c)-1$, the imaginary part of $r\lambda(w)$ is $D\sin\theta$. Its real part is

$$
c+2r+(1+t)r^2c+tr^3(2c^2-1)=2r+2c-tr^3+cD.
$$

Consequently the value of $\lambda$ on this contour is $L_t(c)=2+2c/r-tr^2$.

To see how this value varies, differentiate $D=0$ to get $r_t'(c)=-tr^2/B_0$. Substitution in the derivative of $L_t$ yields

$$
\frac{r^3B_0}{2}L_t'(c)=r^2 B_0+tr^3(c+tr^3).
$$

On the contour, the polynomial identity below reduces the derivative to a sum of squares.

$$
r^2 B_0+tr^3(c+tr^3)
=(1+tcr^3)^2+t^2r^6(1-c^2)+D.
$$

For $-1<c<1$, the second summand is strictly positive. Since the denominator $r^3B_0$ is positive, the derivative is strictly positive there.

For the lower endpoint, consider $q(r)=\lambda(-r)=-1/r+2-(1+t)r+tr^2$. Its derivative satisfies $r^2q'(r)=1-G_t(r,-1)$. The function $G_t(r,-1)=(1+t)r^2-2tr^3$ increases strictly from zero to infinity for $r\geq0$, because $1+t>0$ and $t<0$. Hence $q$ has a unique global maximum at $r_t(-1)$.

Now $q(1)=0$ and $q'(1)=t<0$, so values just to the left of $1$ are positive. This gives $L_t(-1)=q(r_t(-1))>0$.

The contour has winding number one around zero because its radius is positive and its argument increases from $0$ to $2\pi$. The constant term is the residue of $\lambda(w)^n/w$, so

$$
f_n(t)=\frac{1}{2\pi i}\int_0^{2\pi}
 L_t(\cos\theta)^n\big(d\log r_t(\cos\theta)+i\,d\theta\big).
$$

The change $\theta\mapsto2\pi-\theta$ pairs the two halves of the contour. It preserves both $L_t(\cos\theta)^n$ and $\log r_t(\cos\theta)$ as functions of the paired point, while reversing the sign of the derivative of the logarithm. Thus the logarithmic term integrates to zero, giving

$$
f_n(t)=\frac1{2\pi}\int_0^{2\pi}L_t(\cos\theta)^n\,d\theta.
\tag{1}
$$

## The endpoint $t=\alpha$

Define $r_*(\alpha)=-(1+\alpha)/(3\alpha)$. At $t=\alpha$, $G_\alpha(r_*(\alpha),1)=1$, and $G_\alpha(r_*(\alpha),c)>1$ for $c<1$. For each $c\in[-1,1]$ the function is strictly increasing in $r$ on $[0,r_*(\alpha)]$, since the derivative is positive in its interior. This gives a unique root $r_\alpha(c)$ in that interval.

For $c=1$ the root is double because $\partial_rG_\alpha=0$ and $\partial_r^2G_\alpha=-2(1+\alpha)\ne0$ there.

For $t$ in a fixed closed interval from $\alpha$ to a point of $(\alpha,0)$, the bound $r_t(c)\leq r_*(t)$ gives a common upper bound $M$. The radial equation gives

$$
1\leq \bigl(|1+t|+2|t|M\bigr)r_t(c)^2,
$$

so the radii have a common positive lower bound as well.

For each fixed $c$, every limit of a convergent subsequence as $t\downarrow\alpha$ solves $G_\alpha(r,c)=1$ in $[0,r_*(\alpha)]$. Uniqueness forces $r_t(c)\to r_\alpha(c)$. The same compactness argument with $t=\alpha$ and varying $c$ proves continuity in $c$.

The bounds on $r$ give a uniform bound on the integrand in (1) for each fixed $n$. Dominated convergence, together with continuity of the polynomial $f_n(t)$, gives (1) at $\alpha$. The inequalities $L_t(c)\geq L_t(-1)$ pass to the limit, and the argument with $q(r)$ still gives $L_\alpha(-1)>0$ because $-1<\alpha<0$.

For each $\alpha\leq t<0$, push forward the probability measure $d\theta/(2\pi)$ by $\theta\mapsto L_t(\cos\theta)$. Its support lies in the compact positive interval $[L_t(-1),L_t(1)]$, and (1) shows all its moments are strictly positive. For $t\geq0$ the defining sum is nonnegative term by term and the $k=0$ term is positive.

## Both signs below the threshold (restatement of #511)

This section restates [Theorem A of merged #511](https://github.com/Foundation-0/math0/blob/cac8b85132a758511013aaea010268db429b8367/studies/hagihara-example-3-7-sign-changes/PROOF_REPORT.md) for self-containment, using its constant-term identity and analytic argument.

Fix $t<\alpha$, and put $g(w)=w\phi'(w)-\phi(w)=(1+t)w^2+2tw^3-1$. Expansion gives

$$
p(t)-27t^2g(w)=(1+t+3tw)^2(1+t-6tw).
\tag{2}
$$

For $-1<t<\alpha$ and $w\geq0$, the last factor is positive, hence $27t^2g(w)\leq p(t)<0$. For $t\leq-1$ and $w\geq0$ both nonconstant terms in $g$ are nonpositive, so $g(w)\leq-1$.

Write $h(w)=w/\phi(w)$. The least positive real zero $b$ of $\phi$ exists since $\phi(0)=1$ and the leading coefficient $t$ is negative. On $[0,b)$, $\phi>0$ and $h'=-g/\phi^2>0$. Since $h(0)=0$ and $h(w)\to+\infty$ as $w\uparrow b$, the inverse $\psi$ is defined for every $z\geq0$. The holomorphic inverse function theorem gives local holomorphic inverses there that agree on real overlaps.

Near zero let $w(z)$ be the holomorphic inverse with $w(0)=0$ and $w'(0)=1$. The function $zw'(z)/w(z)$ extends to zero with value $1$. Apply the residue substitution $z=h(w)$ to obtain the Lagrange inversion formula.

$$
[z^n]\frac{zw'(z)}{w(z)}
=\operatorname{Res}_{w=0}\frac{h(w)^{-n}}{w}
=[w^n]\phi(w)^n=f_n(t).
$$

Thus $F(z)=\sum_{n\geq0}f_n(t)z^n=zw'(z)/w(z)$ near zero and has positive convergence radius. Differentiating $w=z\phi(w)$ gives $F=1/(1-z\phi'(w))=\phi(w)/(-g(w))$.

If $F$ were entire, then $(F(z)-1)/z$ would also be entire after removing its value at zero. Its primitive vanishing at zero gives the entire function

$$
W(z)=z\exp\left(\int_0^z\frac{F(u)-1}{u}\,du\right).
$$

The integral is independent of path. Near zero it equals $\log(w(z)/z)$ with value zero at zero, since the logarithmic derivative is $(F-1)/z$. Hence $W=w$ there and the identity $W=z\phi(W)$ holds everywhere by analytic continuation.

For $|z|\geq1$, $W(z)$ is a root of

$$
tX^3+(1+t)X^2+(2-1/z)X+1=0.
$$

If $M_0=\max(|1+t|,3,1)/|t|$, the absolute values of the three lower coefficients after division by $t$ are at most $M_0$. For $|X|>1+M_0$, their sum in absolute value is bounded by $M_0(1+|X|+|X|^2)<|X|^3$. Thus $W$ is bounded outside the unit disk, and it is bounded on the closed disk by continuity. Liouville's theorem contradicts $W'(0)=1$. The convergence radius $R$ of $F$ is therefore finite.

The same primitive defines $W$ on $|z|<R$, with $W=z\phi(W)$ and $(-g(W))F=\phi(W)$ there by the identity theorem.

The real analytic functions $W$ and $\psi$ agree near zero, so they agree on $[0,R)$.

Near $R$, the local inverse extending $\psi$ gives a holomorphic $\phi(\psi)/(-g(\psi))$, because $g(\psi(R))<0$. It agrees with $F$ on a real interval to the left of $R$, hence on the intersection of the two disks by the identity theorem. In particular $F$ is regular at $R$.

If $f_n(t)$ were eventually nonnegative, subtracting a finite polynomial from $F$ would give a series $A(z)=\sum_n a_nz^n$ with $a_n\geq0$ and radius $R$. Pringsheim's theorem says this series is singular at $R$. To see the obstruction, suppose it extends there. For each $k$, take the limit of $A^{(k)}(x)/k!$ as $x\uparrow R$. Monotone convergence gives

$$
\frac{A^{(k)}(R)}{k!}=\sum_{n\geq k}\binom nk a_n R^{n-k}.
$$

For sufficiently small $\varepsilon>0$ the Taylor series of the extension at $R$ converges at $R+\varepsilon$. Since the terms on the right are nonnegative, summation over $k$ with weights $\varepsilon^k$ gives $\sum_n a_n(R+\varepsilon)^n<\infty$, contradicting the radius $R$.

Regularity at $R$ excludes an eventually nonnegative tail of $F$. Applying the same reasoning to $-F$ excludes an eventually nonpositive tail. This proves recurrence of both strict signs for every $t<\alpha$.

## Remark: ramification over zero

The Taylor germ is regular at zero. Other sheets can ramify there. The merged Lemma L5 restricts its statement about singularities to finite nonzero points. [Merged proof report, Section 2](https://github.com/Foundation-0/math0/blob/cac8b85132a758511013aaea010268db429b8367/studies/hagihara-example-3-7-sign-changes/PROOF_REPORT.md#L93)

In the inverse equation

$$
P_z(w)=tz w^3+(1+t)z w^2+(2z-1)w+z=0,
$$

the leading coefficient is nonzero for finite $z\ne0$ when $t<\alpha$.

Away from the discriminant zeros, the roots are distinct and holomorphic locally by the implicit function theorem. The denominator $1-z\phi'(w)=-\partial_wP_z(w)$ is then nonzero, so $F$ is holomorphic on each local sheet.

At $t=-1/2$, set $v=1/w$. In the chart at $w=\infty$ the rational formulas become

$$
z=\frac{v^2}{D_\infty(v)},\qquad
F=\frac{D_\infty(v)}{E_\infty(v)},\qquad
D_\infty(v)=v^3+2v^2+v/2-1/2,\quad E_\infty(v)=v^3-v/2+1.
$$

Here $D_\infty(0)=-1/2$ and $E_\infty(0)=1$, so $z=-2v^2+O(v^3)$. The linear coefficient of $F$ as a function of $v$ is

$$
\frac{D_\infty'(0)E_\infty(0)-D_\infty(0)E_\infty'(0)}{E_\infty(0)^2}=\frac14.
$$

A holomorphic function of $z$ at this point would give a constant plus $O(v^2)$ after substitution. The local map has order two and can be written as the square of a local coordinate, by taking a holomorphic square root of $1/D_\infty$. Thus its two inverse determinations exchange around zero and the nonzero linear coefficient distinguishes them.

The rational map $h(w)$ has finitely many critical values. In the $w$-sphere, take a path from near $0$ on the Taylor sheet to $\infty$. The path can avoid the preimages of the critical values, zero and infinity until the endpoint because these form a finite set. Along its image the local inverses of $h$ continue the germ to the $v$-chart.

## Proposition: the unique modulus crossover

For $t<\alpha$ the discriminant gives the root types. The merged report compares their moduli in the paper's range and gives an example of the reverse ordering. [Merged proof report, Section 5](https://github.com/Foundation-0/math0/blob/cac8b85132a758511013aaea010268db429b8367/studies/hagihara-example-3-7-sign-changes/PROOF_REPORT.md#L204)

Write Hagihara's characteristic cubic for $t<\alpha$ as

$$
\chi_t(X)=4tX^3+(t^2-22t+1)X^2-(22t^2-22t+4)X+t^2(1-4t).
$$

For a cubic $a_3X^3+a_2X^2+a_1X+a_0$, the discriminant is $a_2^2a_1^2-4a_3a_1^3-4a_2^3a_0-27a_3^2a_0^2+18a_3a_2a_1a_0$. This gives $\operatorname{disc}(\chi_t)=16p(t)^3<0$ and $\operatorname{disc}_w(P_z)=z^4\chi_t(1/z)$ for $z\ne0$. The first identity implies that $\chi_t$ has one real root $\lambda_0$ and one conjugate pair $\lambda_\pm$.

Since $\chi_t(0)>0$ and its leading coefficient is negative, $\lambda_0>0$.

Put $s=-t$, $B=s^2+22s+1$, $C=22s^2+22s+4$ and $\delta=(s(4s+1)/4)^{1/3}>0$. The product of the three roots is $\lambda_0|\lambda_\pm|^2=\delta^3$. Substituting $X=\delta$ in

$$
\chi_{-s}(X)=-4sX^3+BX^2-CX+s^2(1+4s)
$$

cancels the cubic and constant terms and gives $\chi_{-s}(\delta)=\delta(B\delta-C)$. The real factor $X-\lambda_0$ is multiplied by the positive factor $|X-\lambda_+|^2$ and a negative leading coefficient. Therefore $\lambda_0>|\lambda_\pm|$ is equivalent to $\lambda_0>\delta$, which is equivalent to $B\delta>C$.

Both $B\delta$ and $C$ are positive. Cubing gives $B\delta>C$ exactly when the polynomial

$$
\begin{aligned}
Q(s)&=B^3s(4s+1)-4C^3\\
&=4s^8+265s^7-36706s^6-83201s^5-134408s^4\\
&\quad-87337s^3-27386s^2-4223s-256
\end{aligned}
$$

is positive. Its sign agrees with that of $Q(s)/s^6$ on $s>0$. The quotient has the form

$$
\frac{Q(s)}{s^6}=4s^2+265s-36706
-\frac{83201}{s}-\frac{134408}{s^2}-\frac{87337}{s^3}
-\frac{27386}{s^4}-\frac{4223}{s^5}-\frac{256}{s^6}.
$$

Each nonconstant summand is strictly increasing for $s>0$. The sum tends to $-\infty$ as $s\downarrow0$ and to $+\infty$ as $s\to\infty$. Integer substitution gives the following bounds on its unique zero.

$$
\frac{69729462633318240}{10^{15}}<s_0<
\frac{69729462633318241}{10^{15}}.
$$

For $-\alpha<s<s_0$, the nonreal pair has greater modulus. At $s=s_0$ the moduli agree. For $s>s_0$ the positive root has greater modulus. The discriminant gives the root types throughout this range, while $Q$ gives the modulus order.

The following radius formula restates Theorem B of [merged #511](https://github.com/Foundation-0/math0/blob/cac8b85132a758511013aaea010268db429b8367/studies/hagihara-example-3-7-sign-changes/PROOF_REPORT.md). The positive real reciprocal $1/\lambda_0$ is regular for the germ from the positive ray, even where the real root has largest modulus. Indeed, a power series of finite radius has a singularity on its convergence circle.

By the discriminant identity and regularity on the positive ray, for $F$ one of the nonreal reciprocals must be on the circle and singular. Reflection using the real coefficients makes the other one singular too, so $R=1/|\lambda_\pm|$. In particular $1/\lambda_0<R$ when $s>s_0$.

## Exact checks and references

The certificate records the coefficients of $f_n$ through $n=24$ and the leading Hankel determinants $\det(f_{i+j}(t))_{0\leq i,j<m}$ for $1\leq m\leq8$. Each determinant is positive at $t=-3/20,-1/8,-1/20,0$. It also records alternating strict signs at the following positions.

| Parameter | Increasing indices with signs $+,-,+,-$, then $+$ if present |
|:---|:---|
| $-1/2$ | $7,8,19,30,41$ |
| $-1/4$ | $26,27,66,104$ |
| $-19/125$ | $12102,12103,28500,44302$ |

Hagihara introduces the sequence and its characteristic polynomial in Example 3.7 and treats the threshold value in Example 6.2. [Hagihara, arXiv:2611.10920v2](https://arxiv.org/abs/2611.10920v2)

Merged #511 already proves the sign theorem below the threshold and gives the exact radius and recurrence; it also notes ramification at zero and the reversal of the root-modulus ordering. The additional results here are the positive moment representation throughout $[\alpha,0)$, an independent contour proof at the threshold (whose positivity is already treated by Hagihara), and the exact unique modulus crossover. No correction to the merged #511 report is claimed.
