# Positive Riesz charges on quadrilaterals, triangles and regular simplices

Write $U_\alpha=\sum q_i|p-a_i|^{-\alpha}$, $s=\alpha+2=2d$, $r=1-1/d$ and $R_i=|a_i-p|^2$. This distance exponent is twice the power on squared distance in [Moran and Cordella](https://arxiv.org/abs/2612.22234). Coulomb means $\alpha=1$ and the four-dimensional harmonic exponent is $\alpha=2$. Index in a signed sum means local degree of the gradient. Morse index counts negative eigenvalues.

The [boundary calculation](RIESZ_BOUNDARY.md) brings the convex examples below 12, gives the exact ratio of the two interpolation slopes and derives the harmonic jet. The [verifier](verify_riesz_open_strike.py) checks the boxes, polynomial identities and finite regressions used here. The flow, winding and all-dimension arguments are mathematical proofs below.

## 1. Strictly convex four-site counterexamples

### 1.1 Exact witnesses

In counterclockwise order $P=((1,0),(0,T),(-1,0),(0,-B))$, take the following data. The listed centers are **exact decimals**. Include both signs of the off-axis abscissa. Use closed boxes of coordinate radius $10^{-10}$.

| $\alpha$ | $T,B$ | Charges in cyclic order | Axis ordinate | Off-axis center, positive abscissa |
|---|---|---|---|---|
| 20 | 7, 9 | $1,10^{14},1,10^{19}$ | −0.339229261305754 | (0.174859114896447, 1.153675267284341) |
| 30 | 5, 5 | $1,10^{13},1,10^{20}$ | −0.302728287191233 | (0.249543427486258, 1.289202005701740) |
| 50 | 3, 3 | $10,1,10,10^{23}$ | −0.196432911623389 | (0.083229269735902, 1.435742816969154) |

The second and third configurations are rhombi with unequal charges at the poles. Each example also has six certified disjoint saddle boxes in the [certificate](RIESZ_OPEN_STRIKE_CERT.json). All four directed edges put the entire corresponding set of boxes strictly on the interior side. The nine degrees add to $3-6=-3$, the degree budget of four planar poles. Further cancelling groups are not excluded. The minima persist under sufficiently small independent changes in all coordinates, positive weights and exponent by the implicit function theorem. The log limit after subtracting the constant and dividing by $\alpha$ is $-\sum q_i\log|x-a_i|$, harmonic off the sites, so it has no strict minimum there.

**Certificate proof.** Write $v_i=a_i-x,\ w_i=q_i R_i^{-s/2}$. Use the field and derivative
$$
 G=\nabla U/\alpha=\sum w_i v_i,\qquad J=DG=\sum w_i(s v_iv_i^T/R_i-I).
$$
For a box with midpoint $c$ and coordinate radius $\epsilon$, set $L_i=R_i(c)-2\epsilon\|v_i(c)\|_1>0$. Differentiation bounds each coordinate derivative of each entry of the ith summand in $J$ by $s(s+5)w_i/\sqrt{R_i}$. The three linear terms contribute $3s$ and the cubic term $s(s+2)$. Hence every entry of $J(X)-J(c)$ belongs to $[-E,E]$ with
$$
 E=2\epsilon s(s+5)\sum q_i L_i^{-s/2}\max(1,1/L_i).
$$
For $C=J(c)^{-1}$, the relative Krawczyk radius is bounded by
$$
 K=\|C G(c)\|_\infty/\epsilon +2E\|C\|_\infty.
$$
The verifier checks **$K<10^{-5}$** for all 27 boxes with exact fractions. Thus $x-CG(x)$ contracts the closed box strictly into itself. Writing $J(c)$ as the symmetric matrix with entries $A,B,B,C_0$, the determinant error is at most $E(|A|+|C_0|+2|B|)+2E^2$. Its interval is strictly positive with $A>E$ in the minimum boxes and strictly negative in the saddle boxes. For the two closest reflected pairs of saddles the coordinate radius is $10^{-23}$. The tighter boxes let the edge test certify even these roots strictly inside.

### 1.2 How the search found the extra minimum

For a prescribed off-axis point $(x,y)$ with $x>0$, scale the effective weights of the horizontal pair to sum to one. Their difference is
$$
 L=\tanh\!\left(d\,\operatorname{atanh}\frac{2x}{1+x^2+y^2}\right).
$$
The required effective pole weights obey
$$
 u+v=L/x-1=:W,\qquad u=\frac{y+W(B+y)}{T+B},\quad v=W-u.
$$
These equations solve both components of force balance. Recover charges by multiplying the effective weights by $R_i^d$. Filter positive weights by the Hessian, then seek a **second stable branch on the axis** for the same charges. Reflection gives the third minimum. Bottom charge ratios of order $10^{19}$ are far outside the initial bounded exploration. No nearly collinear continuation is necessary. At an ordinary hull edge a positive equilibrium is impossible by the inward component of $G$, as long as the sites span the plane. A nondegenerate interior equilibrium at a collinearity of three distinct sites would persist to both sides. Collinearity itself supplies no determinant equation.

### 1.3 A three-minimum family for every sufficiently large real exponent

Use $T=10/3,\ B=11/3$ and $c_i=(1,225/221,1,9)$ in cyclic order. Let $q_i=c_i^{\alpha/2}$, $f_i=\tfrac12\log(c_i/R_i)$. Then $U=\sum\exp(\alpha f_i)$. Here are the four values of $R_i/c_i$ at two limiting points.

| point | right | top | left | bottom |
|---|---|---|---|---|
| $(0,-5/12)$ | $169/144$ | $221/16$ | $169/144$ | $169/144$ |
| $(1/4,19/12)$ | $221/72$ | $221/72$ | $293/72$ | $221/72$ |

Reflect the second row for the third point. In each row the three least values tie. The active gradients $g_i=\nabla f_i=v_i/R_i$ form a triangle with zero strictly inside. In active cyclic order the barycentrics are $(13/56,13/56,15/28)$ and $(17/140,15/49,561/980)$, respectively.

For each such point $p$, put $x=p+\delta z,\ \delta=1/\alpha$. After dividing $U$ by $\exp(\alpha\max_i f_i(p))$ the rescaled function converges in $C^2$ on compact $z$-sets to $\sum_{\rm active}\exp(g_i\cdot z)$. Taylor expansion gives smooth extension to $\delta=0$ for active terms. A strict inactive gap gives a smooth extension by zero on the negative side for the remaining term. The limit is coercive because $\max_i g_i\cdot u$ has a positive minimum over the unit circle. Its Hessian is positive definite because the active vectors span. Its unique minimizer continues by the implicit function theorem, giving three distinct strict minima for every sufficiently large $\alpha$. The charges vary with the exponent. This is a multiplicatively weighted nearest-site limit, so an ordinary unweighted two-triangle Delaunay count cannot bound these examples.

## 2. All triangles, all positive exponents

**Prior work.** At Coulomb, $\alpha=1$, the conclusions of this section are already proved: analytically in [Kintali, *A Sharp Maxwell Bound for Three Point Charges*](https://shivakintali.github.io/papers/Maxwell3.pdf) (1 August 2026), and with interval certification over blown-up triangle moduli in [Besevic, hexagon:2612.01132v2](https://hexagonmath.org/pdf/2612.01132v2) (10 December 2026; [doi:10.5281/zenodo.25069237](https://doi.org/10.5281/zenodo.25069237), code at [`ivan-fr/maxwell-three-charges-proof`](https://github.com/ivan-fr/maxwell-three-charges-proof)). Kintali's shape function $\Xi=\sum\lambda_i e^{2i\theta_i}$ (his angles, written $\theta_i$ here to keep $\alpha$ for the exponent) is the $Z$ below, his fold condition $|\Xi|=1/3$ is $|Z|=r$ at $r=1/3$, his $\operatorname{Jac}\Xi<0$ is the inequality $|b|<|c|$ of §2.2, and he proves exactly three ordinary cusps on each fold circle by a projective-degree count. Besevic's Theorem 3.1 is the determinant identity of §2.1 at $d=3/2$: his $H_{\rm circ}$ is our $J$, and his criterion $\sum\lambda_j\lambda_k\sin^2\theta_i>2/9$ is $9A^2\mu_1\mu_2\mu_3J/(R_1R_2R_3)>2$. What is new here is the extension to every $\alpha>0$, where §2.3 needs $M^{(4)}<0$ for every $r\in(0,1)$; the closed-form orientation identity of §2.2, which replaces Kintali's degree-11 polynomial; and the incenter as the unique zero of $Z$. Regularity of each level $|Z|=r$ is close to a corollary of $\operatorname{Jac}Z\ne0$ once that is known, so the substance of the extension is the cusp count. Moran and Cordella already bound the number of equilibria for every exponent, so this section is about the geometry of the caustic, not about counting.

### 2.1 Which curve is singular?

Let $\mu_i(p)>0$ be the barycentric coordinates, $A$ twice the area, and $J=\sum\mu_iR_i$. The projective charge map is
$$
 \eta(p)=[\mu_i R_i^d].
$$
In any positive normalization $q_i=\kappa\mu_i R_i^d$, the equilibrium Hessian is $\alpha\kappa(s S-I)$, where $S=\sum\mu_i v_i v_i^T/R_i$ has trace one. In the plane define
$$
 z_i=a_i-p\in\mathbb C,\quad e_i=z_i/\bar z_i,\quad Z=\sum\mu_i e_i.
$$
Then $2S-I$ has rows $(\Re Z,\Im Z),(\Im Z,-\Re Z)$. The exact normalized determinant is
$$
 \frac{\det H}{(\alpha\kappa)^2}=(d-1)^2-d^2|Z|^2
 =4d^2\frac{A^2\mu_1\mu_2\mu_3 J}{R_1R_2R_3}-(2d-1).
$$
Indeed each pair in Cauchy–Binet contributes $\mu_i\mu_j A^2\mu_k^2/(R_iR_j)$. Thus the **physical critical curve** is $|Z|=r$. The full Hessian has rank one there. Differentiating the equilibrium equation in two log-charge ratios shows $D\eta$ has the same kernel as $H$ and its determinant is a smooth nonvanishing multiple of $\det(sS-I)$. The two charge columns are nonzero multiples of $v_1,v_2$, which are independent throughout the interior.

For a unit null vector $u$, put $\beta_i=v_i\cdot u$. At fixed charges,
$$
 \frac{D^3 U[u,u,u]}{\alpha\kappa s}
 =\sum_i\mu_i\left((s+2)\frac{\beta_i^3}{R_i^2}-3\frac{\beta_i}{R_i}\right).
$$
The derivative of the determinant along $u$ equals the positive nonzero eigenvalue times this unnormalized cubic. Along $u$, varying charges via $\eta$ changes neither the vanishing test nor its sign, since $D\eta\,u=0$ and a change of common scale contributes zero to the derivative of the zero determinant. The cubic equation says that the null line is **tangent** to the physical curve, provided that curve is regular. This is a critical point of its charge image. A singular point of the physical level would require both components of the moving determinant gradient to vanish.

### 2.2 An orientation inequality proves regularity

Order the sites counterclockwise. At each fixed $p$ interpolate the three values $e_i$ by the unique real affine map
$$
 e_i=Z+b z_i+c\bar z_i .
$$
The constant is $Z$ by barycentric averaging. With $[v,w]$ the oriented two-vector determinant and $[a,b,c]=[b-a,c-a]$, direct expansion gives
$$
 [e_1,e_2,e_3]=
 -4\frac{[v_1,v_2][v_2,v_3][v_3,v_1]}{R_1R_2R_3}<0.
$$
The three factors in the numerator are positive by interiority. Hence the affine linear part has determinant $|b|^2-|c|^2<0$. In particular **$|b|<|c|$**. Also $|Z|<1$ since the three unit values are distinct.

Write $T=\sum\mu_i/\bar z_i$ and $\partial_p=(\partial_x-i\partial_y)/2$. Dividing the interpolation equation by $z_i$, then separately by $\bar z_i$, and averaging gives
$$
 T=Z\bar T+b+c\bar Z,\qquad
 \sum\mu_i e_i/\bar z_i=ZT+bZ+c .
$$
When differentiating $Z$, the derivatives of the barycentrics alone give the slopes $b,c$ of the interpolant with sample values frozen. The remaining derivatives act on the directions. Consequently
$$
 Z_p=b-T,\qquad Z_{\bar p}=2c+Z(T+b),\qquad
 \boxed{\ \partial_p |Z|^2=2Z\bar c+|Z|^2\bar b-c\bar Z^2\ } .
$$
Its modulus is at least $|Z|(2|c|-|Z|(|b|+|c|))>0$ whenever $Z\ne0$. This proves the claimed absence of physical singularities without shape restrictions or a small-exponent assumption.

For completeness, $|Z|\to1$ at the boundary. At an open side the two surviving directions have the same square. At a vertex the corresponding mass tends to one. Thus each sublevel $|Z|\le a<1$ is compact in the interior. A global minimum exists and must be zero. At every zero $Z_p=0,\ Z_{\bar p}=2c\ne0$, so zeros are isolated and orientation reversing. There are finitely many by compactness. Small positive sublevels consist of one closed disk per zero. On every closed annulus of positive levels below one the flow of $\nabla |Z|^2/\|\nabla |Z|^2\|^2$ gives a product with the level interval. Hence different disks can never join. A path in the open triangle between any two zeros would be contained in a sublevel below one, giving uniqueness. This zero is the incenter by the contact-normal identity in the [incenter calculation](DEEP_ANALYSIS_AND_GENERALIZATIONS.md). Equivalently the squared bisector directions there are a common unit multiple of the conjugate opposite contact normals, whose side-length weighted sum is zero. Every positive level below one is a single regular analytic oval and the winding of $Z$ on it counterclockwise is $-1$.

**A separate fixed-charge check.** Even the gradient of the determinant with charges frozen cannot vanish at a degenerate equilibrium. Rotate axes so $Z=r>0$, with kernel $e_y$. Identify the vector $V=D^3U[e_y,e_y,\cdot]/(\alpha\kappa s)$ with a complex number. Direct expansion of the third derivative gives
$$
 4V=2(s-2)T-(s+2)(rT+rb+c)+(2-s)\bar T.
$$
For example the single-site vector before averaging is $((s+2)(\Im z_i)^2/R_i-1)/\bar z_i-2i\Im z_i/R_i$. Now $T-r\bar T=b+rc$. Using $s=2/(1-r)$, the real and imaginary components of $4V$ are respectively
$$
 -\frac{4r(1+1/s)}{1-r}\left(\Re b+\frac{r^2-r+2}{r(3-r)}\Re c\right),\qquad
 -\frac{4r(1-1/s)}{1+r}\left(\Im b+\frac{r+2}{r}\Im c\right).
$$
The two ratios exceed one by $2(1-r)^2/(r(3-r))$ and $2/r$. Vanishing of both would force $|b|>|c|$. Multiplication by the nonzero Hessian eigenvalue gives the same nonvanishing conclusion for the fixed-charge determinant gradient. This assertion concerns equilibrium points only.

### 2.3 A fourth derivative controls every tangency

Here is the variational step, including the signs needed for the cusp count. Work in physical affine coordinates with $\mu=\mu(p)$, keeping projective charges $q$ fixed when differentiating
$$
 M=\left(\sum q_i^{1/d}\mu_i^r\right)^{1/r},\qquad F=\log(M/J).
$$
At the equilibrium charges, $F_p=0$ and
$$
 F_{pp}=\frac{1}{J}\left(2I-\frac1d S^{-1}\right).
$$
To see this, for a barycentric variation $\xi$ with $\sum\xi_i=0$, set $w=\sum\xi_i v_i$. Then $J'=\sum R_i\xi_i,\ J''=-2|w|^2$. The weights in $\log M$ at equilibrium are $\mu_i R_i/J$, so $M'/M=J'/J$ and
$$
 J F''=2|w|^2-\frac1d\left(\sum R_i\xi_i^2/\mu_i-(J')^2/J\right).
$$
Subtract $\mu_i J'/J$ from $\xi_i$. The resulting vector has $R$-weighted sum zero and maps to $w$. Those constraints determine it uniquely because the kernel of the map to $w$ is spanned by $\mu$. Its entries are $\mu_i v_i^T S^{-1} w/R_i$, proving the formula. In particular $F_{pp}$ and $H$ have the same null line and signs. The moving determinant of $F_{pp}$ equals $\det(sS-I)/(d^2J^2\det S)$.

On any nonconstant affine chord the following formula holds pointwise. Under weights proportional to $q_i^{1/d}\mu_i^r$, let $m$ be the mean of $\mu_i'/\mu_i$ and $V,B,C$ its central moments of orders 2, 3, 4. The variance $V$ is positive since a proportional variation with zero sum vanishes. Expanding the fourth derivative gives
$$
 \frac{M^{(4)}}{(r-1)M}=
 12V\left(m+\frac{(2-r)B}{3V}\right)^2+
 (1+r)(3-2r)V^2+
 (2-r)(3-r)(C-V^2-B^2/V)+
 \frac{(1+r)(2-r)B^2}{3V}.
$$
The moment slack is the mean square of $Y^2-V-BY/V$ for the centered variable $Y$. Thus $M^{(4)}<0$. The verifier derives the expansion from raw moments. This supplies the power-mean sign used in [Moran and Cordella, §§6–7](https://arxiv.org/pdf/2612.22234).

Define $D(p)$ on a neighborhood of a tangency as the Schur complement
$$
 D=F_{yy}-F_{xy}^2/F_{xx},\qquad K=(-F_{xy}/F_{xx},1).
$$
All $F$-subscripts denote fixed-charge derivatives followed by evaluation at $q=\eta(p)$. Choose orthonormal coordinates with $y$ in the null direction at the point and $F_{xx}>0$. On the oval $D=0$, $K$ spans the kernel and $D$ is positive on the inside. Its gradient is nonzero. On that curve the scalar $L=\nabla D\cdot K$ equals the fixed-charge directional derivative of the Schur complement because $D\eta\,K=0$. At tangency $K=(0,1)$, $L=F_{yyy}=0$. Along the straight $y$-line, the first three derivatives of $F$ vanish. Since $M=Je^F$ and $J$ is quadratic this gives $F_{yyyy}=M^{(4)}/M<0$.

Differentiate the **fixed-charge expression for $L$ restricted to the curve** along its tangent $K$ at this point. The first charge variation again vanishes. Two contributions from the square in $D$ and one from the changing $K$ give
$$
 \boxed{\ \partial_{\rm tangent} L= F_{yyyy}-3F_{xyy}^2/F_{xx}<0.\ }
$$
In particular no higher order tangency occurs. This computation does not differentiate the moving determinant twice while discarding a second charge variation.

### 2.4 Exactly three ordinary charge cusps

Orient the physical curve counterclockwise. The line winding number counts half turns, so the tangent line has degree $+2$ by the turning theorem for a simple closed regular plane curve. The null line has doubled angle $\arg Z+\pi$, hence degree $-1$. Their relative line map has degree $-3$. At a coincidence choose the sign of the kernel to agree with the oriented tangent. The inward normal is the left normal, and $L$ has the sign of the sine of the angle from tangent to kernel. The derivative just computed is strictly negative. Reversing the local sign of $K$ reverses both $L$ and the differentiating direction, leaving that test unchanged. Each coincidence therefore contributes $-1$. There are exactly three.

For an explicit local proof of ordinary cusp type, choose smooth coordinates making the charge map $(x,y)\mapsto(x,w(x,y))$, possible by rank one. The critical set is $w_y=0$. Tangency gives $w_{yy}=0$, level regularity gives $w_{xy}\ne0$, and the simple tangency gives $w_{yyy}\ne0$. Indeed the determinant defining functions differ by a smooth nonzero factor and their kernel vectors by nonzero factors on the critical set. The critical graph $x=x(y)$ then satisfies $x'=0,\ x''=-w_{yyy}/w_{xy}\ne0$. For its image $\gamma$, $\det(\gamma'',\gamma''')=2(x'')^2w_{xy}\ne0$. All other points are folds.

Distinct PSD equilibria for fixed charges are impossible by [Moran and Cordella, Theorem 1.1](https://arxiv.org/abs/2612.22234). One short proof uses the chord above. At two such endpoints, $f=M/J$ has $f'=0,\ f''\ge0$. With $a$ the larger endpoint value, $M''\ge fJ''\ge aJ''$ at both ends since $J''<0$. Strict concavity of $M''$ implies $M-aJ$ is strictly convex. It vanishes with its derivative at the larger endpoint and is nonpositive at the other, a contradiction. Hence the charge oval has no self-intersections.

**Rational check of the distinction.** Take $(1,0),(-1,0),(0,2)$, $p=(0,1)$, $\alpha=2$, $q=(1,1,1/2)$. The barycentrics are $(1/4,1/4,1/2)$, $H=\operatorname{diag}(0,4)$ and $U_{xxx}=0$. The determinant and null cubic both vanish. The physical gradient of the moving determinant is nonzero. For $P=\prod R_i,\ M_0=P(4S-I),\ u=((M_0)_{22},-(M_0)_{12})$, the verifier uses the polynomial system
$$
 \det M_0=0,\quad P^2\sum \mu_i\left(6(v_i\cdot u)^3/R_i^2-3|u|^2(v_i\cdot u)/R_i\right)=0 .
$$
At the stated point its Jacobian determinant is $-2752512$. Absolute Taylor coefficient sums on a radius $10^{-6}$ square give a rational Krawczyk ratio at most $360001/40000000000$. The root is exact and locally unique. It is one of the three image cusps. There is no physical shape wall.

## 3. Regular simplex with equal charges in every dimension

### 3.1 Stability and reduction to two levels

Let $n=D+1$, each charge $q>0$, circumradius $\mathcal R$. Summing the frame at the center gives $nI/D$ by simplex symmetry, or directly from the centered coordinate vectors. Thus every central eigenvalue equals
$$
 \boxed{\ \lambda_0=\alpha q n\,\mathcal R^{-\alpha-2}\frac{\alpha+2-D}{D},\qquad \alpha_0=D-2.\ }
$$
For $s>D$ it is a strict minimum, for $s<D$ a strict maximum, and for $s=D$ the Hessian is zero. The positive-exponent harmonic case has neither extremum by the strong maximum principle. At $D=2$ equality would require exponent zero, outside this classification.

Set the length scale so $v_i=e_i-\mathbf1/n$ in $\mathbf1^\perp$. Its radius is $\sqrt{D/n}$. In general multiply the $v_i$ and all positions below by $\mathcal R\sqrt{n/D}$. Every equilibrium lies in the interior, with
$$
 p=\lambda-\mathbf1/n,\quad R_i=1+\sum_j\lambda_j^2-2\lambda_i,\qquad
 \lambda_i(C-2\lambda_i)^d=\text{constant},\quad C=1+\sum\lambda_j^2.
$$
On $0<z<C/2$, $z(C-2z)^d$ has derivative $(C-2z)^{d-1}(C-2(d+1)z)$. It increases then decreases strictly. Thus either all $\lambda_i$ coincide or there are exactly two distinct levels. This rules out every extra off-ray orbit.

Let $I$ be the high group of size $m=k+1$, $\ell=n-m$, including $m=1$ for vertex rays. Each of the $\binom nm$ rays is parametrized uniquely by
$$
 p=t\sum_{i\in I}v_i,\quad 0<t<1/m,\qquad
 L=\frac{1+\ell t}{n},\quad M=\frac{1-mt}{n}.
$$
The fraction of the distance to the face barycenter is $mt$. Write
$$
 A=n R_{\rm high}=D-2\ell t+m\ell t^2,\qquad
 B=n R_{\rm low}=D+2mt+m\ell t^2.
$$
The exact equilibrium equation and log residual are
$$
 \boxed{\ (B/A)^d=\frac{1+\ell t}{1-mt},\quad
 f_s(t)=\tfrac{s}{2}\log(B/A)-\log\frac{1+\ell t}{1-mt}=0.\ }
$$
For $d=a/b$ in positive lowest terms this is exactly the polynomial
$$
 B^a(1-mt)^b-A^a(1+\ell t)^b=0
$$
on the specified interval. Positive factors remove any sign ambiguity. Zero is excluded. For arbitrary real exponents a nonzero rational-coefficient polynomial cannot always have the required root. For example choose $m\ge2$ and any transcendental interior $t$, then choose $s=2\log(L/M)/\log(B/A)>2$ by the inequality below. This gives that very root. The log equation and polynomial derivative test apply without any arithmetic assumption on $s$.

### 3.2 Complete count per ray

For $2\le m<n/2$ define the exact fold threshold
$$
 \sigma_m=\min_{0<t<1/m}
 \frac{2\log((1+\ell t)/(1-mt))}{\log(B/A)} .
$$
This is a unique interior minimum with $2<\sigma_m<D$. These thresholds increase strictly with $m$ for fixed $n$. The following table counts **distinct noncentral roots per ray**. Multiply by $\binom nm$.

| Group | Condition | Count and radial curvature signs in increasing $t$ |
|---|---|---|
| $m=1$ | $2<s<D$ | 1 positive |
| $m=1$ | $s\ge D$ | 0 |
| $2\le m<n/2$ | $2<s<\sigma_m$ | 0 |
| same | $s=\sigma_m$ | 1 zero, simple fold |
| same | $\sigma_m<s<D$ | 2 positive then negative |
| same | $s\ge D$ | 1 negative |
| $2\le m\le n-1,\ m\ge n/2$ | $s\le D$ | 0 |
| same | $s>D$ | 1 negative |

**Proof of the count.** Put $u=t/(1-mt)>0$, so $L/M=1+nu$. Multiply $A,B$ by $(1+mu)^2$ to get
$$
 a=D+2n(m-1)u+mn(m-1)u^2,\quad
 b=D+2mnu+mn(m+1)u^2,\quad
 c=D+2mD u+mn(m-1)u^2 .
$$
Then $b'a-ba'=2nc$ and
$$
 \frac{df_s}{du}=\frac{n P_s(u)}{(1+nu)ab},\qquad
 P_s=s c(1+nu)-ab.
$$
The coefficients of $P_s$ in degrees $0,1,2,3$ are $h_j(s-\rho_j)$, with
$$
 (h_0,h_1,h_2,h_3)=(D,D(2m+n),mn(m+2n-3),mn^2(m-1)),
$$
$$
 (\rho_0,\rho_1,\rho_2,\rho_3)
 =\left(D,\frac{2n(2m-1)}{2m+n},
 \frac{2(3mn-m-2n)}{m+2n-3},\,4m+2\right).
$$
The last coefficient is $-m^2 n^2(m-1)(m+1)$.

For $m=1$ the last two coefficients vanish, $\rho_1=2n/(n+2)<2,\ \rho_2=1$. The residual starts at zero and tends to $+\infty$ since $b/a$ grows quadratically and $s>2$. It has a single local minimum if $s<D$, and is increasing otherwise. This proves the vertex rows.

For $m\ge2$, $f_s(0)=0$ and $f_s\to-\infty$ at infinity. We have
$$
 \rho_1-D=\frac{(2m-n)(n+1)}{2m+n},\qquad
 \rho_3-\rho_2=\frac{2(2m^2+mn-4m+4n-3)}{m+2n-3}>0.
$$
If $2m\ge n$ then $\rho_2>\rho_1$, since the sign of their difference is that of $mn(4m-n)+2m(n-m)-3n>0$. Thus in this case the ratios are nondecreasing. If $2m<n$, the ratios first drop and then rise, with the minimum at index 1 or 2. Zeros of coefficients are ignored in counting changes.

* If $s>D$, or if $s=D,\ 2m<n$, the nonzero signs start positive and end negative with one change. Descartes' rule and the endpoints give one simple positive derivative root. The residual rises then falls, with one descending positive zero.
* If $s\le D,\ 2m\ge n$, the derivative is strictly negative on $u>0$.
* If $s<D,\ 2m<n$, the derivative starts and ends negative with at most two positive roots counted with multiplicity. Thus $f_s$ has at most two positive roots, and can be positive only between an ascending and a descending zero.

For the last case $b-a=2nu(1+mu)$. Also
$$
 a-2(1+mu)=n-3+2(n(m-1)-m)u+mn(m-1)u^2>0.
$$
So $1<b/a<1+nu$, and the threshold ratio exceeds 2 everywhere. It tends to $D$ at zero and to infinity at infinity. The positive initial rise of $f_D$ places its minimum strictly below $D$. At $s=\sigma_m$ the residual starts negative and touches zero at an interior maximum. There is a preceding derivative root at a negative local minimum. Descartes' bound makes both derivative roots simple and leaves room for only one maximum. Thus the touch is quadratic and $\partial_s f_s=\tfrac12\log(b/a)>0$ gives a genuine fold. Increasing $s$ up to $D$ gives exactly the two simple crossings stated. For a one-variable alternative to the minimum definition, solve $P_s=0$ for $s=ab/(c(1+nu))$ and substitute in $f_s=0$ with $2<s<D$. The preceding argument gives uniqueness.

Finally $\partial_m(a/(1+mu))=u[n(1+mu)^2+nu+1]/(1+mu)^2>0$ at fixed $n,u$. Therefore $b/a=1+2nu(1+mu)/a$ decreases, and the threshold ratio increases pointwise. Evaluating at the minimizer of the larger $m$ proves strict ordering.

### 3.3 All Hessian indices and the degree check

Remove the positive factor $\alpha\sum q R_i^{-d}$ from the Hessian. There are three orthogonal blocks, from displacements of zero sum within each group and the radial vector. Their eigenvalues and multiplicities are
$$
 \begin{array}{c|c|c}
 \text{block}&\text{eigenvalue}&\text{multiplicity}\\ \hline
 \text{high}&s(1+\ell t)/A-1&m-1\\
 \text{low}&s(1-mt)/B-1&\ell-1\\
 \text{radial}&s(1+\ell t)(1-mt)(D-m\ell t^2)/(AB)-1&1 .
 \end{array}
$$
Indeed for a within-group displacement $w$, $w\cdot(v_i-p)=w_i$. The radial value follows by taking the remaining trace $s-D$, or projecting along $\sum_I v_i$. The expression $sz/(C-2z)-1$ is positive on the decreasing side of $z(C-2z)^d$, negative on the increasing side. Hence every present high block is positive and every present low block negative. The radial value is $(1+\ell t)(1-mt) f'_s(t)/n$. Equivalently the radial first derivative of the potential has the sign of $f_s$, by differentiating $mA^{-d+1}+\ell B^{-d+1}$.

The Morse index is **$\ell-1$** for an ascending root and **$\ell$** for a descending root. At a fold there are $\ell-1$ negative directions, one zero, and degree zero by local cancellation of the two ordinary roots. No companion is a minimum. If $\ell=1$ its only possible radial sign is negative. In all other cases there is a negative low direction. For $s>D$ there are $2^n-n-1$ equilibria including the center, with $\binom n j$ companions of index $j$ for $1\le j\le n-2$. This exponential count concerns saddles alone apart from the center.

On a large sphere and on small spheres about each site the gradient is homotopic to the inward radial map of degree $(-1)^D$. Subtracting the small spheres gives total degree $(-1)^D(1-n)$. For $s<D$ the center contributes $(-1)^D$, the $n$ vertex roots each contribute $(-1)^{D-1}$, and every fold family contributes zero. For $s>D$,
$$
 1+\sum_{m=2}^{n-1}\binom nm(-1)^{n-m}=(-1)^D(1-n).
$$
At $s=D$ the only companions have $2\le m\le j=\lfloor D/2\rfloor$, all descending. The center is isolated by the classification. Subtracting the companion sum and telescoping Pascal's identity yields
$$
 \boxed{\ \operatorname{ind}_0=-\sum_{m=0}^{j}(-1)^{n-m}\binom nm
 =(-1)^{D+j}\binom D j.\ }
$$
In particular $D=3$ gives $+3$ and no companions. An even leading quadratic map with zeros on the sphere cannot determine degree by parity alone.

### 3.4 Four-dimensional checks

For $D=4,\ m=2$, $A=4-6t+6t^2,\ B=4+4t+6t^2$. At $\alpha=2$ the cleared polynomial is
$$
 B^2(1-2t)-A^2(1+3t)=-20t^2(9t^3-6t^2+13t-3).
$$
The cubic has discriminant $-57375$ and one real root in $(31/125,249/1000)$. Ten companions of Morse index three give $+6-10=-4$. At $\alpha=1$, all coefficients of $P_3$ for $m=2$ are negative. There are **five vertex-ray companions**, a central maximum and no edge companions. At $\alpha=19/10$ the polynomial $B^{39}(1-2t)^{20}-A^{39}(1+3t)^{20}$ has signs $-,+,-$ at $1/200,1/10,1/4$. Hence two roots per edge ray, ten of Morse index two and ten of Morse index three, in addition to the center and five vertex-ray roots.
