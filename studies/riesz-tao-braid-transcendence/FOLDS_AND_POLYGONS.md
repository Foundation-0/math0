# Where the exponent enters, and how a pentagon acquires three minima

A regular simplex with equal charges has a transcendental exponent at every interior onset towards a face of size $2\le m<(D+1)/2$. Allow two rational charges and $D=8,m=2$ already admits a fold at $s=6$ with relative charge $7/8$. Even with that freedom the rational exponents are locally finite for each fixed pair of group sizes.

**Five strictly convex planar sites suffice for three nearby strict minima at every positive distance exponent. Seven suffice for four.** I let the transverse critical point move as I varied the horizontal coordinate. Preserving both reflections had suppressed precisely that motion. The seven-site result improves on the eight sites required by the symmetric octic construction. The unrestricted minimum site counts remain open here.

I use $U_\alpha(p)=\sum q_i|p-a_i|^{-\alpha}$, $s=\alpha+2=2d$, and $q_i>0$. The planar constructions can depend on $\alpha$. Where I say fixed, the sites stay fixed through the perturbation at that exponent. The [earlier analysis](BRAID_ANALYSIS.md) supplies the two starting observations. The [verifier](verify_folds_and_polygons.py) produces the [certificate](FOLDS_AND_POLYGONS_CERT.json). It checks arithmetic, polynomial identities by bounded-degree interpolation and local enclosures. I give the analytical arguments separately. These are deductions relative to the earlier study, with no claim of priority.

## A. Why the simplex fold is transcendental

### Which quantity collides?

Write $n=D+1=m+\ell$, $\ell>m\ge2$. Use the centred vertices $e_i-\mathbf1/n$. On the ray let $y>1$ be the ratio of the large barycentric coordinate to the small one, so the coordinates are $y/(my+\ell)$ and $1/(my+\ell)$. By equilibrium they must be proportional to charge times squared distance to power $-d$. With $c=w_1/w_2$, squaring the two displacements gives

$$
 A=m(m-1)y^2+2\ell(m-1)y+\ell(\ell+1),\qquad
 B=m(m+1)y^2+2m(\ell-1)y+\ell(\ell-1),
$$

up to a common scale. Thus $V=B/A$, $cV^d=y$. At $c=1$ the first contact is at $\sigma_m=2\min_{y>1}\log y/\log V$. Here $1<V<y$ since $B-A=2(my+\ell)(y-1)$ and $A>2(my+\ell)$ for $y>1$.

### Why does varying the parameter matter?

Fix $d=a/b$ in lowest terms. Clearing positive powers gives $c^b B^a-y^b A^a=0$, linear in $c^b$. A repeated interior root is also a zero of

$$
 H=y(AB'-BA'),\qquad P_d=dH-AB.
$$

Indeed $f_d=d\log V-\log|y|$ has derivative $P_d/(yAB)$. At fixed rational $d$ the stationary quartic has rational coefficients and the required weight is algebraic. One must still select the positive branch, remove endpoints and test contact order. When $d$ itself varies, the degree of the cleared equation varies. Only the derivative equation has stayed quartic.

### Why only two possible conjugates?

The discriminants of $A,B$ are $-4\ell(m-1)n,-4m(\ell-1)n$. The threshold ratio tends to $(n-1)/2$ at 1 and to infinity at infinity. In $P_d(1+nu)/n^2$ the constant has the sign of $2d-(n-1)$, the leading coefficient is negative and the intermediate coefficients are

$$
 2(n-1)[d(2m+n)-n(2m-1)],\quad
 2mn[d(m+2n-3)-(3mn-m-2n)],\quad
 2mn^2(m-1)[d-2m-1].
$$

At the central value the linear term is positive, so $f_d$ rises above zero just to the right of 1. The minimum ratio is attained inside and strictly below the central value. It exceeds $m-1/2$ since at or below that bound every coefficient is nonpositive with negative constant. For the middle bracket the excess of the subtracted term over the first term at that bound is $(m-1)(2\ell+3)/2$.

At the minimum exponent $d$, $f_d$ falls from zero at 1 and returns to zero at the interior contact. There must be an earlier stationary point with negative value. The quartic is negative at zero and at either infinity, positive at $-\ell/m$ where it equals $(2d-1)(\ell n/m)^2$. This accounts for all four roots, each simple. The contact is unique and quadratic. On $(-\ell/m,0)$ the stationary point is a minimum with value below $-\log(\ell/m)<0$ because the derivative denominator has reversed sign.

If $d=a/b$ were rational, every conjugate of the contact $y_+$ would satisfy both the quartic and $B^a=y^b A^a$. Taking absolute values leaves only $y_+$ and possibly the outer negative root $y_-<-\ell/m$. Thus the degree is at most two, and in degree two $b$ is even.

### Where is multiplicative independence actually proved?

At contact the positive quantities are $y$ and $V$. Rational dependence of their logarithms is precisely $y^b=V^a$ for coprime positive $a,b$. One cannot assume these bases are rational and compare their prime lists. Bézout instead gives $v=y^{1/a}=V^{1/b}=y^iV^j$ for $ai+bj=1$, in the same field as $y$. Its degree is one or two.

By Gauss's lemma the leading coefficient of the primitive polynomial of $y$ divides $L=bm^2(m^2-1)$, from $bP_d$. So the denominator of its norm divides $L$. A prime appearing to order $e$ in the reduced denominator of the norm of $v$ forces $p^{ae}\mid L$. If that norm is integral but the quadratic trace has denominator $k>1$, then $\operatorname{Tr}(v^a)$ has denominator exactly $k^a$. The recurrence $S_0=2,S_1=T,S_j=TS_{j-1}-NS_{j-2}$ is monic in $T$ for $j\ge1$, with $N$ integral. Clearing denominators leaves the leading numerator a unit at each prime of $k$. The trace of $y$ has denominator dividing $L$ too.

Thus in every nonintegral case $2^a\le k^a\le L<2am^3\le2a^4$, using $a\ge m$ and $b<2a/m$. The inequality fails from 18 on by comparing successive ratios. For $2\le m\le a\le17$, $1\le b<a$, $2a>(2m-1)b$ and $\gcd(a,b)=1$, exact division leaves only $(m,a,b,k)=(i,i,1,2)$ for $i=2,3,4$. This already excludes quadratic nonintegers.

### Why can the integral cases be closed?

For positive $y$, $V<(m+1)/(m-1)$ by $(m+1)A-(m-1)B=2n((m-1)y+\ell)$. On the whole real line $V<4$ by the positive leading coefficient and discriminant $-4n(9\ell m-16\ell-m)<0$ of $4A-B$. In degree two, $a$ is odd, $b$ even, and both $v_+$ and $-v_-$ are in $(1,2)$. Integral trace forces $v_-=-v_+$, giving $y_-=-y_+$ and identical ratios. Stationarity at both arguments would make $V(y)-V(-y)$ have a double positive zero. Its numerator is $4ny(\ell(\ell-1)-m(m-1)y^2)$, whose nonzero roots are simple.

For integral rational $v$ only $v=2,m=2,b=1$ remains. With $p=my/(my+\ell)$,

$$
 G=2V/(V-1)=m+(n-1)/(y-1)+p,\qquad
 -yG'=(n-1)y/(y-1)^2-p(1-p).
$$

Here $G=4$ and $-yG'=4/a>3/4$ since $(n-1)/(y-1)=2-p>1$. This leaves $a=2,3,4,5$. For the half-integers the same positive bound on $V$ leaves $3/2,5/2$ for $m=2$ and $3/2$ for $m=3,4$. Substituting $y=v^a$, all eight resultants in $\ell$ of $B-vA$ and $aH-AB$ are nonzero. The certificate records each unscaled value. This finishes the rational obstruction.

### Where does transcendence enter?

Were $d$ algebraic irrational, the quartic would make $y$ algebraic, hence also $V>1$. [Gelfond–Schneider](https://mathworld.wolfram.com/GelfondsTheorem.html) would make $V^d=y$ transcendental. That contradiction, together with the rational obstruction, proves the claim for $2d$ and its translate $2d-2$. This last implication uses an external theorem.

[FoldArithmetic.lean](FoldArithmetic.lean) imports only `Init`. It checks the small denominator cut-off, the complete finite sieve and the eight modular obstructions by kernel reduction. For the latter, clear $y=N/D$ and form $F=kB-jA=f\ell^2+g\ell+h$ for $v=j/k$. Modulo 101, $f$ is a unit. Replace $f\ell^2$ by $-g\ell-h$. The resulting scaled stationary remainder $r+t\ell$ has $fr^2-grt+ht^2\ne0$ in every row. This is the quadratic resultant, so the integer resultant cannot vanish. The three declarations print empty axiom dependencies. The conjugate analysis, passage from arithmetic to field statements and Gelfond–Schneider are outside those declarations.

## The two neighbouring exponent problems

### Rational weights give an exact decision procedure

For any specified reduced $d=a/b>1$, isolate all real roots $y>1$ of $aH-bAB$. Retain simple roots for ordinary folds. For each irreducible factor containing such a root reduce $y^b(A/B)^a$ in the quotient field. **Exactly** the positive rational constants whose coprime numerator and denominator are both perfect $b$th powers give rational charges. Take the positive $b$th root to recover $c$. The rule follows by raising $c=y/V^d$ to power $b$ and works for irrational contact coordinates too. The sign of $P_d'$ distinguishes a local minimum of $c(y)$ (negative) from a maximum (positive). Multiple stationary roots require a separate higher-order test. With rational $c>0$, algebraic irrational $d$ is again excluded by the quartic and Gelfond–Schneider.

* For $(m,\ell)=(2,7)$, $d=3$, $P_d=-12(y-7)(y+2)(y^2+7y-14)$. At $y=7$, $V=2$, $P_d'=-9072$, $c=7/8$. This is a local minimum of the weight and a simple exponent fold as $\log V>0$. The verifier searches $2\le m\le5$, $m<\ell\le15$, coprime $1\le v<u\le16$ for $y=u/v$ and integral $2\le d\le16$.
* At $(m,\ell)=(2,3)$, $d=2$, the stationary polynomial factors as $-12(y-1)(y^3+2y^2-7y-6)$. After discarding the centre the weight resultant is proportional to $64c^3+272c^2-223c-96$. There is one positive root, in $(0,1)$, and none modulo 7. Thus $s=4$ is forbidden for rational weights on this ray.

**Why rational exponents cannot be dense at fixed $m,\ell$.** On a bounded $d$ interval, the quartic has integer coefficients $O(b)$ after clearing. Eliminating $y$ against $B-XA$ gives a nonzero integer polynomial of degree at most four in $X$, coefficients $O(b^2)$ by the Sylvester determinant. The quadratics are coprime by their difference and positivity. Its roots include $V$ and all conjugates. If $c$ is rational, $V=v^b$ with $v=(y/c)^i V^j>1$ by the same Bézout formula. Its degree is at most four.

An elementary height bound suffices. If the primitive polynomial of $v$ has leading coefficient $A_*>0$ and roots $v_i$, then $A_*^b\prod_i(X-v_i^b)$ is primitive. Up to sign it is the resultant against $T^b-X$. Modulo any prime the first polynomial stays nonzero and the second is monic with indeterminate constant term, so the resultant stays nonzero even if the first degree drops. This primitive polynomial is a power of the primitive polynomial of $V$, of multiplicity at most four. Hence $A_*^b\le (C b^2)^4$ by Gauss's lemma. For unbounded $b$ one must eventually have $A_*=1$. The root bound gives $|v_i|\le(1+C b^2)^{1/b}$. Only finitely many monic integer polynomials of degree at most four have roots bounded by 2, by their elementary symmetric functions. None of their real roots strictly above 1 can obey the shrinking bound indefinitely. Thus denominators are bounded on every bounded interval. No uniform assertion over varying dimensions is needed.

### Cross-polytopes and cubes, dimensions 3 through 24

Take the ray $x$ times a proper face centre, $0<x<1$. For the cross-polytope with vertices $\pm e_i$, the centre has $k$ entries $1/k$. For the cube with vertices $(\pm1,\ldots,\pm1)$ it has $k$ entries 1. Other coordinates vanish. In each case $1\le k\le D$. The stabiliser fixes only this line, so radial stationarity is full stationarity. Let $c$ now denote the ratio of squared centre radius to squared vertex radius. Divide the vertex projection by the centre length and call it $v$. The equation after removing a common positive factor is

$$
 F(x,d)=\sum_v w_v(v-x)R_v^{-d}=0,\qquad R_v=1+cx(x-2v).
$$

| Family | $c$ | $v$ and multiplicity $w_v$ | Interior onset | Central onset | Vertex |
|---|---|---|---:|---:|---:|
| $\beta_D$ | $1/k$ | $1,-1$ each $k$, zero $2(D-k)$ | 77 | 198 | 22 |
| $Q_D$ | $k/D$ | $(k-2j)/k$ with $2^{D-k}\binom{k}{j}$, $0\le j\le k$ | 169 | 106 | 22 |

These are counts of symmetry types. In the checked range, excluding vertices, the interior cases are exactly $3k<D+2$ for the cross-polytope and $3k>D+2$ for the cube. A central onset has infimum $d=D/2$ at the excluded origin. The vertex ray reaches all the way down to the physical lower endpoint $d=1$ in the sense that roots occur for $d$ arbitrarily close above 1. Indeed the linear coefficient is negative there and a positive sample already exists at 1. These statements classify the **first onset**, without enumerating all subsequent stationary branches.

To see why the tests suffice, divide $F$ by $\sum w_v R_v^{-d}$. Its derivative in $d$ is the covariance of $v$ and $-\log R_v$ under the tilted weights, strictly positive for $x>0$ by pairing unequal projections. After division by total vertex count the linear coefficient of $F$ is $2d/D-1$. At $d=D/2$ its cubic coefficient is

$$
 \frac{D(D+4)c}{6}\left((D+2)c^2\mathbb E[v^4]-\frac3D\right)
$$

with the original uniform vertex distribution. The bracket is $(D+2-3k)/(kD)$ or $2(3k-D-2)/(kD^2)$ respectively. Where this is nonpositive, the verifier proves strict negativity on the entire open ray at the central value, including the fifth-order cases. For any $c<1$, $F(1,d)<0$. This gives the central infimum in those rows.

Every interior row has two adjacent dyadics $d_-<d_+$ of spacing $2^{-42}$, a sample $x_*$ and a radius $h$. The checks give

* $F(\cdot,d_-)<0$ on $(0,1]$ and $F(x_*,d_+)>0$.
* $F(\cdot,d_+)<0$ off $[x_*-h,x_*+h]$ and $F_{xx}<0$ throughout that interval for the entire exponent bracket.

The first contact therefore occurs inside, with negative second derivative and strictly positive exponent derivative, and is unique. For example the numerators over $2^{42}$ are $10705655477746,10705655477747$ at $(\beta_5,k=2)$ and $6487725887267,6487725887268$ at $(Q_3,k=2)$. Each of the 246 closed brackets misses every rational $d$ of reduced denominator at most 10,000. This includes every rational $s$ of denominator at most 5,000.

**How the continuous sign is certified.** On a dyadic cell put $x=(i+z)/n$, $|z|\le1$, using $0<z\le1$ at the origin. Write $R=(A+Bz+Cz^2)/M$. Directed integer square roots and products enclose the dyadic power at zero. For $f=R^{-d}$, $Rf'=-dR'f$ gives the Taylor recurrence through degree 12. For $L=\max(4,\lfloor n/16\rfloor)$ require $E=A-L|B|-L^2C>0$. The absolute coefficient sum weighted by $L^j$ is at most $f(0)(A/E)^{\lceil d\rceil}$ by the binomial majorant. Multiply by the absolute linear-factor bound and divide by $L^{13}$ for the tail. At the origin divide out the known first, third or fifth power of $z$ before checking the sign. The tail bound still applies for $0<z\le1$. Failed cells bisect. The curvature enclosure uses the direct summand

$$
 w_v(v-x)dc\left(4c(d+1)(v-x)^2R_v^{-d-2}-6R_v^{-d-1}\right).
$$

In contrast to the two-distance simplex, several different powers survive the two equations $F=F_x=0$. The simplex argument supplies no algebraic quartic for the location here. Even for three distances, solving for two ratios of powers as functions of $x,d$ leaves the algebraicity of $x$ unresolved. **The arithmetic type beyond the denominator exclusion is open in this study.** No algebraic example was certified and the finite brackets cannot establish transcendence.

## B. Why a positive sextic can survive at arbitrarily small exponent

### What had the four-site search established?

The convex quadrilateral witnesses near $11.354$ and the negative searches through 10 concern particular searches. They provide no lower bound on the exponent for general quadrilaterals. In two dimensions $\alpha=2$ is inverse square. The harmonic limit is at zero. The new construction uses the positive trace available at every $\alpha>0$.

### What does the squared-direction lift control?

Normalise unit-circle charges to sum one and work with $G=(U_\alpha-1)/\alpha$. At a balanced origin, $H G=s\mathbb E[uu^t]-I$ for site direction $u=(X,Y)$. Under both coordinate reflections $y=0$ is stationary transversely. Put $T=X^2$. Vanishing horizontal curvature gives $\mathbb E T=1/s$, leaving vertical curvature $s-2=\alpha$. In the squared direction $c_2=-h$, $h=(s-2)/s$. The order-two Kac–Murdock–Szegő (KMS) extremum $\rho=1/h-2h$, $W=2\rho/h$ has $\rho>1$ only for $0<h<1/2$. Its $c_4=2h^2-1$ forces zero variance of $T$. The quartic is strictly negative, since

$$
 G_{xxxx}=s\big[(s+2)(s+4)\mathbb E T^2-6(s+2)\mathbb E T+3\big].
$$

Cancelling it instead requires $c_4/c_2=(4-s)/(s+2)<1$. The literal KMS progression already fails here, including at order three. What transfers is the moment problem after squaring the directions.

### What do the extra controls buy?

Expanding $(1-2Xx+x^2)^{-\alpha/2}$ shows that the first $r$ even derivatives vanish precisely when

$$
 m_j=\mathbb E T^j=\prod_{i=0}^{j-1}\frac{2i+1}{s+2i},\qquad 1\le j\le r.
$$

For the orders used here ($r\le4$) the verifier substitutes the moments directly. The equations are triangular with strictly positive diagonal. For $r=1$ the constant $T=1/s$ needs four sites and cannot also cancel the quartic. To cancel orders two and four and subsequently prescribe both of them requires two independent even controls.

The six-site rule has $T=1/(s+2),1$ with mass $2/[s(s+1)]$ at 1. Moving the internal node $t$ and the endpoint mass $w$ has moment Jacobian of magnitude $(1-w)(1-t)^2$. The fixed eight-site rule has $T=0,1/s,1$ with mass $2/[s(s+2)]$ at 1, and the middle mass follows from $m_1$. Two free masses give the Vandermonde determinant up to sign. Distinct sign choices in each orbit share mass equally. In both cases $K=G_{xxxxxx}/120$ is positive, respectively

$$
 K_6=\frac{(s-1)(s+1)(s+6)(s+8)}{60(s+2)},\qquad
 K_{8f}=\frac{(s-2)(s-1)(s+6)(s+8)}{60s}.
$$

### What happens when the transverse point can move?

Keep reflection in the vertical axis. Let $z_j=\mathbb E Y^j$, with $z_0=1,z_1=0$. Write $g(x)=G(x,y(x))$, where $G_y=0$ and $y(0)=0$. Since $G_{yy}=\alpha$ when $G_{xx}=0$, the implicit function theorem gives $y(x)=u x^2+O(x^4)$. Here $u$ is a scalar bend coefficient. At the origin

$$
 G_{xxy}=-s(s+2)z_3,\quad u=-G_{xxy}/(2\alpha),\quad
 g^{(4)}=G_{xxxx}-3G_{xxy}^2/\alpha.
$$

The negative correction is important. Put

$$
 z_2=1-1/s,\quad z_3=\frac{2\alpha u}{s(s+2)},\qquad
 z_4=1-2/s+\frac{3}{s(s+2)}+\frac{12\alpha u^2}{s(s+2)(s+4)}.
$$

This sets $g''=g^{(4)}=0$. For the pentagon choose $u=1/2$. Four moments determine a rule with one prescribed endpoint and two interior nodes. One vertical site and two horizontal pairs are five distinct points on a circle, all exposed. The sextic coefficient of $g$ equals $[x^6]G(x,ux^2)$ because $G_y(x,ux^2)=O(x^4)$ and the change in value is $O(x^8)$ at fixed exponent. The next section proves this coefficient strictly positive for every $s>2$.

### Can the same mechanism reach order eight?

For the seven-site rule choose $u=-1/2$ and use the same first four moments. Additionally prescribe

$$
 z_5=\frac{4u(s-2)(s^2+7s+30u^2+6)}{s(s+2)(s+4)(s+6)},
$$

$$
 z_6=\frac{s^5+17s^4+(36u^2+89)s^3+(252u^2+127)s^2+
 (1680u^4-360u^2-90)s-3360u^4-576u^2-144}{s(s+2)(s+4)(s+6)(s+8)}.
$$

For $C_j(u)=[x^j]G(x,ux^2)$ these choices solve $C_6=\partial_u C_6=0$, taking the partial derivative **with the measure held fixed**. The second equation kills the transverse residual of order four because $\partial_uG(x,ux^2)=x^2G_y(x,ux^2)$. Consequently $y(x)=ux^2+O(x^6)$, so the reduced octic is exactly $C_8$. The coefficient check below gives $C_8>0$. This is a different construction from the progression of KMS Fourier coefficients.

**Proof of feasible moments and signs for both polygons.** Let $n=2,3$ respectively and $R=\prod_{j=0}^4(s+2j)$. In both cases the verifier checks positive leading minors of

$$
 R(z_{i+j})_{0\le i,j\le n},\qquad R(z_{i+j}-z_{i+j+2})_{0\le i,j<n}.
$$

Write $L_j=z_j-z_{j+1}$. In the inner product from $L$ on degree $<n$ polynomials, both $L((1-Y)p^2)$ and $L((1+Y)p^2)$ are strictly positive for nonzero $p$, by the two matrices. Their average gives positivity of $L$. Compressed multiplication by $Y$ is therefore symmetric with spectrum in $(-1,1)$. The constant is cyclic since its first $n$ iterates span, giving $n$ distinct eigenvalues. Equivalently they are the roots of $Y^n-\sum_{i<n}b_iY^i$, where

$$
 (RL_{i+j})_{i,j<n}\,b=(RL_{i+n})_{i<n}.
$$

Indeed the polynomial annihilates the constant under compression by the defining equations. Interpolate at these roots and $+1$ using the original moments. Division by $(1-Y)(Y^n-\sum b_iY^i)$ proves exactness through degree $2n$ by orthogonality. The weights equal integrals of squared cardinal polynomials and are strictly positive by the first matrix. The rule is smooth locally since the roots are simple. Extend the moments to degree $2n+2$ by $L_{n+j}=\sum b_iL_{i+j}$ for $j=n,n+1$ and $z_{j+1}=z_j-L_j$ at the corresponding indices.

For reproducibility, expand the power of $1-2Xx+(1-2uY)x^2+u^2x^4$ in $G$. Each term of $C_{2r}$ with $h+t+2f=r$ contributes

$$
 \frac{(-1)^k(\alpha/2)_k\,4^h u^{2f}}{\alpha(2h)!t!f!}
 \mathbb E[(1-Y^2)^h(1-2uY)^t],\qquad k=2h+t+f
$$

where the factorial with subscript is rising. Cancel $\alpha$ before specialising at zero. Denote $\det(RL_{i+j})_{i,j<n}$ by $\delta$. The final sign polynomial is $R\delta^2 C_{2n+2}$. Each $Rz_i$ initially has degree at most five, so Cramer's numerators and $\delta$ have degree at most $5n$. Each extension costs at most one more $\delta$ in the denominator. The scaled sign polynomial has degree at most $5+10n+2n+1\le42$, including the jet factor. Lower zero identities and the minors obey the same bound. Values at $s=2,\ldots,45$ suffice for exact interpolation. For the minors, $\delta$ and the final sign polynomial the certificate gives the coefficients in ascending powers of $s-2$. All are nonnegative with positive constants. Both unscaled leading coefficients tend to $1/2$. This proves positivity on the full half-line. The symmetric identities above use 36 integer inputs, with cleared degrees below 30 by the displayed products.

**Why seven here?** With one reflection and these moment constraints the rank of the first matrix requires at least $n+1$ ordinates. The second requires at least $n$ interior ordinates, each costing two sites. Thus $2n+1$ is sharp for these data. In fact for bounded $u$ approaching $s=2$ with the displayed moment formulas both matrices retain full rank by continuity, since the limiting moments are those of a uniform direction. This argument does not impose those moments on arbitrary polygons.

### Why do the claimed minima actually exist?

First finish the two-reflection octic comparison. Matching $m_1,m_2,m_3$ with $T=0,t,1$ gives

$$
 t=\frac{3}{s+4},\qquad
 (w_0,w_t,w_1)=\left(\frac{2(s-1)(s+1)}{3s(s+2)},
 \frac{(s-1)(s+4)^2}{3s(s+1)(s+2)},\frac6{s(s+1)(s+2)}\right).
$$

Here $K=(\partial_x^8 G)/7!=(s-1)(s+1)(s+8)(s+10)(s+12)/(840(s+4))>0$. Three controls are available since $t=(m_2-m_3)/(m_1-m_2)$ and the masses follow by interpolation. The site count is eight. With at most two $T$ nodes the fourth moment must be strictly below the target if the first three match. Indeed the target moments through four integrate the density proportional to $T^{-1/2}(1-T)^{(s-3)/2}$ by integration by parts. The square of the monic quadratic vanishing on the nodes has positive target integral and zero discrete integral. Only the fourth moment can differ. At least three nodes therefore are needed, and even the cheapest three require two axial pairs and four obliques. Eight is minimal within the two-reflection unit-circle positive-octic model.

For all the models let $2r+2$ be the first positive even order, $r=2$ or $3$, and $K=g^{(2r+2)}(0)/(2r+1)!$ at the initial configuration. Prescribe the lower coefficients of $g'$ to agree through degree $2r-1$ with

$$
 K x\prod_{j=1}^r(x^2-j^2\epsilon^2).
$$

For $r=2$ this means $g''=4K\epsilon^4$, $g^{(4)}=-30K\epsilon^2$. For $r=3$ the derivatives of orders two, four and six are $K(-36\epsilon^6,294\epsilon^4,-1680\epsilon^2)$. The two-reflection rules have the independent moment controls just derived. For one reflection keep $z_1=0$, prescribe $g''=J$ via $1-z_2=(1+J)/s$, and put $z_3=2u(\alpha-J)/(s(s+2))$ to keep the bend. Solve for $z_4$ via the reduced fourth derivative and for seven sites keep $z_5$ fixed and solve for $z_6$ via $6!C_6$. Each new even moment enters with nonzero coefficient from the highest even power of $X$, since $X^2=1-Y^2$. The moment inequalities are strict, so the rule persists with positive weights. No count of parameters alone would guarantee this.

For each fixed $\alpha>0$, transverse curvature stays positive locally. Taylor expansion gives $g'(\epsilon z)/(K\epsilon^{2r+1})\to z\prod_{j=1}^r(z^2-j^2)$ in $C^1$ on compact intervals. All roots are simple, the slopes in increasing order are $(24,-6,4,-6,24)$ or $(720,-120,48,-36,48,-120,720)$. At a positive slope the reduced second derivative is positive. It is the Schur complement of the positive transverse entry, proving positive definiteness of the full Hessian. This gives three minima for five, six and fixed eight sites, and four for seven and movable eight sites, for every positive exponent. The configurations remain strictly convex on the unit circle. The argument makes no assertion that these are all the minima.

## At zero and on the way to zero

For general total charge subtract $\sum q_i$ before dividing by $\alpha$. The limiting function $V_0=-\sum q_i\log|p-a_i|$ has distributional Laplacian $-2\pi\sum q_i\delta_{a_i}$, hence is superharmonic and harmonic off the charges. For $r_i=p-a_i$, $R_i=|r_i|^2$,

$$
 \nabla V_0=-\sum q_i r_i/R_i,\qquad
 H V_0=\sum q_i(2r_ir_i^t/R_i^2-I/R_i).
$$

The trace vanishes. The harmonic mean-value property excludes even a degenerate strict local minimum. Positive poles cannot be minima. For positive exponent the exact identity is $\operatorname{tr}H U_\alpha=\alpha^2\sum q_i R_i^{-1-\alpha/2}$. At the constructed wells the sum tends to one for the normalised families approaching the origin. A trace estimate alone does not give a lower bound for either eigenvalue.

**A specified path.** Use the sextic prescriptions above with $\epsilon=\alpha\downarrow0$ and the unperturbed $K$ at each exponent. The following equivalents are for the raw $U_\alpha$. In each row $\lambda_{\max}\sim\alpha^2$ at each of the three wells. Let $b$ denote the height of the intervening saddle above the indicated well.

| Family | $K$ | $\lambda_{\min}$ centre | $\lambda_{\min}$ each outer | $b$ centre | $b$ each outer |
|---|---|---|---|---|---|
| Five | $\sim3$ | $\sim12\alpha^5$ | $\sim72\alpha^5$ | $\sim(11/4)\alpha^7$ | $\sim(27/4)\alpha^7$ |
| Six | $\sim1$ | $\sim4\alpha^5$ | $\sim24\alpha^5$ | $\sim(11/12)\alpha^7$ | $\sim(9/4)\alpha^7$ |
| Eight fixed | $\sim2\alpha/3$ | $\sim(8/3)\alpha^6$ | $\sim16\alpha^6$ | $\sim(11/18)\alpha^8$ | $\sim(3/2)\alpha^8$ |

Here is why this joint limit is legitimate despite the collapsing transverse curvature. The circle rules remain smooth at zero by the strict moment tests and explicit nodes. Away from the poles $G$ extends analytically, with uniformly bounded jets. The changes in moments are $O(K\epsilon^2)$, hence the coefficient of $x^5$ along the prescribed parabola in the derivative changes by $O(K\epsilon^2)$. The direct remainder in the value is $O(\epsilon^8)$ by reflection. For the pentagon $G_y(x,ux^2)=O(\epsilon^4)$ on $x=\epsilon z$ and $G_{yy}=\alpha+O(\epsilon^2)$ there by evenness in $x$ and $J=O(\epsilon^4)$. Write $y=ux^2+\epsilon^3 v$. Dividing the transverse equation by $\epsilon^4$ gives a smooth equation in $z,v,\epsilon$ with limiting $v$ derivative 1. Thus $v$ and its first two $z$ derivatives stay bounded on compact intervals by implicit differentiation. The extra change of value is $O(\epsilon^7)$ in $C^2_z$, negligible against $K\epsilon^6$ for the pentagon. For the other two families the transverse solution is identically zero, and $\epsilon^8=o(K\epsilon^6)$ even for the fixed eight.

Consequently the scaled value difference divided by $\alpha K\epsilon^6$ tends in $C^2_z$ to $z^6/6-5z^4/4+2z^2$. Its values at $0,1,2$ are $0,11/12,-4/3$. Its curvatures at the minima are $4,24,24$. The raw transverse entry is asymptotic to $\alpha^2$, as is the trace, so the larger eigenvalue has that equivalent. The determinant equals transverse entry times reduced curvature, giving the table. These are local saddle barriers. Within the local strip any path between adjacent wells must cross the saddle abscissa, where the transverse minimum is on the reduced curve. The curve attains the bound. The global escape problem and other rates of choosing $\epsilon$ are separate questions.

## Exact witnesses and independent replay

The rational input list records sites, charges and trial centres to denominator $10^{48}$. For discovery I tested $u=-1/2,-1/4,0,1/4,1/2$ in the moment equations at $\alpha=1,2$, then checked the two selected signs on the entire half-line. To generate trial data I used the prescriptions above with $\epsilon=3/250$, solved the low-degree moment rules, located stationary points numerically and rounded. The rounded data define new exact polygons. None of the proof of enclosure assumes that rounding preserves a critical point or exact unit radii.

For $\alpha=1/2,1,2,4$ the verifier checks five configurations each, all charges positive, every nonincident vertex strictly to the left of each directed edge, and pairwise disjoint boxes within each list of wells. The half-width in both coordinates is $10^{-21}$. It encloses the gradient and Hessian of $G$ using rational intervals, taking integer roots after scaling to bound $R^{-d}$ and $R^{-d-1}$ outwards. For centre $p$, box $B$ and inverse $C$ of the midpoint Hessian at $p$, it verifies

$$
 \|C\nabla G(p)\|_\infty/10^{-21}+\|I-C H G(B)\|_\infty<10^{-3}.
$$

This bounds the Krawczyk image strictly inside $B$ and makes $x\mapsto x-C\nabla G(x)$ a contraction there. In each of **68 minimum boxes** the first principal minor and determinant are positive throughout. The reported lower margin uses determinant divided by trace for the normalised Hessian. At zero, the same test with the logarithmic derivatives certifies a saddle in a box about the origin for each of the 20 rounded configurations, with negative determinant. These checks hold the rounded sites and charges fixed while changing the kernel. The scaling table instead follows a moving family. The mean-value argument covers every point of every logarithmic example.

## Five neighbouring tests

| Lens | Exponent problem | Planar problem |
|---|---|---|
| Phase boundaries | The fourth moment decides which side of the central exponent to investigate. The continuous sign test includes the zero cubic. | The transverse entry is positive for every positive exponent and vanishes at zero in the limiting configurations. |
| Logarithms and dual variables | The derivative of a logarithm fixes the polynomial degree. The height argument bounds denominators even as the weight varies. | Subtracting total charge and dividing by the exponent recovers a harmonic potential away from its poles. |
| Modes | Three or more distance levels remove the direct two-base argument. | Keeping the odd vertical moments permits the bend that the second reflection forbids. |
| Defects | A discriminant can include the excluded centre. A dyadic enclosure cannot decide irrationality. | Omitting the transverse residual would give a spurious octic. The partial derivative condition removes it. |
| Opposite constructions | Compare $7/8$ in dimension eight with the cubic obstruction in dimension four. | Keep both reflections for eight sites, then release one and prescribe the transverse motion for seven. |

## What I missed in the first comparison

I had treated the companion polynomial and the squared-direction Gram matrix as the outcomes of bringing the Moran–Cordella and Tao problems together. That put the two further questions in the same pass as the constructions which exposed them. I had cleared the exponent to build the companion, so I needed to ask what happened to its degree if I varied the exponent again. I had squared the directions to retain the even moments, so I needed to ask which movements of a critical point I had excluded by imposing both reflections. The first question led to a fixed quartic and the arithmetic of its conjugates. The second led to a transverse derivative and, eventually, the pentagon.

What I would carry into the next comparison is the rank of the map from admissible variations to the equations being controlled, with the eliminated conditions written alongside it. A polynomial at a given exponent does not vary in a fixed degree when that exponent changes. A list of moments sufficient to prescribe a horizontal jet may lose the equation that determines the transverse displacement. Both losses are testable before proposing a transfer.

## Replay

The verifier uses only the Python standard library. The three isolated modes below give the same bytes. The finite Lean proofs were checked with Lean 4.37.0.

```bash
python3 -I -B verify_folds_and_polygons.py
python3 -I -O -B verify_folds_and_polygons.py
python3 -I -B -W error verify_folds_and_polygons.py
sha256sum FOLDS_AND_POLYGONS_CERT.json
lean FoldArithmetic.lean
```

Certificate SHA-256 `4043d753188291c23538fd458cb1d20ed223cb656b6e78c35e8e16cc7ab2a0f6`.
