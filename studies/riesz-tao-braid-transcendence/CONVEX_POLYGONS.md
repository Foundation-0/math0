# How many wells can we put together on a convex polygon?

**For each integer $m\ge3$, each $\alpha>0$ and each $\eta>0$, positive charges on $2m-1$ distinct sites of the unit circle can have $m$ strict planar minima in a ball of radius $\eta$.** We can keep one reflection. Keeping both coordinate reflections, $2m$ sites suffice, and the ball can be centred at the origin. All the minima constructed here have positive definite Hessian. All sites are exposed.

There are two different ways of bringing the minima together. One unfolds a single flat point of order $2m$. The other brings a group of sites and wells towards the same point of the circle. The first works at every exponent with both reflections. With one reflection I prove it for every fixed $m$ at sufficiently small positive exponent, and for $m=3,4,5$ throughout the positive half-line. The second gives the stated quantifiers in full. Whether a single centred flat point works with $2m-1$ sites for all larger orders and exponents remains open here.

Let $U=\sum q_i|p-a_i|^{-\alpha}$, $G=(U-\sum q_i)/\alpha$, $s=\alpha+2$ and $\lambda=\alpha/2$. Charges on the centred circle sum to one unless indicated. Write $(X,Y)$ for the random site, $p=(x,y)$. I use $G$ for the construction and $U$ for the rates.

## 0. Which data does the site count measure?

At a balanced origin $D^2G=s\,\mathbb E[aa^t]-I$, with trace $\alpha$. If $x$ is the flat direction, the transverse curvature is positive. Reflection $x\mapsto-x$ gives an even transverse critical curve $y(x)$. Imposing the second reflection forces $y(x)=0$. The derivatives on the two curves agree at second order and can already differ at fourth order.

For a reflection in the vertical axis write $\zeta=Y+iX$. Its $j$th circular moment is real and equals $\mathbb E T_j(Y)$ with $T_j$ the Chebyshev polynomial. The change from powers to these polynomials is triangular with nonzero diagonal. The Gram matrix of $1,\zeta,\ldots,\zeta^{2n}$ is Toeplitz. Shift the exponents to $-n,\ldots,n$ and take sums and differences of opposite frequencies. The cosine block spans polynomials of degree at most $n$ in $Y$, the sine block spans $X$ times polynomials of degree below $n$, and reflection makes the blocks orthogonal. Thus full rank means precisely

$$
 (z_{i+j})_{0\le i,j\le n}>0,\qquad
 (z_{i+j}-z_{i+j+2})_{0\le i,j<n}>0,\qquad z_j=\mathbb E Y^j .
$$

Here $>0$ denotes positive definiteness. A discrete measure factors the Gram matrix through a Vandermonde matrix with one column per site. Consequently these moments require at least $2n+1$ sites. They also suffice.

Indeed, form $L(f)=\mathbb E[(1-Y)f]$ and let $P_n$ be its monic orthogonal polynomial. The two forms $L((1\pm Y)p^2)$ are positive on nonzero polynomials of degree below $n$. Compressed multiplication by $Y$ therefore has spectrum in $(-1,1)$. The constant is cyclic, so its $n$ eigenvalues are simple and are the zeros of $P_n$. Interpolate at these zeros and $+1$. Division by $(Y-1)P_n$ proves exactness through degree $2n$. Squaring the cardinal polynomials proves positivity of all weights. The roots and weights vary smoothly under small moment changes. Lifting interior ordinates in pairs gives $2n+1$ sites. This is the Radau rule used below with $n=m-1$.

This explains the five and seven in the [earlier constructions](FOLDS_AND_POLYGONS.md). The lower bound assumes the indicated full moment data. Merely counting local minima imposes no such Gram matrix.

## 1. Why do both reflections give exactly $2m$ in the centred model?

With $T=X^2$ the cancellation conditions through order $2m-2$ are

$$
 \mathbb E T^j=\mu_j=\frac{(1/2)_j}{(s/2)_j},\qquad 0\le j<m,
$$

where $(a)_j$ is the rising factorial. These are the moments of the beta probability measure $\mu$ with density proportional to $T^{-1/2}(1-T)^{(s-3)/2}$. Indeed the coefficient of $x^{2j}$ in $G(x,0)$ for $j>0$ is

$$
 \sum_{k=0}^j\frac{(-1)^{j+k}(\lambda)_{j+k}4^k\,\mathbb E T^k}
 {\alpha(2k)!(j-k)!}.
$$

Substitution leaves a constant times the alternating binomial sum of $(\lambda+k+1)_{j-1}$, a polynomial of degree $j-1$. It vanishes. The last coefficient is positive. Thus the sign at order $2m$ is the sign of the excess in moment $m$.

Take $b=0$ for odd $m$, $b=1$ for even $m$, and $l=(m-1-b)/2$. Include $1$, include $0$ if $b=1$, and use the $l$ zeros of the monic orthogonal polynomial $P_l$ for $T^b(1-T)\,d\mu$. Division by $T^b(1-T)P_l$ gives exactness through $m-1$. For an interior weight integrate $T^b(1-T)(P_l/(T-t_i))^2$, for an endpoint integrate $P_l^2$ times the factor vanishing at the other endpoint if present. These nonnegative tests isolate the weights within the exact range. The same argument works for nearby lower moments by continuity. The test $T^b(1-T)P_l^2$ has leading coefficient $-1$, so its strictly positive integral is exactly the excess. Each interior orbit costs four sites and each endpoint two, giving $2m$.

Conversely, the product of the factors $T$ and $1-T$ for endpoints present and $(T-t_i)^2$ for all interior nodes has degree $N/2$. It integrates to zero on the rule and positively on $\mu$. Thus $N/2\ge m$. This sharpness statement is for the centred two-reflection cancellations.

## 2. How does one reflection yield a positive leading term?

Fix $u$ and put $C_j=[x^{2j}]G(x,ux^2)$. Prescribe $\partial_u C_j=0$ and then $C_j=0$ for $1\le j<m$, differentiating at fixed charges and sites. The first equation controls $[x^{2j-2}]G_y$ on the parabola. To see the triangular system, expand

$$
 C_j=\sum_{h+t+2f=j}
 \frac{(-1)^k(\lambda)_k\,4^h u^{2f}}{\alpha(2h)!\,t!\,f!}
 \mathbb E[(1-Y^2)^h(1-2uY)^t],\qquad k=2h+t+f.
$$

The $z_{2j}$ term comes solely from $h=j$ and is independent of $u$. In the derivative the $z_{2j-1}$ term comes solely from $h=j-1,t=1$. Both pivots remain nonzero at zero after cancellation of $\alpha$. This solves for $z_1,\ldots,z_{2m-2}$. In particular $z_1=0$. The transverse residual is $O(x^{2m-2})$, so at fixed positive exponent transverse minimisation changes the value by $O(x^{4m-4})$, beyond the leading order.

At $\alpha=0$, $G$ becomes the negative logarithmic potential. Uniform angular moments solve the equations because the circular average is constant inside the disk. Uniqueness gives exactly those truncated moments. Their Radau lift is the regular $(2m-1)$-gon containing $i$ in physical complex coordinates. Indeed this polygon has all the required moments and the Radau construction is unique with that endpoint. Its first nonconstant logarithmic term is

$$
 \Re\frac{(-i)^{2m-1}(x+iy)^{2m-1}}{2m-1}.
$$

On the parabola $C_m=(-1)^{m+1}u$. Thus $u=(-1)^{m+1}/2$ gives strict positivity and full rank for every fixed $m$ near zero. With both reflections the limiting rule is the regular $2m$-gon containing $1$ by the same moment and uniqueness argument, so $[x^{2m}]G=1/(2m)$.

**The decic for all positive exponents.** The bend $1/2$ gives $C_5=-1621021249/1061195776$ at $\alpha=2$. Take $u=1/4$. The following finite polynomial proof extends the sign over the whole half-line. Set $R=\prod_{i=0}^6(s+2i)$ and $\delta=\det(RL(Y^{i+j}))_{i,j<4}$. Check the leading minors of the two matrices in §0 scaled by $R$, then $\delta$, then $R\delta^2 C_5$ after extending moments by the Radau recurrence.

For the degree bound, each occurrence of $z_d$ has $d\le k$, and $(\lambda)_k/\alpha$ contains all factors $s+2i$ for $0\le i\le d-2$. Induction in the triangular equations gives denominator dividing $\prod_{i=0}^{d-2}(s+2i)$ up to constants and numerator degree at most $d-1$, since the pivot has degree $d-1$ and all terms have $k\le d$ in the equation solving for $z_d$ (in the odd equation the top even term differentiates away). Thus $Rz_d$ has degree at most seven through $d=8$. Cramer's numerators and $\delta$ have degree at most 28. Each of the two further moments costs at most one more factor of $\delta$. The total degree is at most $7+56+9=72$. The verifier reconstructs the coefficients from $\alpha=0,\ldots,73$. Every listed polynomial has nonnegative coefficients and positive constant. The decic therefore works at every positive exponent. The earlier sextic and octic use $1/2$ and $-1/2$ respectively.

## 3. How do we turn the jet into actual minima?

Write $K=2m C_m>0$ at the original rule, using the straight line for both reflections. Define

$$
 P(z)=z\prod_{j=1}^{m-1}(z^2-j^2),\qquad F(z)=\int_0^z P(v)\,dv.
$$

Prescribe each lower coefficient of the value on the trial curve to equal its coefficient in $K\epsilon^{2m}F(x/\epsilon)$, keeping the transverse equations zero. The triangular maps and strict moment tests above allow these small changes. At fixed exponent the rescaled reduced value after subtraction of its central value and division by $K\epsilon^{2m}$ tends to $F$ in $C^2$ on compact intervals. This follows by Taylor expansion, the transverse residual estimate and the implicit function theorem. Each simple root of $P$ persists. The slope at integer $r$ from $1-m$ to $m-1$ is

$$
 P'(r)=(-1)^{m-1-r}(m-1+r)!(m-1-r)!.
$$

There are $m$ positive slopes. The reduced second derivative is the Schur complement of the positive transverse entry. This proves positive definiteness in the plane.

The weighted symmetries in the centred constructions are exact. The distinct second moments near the flat point force every orthogonal symmetry of the measure to preserve the coordinate axes. Odd cardinality excludes a half turn. Every symmetry must fix the circumcentre.

## 4. Can we collect more wells without solving every higher centred sign problem?

It suffices to put the three-well and four-well examples close to a short arc **on the unit circle**, then add two wells at a time. The location matters because an additional small pair produces its well near the boundary. I give the construction in detail since simply shrinking a polygon would lose the unit-radius statement.

### Moving the initial wells to an arc

Use $m=3,4$, $n=m-1$, and let $\sigma=1,-1$ respectively. For $c=\sigma\sqrt{1-h}$ with $h>0$ small put

$$
 \Phi(w)=\frac{w}{1-icw},\qquad p=h\Phi(w)+ic,\qquad w=x+iv.
$$

This last map preserves the unit circle and the vertical reflection. Take angular sites $\xi=X+iY$, weights $\omega$ summing to one, and physical charges $\omega h^\alpha/|1-ic\xi|^\alpha$ at their images. The physical potential in the new coordinates is exactly

$$
 (1+2cv+c^2|w|^2)^\lambda\mathbb E|w-\xi|^{-2\lambda}.
$$

At $w=0$ the physical point is $ic$. Its distance to the transformed site is $h/|1-ic\xi|$. At a balanced origin the trace of the Hessian of the transformed potential divided by $\alpha$ is $\alpha\mathbb E|1-ic\xi|^2=\alpha h$, since $\mathbb E Y=-c$ and the differential has scale $h$. Subtracting constants makes no difference here.

Define a target moment functional $Z$ through degree $2m$ by coefficient matching in

$$
 Z[(1-2Xx+x^2)^{-\lambda}]=(1+c^2x^2)^{-\lambda},\qquad
 Z[Y(1-2Xx+x^2)^{-\lambda-1}]=-c(1+c^2x^2)^{-\lambda-1}.
$$

Use even powers through $2m$ in the first equation, $2m-2$ in the second. Odd powers vanish by reflection. These equations make the value constant and the transverse derivative zero to the displayed orders. Each coefficient solves for the next $X^{2j}$ or $YX^{2j}$ moment with a nonzero diagonal, equivalently the next even or odd $Y$ moment since $X^2=1-Y^2$. We need a positive rule only through $2n$. The two higher moments serve to compute the sign of the error.

Here are the exact first variations used to prove that sign. At $h=0$, $Z$ is evaluation at $-\sigma$. Denote its derivative at zero by $D$. For $e=0,1$, $j\ge1$,

$$
 D(Y^e X^{2j})=(-\sigma)^e b_j(\lambda+e),\qquad
 b_1(t)=\frac1{2t+2},\qquad
 \frac{b_{j+1}(t)}{b_j(t)}
 =\frac{(2j-1)(2j+1)}{(t+2j)(t+2j+1)}.
$$

Also $D(1)=0$ and $D(Y)=\sigma/2$. For the calculation divide the equations by $(1+x^2)^{-t}$ and set $a=2x/(1+x^2)$. The right side after removal of the factor $(-c)^e$ becomes $(1-h(1-\sqrt{1-a^2})/2)^{-t}$. Compare the derivative in $h$ with the series of $(1-aX)^{-t}$. This proves the recurrence, and binomial expansion now gives all $D(Y^j)$.

### The finite sign tests

For a functional $B$ write $H_j(B)=\det(B(Y^{p+q}))_{0\le p,q<j}$ and $J_j(B)$ for the same determinant with the last column advanced by one power. Write $fD$ for $g\mapsto D(fg)$. Use

$$
 A=(Y+\sigma)^2 D,\quad V=(1-Y^2)D,\quad
 k=n-\mathbf1_{\sigma=1},\quad
 W=\begin{cases}(1+Y)V&\sigma=1,\\ (1-Y)D&\sigma=-1,\end{cases}
 \quad B=(1-Y)W.
$$

The [coefficient certificate](CONVEX_POLYGONS_CERT.json) checks the following finite list for each sign. Multiply $D$ by $2\prod_{i=1}^{2m}(\lambda+i)$ before evaluation. Each entry is then a polynomial of degree at most $2m$, directly by the recurrence.

* $H_j(A),H_j(V)$ for $1\le j\le n$, $H_j(B)$ for $1\le j\le k$, and $H_j(W)$ for $1\le j\le k+1$ are positive.
* The polynomial
  $(-1)^m(-\sigma H_k H_{k+1}+J_k H_{k+1}+J_{k+1}H_k)$, all four determinants for $W$, is positive.

All coefficients in ascending powers of $\lambda$ are nonnegative with positive constant. The maximum degree is $d=2m(2k+1)$. Interpolation on integers $0,\ldots,d+1$ suffices, with the final value redundant. These are identities over the entire half-line.

Why these tests? At $h=0$ the Gram form of $Z$ has rank one. On its nullspace factor out $Y+\sigma$, so the derivative there is $A$. In a basis starting with the constant the off-diagonal block is $O(h)$ and its Schur correction $O(h^2)$. Hence the form is positive through degree $n$ for small $h>0$. The second form of §0 has derivative $V$ and zero constant term. This proves feasibility.

For $L=(1-Y)Z$ the limiting compression needs a little care. When $\sigma=-1$, $L/h$ tends to $W$. When $\sigma=1$, the first basis vector is the constant and the others are $(1+Y)Y^i/\sqrt h$. The Gram and multiplication forms tend to block diagonal pairs with a single eigenvalue $-1$ and the remaining block from $W$. In both cases the remaining $k$ eigenvalues are strictly interior because $(1-Y)W=B$ and $(1+Y)W$ is respectively $(1+Y)^2 V$ or $V$, positive on degrees below $k$. Thus for $\sigma=1$ exactly one interior ordinate tends to $-1$ and the other stays interior. For $\sigma=-1$ all three stay interior.

Write $\tau_j=J_j(L)/H_j(L)$, the sum of zeros of the monic $P_j$ by Cramer's rule. The same block limit in dimensions $n,n+1$ shows that

$$
 1+\tau_n+\tau_{n+1}\ \longrightarrow\
 -\sigma+J_k(W)/H_k(W)+J_{k+1}(W)/H_{k+1}(W).
$$

Only the leading Gram matrix and the shifted last column are needed in the larger dimension. The excess of the Radau moment over $Z(Y^{2m})$ is exactly

$$
 L(P_n^2)(1+\tau_n+\tau_{n+1}).
$$

Indeed on dividing $Y^{2n+2}$ by $(Y-1)P_n$, the quotient starts with $Y^{n+1}+(1+\tau_n)Y^n$. Subtract $P_{n+1}$ and use orthogonality. The remainder integrates exactly. Since $X^{2m}=(1-Y^2)^m$, the second sign test gives the required positive coefficient. The transverse residual still begins at order $2m-2$. The same triangular matching through $2n$ allows the perturbation in §3, solving the value equation before the transverse equation at each even power of $x$. Thus the wells are as close to $ic$ as desired for fixed small $h$.

On the circle the map is $(\xi+ic)/(1-ic\xi)$, so the transformed ordinate is $((1+c^2)Y+2c)/(1+2cY+c^2)$. In the three-well case the endpoint and one interior pair approach $+i$, leaving a gap on either side of the endpoint. In the four-well case the three interior pairs approach $-i$, leaving gaps between successive sites on either side. These gaps may be taken arbitrarily short and close to the wells. Choose the unfolding small enough to retain them.

### Inserting two wells

In any open gap between consecutive sites the old potential on the circumference tends to infinity at both ends. At an interior minimum on that arc the tangential force vanishes. At its position $a$ the gradient is $-F_0 a$ with $F_0>0$, since $a\cdot(a-a_i)>0$ for every old site.

Put two new sites at angular offsets $\pm\delta$ about $a$, each of charge $b\delta^{\alpha+1}$. In coordinates $p=a+\delta z$, subtract the old value at $a$ and divide by $\delta$. On compact sets away from $\pm e$, where $e$ is the unit tangent, the functions converge in $C^2$ to

$$
 -F_0 a\cdot z+b\bigl(|z-e|^{-\alpha}+|z+e|^{-\alpha}\bigr).
$$

Take $b=F_0\,2^{(\alpha+2)/2}/(2\alpha)$. At $z=-a$ the gradient is zero and the Hessian is $(\alpha F_0/2)I$, strictly positive. A minimum persists inside the circle. Do the same in the reflected gap at the same time. The other pair contributes a vanishing perturbation there, and the previous wells persist by $C^2$ convergence near each one. Each insertion leaves smaller reflected gaps. For any finite number of steps choose the successive scales small enough to keep all wells in the desired ball.

Starting at $m=3$ for odd $m$ and $m=4$ for even $m$, each step adds four sites and two wells. The original weighted configurations near the boundary can be taken with only the vertical reflection. In the four-well case there is a unique isolated endpoint opposite six clustered sites. In the three-well case the endpoint and two adjacent vertices cluster at $+i$. To exclude accidental rotations more generally, for five or seven sites a nontrivial rotation would force a regular polygon by primality. In further steps all new charges can be made strictly smaller than every old charge, so any symmetry must preserve the old configuration. This proves the one-reflection assertion.

## 5. Which rates survive the harmonic limit?

Return to the centred rules of §§2–3. Put $\epsilon=\alpha\downarrow0$. The moments, nodes and masses vary smoothly at zero. The unperturbed $K$ tends to $K_0=m$ with $u=(-1)^{m+1}/2$ and to $K_0=1$ with both reflections. For the decic with $u=1/4$ it tends to $5/2$. The lower perturbations are $O(\alpha^2)$ and do not change these limits.

The implicit function theorem at a fixed exponent alone would leave a gap here. At $x=\alpha z$ the transverse residual on the parabola is $O(\alpha^{2m-2})$, while $G_{yy}=\alpha+O(\alpha^2)$ there by evenness and the prescribed horizontal curvature $O(\alpha^{2m-2})$. Substitute $y=ux^2+\alpha^{2m-3}v$ and divide $G_y$ by $\alpha^{2m-2}$. The equation extends smoothly, with limiting $v$ derivative one. Its solution and two $z$ derivatives stay bounded on compact intervals. The cost in value is $O(\alpha^{4m-5})$ in $C^2_z$, negligible against $\alpha^{2m}$ for $m\ge3$. The straight case has no correction. Consequently the reduced raw difference divided by $K_0\alpha^{2m+1}$ converges to $F$ in $C^2_z$.

At a well indexed by $r$ with $P'(r)>0$ and an adjacent saddle indexed by $r'=r\pm1$ in range,

$$
 \lambda_{\max}\sim\alpha^2,\qquad
 \lambda_{\min}\sim K_0 P'(r)\alpha^{2m-1},\qquad
 b_{r,r'}\sim K_0(F(r')-F(r))\alpha^{2m+1}.
$$

Indeed $\operatorname{tr}D^2U=\alpha^2\sum q_i|p-a_i|^{-\alpha-2}\sim\alpha^2$, as is the transverse entry. The determinant equals that entry times the reduced curvature. Within a small strip where the transverse direction is convex any path to the next well must cross the saddle abscissa, and the reduced curve attains this barrier.

| $m$ | Sites | Small eigenvalue power | Local height power |
|---:|---|---:|---:|
| 3 | 5, 6 | 5 | 7 |
| 4 | 7, 8 | 7 | 9 |
| 5 | 9, 10 | 9 | 11 |

There is no path-independent exponent. The earlier fixed eight-site **sextic** uses $T=0,1/s,1$ with endpoint mass $2/[s(s+2)]$ at $1$ and the mean fixing the other two masses. Substitution gives $K=(s-2)(s-1)(s+6)(s+8)/(60s)\sim2\alpha/3$. Its straight-line remainder $O(\alpha^8)$ in $G$ is still negligible against $K\alpha^6$, and its charge perturbation is $O(K\alpha^2)$. This gives powers $6,8$. The movable eight-site **octic** gives $7,9$. At zero itself harmonicity excludes strict minima away from the poles.

## Rational polygons and replay

For discovery I used the decic prescriptions with $\epsilon=1/125$, solved the quadrature and stationary equations numerically and rounded half-angle tangents, charges and trial centres on a $10^{-60}$ grid. The exact inputs define new polygons. The rational parametrisation $(2t,1-t^2)/(1+t^2)$ keeps unit radii exactly. The [verifier](verify_convex_polygons.py) checks the directed edges against every nonincident vertex, positive charges and five disjoint closed boxes of half-width $10^{-24}$ inside $|p|<1/25$ for each of the eight cases.

For $\alpha=1/2,1,2,4$ the powers of the squared distances have denominators dividing four. Integer square roots, iterated if necessary, round inverse powers outwards in units of $10^{-84}$. For box $B$ centred at $p$ and inverse $C$ of the midpoint of the enclosed centre Hessian of $G$, the checks give

$$
 10^{24}\|C\nabla G(p)\|_\infty+\|I-C D^2G(B)\|_\infty<1.1\cdot10^{-9}.
$$

Thus $x\mapsto x-C\nabla G(x)$ contracts the box into its interior. The first principal minor and determinant stay positive and determinant divided by trace exceeds $1.8\cdot10^{-14}$ in each box. This certifies **40 strict minima**. The [certificate](CONVEX_POLYGONS_CERT.json) gives individual bounds and the polynomial coefficients. Its finite harmonic checks through $m=8$ illustrate the all-order proof above.
