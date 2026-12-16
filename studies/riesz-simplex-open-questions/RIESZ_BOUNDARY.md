# How far can three wells persist on a convex quadrilateral?

I use $\alpha$ for the **distance exponent** in $U_\alpha=\sum q_i|p-a_i|^{-\alpha}$. With $R_i=|p-a_i|^2$ this is $R_i^{-\alpha/2}$, so the exponent in [Moran and Cordella](https://arxiv.org/abs/2612.22234) is $\alpha/2$. Write $s=\alpha+2=2d$.

## Three minima and the meaning of a boundary

Let $E$ consist of the positive distance exponents for which **some** strictly convex four-site configuration with positive charges admits at least three strict local minima. We can prove

$$
12\in E,\qquad \alpha_*=\frac{12484029160831}{1099511627776}\in E,\qquad
0\le\inf E<\alpha_*=11.3541583785545299178920686244964599609375.
$$

There is a reason to distinguish a lowest example from a lowest possible exponent. **$E$ is open.** Around each strict minimum take a disjoint closed ball inside the hull avoiding the poles, with all boundary values strictly higher than the value at its centre. The three gaps survive small changes of the charges and exponent by uniform continuity. Thus each ball retains an interior minimiser. To see that the minima can be taken strict even if the original Hessians were singular, fix any nearby exponent. The charge derivative of the gradient has columns proportional to $a_i-p$, which span the plane. The joint zero set of the gradient in position and charge space is therefore smooth. Apply Sard's theorem to its projection to charge space. A regular value makes every equilibrium in the balls nondegenerate, since the kernel of the derivative of this projection is exactly the spatial Hessian kernel. Such positive charge vectors can be chosen arbitrarily close. At each minimiser the Hessian is then positive definite. For our particular witnesses the ordinary implicit function theorem already works with charges fixed.

Consequently **no least positive exponent is attained**. Whether $\inf E=0$, whether $E$ is an interval and whether $1\in E$ remain open here. Absence of a logarithmic well cannot distinguish these possibilities.

### The two certificates

Order the vertices counterclockwise as $(1,0),(0,T),(-1,0),(0,-B)$ with charges $(1,Q,1,P)$. The word cyclic refers only to the ordering. Concyclicity would require $TB=1$.

* At 12 take $T=7$, $B=40$, $Q=2263557000$ and $P=197560550000000000000$. The centres are near $(\pm0.02999678,1.09999993)$ and $(0,-0.33975026)$.
* At $\alpha_*$ take $T=6.180061949782806$, $B=10^{15}$. Two centres are exactly $(\pm10^{-8},1.053297460706791)$ and the third is near $(0,-0.279240335)$. The charges are about $2.20135\cdot10^8$ and $7.38718\cdot10^{184}$ at the poles. Rounding those charges for a computation can destroy the example.

The [certificate](RIESZ_BOUNDARY_CERT.json) gives all four exact charges, centres and coordinate radii for each configuration. The radii are $10^{-14}$ and $10^{-40}$ respectively. The [independent verifier](verify_riesz_boundary.py) takes rational literals, checks every directed edge against the full boxes, checks their separation and computes natural interval extensions of

$$
G=\nabla U/\alpha=\sum q_i R_i^{-d}v_i,\qquad
J=DG=\sum q_i R_i^{-d}(2d\,v_iv_i^\top/R_i-I),\qquad v_i=a_i-p.
$$

Write the dyadic fractional part of $d$ in binary. Starting with $R$, take successive square roots, multiplying the selected ones into $R^{\lfloor d\rfloor}$. For a positive interval $[l,h]$ enclose its root by the integers $\lfloor\sqrt{\lfloor lN^2\rfloor}\rfloor$ and $1+\lfloor\sqrt{\lfloor hN^2\rfloor}\rfloor$ divided by $N=10^{140}$. Both endpoints are checked by squaring. Products rounded to the grid use outward floor and ceiling. Reciprocals reverse the endpoint order. Every bound uses integers and fractions.

For midpoint $m$, radius $\epsilon$ and box $X$, invert the rational midpoint matrix of $J(\{m\})$ to get $C$. The maximum absolute row sum bounds the interval matrix norm. For all six boxes,

$$
\|C G(\{m\})\|_\infty/\epsilon+\|I-CJ(X)\|_\infty<10^{-8}.
$$

The map $p\mapsto p-CG(p)$ contracts $X$ strictly into itself by the integral mean value formula. The leading minor and determinant have positive lower endpoints throughout. Each box therefore contains a unique equilibrium and that point is a strict minimum. This gives $M_2^{\rm convex}(4)\ge3$ at both exponents. A fourth minimum elsewhere is not excluded.

### Why a far pole helps

Choose a desired equilibrium $(x,y)$, $x>0$. Normalise the effective side weights $q_i R_i^{-d}$ to sum to one. Their difference is $L=\tanh(d\,\operatorname{atanh}(2x/(1+x^2+y^2)))$. The effective top and bottom weights $u,v$ must satisfy

$$
u+v=L/x-1=W,\qquad u(T-y)-v(B+y)=y.
$$

This solves the force equations before testing either eigenvalue. As $x\to0$ and $B\to\infty$, set $h=T-y$ and $R=1+y^2$. Then $W\to s/R-1$, $u\to W$, and $vB\to Wh-y$. The bottom force can survive while the bottom Hessian tends to zero. Its raw charge grows like $B^{s-1}$ when $Wh>y$. The limiting vertical field at $(0,z)$ in units of twice the side charge becomes

$$
F(z)=\frac{Wh[(h/(h+y-z))^{s-1}-1]+y}{R^d}
       -\frac{z}{(1+z^2)^d}.
$$

Meanwhile the horizontal second derivative at $(0,y)$ tends to zero in the normalised field. To locate the splitting of the reflected pair, minimise the fourth-order coefficient along $(x,y+c x^2)$. In units of the total effective side weight, expand $U/\alpha$ with $e_2=d/4$, $e_3=-d(d+1)/12$, $e_4=d(d+1)(d+2)/48$ and $A=4/R^2$. Binomial expansion gives

$$
K_4=R(e_2/R^2+3e_3A/R+e_4A^2)+We_2/h^2-
\frac{[2y(2e_2/R+3e_3 A)-4e_2W/h]^2}{2\alpha(1+W)}.
$$

The subtracted term comes from completing the square in $c$, since the vertical curvature is $\alpha(1+W)$. Searching near $K_4=F=F_z=0$ and $F_y(K_4)_h-F_h(K_4)_y=0$ led to the finite dyadic test above. Those limiting equations guided the search. They impose no necessary condition on arbitrary quadrilaterals.

### What happens at the logarithmic end?

Off the sites $(U_\alpha-\sum q_i)/\alpha\to-\sum q_i\log|p-a_i|$ smoothly on compact sets. The limit is harmonic. Its critical equation in complex coordinates is $\sum q_i/(z-a_i)=0$. Clearing denominators gives a cubic with leading coefficient $\sum q_i>0$, nonzero at each pole. A root of multiplicity $j$ has gradient degree $-j$ by complex conjugation, so the total is $-3$. The mean value property excludes every strict interior minimum. For positive $\alpha$, $\Delta U_\alpha=\alpha^2\sum q_iR_i^{-d}>0$, and a degree budget of $-3$ accommodates three minima and six saddles.

There is also a fixed-data obstruction. If the logarithmic cubic has only simple roots, all three are nondegenerate saddles. For those fixed sites and weights no minimum exists for all sufficiently small positive exponents. Indeed all equilibria lie in the convex hull by positive force balance. The singular term dominates uniformly in small punctured discs about the poles, and convergence of the normalised gradients is uniform on the remaining compact set. The implicit function theorem then leaves only the three saddles. This argument loses uniformity near multiple roots or escaping parameter sequences.

## Why the triangle inequality is strict

Translate an **interior** point to zero. Let $z_i=a_i-p$, $h_i=\bar z_i$, $R_i=z_i h_i$, $e_i=z_i/h_i$. For positive orientation put $A_i=[z_j,z_k]$ cyclically, using the real two-vector determinant. Set $A=\sum A_i$, $\mu_i=A_i/A$, $J=\sum\mu_i R_i$. All three $A_i$ are positive. The affine interpolant has the form $e_i=Z+bz_i+ch_i$ with $Z=\sum\mu_i e_i$.

The circumcircle has equation $R_i=O h_i+\bar O z_i+J$ since averaging kills the two linear terms. Thus $J=\mathcal R^2-|O|^2$ for circumcentre $O$ and radius $\mathcal R$. Multiply each interpolation row by $h_i$. Cramer's rule gives

$$
c=\frac{\det[h,R,z]}{\det[h,R,h^2]}=\frac{-2iAJ}{-2iA h_1h_2h_3}
=\frac{J}{h_1h_2h_3}.
$$

The image triangle has oriented double area $-4A_1A_2A_3/(R_1R_2R_3)$ by expanding the determinant of the three rows $(R_i,\Re z_i^2,\Im z_i^2)$ and dividing by $\prod R_i$. The real Jacobian of the affine map is $|b|^2-|c|^2$. Dividing the area ratio by $|c|^2$ gives the promised scalar identity

$$
\boxed{\frac{|b|^2}{|c|^2}=1-\frac{4A^2\mu_1\mu_2\mu_3}{J^2}<1.}
$$

Interiority matters. On an open edge the gap vanishes. A point outside across one side reverses its sign. The verifier expands both Cramer numerators independently in six real indeterminates.

For a strictly convex four-site configuration no single real affine map fits all four values at any interior point. Away from both diagonals, each diagonal divides the quadrilateral into two triangles. One contains the point and the other has exactly one negative subarea. Their interpolants have opposite determinant signs. On just one diagonal the triangles using that diagonal give determinant zero, whereas a triangle from the other division gives negative determinant. At the intersection both opposite pairs have equal image within each pair, so a linear part would annihilate two independent lines. A constant cannot give the two distinct squared directions. Equivalently moving along the one-dimensional barycentric fibre changes $Z$, since otherwise its four samples would belong to the affine row space. This explains why the triangle argument stops. Existence of three minima still requires the independent force and inertia tests.

For a triangle the equilibrium charges are $q_i=\kappa\mu_i R_i^d$ and $\det H/(\alpha\kappa)^2=(d-1)^2-d^2|Z|^2$. Differentiating the interpolant with moving barycentrics gives

$$
\partial_p |Z|^2=2Z\bar c+|Z|^2\bar b-c\bar Z^2.
$$

The first term dominates the other two together when $0<|Z|<1$. Compact sublevels, the invertible orientation-reversing derivative at zeros and the flow between regular levels give one physical oval. Its tangent line winds twice in doubled angles while the Hessian kernel winds once negatively. The negative fourth-order crossing sign makes each alignment contribute $-1$, so there are precisely three ordinary cusps in the charge image and none on the physical oval. The [full argument](RIESZ_CLASSIFICATION.md) supplies the crossing sign and cusp jet.

## Why the flat index is a central binomial coefficient

Use $n=D+1$, equal unit charges and $v_i=e_i-\mathbf1/n$ on $\sum x_i=0$, with squared radius $R=D/n$. At $s=D$ use $U_\alpha/\alpha$ up to an additive constant, extending to the logarithmic potential for $D=2$. Permutation symmetry makes the Hessian scalar and harmonicity makes its trace zero. In the expansion of $(R-2x_i+|x|^2)^{-\alpha/2}/\alpha$, the mixed cubic cancels since $\sum x_i=0$. The first nonconstant term is

$$
\frac{s(s+2)}6 R^{-s/2-2}\sum_i x_i^3 .
$$

It is harmonic on the hyperplane, since the projected Laplacian of the sum is $6(1-1/n)\sum_i x_i$. Its gradient is proportional to $(x_i^2-|x|^2/n)_i$. On the sphere this vanishes only for equally many positive and negative entries of equal magnitude. These balanced directions occur for even $n$. Along them $\sum x_i^4=|x|^4/n$, and the quartic coefficient of $|x|^4$ is

$$
\frac{s R^{-s/2-3}}{24n}\{3s^2-6s(s+2)+(s+2)(s+4)\}
=-\frac{s(s+4)(s-1)}{12n}R^{-s/2-3}<0.
$$

Thus parity of the quadratic gradient alone would be inadequate. The [ray classification](RIESZ_CLASSIFICATION.md) proves isolation and counts every noncentral contribution. The common equation $\lambda_i(C-2\lambda_i)^d=\mathrm{constant}$ has at most two levels. At $s=D$ only high groups of size $2\le m<n/2$ have a noncentral root. Each is descending with $n-m$ negative directions, giving degree $(-1)^{n-m}$ on each of $\binom nm$ rays. Here $m$ counts vertices of the face, whose dimension is $m-1$.

On the outer sphere and on each small sphere about a pole the field is homotopic to the inward radial field, of degree $(-1)^D$. Subtracting the holes gives $(-1)^D(1-n)$. This is just the negative of the first two terms of the alternating row with sign $(-1)^{n-m}$. Put $j=\lfloor D/2\rfloor$. The companion sum removes exactly the terms from $2$ through $j$. Pascal's rule, with $\binom D{-1}=0$, now gives

$$
(-1)^m\binom{D+1}m=(-1)^m\binom Dm-(-1)^{m-1}\binom D{m-1},
$$

$$
\operatorname{ind}_0=-\sum_{m=0}^j(-1)^{n-m}\binom nm
=(-1)^{D+j}\binom Dj.
$$

This proves the identity in every dimension. Integer replays through 512 test the endpoint convention. In dimension two the normalised log gradient has a double zero, degree $-2$, also seen from $3z^2/(z^3-\mathcal R^3)$ after rotation. The unnormalised power at zero is constant and has no isolated index. In dimensions three and four the results are $+3,+6$. In four dimensions $s=4$ means **$\alpha=D-2=2$**. The ten companions lie on rays towards edge midpoints at the root of $9t^3-6t^2+13t-3=0$. At $\alpha=1$, $s=3$, the centre is a maximum with five vertex companions and no edge companions.
