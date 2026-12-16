# Moran–Cordella × Tao ISP · Exact operators, simplex folds and planar minima

The [Riesz simplex study (#134)](https://github.com/Foundation-0/math0/pull/134) and the [cyclic chain study (#135)](https://github.com/Foundation-0/math0/pull/135) both lead to finite moment matrices. Which conclusions survive when we carry the operator from one problem into the other?

**Every interior exponent threshold $\sigma_m$ of the equal-weight regular simplex is transcendental** for $2\le m<(D+1)/2$. Section 3 gives the proof. A different parameter, the relative group weight, really does give an algebraic fold at rational exponent.

Three other results depend on retaining the correct measure. A complex residual reads out the entire four-site fiber deficit. A two-node bound at power $1/2$ improves the square benchmark from $3.169902\ldots$ to $5.175648\ldots$. The squared-direction construction in §5 gives both signs of a sixth derivative, an eight-site fixed-position unfolding, and a six-site convex construction with three nearby minima for every positive distance exponent. The lower bound for four sites at exponent 20 is independently rechecked here. None of these gives an upper bound of three.

**Scope of the evidence.** The [verifier](verify_braid_riesz_x_tao.py) writes the [certificate](BRAID_RIESZ_X_TAO_CERT.json) using integers, rationals and symbolic identities. The analytic arguments, including topology, asymptotics and transcendence, are proofs in the text. The verdicts below distinguish deductions from the cited results, counterexamples and limits of the method. We make no priority claim.

## What each problem retains

Keep five data types separate. A probability on unit vectors can carry a positive radial mark. A probability on positive real numbers can be tilted by a power. A finite matrix carries an inner product. A polynomial can be evaluated on a real interval, on a complex disk, or in a truncated polynomial ring. An integer list of points has multiplicities. Passing to positive real masses drops that last constraint.

## Five operations

1. For a finite probability space and a unit vector $u$ in an oriented Euclidean plane, retain $L_j(f)=\mathbb E[R^{-j} f(u)]$, where $R>0$ is a **length** in this section only. The first constraint is $L_{-1}(u)=0$. The second operator is $S=L_0(u\otimes u)$. The degree-$k$ Gram form is $(f,g)\mapsto L_0(\bar f g)$ on sums of characters of orders $0,\ldots,k$. Choosing an oriented unit axis expresses those characters as powers of $u$. Rotating the axis conjugates the Gram matrix by a unitary diagonal. No equation identifies $L_{-1},L_0,L_1$.
2. On any inner product space, compress multiplication by a real function to a subspace, or project a vector off a span. The squared residual is the Schur complement of that span's Gram form. The same statement holds for a complex function after complexifying. Positivity and the equality case follow from orthogonal projection.
3. For positive affine functions $x(t)$, form $M_r=(\mathbb E x^r)^{1/r}$ by continuity at zero. For a linear map $Y$, apply this to the spectral measure of $I+t(Y^*Y-I)$ under normalized trace. A path of maps $Y(t)$ need not produce affine eigenvalues.
4. For $f\in\mathbb Q[X]$, multiplication by $X$ on $\mathbb Q[X]/(f)$ gives a cyclic endomorphism. For $g$ define the symmetric bilinear form $(u,v)\mapsto\operatorname{Tr}(M_{guv})$. This trace concerns a finite algebra. A separate operation is the involution $f\mapsto z^n\overline{f(1/\bar z)}$ on degree-bounded polynomials.
5. For $T^k=0$ retain $\det(I-wY(T))$ in $\mathbb Q[T]/(T^k)[w]$, and separately the Gram inequality $B^2I-E^*E\succ0$ in a specified metric. Neither operation fixes the other. Averaging the identity and pushforward by negation projects onto the even characters and kills the odd ones. Its action on a list with integral multiplicities requires a separate check.

### Which implications survive?

A PASS applies to the map or implication in its row. FALSIFIED records a counterexample or impossibility proof. DESTRUCTIVE INTERFERENCE records the extra hypothesis, lost invariant or weaker bound that prevents the proposed use.

| Braid | Exact test | Verdict | Reason |
|---|---|---|---|
| 1 | Same weights give $c_1=0$ at every equilibrium | FALSIFIED | $c_1=(2+i)/15$ in §1 |
| 1 | Gram slice, support rank, phase family, cubic disk | PASS | Explicit unitary extension and two projections |
| 1 | Rank one on the antipodal wall, unique interior three-point phase | FALSIFIED | Full rank there is two. Every unimodular phase works in the interior |
| 1 | Unscaled Toeplitz PSD factors the Hessian determinant | FALSIFIED | Wrong determinant threshold. A scaled directional factor survives |
| 1 | Direct rank explanation of zero physical cusps or three wells | DESTRUCTIVE INTERFERENCE | Missing radial weights, orientation, moving interpolant and global existence |
| 1 | All angular moments determine the singularity | FALSIFIED | Same measure gives $A_2,A_3,A_5$ in §5 |
| 1 × 2 | One complex residual gives the four-site deficit | PASS | Weighted projection and real nullity one |
| 2 | Curvature SOS on affine squared spectra | PASS | $r=1$ excluded, endpoint and zeros treated separately |
| 2 | Stronger scalar Lemma 6.1 past 1 or along arbitrary matrix paths | FALSIFIED | Symmetric variance and scalar path controls |
| 2 | Improvement over the optimal determinant and trace bound or the disk optimum | DESTRUCTIVE INTERFERENCE | Attaining spectrum and feasible moment extremizer |
| 2 | KMS quadrinomial for arbitrary chord or fiber data | DESTRUCTIVE INTERFERENCE | No geometric Fourier progression. Unconstrained Hölder optimizer can leave the fiber |
| 2 | Unconditional fiber maximum from Hölder or bounded ratio of extrema | FALSIFIED | Unequal opposite charges and the family with $\eta\downarrow0$ |
| 2 | Uniform norm at 13 slots and leading constant with variable links | PASS | Shift inertia, simultaneous endpoint test and companion estimate |
| 2 | Positive-polynomial dual at $r=1/2$ | PASS | Sharp two-node relaxation, strictly improved square floor |
| 3 | Disk inertia counts interval roots, or a raw discriminant detects the fold | FALSIFIED | Nonreal pair, central double and reciprocal controls |
| 3 | Companion trace inertia, interior gcd, group-weight pencil | PASS | Exact real counts and algebraic collision |
| 3 | Algebraic exponent threshold from rational powers | FALSIFIED | All-dimension proof in §3 |
| 3 | Same eigenvalue collision fixes a norm budget or gives the truncated determinant | DESTRUCTIVE INTERFERENCE | Similarity changes the norm and the inverse-series target is extra |
| 4 | Odd scalar count wall and restricted asymptotic crossover | PASS | Schur step and comparison of two coefficients |
| 4 | Real-matrix parity, universal $M=4$ onset, identification with codimension or degree | FALSIFIED | Complex atom proof, 13-slot counterexample and degree controls |
| 4 | Isotropy codimension and flat index as separate statements | PASS | Edge incidence rank and signed face count |
| 5 | Squared-angle KMS lift and sharp quartic and sextic tests | PASS | Explicit $M=2$ slice and interval moment extremizers |
| 5 | Exact $M\ge2$ KMS progression at a symmetric butterfly | FALSIFIED | The required fourth moment violates the progression |
| 5 | Three nearby strict minima for each $\alpha>0$ | PASS | Six sites with motion or eight held fixed during the unfolding |
| 1 | Three disjoint minima on four convex sites at $\alpha=20$ | PASS | Positive curvature and outward derivative on three balls |

## 1 · Planar moments and the missing mark

Use $U=\sum q_i|p-a_i|^{-\alpha}$, $s=\alpha+2=2d>2,\ h=(d-1)/d=1-2/s$. This $\alpha$ is twice the exponent in the squared-distance convention of [Moran and Cordella](https://arxiv.org/abs/2612.22234). From here $z_i=a_i-p,\ r_i=|z_i|,\ R_i=r_i^2,\ u_i=z_i/r_i$. Set $\kappa=\sum q_i r_i^{-s}$ and $\mu_i=q_i r_i^{-s}/\kappa$. Expectations use these weights unless specified. Write $c_j^{[k]}=\mathbb E(r_i^{-k}u_i^j)$, $c_j=c_j^{[0]}$. Direct differentiation at fixed weights $q_i$ gives

$$
 \nabla U/(\alpha\kappa)=\mathbb E z,\qquad
 H/(\alpha\kappa)=sS-I,\qquad S=\mathbb E(u\otimes u).
$$

Thus equilibrium is $c_1^{[-1]}=0$. The angular probability proportional to $\mu_i r_i$ has zero first moment, but its second moment is generally different from $Z=c_2$. For displacements $3,4i,-3-4i$ take $\mu_i=1/3,\ q_i=\mu_i r_i^4,\ \alpha=2$. Their sum vanishes. The bare $c_1=(2+i)/15,\ Z=(-7+24i)/75$, whereas reweighting gives $Z'=(-1+2i)/5$. In a noncollinear triangle both first-moment equations hold with the same weights only at equal distances, since the real kernel of the two-row direction matrix has dimension one. For two sites equilibrium forces antipodal directions with $\mu_1r_1=\mu_2r_2$, while the extra $c_1=0$ forces equal masses.

### The exact slice, rank, and surviving factorization

Use $T_k=(c_{j-i})_{0\le i,j\le k}$. At $c_1=0$,

$$
 T_2=\begin{pmatrix}1&0&Z\\0&1&0\\\bar Z&0&1\end{pmatrix},
 \qquad \operatorname{spec}T_2=\{1,1-|Z|,1+|Z|\}.
$$

The last pivot is $1-|Z|^2$. At modulus one all $u^2$ are the same by equality in the triangle inequality. The unique measure there is the equal antipodal pair. Only the even $2\times2$ block has rank one. The full minimum support is **2 on the wall and 3 in the interior**, with no realization outside. Indeed evaluation factors the Gram form through the support, giving the lower bound.

For existence when $|Z|<1$, in the polynomial basis $1,z,z^2$ with Gram matrix $T_2$ take

$$
 U_\tau=\begin{pmatrix}0&0&\tau\\1&0&Z\\0&1&-\tau\bar Z\end{pmatrix},
 \quad |\tau|=1,\qquad
 \chi_\tau(z)=z(z^2-Z)-\tau(1-\bar Zz^2).
$$

It preserves that form and the constant is cyclic. Its spectral probability at the constant has three simple unit atoms, all weights positive. This exhausts the extensions since shifting $1,z$ specifies an isometry on a codimension-one subspace. The phase equation $z(z^2-Z)/(1-\bar Z z^2)=\tau$ is a finite Blaschke level. **Fixing two moments leaves a circle of phases.** Even on the unit-radius triangle, the interpolation slopes below are $b=-\tau\bar Z,\ c=\tau$ by dividing the cubic by $z$. The inequality on their moduli removes no phase.

The normalized Hessian has eigenvalues $d(h\pm |Z|)$, with

$$
 \det H/(\alpha\kappa)^2=d^2(h^2-|Z|^2).
$$

For example $d=2,\ |Z|=3/4$ gives a PD $T_2$ and negative determinant. The correct positive polynomial is the directional curvature divided by $d\alpha\kappa$,

$$
 h+\Re(Z e^{-2i\psi})=\left|a+\frac{\bar Z}{2a}e^{2i\psi}\right|^2,
 \qquad a^2=(h+\sqrt{h^2-|Z|^2})/2
$$

exactly on $|Z|\le h$. Its $2\times2$ matrix with diagonal $h$ and off-diagonal $Z$ has determinant $h^2-|Z|^2$. Up to a phase and scale it is the $M=1$ pencil $WI-A$ with $|Z|/h=2\rho/W,\ \rho=\varepsilon^{-2}$ for $Z\ne0$. Higher Kac–Murdock–Szegő (KMS) constraints are additional equalities, treated in §5.

### Higher moments and actual derivatives

At $m=c_1$, put $C=\left(\begin{smallmatrix}1&m\\\bar m&1\end{smallmatrix}\right)$. Project the endpoints $1,z^3$ off $z,z^2$ in $T_3$. When $|m|<1$ the two diagonal residuals coincide and give

$$
 \left|c_3-(m,Z)C^{-1}(Z,m)^t\right|\le
 \frac{(1-|m|^2)^2-|Z-m^2|^2}{1-|m|^2}.
$$

At $|m|=1$ the direction is constant. At $m=0$ the determinant is $(1-|Z|^2)^2-|c_3|^2$. The whole closed disk is attained by mixing the phase measures above, since $c_3=\tau(1-|Z|^2)$ and $c_4=Z^2-\tau^2\bar Z(1-|Z|^2)$ on its boundary. For three distinct directions the residual determinant vanishes. At four distinct directions $T_3$ is positive definite by Vandermonde rank.

For a unit vector at angle $\psi$, write $C_j^{[k]}=\Re(e^{-ij\psi}c_j^{[k]})$. Differentiating each radial term gives

$$
 \frac{4D^3U[v^3]}{\alpha\kappa s}=3(s-2)C_1^{[1]}+(s+2)C_3^{[1]},
\quad
 \frac{8D^4U[v^4]}{\alpha\kappa s}
 =3s(s-2)c_0^{[2]}+4(s+2)(s-2)C_2^{[2]}+(s+2)(s+4)C_4^{[2]}.
$$

Unit diagonals, homogeneity and polarization recover the full tensors. More generally use $X=u\cdot v,\ P_0=1,\ P_1=(s-2)X$ and

$$
 P_{k+1}=(2k+s-2)XP_k-k(k+s-3)P_{k-1},
 \qquad D^k U[v^k]=\kappa\mathbb E[r^{2-k}P_k(X)] .
$$

Here the $r$ inside the expectation denotes the individual radius. This follows by differentiating the generating function $(1-2Xt+t^2)^{-(s-2)/2}$. The fourth derivative needs inverse **squared** radii.

At common radius $R_*$, equilibrium and degeneracy therefore imply the sharp bound

$$
 |D^3U[v^3]|/(\alpha\kappa s)\le (s+2)(1-h^2)/(4R_*).
$$

In the null direction $x$ with $Z=-h$, phases $1,i$ attain the upper bound and zero respectively. In general one can apply the disk to the normalized inverse-radius measure, but its first and second moments have changed. A mixed bound retaining the original $Z$ comes from replacing the last endpoint by $u^3/r$. With $q=(c_2^{[1]},c_1^{[1]})^t$ and $\delta$ the right side of the preceding disk,

$$
 |c_3^{[1]}-(m,Z)C^{-1}q|^2\le
 \delta\,(c_0^{[2]}-q^* C^{-1}q).
$$

This is Cauchy–Schwarz on the two residuals. Without a length normalization even a uniform dilation changes the normalized cubic inversely. Section 5 refutes the stronger angular identification with matched data.

### Which cusp?

At a corank-one stationary point choose a soft axis $y$ and a stiff axis $x$. Write $U_{ij}=\partial_x^i\partial_y^j U$ there and $A=U_{20}>0,\ B=U_{12},\ C=U_{21},\ D=U_{13}$. Solve $U_x=0$ with $x=u y^2+v y^3+O(y^4)$, where $u=-B/(2A),\ v=-(Cu+D/6)/A$. The reduced derivatives are

$$
 g_3=U_{03},\quad g_4=U_{04}-3B^2/A,\quad
 g_5=U_{05}+60Cu^2+20Du,\quad
 g_6=U_{06}-360Av^2+120U_{30}u^3+180U_{22}u^2+30U_{14}u.
$$

The unknown fourth-order displacement multiplies $Au+B/2=0$. The first nonzero order 3, 4, 5 or 6 gives respectively $A_2,A_3,A_4,A_5$ for the function germ after splitting off the stiff square. A claim about a parameterized catastrophe also needs a transverse unfolding. A physical determinant level is singular only if its **whole moving gradient** vanishes.

For a triangle, at each interior $p$ interpolate $e_i=u_i^2=Z+bz_i+c\bar z_i$ with barycentric $\mu$. Multiplying by $\bar z_i$ and averaging yields

$$
 bJ+c\,\overline{\mathbb E z^2}=0,\qquad J=\mathbb E|z|^2.
$$

Thus $b/c$ is minus the conjugate second moment for the **third** probability, proportional to $\mu_i R_i$. It has modulus below one by noncollinearity, and $c=0$ would force a constant image. Equivalently $1-|b/c|^2=4\det(\mathbb E zz^t)/J^2=4A_\triangle^2\prod\mu_i/J^2$ in real coordinates, with $A_\triangle$ twice the area. This gives a two-row moment proof of the orientation step. Equal radii are unnecessary.

To see the rest, put $T=\mathbb E(1/\bar z)$. Division by $z,\bar z$ gives $T=Z\bar T+b+c\bar Z$ and $\mathbb E(e/\bar z)=ZT+bZ+c$. Differentiating the barycentric interpolant with its sample values first frozen and then varied gives $Z_p=b-T,\ Z_{\bar p}=2c+Z(T+b)$, hence

$$
 \partial_p|Z|^2=2Z\bar c+|Z|^2\bar b-c\bar Z^2\ne0\qquad(0<|Z|<1).
$$

The first term strictly dominates. Thus there are zero physical cusps. At zero the derivative is purely anticonformal. Compactness below unit modulus and the absence of intermediate critical values give one oval by gradient flow, since small disks around separate zeros could never merge inside the connected triangle. At the boundary $|Z|\to1$ by concentration at a vertex or agreement of the two surviving squares on an edge.

For the map $p\mapsto[\mu_iR_i^d]$, differentiating balance shows kernel equality because two independent charge columns span the plane. Its image has three ordinary cusps by the signed crossing proof in [the triangle classification, §2](https://github.com/Foundation-0/math0/blob/2f45c66e8cc6906e65b18f8af6d4c9761106b6c3/studies/riesz-simplex-open-questions/RIESZ_CLASSIFICATION.md). The doubled tangent and null angles have degrees $2,-1$. Each coincidence contributes $-1$ by $F_{yyyy}-3F_{xyy}^2/F_{xx}<0$ for $F=\log(M_h/J)$ at contact. Along the kernel chord $J$ is quadratic and the first three $F$-derivatives vanish, so $F_{yyyy}=M_h^{(4)}/M_h<0$ by §2. This extra sign and the moving gradient are essential. The index count concerns the image.

Four convex sites have a one-dimensional affine fiber. A single interpolant is impossible at any interior point. Away from the diagonals, split along one diagonal. The two triangles have opposite interpolation determinant signs since the oriented image area is $-4[z_1,z_2][z_2,z_3][z_3,z_1]/\prod R_i$, where brackets denote planar determinants. On one diagonal compare a zero determinant to a strict one from the other split. At their intersection a linear part killing both diagonals would be zero, with distinct image values on the two lines. See also the [four-site argument](https://github.com/Foundation-0/math0/blob/2f45c66e8cc6906e65b18f8af6d4c9761106b6c3/studies/riesz-simplex-open-questions/RIESZ_BOUNDARY.md). This obstruction permits variation and gives no count.

**Independent existence check.** For $\alpha=20$, the counterclockwise order $(1,0),(0,7),(-1,0),(0,-9)$ with weights $1,10^{14},1,10^{19}$ has three disjoint certified balls of radius $10^{-10}$ using the [centres in §1](https://github.com/Foundation-0/math0/blob/2f45c66e8cc6906e65b18f8af6d4c9761106b6c3/studies/riesz-simplex-open-questions/RIESZ_CLASSIFICATION.md). For $G=\nabla U/\alpha$ the single-site derivative of $DG=w(suu^t-I)$ in unit direction has norm at most $s(s+1)w/r$, using $\|D(uu^t)\|\le2/r$. Set $L_i=R_i(c)-2\epsilon\|z_i(c)\|_1$, and sum $s(s+1)q_i L_i^{-11}\max(1,1/L_i)$ to bound the Lipschitz constant $K$. At each center the two minors are positive and

$$
 \lambda=\det DG(c)/\operatorname{tr}DG(c)-\epsilon K>0,\qquad
 \|G(c)\|_1<\epsilon\lambda.
$$

Strong convexity holds throughout and the outward derivative on the sphere is positive. Minimization on the closed ball gives an interior strict minimum. The largest certified ratio is at most $238397/10^9$. This proves $M_2^{\rm convex}(4)\ge3$ separately from the rank argument. The [lower-exponent witnesses](https://github.com/Foundation-0/math0/blob/2f45c66e8cc6906e65b18f8af6d4c9761106b6c3/studies/riesz-simplex-open-questions/RIESZ_BOUNDARY.md) are outside this replay.

## 2 · Affine spectra, the norm question and the reverse transfer

### What survives differentiation

For positive affine inputs on an open interval let $Y_i=x_i'/x_i$, under weights proportional to $w_i x_i^r$. Let $m,V,b,c$ be the mean and centered moments of orders 2 through 4. Take $V>0$ and $r\ne1$, and put $K=c-V^2-b^2/V$. This is the squared residual of centered $Y^2$ in the following precise sense. For $Z=Y-m$ it equals $\mathbb E(Z^2-V-bZ/V)^2$. With $L=\log|M_r''|$,

$$
 M_r''=(r-1)M_r V,\quad L'=-3m-(2-r)b/V,
$$

$$
 L''=(1+r)m^2+(1+r)(3-2r)V+(2-r)(3-r)K/V+(2-r)(m+b/V)^2,
$$

$$
 L''-(L')^2/3=(1+r)(3-2r)V+(2-r)(3-r)K/V+
 \frac{(1+r)(2-r)b^2}{3V^2}.
$$

To derive these formulas, normalize at the evaluation point and let $G(t)=\mathbb E(1+tY)^r$ with probabilities frozen there. The Taylor recurrence follows from $G M'=M G'/r$. The coefficients of $G'/r$ have polynomial continuation to $r=0$, which gives the log mean directly. The cancellation $(1+r)+(2-r)=3$ gives the last square completion. Thus $(|M_r''|^{-1/3})''<0$ on $-1<r<3/2,\ r\ne1$. The right endpoint gives a weak sign. Symmetric two-point data at the midpoint give zero there. At $r=1$ the mean is affine and the log curvature is undefined. For $-1<r<1$, $L''\ge(1+r)\mathbb EY^2$. Applying this stronger scalar bound at $r=5/4,\ Y=\pm1$ equally likely would require $9/8\ge9/4$. The inverse-third statement survives this test.

Set $x_i(t)=1+t(\sigma_i^2-1)$ for a fixed $N$-column matrix. At $t=1$ the orders $1/2,1,3/2,0$ give $(\|Y\|_*/N)^2,\ \|Y\|_F^2/N,\ (\sum\sigma_i^3/N)^{2/3},\ (\det Y^*Y)^{1/N}$. The last log is finite for full column rank. For singular matrices work at $t<1$ and take only defined limits. Even a scalar path $Y(t)=1+t$ gives a quadratic squared singular value. A path $\operatorname{diag}(1+t,1-t)$ gives $M_1=1+t^2$, contradicting the affine premise. Eigenvalues can replace squared singular values only on suitable positive spectra.

The certificate evaluates the SOS at $t=0$ for the $M=2,\rho=7/3$ Hermitian matrix $A_{ij}=2\rho^{|i-j|}$ off the zero diagonal, a rational quartic companion at scalar argument 1, and the actual compressed shift perturbation at 13 slots. In the first case $W^*=14$ by inertia. The singular values of $A$ are absolute eigenvalues. The top one equals its Perron root. The pencil $W^*I-A$ itself is singular. These are different inputs. The quartic has reciprocal characteristic polynomial $\det(I-zC)=1+z^2/10+11z^4/200$, whose tenth power solves the order-six target after multiplying by $1-z^2$. Its scalar block test alone leaves the interblock links to be bounded.

### The optimal two-invariant test

Let $S=\sum\sigma_i^2,\ P=\prod\sigma_i^2,\ L=\|Y\|_{\rm op}^2,\ N\ge2$. For nonzero data the best lower bound using only $S,P,N$ is the unique $L_*$ in $[S/N,S/(N-1)]$ solving

$$
 L_*^{N-1}(S-(N-1)L_*)=P.
$$

For $L$ in this interval, the smallest product under cap $L$ is attained at $N-1$ copies of $L$ and the remainder. Indeed replacing two interior entries by a more separated pair with the same sum reduces their product until one hits a bound. The minimum product decreases strictly away from $S/N$, ending at zero. Larger caps already satisfy the conclusion. The stated spectrum realizes equality, including the singular limit. Zero data are trivial. Rational cap tests use just the displayed polynomial comparison. For instance the two diagonal lists $(1,10,12),(2,4,15)$ both give $S=245,\ |\det|=120$, yet their norms differ. The sharp test improves elementary separate AM–GM and RMS bounds in the unequal case. It is a majorization bound. No universal improvement with those invariants alone can follow from the SOS.

For the strict comparison take $k=6,\varepsilon=1/2,\ B=2\varepsilon=1$ and $D_{\rm slots}=13$. Work in $\mathbb F[T]/(T^k)$ with $D_{\rm slots}=n+2$, where $n$ counts the middle slots and $M=\lfloor(k-1)/2\rfloor$. Require the powers of $Y$ on one vector through degree $D_{\rm slots}-1$ to form a basis over this ring, with $Y^{D_{\rm slots}}=0$. The strict norm bound on the perturbation is $B$, uniformly for contractions with $T^k=0$. Fix both endpoint actions as in [Tao's cyclic chain](https://arxiv.org/abs/2612.21477v1). Remove the zero first row and last column of $E=Y-\operatorname{diag}(-T,0,\dots,T)$. What remains at $T=J_6$ is

$$
 E_c=I/2-Z/5-16Z^2/25,\qquad Z=(J_{12}^*)^2\otimes J_6^2,\quad Z^3=0.
$$

Here $J_n$ is the forward shift. Exact inertia gives $I-E_c^*E_c\succ0$. The norm is uniform over $T^6=0,\ \|T\|\le1$ by the isometric intertwiner $v\mapsto(LT^5v,\ldots,Lv)$, $L^2=I-T^*T,\ L\succeq0$. Its squared norm telescopes. Each matrix entry has power $1+j-i$ of $T$, so closed determinant terms carry the corresponding total degree. The direct determinant test on the 11 middle slots gives $(1-z^2)Q(z)=1\bmod z^6$. The nonzero links give a cyclic basis modulo $T$, hence in the local ring. Cayley–Hamilton gives nilpotence, and the two endpoint powers 6 fit simultaneously. Indeed the first row of $Y^{D_{\rm slots}-j}$ and the last column of $Y^{j-1}$ must both vanish for the same $j$. Take $j=7$ since $13=2\cdot6+1$.

The compressed trace is $16346/625$ and product $2^{-144}$. The two-invariant test only puts $L_*$ below $16346/44375$, with a strictly larger true norm squared by inertia. The full $Y$ and uncompressed $E$ have zero determinant on the shift. The polynomial trace coefficient $\operatorname{tr}F^{2M}=-2T^{2M}$ of the middle block $F$ gives $n>2B^{-2M}$ under the strict budget by reading degree $0\to2M$ at $J_k$. The fixed endpoint and cyclic assumptions supply that trace. Variable links attain the leading constant $2/4^M$ in $n/\rho^M$ for fixed $k$ as $\varepsilon\downarrow0$.

To see attainment, set $K=2M$ and repeat the $K$-slot companion of $\sum_{j=0}^M a_j z^{2j}$ with $a_j=(1/\mu)_j/j!$ (rising factorial) exactly $\mu$ times. The binomial series gives the required inverse modulo $z^k$. With subdiagonal $b\in(0,B)$, the last column has entries $-a_j T^{2j}/b^{2j-1}$ in rows $K-2j$ numbered from zero, $1\le j\le M$. At the shift, each level of degree plus slot index maps into the next by a submatrix of the scalar block at 1. Eliminating its first $K-1$ columns in the Gram test leaves the sufficient inequality

$$
 \frac{(a_M/b^{K-1})^2}{B^2}+\sum_{j=1}^{M-1}\frac{(a_j/b^{2j-1})^2}{B^2-b^2}<1.
$$

For any $\eta>0$, take $\mu=\lceil(1+\eta)/(MB^K)\rceil$ and $b=\lambda B$ with $\lambda<1$ so close to 1 that $(1+\eta)\lambda^{K-1}>1$. The first term tends to $((1+\eta)\lambda^{K-1})^{-2}$ and the others vanish. Small nonzero links between blocks and to the endpoints preserve strictness because their sources and targets are separately orthogonal. They give cyclicity modulo $T$, and rational choices suffice by strictness. Now $n=K\mu$ and $\rho=\varepsilon^{-2}$, so letting $\eta\downarrow0$ gives the claimed constant.

The disk LP at $M=2,\rho=4$ instead has $35<W^*<36$. No improvement of that attained continuous optimum or the norm leading constant follows here. No general finite-dimensional optimum is inferred from the scalar curvature law.

### Four-site deficit as a measured complex residual

At equilibrium write $\lambda=\mu$, let $X$ have rows $z_i^t$ in real coordinates, $W=\operatorname{diag}(R_i/\lambda_i)$, $J=\sum\lambda_i R_i,\ S=X^t W^{-1}X$. For a chord ${\bf1}^t\delta=0,\ w=X^t\delta$, put

$$
 \xi=\delta-\lambda(R^t\delta)/J-W^{-1}XS^{-1}w,\qquad
 \Delta=\xi^t W\xi.
$$

Since $X^t\lambda=0$, $X^t\xi=0=R^t\xi$. Orthogonality gives
$\Delta=\delta^tW\delta-(R^t\delta)^2/J-w^tS^{-1}w$, the deficit in the chord inequality. Now use the complex column $Y=e-Z{\bf1}$, with $e_i=u_i^2$, and let

$$
 E=Y-XS^{-1}X^tW^{-1}Y,\qquad
 \mathcal C=E^*W^{-1}E,\qquad
 |\xi^tY|^2\le\mathcal C\,\Delta.
$$

Indeed $\lambda^t E=0$, so $W^{-1}E$ is in the complexification of the same real residual space $\ker X^t\cap\ker R^t$ as $\xi$. Its dimension is $N-3$ for planar spanning data, since $R^t\lambda>0$. For $N=4$ equality holds, and for convex sites $\mathcal C>0$ by the interpolation obstruction in §1. **One angular measurement of the residual recovers the entire deficit**. In the basis $z,\bar z$ the Gram block is $\left(\begin{smallmatrix}1&\bar Z\\ Z&1\end{smallmatrix}\right)$, and the two right-hand entries are $c_1^{[1]}-Z\bar c_1^{[1]}, c_3^{[1]}-Zc_1^{[1]}$. This identifies exactly the inverse-radius marks needed by the cubic. The certificate evaluates the equality at both square endpoints. Dropping the projection or replacing $R^t\xi=0$ by ${\bf1}^t\xi=0$ would change the formula.

### A sharper positive-polynomial chord bound

On the fiber $\{\lambda\ge0:\sum\lambda_i=1,\ \sum\lambda_i a_i=p\}$, let $F=\log(M_h/J)$, $M_h=(\sum q_i^{1/d}\lambda_i^h)^{1/h}$. The chord between equilibria has critical endpoints. Its $F''$ is the constrained upper-envelope curvature $(2|w|^2-w^tS^{-1}w/d)/J$ minus $\Delta/(dJ)$. This follows by differentiating twice, using $M_h'/M_h=J'/J$ there, and completing the projection above. Denote the sum of horizontal curvatures by $H_0$ and the sum of scaled deficits by $L_0$.

At $h=1/2$, write $x_i=\sqrt{\lambda_i'/\lambda_i}$ for the ratio of **endpoint** masses, $\omega_i=\lambda_i R_i/J$ at the first endpoint, $A=\mathbb E_\omega x^2,\ B=\mathbb E_\omega x^{-1},\ C=\mathbb E_\omega x,\ \rho_0=C(1+A)/(B+C)$. The two endpoint derivatives of the quadratic $J$ determine $\rho_0=J(1)/J(0)$, since $J'(0)/J(0)=A-1,\ J'(1)/J(1)=1-B/C$. The two variance terms then give exactly

$$
 L_0=H_0-2(A-\rho_0)(1+1/\rho_0)
 +\tfrac12(\mathbb E_\omega[x^4+x^{-3}/C]-A^2-B^2/C^2).
$$

These are [Moran–Cordella §§4–5](https://arxiv.org/abs/2612.22234) in chord variables. The baseline adds $2(AB-C)^2/[C(1+A)(B+C)]$ to $H_0$.

**Two-node refinement.** With distinct endpoints, $BC>1$ by strict Cauchy–Schwarz. For $d\nu=d\omega/x$ the first four moments are $B,1,C,A$. The monic orthogonal quadratic is

$$
 D(x)=x^2-px+q,\qquad p=(AB-C)/(BC-1),\quad q=(A-C^2)/(BC-1).
$$

It has two distinct positive zeros. For two support points this follows from interpolation. Otherwise fewer than two sign changes on the convex hull would let a polynomial of degree at most one make the integrand of fixed sign and nonzero somewhere, contradicting orthogonality. The two-node rule using these roots and matching constants and linear terms integrates cubics exactly by division by $D$. Its weights are positive by integrating squared cardinal polynomials. Let $P$ be the cubic defined by

$$
 x^5+\frac1{Cx^2}-P(x)=D(x)^2\left(x+2p+\frac{q+2px}{Cq^3x^2}\right).
$$

Expansion cancels the degrees 5 and 4 and the two negative powers. All factors on the right are nonnegative for $x>0$. Thus replace the expectation in the exact formula by $\int P\,d\nu$ to get the **sharp lower bound from $A,B,C$ for this relaxed positive-moment term**. The two-node measure, converted back by multiplication by $x$, attains it and has mass one. Equality holds precisely on two support values. The baseline variance inequality applies also to the two-node measure and is strict there by the strict hyperbolic-sine inequality for distinct ratios. One can see the strictness directly. For nodes $x,y$ of masses $u,1-u$ under the reconstructed probability, subtract the baseline and divide by $u(1-u)(x-y)^2$. Using the formula for $\rho_0$ leaves

$$
 \frac{(x+y)^2}{2}\left(1+\frac{1}{C^2x^3y^3}\right)-\frac{2(x+y)}{Cxy}>0,
$$

by AM–GM and $x+y>2\sqrt{xy}$. Consequently this improves the baseline generally at $h=1/2$. Attainability under prescribed site geometry is a separate constraint.

This gives a positive trigonometric certificate after $x=(1-\cos\theta)/(1+\cos\theta)$. Multiply the error by $x^2(1+\cos\theta)^7$ and extend by continuity at the two endpoints. It becomes a nonnegative trigonometric polynomial of degree at most seven, hence a Fejér–Riesz square. The rational factorization already supplies its sign. The prescribed KMS moments $-2\rho^j$ play no role in this particular dual. Imposing them would change the primal.

**Exact square.** For sites $(\pm1,0),(0,\pm1)$ use horizontal charges 1 and vertical charges $1685159/13052377$, $\alpha=2,\ p_\pm=(0,\pm5/12)$. The verifier derives the vertical charge from balance. Here $C=\rho_0=1,\ A=B=219/119,\ H_0=12520000/7123459$. Reducing by $D=x^2-(1+A)x+1$ gives

$$
 \frac{2687100000}{847691621}
 <H_0+(A-1)^2(A+3)=\frac{522095080000}{100875302899}
 < L_0=\frac{45775893482730000}{1428495164352739}.
$$

The last gap is $641193850000/23863536599$. No search or fitted constants enter this bound.

**Scope of the fiber claim.** Hölder gives the unconstrained maximum $(2/\alpha)\log U(p)$ of $\log(M_h/\sum\lambda_iR_i(p))$, reached only at $\Lambda_i\propto q_iR_i^{-d}$. It gives the same fiber value only when $p=\sum\Lambda_i a_i$. For instance at the center of the four unit axes unequal opposite charges violate that condition. For the constrained infimum, the concavity of the positive weighted power mean for $0<h<1$ follows from $M_h''\le0$. Its ratio to a positive affine denominator on the fiber is bounded below by the smallest ratio at an extreme point. Such supports have at most three affinely independent sites. At the center of the unit axes with charges $1,1,\eta,\eta$ in opposite pairs the **ratio of supremum to infimum before logarithms** is $(1+\eta)/\min(1,\eta)$ at $h=1/2$, by taking the two segment endpoints and the interior optimizer. It is unbounded as $\eta\downarrow0$, even with the same sites. Thus the earlier global envelope identification needs qualification. A universal finite gap from the bare disk dual fails. The sharpened chord floor concerns critical endpoints.

## 3 · Polynomial inertia and the arithmetic of a fold

### What the companion realizes

Let $n=D+1,\ \ell=n-m$, and on the open ray $0<t<1/m$ put

$$
 A=D-2\ell t+m\ell t^2,\quad B=D+2mt+m\ell t^2,\quad
 Q=B^a(1-mt)^b-A^a(1+\ell t)^b .
$$

For a regular simplex in ${\bf1}^{\perp}$ with vertices $e_i-{\bf1}/n$, the stationary equation for equal weights is $\lambda_i(C-2\lambda_i)^d=\text{constant},\ C=1+\sum\lambda_i^2$. Its left side has just one turning point in $0<\lambda_i<C/2$. Away from the center there are two levels $(1+\ell t)/n,(1-mt)/n$ with multiplicities $m,\ell$, and $A,B$ are $n$ times their squared distances. For $d=a/b>1$ in lowest terms, positive clearance is equivalent to $Q=0$ on this interval and preserves local orders. For real $d$ use the log residual.

For the monic version $f=X^k+a_1X^{k-1}+\cdots+a_k$, the multiplication matrix $C_f$ has unit subdiagonal and last column $(-a_k,\ldots,-a_1)^t$. This is exactly the companion used for the reversed polynomial $g(z)=1+\sum a_jz^j$. Scaling its subdiagonal to $\epsilon\ne0$ and using last-column entries $-a_j T^j/\epsilon^{j-1}$ realizes $\det(\lambda I-C)=\lambda^k g(T/\lambda)$ by expansion. At $T=1$ this is a diagonal similarity. Over $\mathbb Q[T]/(T^k)$ a unit inverse-series identity for a product with the anchors is a **further** requirement. For the monic ray cubic $a_1=-2/3$, already the linear coefficient of $(1-z^2)g$ fails. Specialization $T=1$ is not a homomorphism of that truncated ring. The same rational construction works over either scalar field with the same slot count. This fact does not compare arbitrary field-specific optima.

The affine map $z=1-2mt$ identifies the interval with a real diameter. It cannot turn a real interval into a two-dimensional open disk. For $D=4,m=2,d=7/4$, after dropping endpoints and multiplicities the Schur–Cohn form in $z$ has inertia $(2,15,0)$, yet no interval roots occur. The disk contains a conjugate pair. The Joukowski substitution $t=(2-z-z^{-1})/(4m)$ lifts each interior root to two points **on** the unit circle. The cleared polynomial is reciprocal. Even for the simple $D=4$ cubic its degree-six Schur form vanishes identically. The KMS quadrinomial is reciprocal too. Its reciprocal real pair is a direct warning against reading zero Schur pivots as a count of unit roots.

### Hermite–Bézout interval count

Take the square-free part $f$ after removing endpoint factors. For $g=1,t(1-mt)$ form

$$
 H_g(i,j)=\operatorname{tr}(C_f^{i+j}g(C_f)),\quad 0\le i,j<\deg f.
$$

Each real root contributes the sign of $g$ to the signature. Each nonreal conjugate pair contributes zero, since the real trace on a complex field factor gives a split plane for a nonzero coefficient. Therefore

$$
 \#_{\rm distinct}(0,1/m)=\tfrac12\big(\operatorname{sig}H_1+
 \operatorname{sig}H_{t(1-mt)}\big).
$$

For a constant polynomial use zero. Apply the same count to $\gcd(Q,Q')$ for repeated **interior** roots, and iterate for multiplicities. Rational congruence suffices, with a sum of two basis vectors if all remaining diagonal entries vanish but an off-diagonal is nonzero. This is the same sign engine as the finite Gram tests. Ordinary positive-definite Cholesky alone cannot handle the indefinite case. Inertia below is ordered positive, negative, zero. The implementation scales the localizer by $1/m$.

| $D,m,d$ | $H_1$ | Localized | Count | Repeats inside |
|---|---|---|---:|---:|
| $4,2,7/4$ | 10,7,0 | 7,10,0 | 0 | 0 |
| $4,2,3/2$ | 5,2,0 | 2,5,0 | 0 | 0 |
| $4,2,2$ | 2,1,0 | 2,1,0 | 1 | 0 |
| $6,2,5/2$ | 8,3,0 | 5,6,0 | 2 | 0 |
| $4,1,3/2$ | 4,1,0 | 2,3,0 | 1 | 0 |
| $4,3,2$ | 2,1,0 | 1,2,0 | 0 | 0 |
| $7,2,3$ | 4,2,0 | 4,2,0 | 2 | 0 |

In particular $Q_{4,2,2}=-20t^2(9t^3-6t^2+13t-3)$. The raw discriminant vanishes at the excluded central collision. The cubic discriminant is $-57375$, and its real root is in $(31/125,249/1000)$. The matrix

$$
 C=\begin{pmatrix}0&0&1/3\\1&0&-13/9\\0&1&2/3\end{pmatrix}
$$

has that eigenvalue. Its norm is below 3 by inertia, and that of $\operatorname{diag}(10,1,1)^{-1}C\operatorname{diag}(10,1,1)$ exceeds 3. The collision eigenvalue is meaningful in the specified pencil. A similarity-independent perturbation budget does not follow.

**A genuine algebraic perturbation.** Hold $d=2,D=4,m=2$ fixed and multiply high-group charges by $c>0$ relative to low-group charges. The new polynomial is $cB^2(1-2t)-A^2(1+3t)$. Its discriminant in $t$ is

$$
 7464960000000000\,c^2(c-1)(64c^3+272c^2-223c-96).
$$

The ratio $c(t)=A^2(1+3t)/(B^2(1-2t))$ starts at 1, drops below 1 by the central cubic factorization, and tends to infinity. The derivative numerator has one simple interior zero by the trace test. This minimum is the unique positive root of the last cubic by Descartes and its endpoint signs at 0 and 1. There the cyclic matrix has a double eigenvalue with one Jordan block. This is a literal parameter collision. The leading polynomial coefficient stays nonzero for positive $c$. One can move the double root to the origin of a local spectral coordinate, but the group-weight threshold is distinct from the equal-weight exponent threshold.

### Theorem · all equal-weight interior exponent folds are transcendental

Fix integers $\ell>m\ge2$. Define

$$
 \sigma_m=2\min_{0<t<1/m}
 \frac{\log((1+\ell t)/(1-mt))}{\log(B/A)} .
$$

The factor 2 means this threshold is in $s=\alpha+2$. Its translates and nonzero rational rescalings are also transcendental. The proof below includes the critical-point structure used in the number-theoretic argument.

**Step 1. A stationary root and its possible conjugates.** Set $y=(1+\ell t)/(1-mt)>1$, so $t=(y-1)/(my+\ell)$. After the identical positive rescaling of both quadratics, write

$$
 A_0=m(m-1)y^2+2\ell(m-1)y+\ell(\ell+1),\qquad
 B_0=m(m+1)y^2+2m(\ell-1)y+\ell(\ell-1),
\quad V=B_0/A_0 .
$$

Both quadratics are positive on the real line by their discriminants. Put $H=y(A_0B_0'-B_0A_0')$. A fold at $d=\sigma_m/2$ obeys

$$
 V(y)^d=y,\qquad P_d(y)=dH-A_0B_0=0.
$$

Indeed $P_d/(yA_0B_0)$ is the derivative of $f_d=d\log V-\log|y|$ off zero.

For clarity, $1<V<y$ for $y>1$, since $B_0-A_0=2(my+\ell)(y-1)$ and $A_0>2(my+\ell)$ there. The threshold ratio tends to $(n-1)/2$ at 1 and infinity at infinity. At $d=(n-1)/2$ the constant coefficient of $P_d(1+nu)$ vanishes and the linear one is positive by $\ell>m$, so the minimum is interior and below $(n-1)/2$. Here and below the coefficients in orders 1 through 3 of $P_d(1+nu)/n^2$ have the signs of

$$
 d(2m+n)-n(2m-1),\quad d(m+2n-3)-(3mn-m-2n),\quad d-2m-1.
$$

They follow by expansion with positive factors $2(n-1),2mn,2mn^2(m-1)$ respectively. At a fold the constant and leading coefficients are negative. The first and last thresholds exceed $m-1/2$, and the middle comparison has difference

$$
 3mn-m-2n-(m-1/2)(m+2n-3)=(m-1)(2\ell+3)/2>0.
$$

Hence $d>m-1/2$, since otherwise every coefficient is nonpositive.

At that minimum $f_d(1)=0$, $f_d'(1)<0$, and $f_d\le0$ for $y>1$, with an interior contact $y_+$. There is a preceding stationary point with strictly negative value. Also

$$
 P_d(0)=-\ell^2(\ell^2-1),\quad
 P_d(-\ell/m)=(2d-1)(\ell n/m)^2>0,\quad
 [y^4]P_d=-m^2(m^2-1).
$$

Thus the quartic already has four distinct real roots, two above one, one on each side of $-\ell/m$ on the negative axis. This proves uniqueness and quadratic contact. The stationary point in $(-\ell/m,0)$ is a minimum with value strictly below $f_d(-\ell/m)=-\log(\ell/m)<0$, since $y<0$ reverses the sign of $P_d$ in the derivative. These sign checks are essential to the degree bound.

**Step 2. Only rational exponents need exclusion.** If $d$ were algebraic irrational, the quartic forces $y_+$ algebraic, and $V(y_+)>1$ is algebraic. [Gelfond–Schneider](https://mathworld.wolfram.com/GelfondsTheorem.html) makes $V(y_+)^d$ transcendental, a contradiction. Suppose therefore $d=a/b$ in lowest positive terms. Every algebraic conjugate of $y_+$ satisfies the quartic and $B_0^a=y^b A_0^a$. Each has $f_d=0$ since $V>0$. Step 1 leaves only $y_+$ and possibly the outer negative root $y_-<-\ell/m$. Thus the field has degree one or two. In the latter case $b$ is even.

**Step 3. A denominator test independent of $\ell$.** Write $v=y_+^{1/a}=V(y_+)^{1/b}>1$. Since $a,b$ are coprime, Bézout gives $v=y_+^i V(y_+)^j$ with $ai+bj=1$, so $\mathbb Q(v)=\mathbb Q(y_+)$. The primitive minimal polynomial of $y_+$ has leading coefficient dividing

$$
 L=bm^2(m^2-1)
$$

by Gauss's lemma applied to $aH-bA_0B_0$. The denominator of the field norm of $y_+$ divides $L$. If the norm of $v$ has reduced denominator $k>1$, then $k^a\mid L$. In degree one this covers every nonintegral $v$.

In degree two there is one further possibility. If the norm of $v$ is integral but the trace has denominator $k>1$, the trace of $v^a$ has denominator exactly $k^a$. Indeed the power-sum recurrence $S_j=\operatorname{Tr}(v)S_{j-1}-\operatorname{Nm}(v)S_{j-2}$ starting with $2,\operatorname{Tr}(v)$ is monic of degree $j$ in the trace for $j\ge1$. Clearing $k^a$ leaves the leading numerator coprime to $k$. Again $k^a\mid L$. This step prevents an integral norm from being mistaken for an integral element.

In all these nonintegral cases $a\ge m$ and $b<2a/m$ by Step 1, so

$$
 2^a\le k^a\le L<2am^3\le2a^4.
$$

At $a=18$ this fails and the exponential to fourth-power ratio increases thereafter. For $2\le m\le a\le17,\ 1\le b<a,\ (a,b)=1,\ 2a>(2m-1)b$, test the divisors $k^a\mid L$ by integer division. **All survivors $(m,a,b,k)$** are $(2,2,1,2),(3,3,1,2),(4,4,1,2)$. Each has $b=1$, ruling out degree two.

**Step 4. Algebraic integers and the last eight tests.** The identities

$$
 (m+1)A_0-(m-1)B_0=2n((m-1)y+\ell),\qquad
 \operatorname{disc}_y(4A_0-B_0)=-4n(9\ell m-16\ell-m)<0
$$

give $V(y_+)<(m+1)/(m-1)\le3$ and $V(y)<4$ for all real $y$, since $4A_0-B_0$ has positive leading coefficient. If $v$ is a quadratic algebraic integer, $b$ is even, $a$ odd, and its conjugate $v_-$ is negative. Both $v$ and $-v_-$ lie strictly between 1 and 2 using $v_-^a=y_-$ and $v_-^b=V(y_-)$. The integral trace is therefore zero, giving $y_-=-y_+$. The equal ratios $V(y_+)=V(-y_+)$ and stationarity $dyV'(y)=V(y)$ at both points force a double positive zero of $V(y)-V(-y)$. Its numerator is

$$
 4ny\big(\ell(\ell-1)-m(m-1)y^2\big),
$$

with simple nonzero roots. This excludes the quadratic case.

An integral rational $v>1$ forces $v=2,\ m=2,\ b=1$. To bound $a$, put $p=my/(my+\ell)$ and

$$
 G=\frac{2V}{V-1}=m+\frac{n-1}{y-1}+p,\qquad
 -yG'=\frac{(n-1)y}{(y-1)^2}-p(1-p).
$$

At the candidate $G=4$, so $(n-1)/(y-1)=2-p>1$. Stationarity gives $4/a=-yG'>3/4$, hence $a\le5$. The rational noninteger cases from Step 3 have $v=j/2$ with odd $j$ and $1<v<(m+1)/(m-1)$. This leaves exactly eight rows. Substitute $y=v^a$ and eliminate $\ell$ between $B_0-vA_0$ and $aH-A_0B_0$. The unscaled resultants are

| $m,a,v$ | Resultant in $\ell$ |
|---|---:|
| $2,2,2$ | $-1990656$ |
| $2,3,2$ | $-137682944$ |
| $2,4,2$ | $1045094400000$ |
| $2,5,2$ | $889337778929664$ |
| $2,2,3/2$ | $-151875/1024$ |
| $2,2,5/2$ | $-147684009375/512$ |
| $3,3,3/2$ | $-1608322868361/2097152$ |
| $4,4,3/2$ | $-13510609666149375/67108864$ |

None vanishes. This contradicts rationality and completes the transcendence proof. In particular a rational input exponent can have zero or two open roots in the subcritical fold regime, never the exact interior touch. Bisection by exact interval counts encloses $\sigma_m$ to arbitrary accuracy.

**Independent finite regression.** Since every field conjugate retained in Step 2 has modulus greater than one, the reduced numerator of $|\operatorname{Nm}v|$ is at least two. Its $a$-th power divides the absolute constant term $b\ell^2(\ell^2-1)$. For $D\le128$ this gives $2^a<a\,128^4$, hence $a<34$. Testing prime valuations leaves 34,622 triples of a face pair and reduced exponent. The shifted coefficient signs leave 736 gcd tests on 3,969 eligible $(D,m)$ pairs in the full range. Every gcd is constant. This uses the opposite end of the quartic from the all-dimension elimination.

## 4 · Parity, dimension and the obstruction triples

Use $R$ for the ambient structure, $T$ for the operator, $C$ for the boundary certificate or obstruction. A shared triple format by itself has no implication.

| Test | $R$ | $T$ | $C$ |
|---|---|---|---|
| Odd count | Complex $n$-atom lists, integer multiplicity, radius $\varepsilon<1$ | Reversed polynomial and one conjugate reciprocal step | Zero-free disk contradicts root product $\le1$ at $n=2M+1$ |
| Continuous mass | Positive measures on the circle | Compress by squaring, then test Fourier Gram data | $WI-A\succeq0,\ A_{ij}=2\rho^{\lvert i-j\rvert}$ off diagonal, zero diagonal |
| Repeated companion bound | Truncated ring, specified links and column norm | Reverse Taylor factor and form column Gram | Second coefficient $(M/(M-1))^2$ versus 2 in the stated asymptotic families |
| Full norm | Slots over $\mathbb F[T]/T^k$ with shift metric | Compress the anchored perturbation at $J_k$ | Strict rational Gram positivity and the coefficient trace constraint |
| Isotropy | Labeled nondegenerate simplex metrics over the reals | Center a frame and require $S=I/D$ | Edge parametrization, codimension $(D-2)(D+1)/2$ |
| Planar interpolation | Interior positive affine coordinates | Fit $z/\bar z$ in the affine row space | Strict moment inequality in dimension two, residual space of dimension $N-3$ |
| Flat degree | Gradient on an isolating sphere in ${\bf1}^\perp$ | Normalize the gradient and sum local degrees | Signed partial binomial sum fixed by the punctured-domain boundary |

**Odd count proof.** Denote the truncation order by $k=2M+1$ here, $M\ge1$. Write $D^*_{\rm int}$ for the least number of middle atoms plus the two endpoints, with $|u_j|\le\varepsilon<1$ and multiplicities integral. The list polynomial $Q=\prod(1-u_jz)$ satisfies $(1-z^2)Q=1\bmod z^k$. Its log gives $\sum u_j^a=-2{\bf1}_{2\mid a}$ for $1\le a<k$. Degree rules out $n<2M$, and the leading product rules out $n=2M$ below unit radius. For $n=2M+1$ write $Q=\sum_{j=0}^M z^{2j}-\gamma z^{2M+1}$, $|\gamma|<1$. On the circle $|Q^*|=|Q|$, and $Q$ has no closed-disk zeros. Rouché gives the same exclusion for $Q+\gamma Q^*$. Its degree is $2M$, leading coefficient 1 and constant $1-|\gamma|^2$, impossible by the root product. Thus $D^*_{\rm int}(2M+1,\varepsilon)\ge2M+4$. At $\varepsilon=1$ the geometric polynomial works with $2M$ middle slots. This proof already allows arbitrary complex lists. A real scalar obstruction $\sum u_j^2\ge0$ is separate. Real matrices can have negative trace of the square, for example the rotation through a right angle. Neither imposes an odd real-matrix dimension wall on the perturbation problem.

**Crossover proof and control.** In the scalar relaxation sign symmetrization removes all odd moments. After squaring the normalized directions the required Fourier coefficients are $-2\rho^j$, $1\le j\le M$. The Toeplitz optimum is $W^*=\lambda_{\max}A=2(U_M(x)-1)$ with $x=(u+1/u)/2,\ \tau=1/\rho=u(1+u^M)/(1+u^{M+2})$, as in [the KMS calculation, Theorem 1](https://github.com/Foundation-0/math0/blob/235969e57600ba27e5f66087700afa4085cd0699/studies/tao-isp-fejer-riesz-companion/COMPANION_AND_KMS_ANALYSIS.md). One checks the positive eigenvector $u^j+u^{M-j}$ by geometric summation. Its polynomial $V(z)$ satisfies

$$
 (1-uz)(u-z)V(z)=(1+u^{M+2})\big(\tau z^{M+2}-z^{M+1}-z+\tau\big).
$$

For $M\ge3$, $u=\rho^{-1}(1+O(\rho^{-M}))$, so the geometric expansion of $U_M$ gives $W^*=2\rho^M+2\rho^{M-2}+O_M(\rho^{M-3})$. For $\mu$ repeats of the $2M$-slot factor with $a_j=(1/\mu)_j/j!$ (rising factorial), the **sufficient** column test is $\sum_{j=1}^M a_j^2\rho^{2j}\le1$. Since $a_j=(j\mu)^{-1}(1+O_M(\mu^{-1}))$, keeping the last two squares and rounding $\mu$ up gives

$$
 2M\mu_{\rm col}=2\rho^M+(M/(M-1))^2\rho^{M-2}+O_M(\rho^{M-3}).
$$

The strict coefficient comparison is precisely $M\ge4$ for integers $M\ge2$. The two expansions used together assume $M\ge3$ and fixed $M$ as $\rho\to\infty$. At $\rho=16$, the least counts passing that test are 8238 for $M=3$ and 131552 for $M=4$. Inertia of $nI-A$ is respectively $(4,0,0)$ and $(4,1,0)$. The 13-slot $M=2$ example in §2 beats the disk value under the strict norm budget with all links fixed at $1/2$. This falsifies a universal onset. The disk lower bound applies to **any** multiplier spectrum in that disk satisfying those power sums, even if the matrix is nonnormal. The norm test allows a different feasible set.

**Metric proof.** If the columns $\sqrt{D\mu_i}\,u_i$ form a coisometry, its Gram matrix is $I-vv^t$ for a positive unit vector $v$, by the balanced positive dependence. Consequently $D\mu_i=1-v_i^2,\ r_i\propto v_i/\sqrt{1-v_i^2}$. Conversely any such projection gives this frame. With $t_i=v_i^2/(1-v_i^2)$, squared edge lengths are

$$
 d_{ij}^2=c(t_i+t_j+2t_it_j),\qquad \sum_i t_i/(1+t_i)=1,\quad c>0 .
$$

Indeed the off-diagonal inner products of the displacements are $-ct_it_j$. The locus has at most $D+1$ dimensions with scale. At the uniform point the independent scale and the zero-sum parameter variations give constant edges and variations proportional to $dt_i+dt_j$. The unsigned incidence of a complete graph on at least three vertices is injective since every triangle kills all three possible kernel coordinates. The dimension bound is attained, giving codimension $\binom{D+1}2-(D+1)$ in metric space. This concerns the dimension of the locus, without a claim of smoothness at all its points. In a triangle, positive tangent lengths $a_i$ give sides $a_i+a_j$, and $t_i=a_i/\sum_{j\ne i}a_j$ realizes the law with a common scale. The corresponding barycentrics are proportional to opposite sides, the incenter. The derivative at the unique isotropic point is anticonformal in §1. Already in dimension three the right tetrahedra with perpendicular lengths $1,1,H$ require $1-H^2=0$ from equality of complementary products of the shifted squared distances $d_{ij}^2+c/2$.

**Degree proof.** At $s=D$, the regular sum of cubic terms is proportional to $\sum x_i^3$ on $\sum x_i=0$. Its projected gradient vanishes on the sphere if there are equally many coordinates of either sign and equal magnitude. Thus one cannot use parity of the leading map alone. For the actual field the outer sphere and the $n=D+1$ pole spheres have degree $(-1)^D$ each, giving the difference $(-1)^D(1-n)$. By [the regular simplex classification, §3](https://github.com/Foundation-0/math0/blob/2f45c66e8cc6906e65b18f8af6d4c9761106b6c3/studies/riesz-simplex-open-questions/RIESZ_CLASSIFICATION.md), at the harmonic value the only noncentral roots are one descending root per high group of size $2\le m\le j=\lfloor D/2\rfloor$. The low-group block has $\ell-1$ negative directions and the radial derivative is negative, so each contributes $(-1)^{n-m}$. Removing them and telescoping Pascal gives

$$
 \operatorname{ind}_0=-\sum_{m=0}^{j}(-1)^{n-m}\binom nm
 =(-1)^{D+j}\binom D j.
$$

Values at $D=2,3,4,5$ are $-2,3,6,-10$, using the normalized logarithmic limit in dimension two. The raw exponent-zero potential is constant. The codimension at $D=3$ is two even though the index there is three. Identical parity of $D=3,5$ yields different index parity. The exact common involution on angular characters kills odd moments, while it simultaneously discards the cubic information one wants for a cusp. This is the destructive effect of transferring the scalar symmetrization indiscriminately.

## 5 · Squared directions and sixth-order extrema

### KMS extremality fixes the sign of the quartic

Restrict to unit radii and reflection symmetry in both axes. Take the soft direction to be the **horizontal** axis and let $X=\Re u,\ T=X^2\in[0,1]$. Equilibrium holds and the vertical coordinate can be eliminated identically along the axis by symmetry and positive vertical curvature. At degeneracy $\mathbb E T=1/s,\ Z=-h$. The normalized even derivatives from §1 are

$$
 F_4(T)=(s+2)(s+4)T^2-6(s+2)T+3,
$$

$$
 F_6(T)=(s+4)(s+6)(s+8)T^3-15(s+4)(s+6)T^2+45(s+4)T-15.
$$

Their expectations divide the actual derivatives by $\alpha\kappa s$ and $\alpha\kappa s(s+2)$, respectively. Fourth-order contact vanishes exactly at $\mathbb E T^2=3/[s(s+2)]$. Equivalently

$$
 c_4=8\mathbb E T^2-8/s+1=\frac{(s-2)(s-4)}{s(s+2)},\quad
 c_4/c_2=(4-s)/(s+2).
$$

The right side is strictly less than 1. A normalized KMS progression of order $M\ge2$ in the squared direction requires $c_4/c_2=\rho>1$ in this axis convention. Thus it forces a **strictly negative** quartic at horizontal degeneracy. In fact negative raw quartic also precludes a zero reduced quartic when a nonzero mixed correction is subtracted.

There is an exact realization at $M=2$. In the even Gram for $1,u^2,u^4$, the constraints $c_2=-h,\ c_4=2h^2-1$ are precisely the lower variance wall $T=1/s$ almost surely. For $0<h<1/2$ choose

$$
 \rho=1/h-2h>1,\qquad W=2\rho/h,\qquad
 WI-A=W T_2((u^2)_*\mu),\qquad (WI-A)(1,2h,1)^t=0.
$$

The right-hand Gram matrix uses the measure pushed forward by $u\mapsto u^2$. Positivity follows from the four directions with $X=\pm1/\sqrt{s}$ and both signs of the other coordinate. The null vector is positive, so this is the optimum. Its polynomial $z^2+2hz+1$ is the KMS factor since $P_{2,1/\rho}(z)=\rho^{-1}(z^2+2hz+1)(z^2-z/h+1)$. At $h=7/25$ the directions are $(\pm3/5,\pm4/5)$, $\rho=527/175,\ W=1054/49$. The quartic is $-2(s-1)(s+4)/s^2$. No assumption of integral multiplicities is needed. At the other extreme take the two axes with total horizontal mass $1/s$, giving $(s-1)(s+4)/s$. These are the sharp quartic endpoints since $(\mathbb E T)^2\le\mathbb E T^2\le\mathbb E T$.

### Sharp interval moments and two butterflies

At the quartic zero write $p=1/s,\ q=3/[s(s+2)]$. The inequalities $\mathbb E[T(T-a)^2]\ge0$ and $\mathbb E[(1-T)(T-b)^2]\ge0$ give

$$
 q^2/p\le\mathbb E T^3\le q-(p-q)^2/(1-p)
$$

by $a=q/p,\ b=(p-q)/(1-p)$. Both are Gram localizers on the interval. Splitting each orbit equally over distinct sign choices yields the following **six-site** extremizers, all on the unit circle.

| Extremum | Support of $T$ | Mass at larger value | $\mathbb E F_6$ |
|---|---|---|---|
| Lower | $0,3/(s+2)$ | $(s+2)/(3s)$ | $-6(s-1)(s+6)(s+8)/(s(s+2)^2)$ |
| Upper | $1/(s+2),1$ | $2/[s(s+1)]$ | $2(s-1)(s+1)(s+6)(s+8)/(s(s+2)^2)$ |

The odd derivatives vanish by symmetry and $H_{\rm vertical}/(\alpha\kappa)=s-2>0$. Thus both are $A_5$ function germs. Their sixth signs are opposite. For the upper case let the oblique squared abscissa $a$ and horizontal mass $w$ vary. The Jacobian determinant of $(w+(1-w)a,w+(1-w)a^2)$ with respect to $(w,a)$ is $-(1-w)(1-a)^2\ne0$. This independently controls the second and fourth derivatives. Biasing right versus left in each of the two orbits controls the first and third derivatives at first order, since the determinant of the first and third abscissa powers is $x(x^2-1)\ne0$ at $x=\sqrt a$. These biases preserve reflection in the horizontal axis. This is a full four-control unfolding modulo constants for the upper $A_5$.

There is also a **fixed-site** realization using eight points. Mix the four oblique directions $T=1/s$ with the four axial ones in total axial proportion $2/(s+2)$. It has the required first two moments and

$$
 \mathbb E F_6=\frac{2(s-2)(s-1)(s+6)(s+8)}{s^2(s+2)}>0.
$$

This mixture works for every $s>2$. The KMS optimum interpretation of its oblique component requires $2<s<4$. The three orbit values $0,1/s,1$ allow both even controls by changes of positive masses alone, since the two-column moment determinant is $(1-s)/s^2$. The same two odd controls work.

**Three minima.** Write $K>0$ for the actual sixth derivative divided by $120$ at either positive model. Keep both reflections and use the two even controls to prescribe $g''(0)=4K\epsilon^4,\ g^{(4)}(0)/6=-5K\epsilon^2$ along the soft axis for small $\epsilon>0$. They exist by the inverse function theorem, and the weights stay positive. Then $g'(\epsilon z)/(K\epsilon^5)\to z(z^2-1)(z^2-4)$ in $C^1$ on compact sets by Taylor expansion. Its five simple roots persist. The three near $0,\pm2$ have positive soft curvature and the transverse curvature stays strictly positive. This proves three nearby strict minima on a strictly convex six-site configuration for every $\alpha>0$, and also on the fixed eight-site geometry for each such exponent. The six-site unfolding uses a geometric control. It supplies no four-site conclusion at small exponent.

### Matched falsification with every angular moment fixed

Use the upper model at $s=119/25,\ x=5/13$, with oblique ordinate magnitude $12/13$ and total horizontal mass $w=2/[s(s+1)]$. Give the horizontal pair radii $L\pm e$ and the oblique points of either abscissa sign radii $1\pm t$, $t=-we/((1-w)x)$. Then $\mathbb E z=0$ identically. Keep $\mu$ fixed by setting $q_i=\mu_i r_i^s$. These positive charges need not be rational. The effective weights, radii, directions and all normalized jets are rational. Reflection across the horizontal axis makes the stiff-coordinate solution zero for all three examples.

| $L,e$ | Normalized soft derivatives | Germ |
|---|---|---|
| $1,0$ | Orders 2 through 5 vanish, order 6 is $2323075392/84968975$ | $A_5$ |
| $2,0$ | Orders 2 and 3 vanish, order 4 is $-141/119$ | $A_3$ |
| $1,1/2$ | Order 2 vanishes, order 3 is $-45115300/175841421$ | $A_2$ |

Here $c_1=0,\ c_2=-69/119,\ c_3=0,\ c_4=1311/20111$ and indeed the entire unmarked measure is identical. Consequently even all its Toeplitz matrices together cannot settle the radial cusp test.

## 6 · Where each argument stops

Read down each column to the proof or counterexample in the last row. Each conclusion applies to the indicated inference.

| Level | 1 · Angular geometry | 2 · Bounds in both directions | 3 · Collision arithmetic |
|---|---|---|---|
| 0 | The same second harmonic controls the planar determinant and an even Gram block. | A curvature identity and a positive-polynomial dual are available. | A rational exponent produces a companion polynomial. |
| 1 | Why does the first moment fail? One displacement contributes an extra radius to the derivative. | Why choose an affine interpolation? The SOS differentiates the inputs as affine functions. | Why does disk inertia fail? The diameter has real dimension one. |
| 2 | Why keep the zero slice? It is exact at equal radius and has a sharp cubic disk. | Why does the SOS leave the optimal norm bound unchanged? The trace and product omit higher moments. | Why add a localizer? Its sign distinguishes the required real arc from other real roots. |
| 3 | Why does a triangle still move regularly? Its interpolant gives $bJ+c\overline{\mathbb E z^2}=0$. | Why can the reverse direction improve? The chord retains three moments beyond normalization. | Why does discriminant elimination stop at fixed $d$? Changing $a/b$ changes the polynomial degree. |
| 4 | Why can a fourth site break the argument? The residual space acquires one real dimension measured by $e-Z$. | Why is a cubic dual optimal? Tilting by $1/x$ supplies exactly four consecutive moments for a two-node rule. | Why can rationality still be decided? The logarithmic derivative quartic leaves at most two conjugates and bounds denominators. |
| 5 | Strict triangle inequality gives regularity. The identical-measure examples disprove determination by angular data. | The cap spectrum attains the norm bound. The squared quadratic remainder and its two zeros attain the relaxed chord floor. | Eight nonzero resultants exclude rationality. Gelfond–Schneider excludes algebraic irrationality. |

| Level | 4 · Obstruction comparison | 5 · Sixth-order test |
|---|---|---|
| 0 | Two count formulas and a coefficient comparison involve integers. | A squared-angle KMS polynomial annihilates four lifted directions. |
| 1 | Why separate integer atoms from real matrices? Their admissible lists and constraints differ. | Why does this fix a derivative? The abscissa square is constant on that support. |
| 2 | Why separate continuous from discrete parity? Averaging halves individual masses. | Why retain the fourth harmonic? It measures the variance of that square. |
| 3 | Why does the asymptotic crossing fail as a universal wall? The repeated-column test is sufficient only. | Why is quartic zero attainable outside KMS? Axial and oblique endpoints have opposite signs. |
| 4 | Why is the degree independent of this test? It subtracts oriented face orbits from a boundary degree. | Why does the sixth sign matter? It controls the two exterior critical points after the even perturbation. |
| 5 | The root product, rank of the incidence map and Pascal identity prove separate assertions. The fixed-link witness rejects identification. | The two interval residual squares attain both signs. The limiting derivative has five simple real roots, three stable. |

### Five further comparisons

| Lens | Test and outcome |
|---|---|
| Resonance and phase boundaries | Distinguish $\lvert Z\rvert=1$, $\lvert Z\rvert=h$ and $g_4=0$. They mark three different conditions. At $h=1/2$ the lifted optimum reaches $\rho=1$. At $r=1$ the curvature functional disappears. At $s=D$ the ray origin changes multiplicity. |
| Logarithms and dual variables | The log derivative in $y$ preserves the fold at fixed exponent and has degree four. Tilting the chord by $1/x$ gives a cubic integration problem. The logarithm of the product in the slot problem gives traces in a truncated ring. Each transformation records its own domain. |
| Modes and factored bases | The even two-character block is insensitive to antipodal splitting. The mixed inverse-radius block restores a bound. A weighted projection detects the single real residual at four sites. The conjugate-pair trace plane removes complex roots from signature counts. |
| Defects as tests | The antipodal rank mistake leads to the full phase family. A central repeated factor gives a false fold. The two nonreal disk roots expose the dimension mismatch. The $5/4$ symmetric test separates the two curvature assertions. A small column count in a different architecture defeats the universal $M=4$ reading. |
| Opposite constructions | Hold every angular moment fixed and change only the radii. Hold every eigenvalue fixed and change the metric representative. Hold $A,B,C$ fixed and collapse to the two-node rule. Hold the exponent fixed and move the relative group charge. These matched tests isolate which conclusions depend on the discarded data. |

### Sources, checks and open questions

The distance power here is $\alpha$ in $|p-a_i|^{-\alpha}$. The dimension $D$ of a simplex and the number of slots $D_{\rm slots}$ of a cyclic chain have separate meanings.

* [Moran and Cordella](https://arxiv.org/abs/2612.22234) give the simplex and power-mean setting. The [Riesz study](https://github.com/Foundation-0/math0/blob/2f45c66e8cc6906e65b18f8af6d4c9761106b6c3/studies/riesz-simplex-open-questions/README.md) gives the square, curvature and metric calculations, the [classification](https://github.com/Foundation-0/math0/blob/2f45c66e8cc6906e65b18f8af6d4c9761106b6c3/studies/riesz-simplex-open-questions/RIESZ_CLASSIFICATION.md) supplies the signed crossing and ray counts, and the [boundary analysis](https://github.com/Foundation-0/math0/blob/2f45c66e8cc6906e65b18f8af6d4c9761106b6c3/studies/riesz-simplex-open-questions/RIESZ_BOUNDARY.md) treats the fourth site. See the [exact checks](https://github.com/Foundation-0/math0/blob/2f45c66e8cc6906e65b18f8af6d4c9761106b6c3/studies/riesz-simplex-open-questions/verify_riesz_open_strike.py) for the three ball centres.
* [Tao, §§13–15](https://arxiv.org/abs/2612.21477v1) gives the cyclic extension. The [companion study](https://github.com/Foundation-0/math0/blob/235969e57600ba27e5f66087700afa4085cd0699/studies/tao-isp-fejer-riesz-companion/README.md) and its [KMS analysis](https://github.com/Foundation-0/math0/blob/235969e57600ba27e5f66087700afa4085cd0699/studies/tao-isp-fejer-riesz-companion/COMPANION_AND_KMS_ANALYSIS.md) give the disk and repeated-column comparisons. The strict norm benchmark in §2 specifies its own constant and checks both endpoint conditions at one common cut.

The verifier imports no project code and reads no upstream certificate. It reads its own source to record the SHA-256 and check the syntax tree. Each isolated run produced the same 11,561 bytes under Python 3.12.16 and SymPy 1.14.0. The largest peak resident set was 69,824 KiB under a 940,000 KiB virtual memory limit.

| Item | Value |
|---|---|
| Verifier SHA-256 | `f93aee70bb6bb20d7eceb6ca80c127a56a088253fd98bb7ac12b7649cdcd2073` |
| Certificate SHA-256 | `664a5e33213eed260bb163905b3d788c09e6b998c621fadc4fc51eed1b236602` |
| Isolated modes | `-I -B`, `-I -O -B`, `-I -B -W error` |

Run from this directory with SymPy installed in the selected interpreter.

```bash
ulimit -v 940000
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -I -B verify_braid_riesz_x_tao.py
python3 -I -O -B verify_braid_riesz_x_tao.py
python3 -I -B -W error verify_braid_riesz_x_tao.py
sha256sum -c SHA256SUMS
```

The proofs leave open the infimum exponent for three minima on four convex sites, the sharp floor for the geometrically constrained chord, and global finite optima for unrestricted perturbation architectures beyond the specified cases. No direct transfer to an infinite-dimensional invariant-subspace conclusion is claimed.
