# Three labelled cusps for every triangle

**N0** marks results already in the supplied work. **N1** marks deductions here relative to that work. Neither label asserts priority. The [earlier classification, §2](../riesz-simplex-open-questions/RIESZ_CLASSIFICATION.md) already proves the smooth oval and the three ordinary cusps for all positive exponents. We give a second proof of the count, because the coordinates that prove it also locate the cusps and separate them by vertex.

## 1. The equilibrium surface and its boundary (N0)

Use the convention of [Moran and Cordella, §§2, 8–10](https://arxiv.org/pdf/2612.22234). The distance exponent in the earlier classification is twice our $\alpha$. Take three labelled noncollinear sites $a_i$ in their Euclidean plane, $q_i>0$ up to common scale, and

$$
V_\alpha(p)=\sum_i q_i R_i^{-\alpha},\qquad v_i=a_i-p,\quad R_i=|v_i|^2,\quad
\alpha>0,\quad d=1+\alpha,\quad T=2d-1,\quad \tau=1/(2d).
$$

Write $\lambda_i$ for barycentrics and $L_{ij}=|a_i-a_j|^2$. For general $p$ away from sites put $\kappa=\sum_i q_i R_i^{-d}$ and $\rho_i=q_i R_i^{-d}/\kappa$. Direct differentiation gives

$$
\nabla V=2\alpha\kappa\sum_i\rho_i v_i,\qquad
\nabla^2 V=2\alpha\kappa(2dS_\rho-I_2),\qquad
S_\rho=\sum_i\rho_i v_i v_i^t/R_i.
$$

Thus equilibria are interior, $\rho=\lambda$ there, and the entire surface of equilibria is parametrised by

$$
\eta(p)=[\lambda_1R_1^d,\lambda_2R_2^d,\lambda_3R_3^d].
$$

From now on $S=S_\lambda$, $H=2dS-I_2$ and $D_0=\det H$ refer to this surface. The Hessian at fixed charges is evaluated **at** equilibrium. Its zero determinant away from equilibria is a different problem.

Let $A$ be twice the unsigned area, $J=\sum_i\lambda_i R_i=\sum_{i<j}\lambda_i\lambda_j L_{ij}$ and $P=\prod_i R_i$. Then $R_i=\sum_j\lambda_j L_{ij}-J$. The squared cross product of $v_i,v_j$ is $A^2\lambda_k^2$ for the remaining index $k$. Expanding the two by two determinant gives

$$
\det S_\rho= A^2\sum_{i<j}\frac{\rho_i\rho_j\lambda_k^2}{R_i R_j},
\qquad
\det S=\frac{A^2\lambda_1\lambda_2\lambda_3 J}{P},
\qquad
E=P D_0=4d^2 A^2\lambda_1\lambda_2\lambda_3 J-TP.
$$

In particular $\det(PH)=PE$. The extra factor matters in elimination. The physical critical locus is $E=0$ in the open triangle. At an open edge the surviving directions are parallel and $D_0=-T$. At a vertex the operator is undefined, but the weight of one unit projector tends to one so $D_0\to -T$ there too. These limits are uniform along convergent sequences of nondegenerate triangles with nondegenerate limit. No boundary solution survives. The vertices of the cleared sextic are spurious.

For opposite **lengths** $a,b,c$, set $l=a+b+c$. At the incenter $I$, $\lambda=(a,b,c)/l$, $J=abc/l$ and $R_1=bc(l-2a)/l$ cyclically. Since $4A^2=l(l-2a)(l-2b)(l-2c)$, we get $\det S(I)=1/4$. Trace one gives

$$
S(I)=I_2/2,\qquad H(I)=\alpha I_2,\qquad
\nabla^2 V(I)=2\alpha^2\kappa I_2
\quad(q_i=\kappa\lambda_i(I)R_i(I)^d).
$$

With other fixed charges the frame uses $\rho$ and the incenter need not be stationary.

### One regular oval (N0)

Here is the regularity argument from the [earlier study](../riesz-simplex-open-questions/RIESZ_CLASSIFICATION.md). Write $v_i$ as complex numbers, $e_i=v_i/\bar v_i$, $Z=\sum\lambda_i e_i$. Then $D_0=\alpha^2-d^2|Z|^2$. At each point interpolate the three values by $e_i=Z+b_0 v_i+c_0\bar v_i$. Use counterclockwise labels and write $[v,w]$ for the determinant of two vectors. Expanding the oriented area of the three unit values gives

$$
[e_2-e_1,e_3-e_1]=-4[v_1,v_2][v_2,v_3][v_3,v_1]/P<0.
$$

Hence $|b_0|^2-|c_0|^2<0$. The three values are distinct and $|Z|<1$. Set $W=\sum\lambda_i/\bar v_i$. Dividing the interpolant by $v_i$ and averaging gives $W=Z\bar W+b_0+c_0\bar Z$. Differentiating the barycentrics contributes the two affine slopes, and differentiating the directions gives

$$
Z_p=b_0-W,\qquad Z_{\bar p}=2c_0+Z(W+b_0),\qquad
\partial_p |Z|^2=2Z\bar c_0+|Z|^2\bar b_0-c_0\bar Z^2
$$

with $\partial_p=(\partial_x-i\partial_y)/2$. The first term strictly dominates for $0<|Z|<1$. At a zero the real differential is invertible since $Z_p=0$ and $Z_{\bar p}=2c_0$.

The boundary limit $|Z|\to1$ makes sublevels below one compact. The zeros are isolated, hence finite, and include $I$. Small positive sublevels are disjoint disks. Between any two positive levels below one, the flow of $\nabla|Z|^2/|\nabla|Z|^2|^2$ identifies their boundaries and adds collars. Two disks could never join, yet a path between two zeros lies in some sublevel below one. Thus $I$ is the sole zero and $|Z|=\alpha/d$ is one analytic Jordan curve with nowhere vanishing gradient.

### Which derivative detects a cusp? (N0)

Use log charge ratios relative to site 3. The charge differential of the force at equilibrium has two independent columns proportional to $\lambda_i v_i$ for $i=1,2$. Implicit differentiation shows that $D\eta$ has the kernel of $H$, and its determinant is a nowhere zero multiple of $D_0$. On the oval $H$ has eigenvalues $0,2\alpha$. A unit null vector $u$ is tangent exactly when

$$
\operatorname{adj}(H)\nabla_p D_0=0.
$$

This gradient is Cartesian. In barycentrics $(s,t)=(\lambda_1,\lambda_2)$ it is $[a_1-a_3, a_2-a_3]^{-t}\nabla_{s,t}D_0$, where the matrix has the indicated columns. One can replace $D_0$ by $E$ on the oval.

The derivative in direction $u$ has the same vanishing test as the fixed-charge third derivative. Indeed $D\eta\,u=0$ and varying the common scale multiplies a vanishing determinant. In an eigenbasis the derivative of the determinant is the nonzero eigenvalue times the derivative of the null entry. Writing $\beta_i=u\cdot v_i$, we therefore test

$$
C=\frac{D^3 V[u,u,u]}{2\alpha\kappa(2d)}
 =\sum_i\lambda_i\left((2d+2)\frac{\beta_i^3}{R_i^2}-3\frac{\beta_i}{R_i}\right)=0.
$$

On the oval $C$ and the null derivative of $D_0$ differ by a smooth nonvanishing factor for each local choice of $u$.

## 2. Inversion turns the contact into a moment identity (N1)

**Theorem (N1).** At every such contact the three numbers $h_i=u\cdot v_i/R_i$ are distinct. The middle one labels a site independently of the sign of $u$. For each choice of that site, the following formulas parametrize all contacts up to similarity, including reflection, at fixed $T>1$.

Invert about $p$. Write $g_i=v_i/R_i=(h_i,k_i)$ in the null and transverse directions and $w_i=\lambda_i R_i/J$. With expectation under $w$,

$$
\mathbb E g=0,\qquad \mathbb E gg^t=S/J=\operatorname{diag}(D,TD),
\qquad D=\tau/J>0.
$$

The three columns with entries $\sqrt{w_i}$, $\sqrt{w_i}h_i/\sqrt D$, $\sqrt{w_i}k_i/\sqrt{TD}$ are orthonormal. The matrix is square. Its rows give the Gram entries

$$
G_{ij}=g_i\cdot g_j=(1-T)h_i h_j+TD(\delta_{ij}/w_i-1).
$$

Since $\lambda_i=Jw_i G_{ii}$ and $\sum\lambda_i\beta_i^3/R_i^2=J\mathbb E h^3$, substitution gives

$$
C=(1-\tau)\left(4\mathbb E h^3/D-3\sum h_i\right)
  =(1-\tau)\left(\sum h_i+4h_1h_2h_3/D\right).
$$

The last equality follows by averaging the monic cubic with roots $h_i$. This removes the exponent from the contact equation once the variance is a coordinate.

Temporarily sort the projections, allowing ties. Zero mean and positive variance allow scaling the extremes to $-1,X$ with $X>0$. Write the middle value as $b$. Averaging $(h+1)(X-h)$ gives $X-D\ge0$. The equation $C=0$ forces

$$
b=\frac{D(X-1)}{4X-D}.
$$

Even at $D=X$ this lies strictly between the extremes. Hence there are no ties and in fact $0<D<X$. Choose $Y=D/(X-D)>0$. For the rest of the construction fix the label of the middle site as 2 and choose the sign giving $h_1<h_3$. We have

$$
h=\left(-1,\frac{(X-1)Y}{4+3Y},X\right),\quad
D=\frac{XY}{1+Y},\qquad
w_i=\frac{D+h_j h_k}{(h_i-h_j)(h_i-h_k)}
\quad(\{i,j,k\}=\{1,2,3\}).
$$

The weights follow by averaging the quadratic Lagrange basis. Conversely for all $X,Y>0$ these are positive. The middle numerator is $D-X<0$ and the others are $D+bX,D-b>0$ by the formula for $b$. They reproduce moments $1,0,D$.

Complete the first two orthonormal columns by a third, unique up to reflection. The resulting $g_i$ span the plane and have positive barycentric mean zero. Invert again to obtain the triangle with $p=0$, $v_i=g_i/G_{ii}$. Each $g_i$ is nonzero since $w_i<1$ and the two variances are positive. Recover

$$
J=1/((1+T)D),\qquad \lambda_i=Jw_i G_{ii},\qquad
R_i=1/G_{ii},\qquad q_i\propto w_i G_{ii}^{1-d}.
$$

Indeed $\sum w_i G_{ii}=(1+T)D$, $\sum\lambda_i v_i=0$, and $S=J\mathbb E gg^t$. Positive barycentrics and spanning exclude collinearity. These data have $C=0$ by construction. The squared sides opposite $i$, up to a common factor, are

$$
F_i\ \propto\ G_{ii}(G_{jj}+G_{kk}-2G_{jk}),
$$

since inversion divides $|g_j-g_k|^2$ by $G_{jj}G_{kk}$. Thus the map from $(X,Y,T)$ to squared shape and barycentrics is rational. Recovering charges can require real powers.

## 3. From the positive quadrant to all triangle shapes (N1)

**Theorem (N1).** For every $T>1$ and every designated middle site, the map of §2 from $X,Y>0$ to labelled shapes is an analytic diffeomorphism. Its inverse varies analytically with $T$. Each contact is simple. Thus the three cusps continue over the entire open shape and exponent domain, without collision, birth or loss.

### Exact sign calculation

Use $B=1+Y$, $a=XY$, $U=4+3Y$, $H_i'=Uh_i$, and set

$$
N_i=aU^2+BH_j'H_k',\qquad W_i=B(H_i'-H_j')(H_i'-H_k').
$$

These give $w_i=N_i/W_i$. Put $G'=BU^2(\prod N_i)G$ and define the specific polynomial representatives

$$
F_i=G'_{ii}(G'_{jj}+G'_{kk}-2G'_{jk})/K,
$$

$$
K=X^4Y^4 B U^{10}(XY+X+2Y+3)(2XY+3X+Y+1).
$$

Here $K$ is strictly positive. The only large expansion used in the proof is

$$
\mathcal J=\det[F,\partial_X F,\partial_Y F].
$$

The exact division and sign are reproducible by [the integer calculation](verify_triangle_caustics.py) in `chart()`. The following is also a recipe to check the computation independently.

1. For each pair $i,j$ form $(1-T)BH_i'H_j'\prod N+TaU^2(\delta_{ij} W_i\prod_{r\ne i}N_r-\prod N)$. These are the entries of $G'$.
2. Form each numerator, divide by $K$ with zero remainder, and differentiate the coefficient arrays. Their respective degrees in $(X,Y,T)$ are $(4,6,2),(6,6,2),(6,6,2)$.
3. Sum $F_i(F_{j,X}F_{k,Y}-F_{j,Y}F_{k,X})$ over cyclic orders. The degree triple is $(14,16,5)$. There are **919 nonzero integer coefficients**, least $-114325772544$, greatest $-576$. All have the same strict sign.

This finite sign certificate proves $\mathcal J<0$ throughout the positive octant. In the chart $(F_1/F_3,F_2/F_3)$ the ordinary Jacobian determinant is $\mathcal J/F_3^3$. In particular it never vanishes.

### Global argument

Fix $T$. Suppose the shapes of a sequence in the chart stay in a compact subset of the nondegenerate shapes. Normalize sites 1 and 2 to $(0,0),(1,0)$ and site 3 to the upper half-plane. Pass to convergent subsequences of the shapes, the marked points and the unit null directions in these coordinates. The limit point is interior by the boundary estimate in §1. It is a contact by continuity. Its projections are distinct by §2. In these physical units the least projection stays negative. Dividing projections by its absolute value and the variance by its square recovers $X,D$, with $0<D<X$ at the limit. Thus $Y=D/(X-D)$ stays finite and positive. This proves properness.

A proper local diffeomorphism has open and closed image here, and is a covering onto that image. The target is the whole connected, simply connected upper half-plane. The positive quadrant is connected, so the covering has one sheet. Keeping $T$ as an additional coordinate gives the asserted analytic dependence by the inverse function theorem. This proves global uniqueness for each label without assuming the prior count.

### Why a contact is ordinary

Allow $b=h_2$ to vary before imposing $C=0$. Near a contact the coordinates $(X,D,b)$ describe the full surface of marked critical points over shapes at fixed $T$. In fact the same weight formula and orthogonal completion are analytic while weights stay positive and projections distinct. Conversely the simple eigenline, the sign choice and scaling recover these three coordinates analytically. Reflection is removed by the upper half-plane normalization. On this three-dimensional surface the normalized contact expression $C/(1-\tau)$ in the chosen scale is

$$
X-1+b(1-4X/D).
$$

Its $b$ derivative is nonzero. Its zero surface projects locally diffeomorphically to shape by the sign computation. Therefore the tangent to the fixed-shape oval, which is vertical for this projection, is transverse to the contact equation. In particular the null derivative of the determinant has a simple zero along the oval.

For clarity, rank one puts the charge map locally in the form $(x,y)\mapsto(x,f(x,y))$. The critical curve is $f_y=0$. At contact $f_{yy}=0$, regularity gives $f_{xy}\ne0$, and the simple zero along the curve gives $f_{yyy}\ne0$. Indeed changing the defining determinant and the null vector multiplies the contact test on the curve by nonzero factors. For its graph $x=x(y)$, $x'=0$ and $x''=-f_{yyy}/f_{xy}$. The image $\gamma(y)$ satisfies $\det(\gamma'',\gamma''')=2(x'')^2 f_{xy}\ne0$. This is an ordinary semicubical cusp. Everywhere else $f_{yy}\ne0$, giving a fold. The physical oval itself stays regular throughout.

## 4. A cubic at each vertex (N1)

**Theorem (N1).** Fix a nondegenerate triangle, put the labelled vertex at zero and call the other two vectors $A_1,A_2$. Write $P_1=|A_1|^2$, $P_2=|A_2|^2$, $M=A_1\cdot A_2$. Let $z$ be the unique positive root of

$$
P_1z^3+(2P_1-M)z^2+(M-2P_2)z-P_2=0.
$$

Set $r=zP_1/P_2$, $W=A_1+r A_2$, $L=|W|$ and choose a unit $e\perp W$ with $e\cdot A_1>0$. Define

$$
B_0=\frac{(e\cdot A_1)^2}{P_1}+r\frac{(e\cdot A_2)^2}{P_2}>0.
$$

As $\tau=1/(2d)\downarrow0$, the contact with this middle label satisfies

$$
p=\tau W/B_0+O(\tau^2).
$$

In particular the contacts approach three different vertices. In the same vertex order the projective powers $[q_i^{1/d}]$ tend to $[0,P_1,P_2]$.

**Proof.** Temporarily vary $r>0$ and put $p=\epsilon W$ with barycentrics $(1-\epsilon(1+r),\epsilon,\epsilon r)$. Use axes $n=W/L,e$. The first site's projector is constant for fixed $r$. In these axes the frame extends analytically to $\epsilon=0$, with

$$
S_{ee}=\epsilon B_0+O(\epsilon^2),\qquad
S_{ne}=\epsilon L C_0+O(\epsilon^2),\qquad
C_0=\frac{(A_1\cdot W)a-r(A_2\cdot W)b}{L^2},
$$

where $a=e\cdot A_1/P_1>0$, $b=-e\cdot A_2/P_2>0$. The least eigenvalue is $\epsilon B_0+O(\epsilon^2)$, so setting it equal to $\tau$ solves analytically for $\epsilon=\tau/B_0+O(\tau^2)$. The corresponding unit eigenvector is $e-\epsilon L C_0 n+O(\epsilon^2)$. Consequently the projections extend analytically with limits $(C_0,a,-b)$, including the cancelling factor of $\epsilon$ at the first site. The variance $D=\tau/J$ tends to $B_0/(P_1+rP_2)=ab$ since $aP_1=rbP_2$.

The contact equation $D\sum h_i+4\prod h_i=0$ now limits to $ab(a-b-3C_0)=0$. With $z=a/b=rP_2/P_1$, the product $(a-b-3C_0)L^2/b$ is $P_1/P_2$ times the displayed cubic. Its coefficient list has one sign change, since $M^2<P_1P_2$ excludes $M>2P_1$ and $M>2P_2$ simultaneously. The constant is negative and the leading coefficient positive. Descartes' rule gives exactly one positive root counted with multiplicity, hence it is simple. The implicit function theorem gives a branch $r(\tau)=r(0)+O(\tau)$. At its limit $C_0=(a-b)/3$ is strictly between $-b$ and $a$. The global uniqueness in §3 identifies the branch. Finally $q_i^{1/d}\propto\lambda_i^{1/d}R_i$ and the three barycentric powers tend to one. This expansion is for fixed shape. No uniform remainder at a flat triangle is assumed.

## 5. Keeping charges fixed at the equilibrium (N0 conclusion, N1 bound)

A separate nonvanishing test is possible even for the spatial gradient of $\det\nabla^2 V$ with charges frozen. Off contact on the oval the null cubic already suffices. At contact let $f$ be the transverse unit vector and $M_*=\mathbb E(h^2 k)$. This is nonzero because the three distinct values of $h$ make $h^2$ independent of $1,h$ and $k$ spans their weighted orthogonal complement. Differentiation and the Gram identity give

$$
\frac{D^3 V[u,u,f]}{2\alpha\kappa(2d)}
=(2d+2)J M_*-\sum\lambda_i k_i
=\frac{M_*}{D}\left(2-(1-\tau)D\frac{\sum k_i}{M_*}\right).
$$

Quadratic interpolation of the leading coefficient gives $w_i k_i=M_*/\prod_{j\ne i}(h_i-h_j)$, since the first two moments against $k$ vanish. Set $m=D/X$ in the normalized coordinates, $a=3-m$. Then

$$
D\frac{\sum k_i}{M_*}
=\sum_i\frac{D}{D+h_j h_k}
=(a+1)\left(\frac1{a+X}+\frac X{aX+1}\right)-\frac m{1-m}
\le 2-\frac m{1-m}<2.
$$

Here $j,k$ are complementary to $i$. Subtracting the parenthesized contribution including its factor from 2 gives $(a-1)(X-1)^2/((a+X)(aX+1))$. The bracket multiplying $M_*/D$ is therefore greater than $2\tau$. The frozen determinant also has nonzero gradient at every degenerate **equilibrium**.

## 6. The two regions, their boundary and the saddle branches

**Classification (N0).** In the plane of log charge ratios the image of the closed physical disk $D_0\ge0$ is a closed topological disk. Indeed [Moran and Cordella, Theorems 1.1–1.3](https://arxiv.org/pdf/2612.22234) give uniqueness of a positive semidefinite equilibrium and exclude degenerate local minima. Thus the map is injective on this compact disk. Its interior maps diffeomorphically to the bounded component by the inverse function and Jordan curve theorems. The boundary is an embedded topological circle with three ordinary cusps. Its smooth arcs are folds. There is no assertion of an exact hypocycloid.

| Projective charges | Strict planar minima | Ordinary saddles | Degenerate point and gradient index | Total |
|---|---:|---:|---|---:|
| Exterior | 0 | 2 | none | 2 |
| Bounded component | 1 | 3 | none | 4 |
| Open fold arc | 0 | 2 | one, index 0 | 3 |
| Cusp | 0 | 1 | one, index $-1$ | 2 |

For the signs, trace is positive and the log charge Jacobian in barycentrics has determinant $D_0/(\lambda_1\lambda_2\lambda_3)$. An ordinary fold has local degree zero. At a cusp the local one-preimage side is exterior since the three-preimage side includes a positive determinant. Its single local saddle gives degree $-1$. For positively oriented sites these local map degrees equal the gradient indices. Indeed the gradient at fixed log ratios $q_{\log}$ is a smoothly varying invertible matrix times $q_{\log}-\eta(p)$, by integrating its charge derivative along the segment. Near the equilibrium the matrix has positive determinant, and negation in the plane preserves orientation. On a large circle the gradient winds once, and it winds once around each of the three poles. The equilibrium indices therefore sum to $1-3=-2$. This gives the table, with Morse indices 0 and 1 on the regular branches. A transverse crossing into the bounded component creates one saddle and one minimum. At a cusp two saddles and the minimum coalesce. A Maxwell set defined by two distinct equal-depth local minima is empty here. The degenerate locus is a bifurcation set.

**Saddle continuation (N1 relative to the supplied classification).** The three interior saddles give three globally single-valued analytic branches. A different branch meets the minimum on each of the three fold arcs. In the exterior a loop once around the disk interchanges the two saddles.

To see this, the charge map is proper. At an open edge one charge tends to zero compared with a surviving one. Approaching vertex $i$ with $\delta=1-\lambda_i$, its raw charge is $O(\delta^{2d})$ while some other is at least a positive constant times $\delta$. Hence log ratios escape every compact set. Over either regular component the restriction is a finite covering, so the interior covering splits over a disk. Along a fold the merging saddle is locally constant as a branch label. The two adjacent folds at a cusp use distinct saddles. In the local three-root region the middle root meets the first root on one arc and the last on the other, by the ordinary cusp normal form $(s,t)\mapsto(s,t^3+st)$. Thus all three arc labels differ.

The preimage of the closed charge disk is compact in the open triangle. Its complement contains a connected collar of the triangle boundary. Every component of this complement covers the entire exterior by path lifting. A component missing the collar would have compact closure in the open triangle and bounded image, which is impossible. So the exterior covering is connected of degree two. A generator of the fundamental group of the exterior must swap the sheets.

## 7. Exact elimination and the limits of a gcd

**Test (N0).** In the coordinates $s,t$ of §1 clear each row of the differential of $\log(q_i/q_3)$ by $\lambda_i\lambda_3 R_iR_3$ for $i=1,2$. Call the two polynomial rows $L_i$. Set

$$
B_i=L_{i1} E_t-L_{i2}E_s.
$$

Then $E=B_1=B_2=0$ in the open simplex is equivalent to the null tangency test. On the regular oval the tangent $(E_t,-E_s)$ must be killed by **both** charge rows. A single adjugate column could vanish. For $d=m/n$ the code multiplies $E$ by $n^2$ and each row by $n$. It checks the row determinant identity exactly.

**Finite calculation and counterexample (N1).** For the ten shapes and nine exponents in the [certificate](TRIANGLE_CAUSTICS_CERT.json), both $\operatorname{Res}_t(E,B_i)$ are nonzero polynomials in $s$. The leading coefficient of the scaled sextic in $t$ is $-n(2m-n)L_{23}^3$, a nonzero constant. Hence no common curve component exists, even a vertical one. The same nonvanishing holds **generically** over the rational function field in the squared sides and $d$ by specialization. A drop of row degree at specialization could only introduce powers of the nonzero sextic leading coefficient in the padded resultant. No statement about every specialization follows from that argument.

The verifier computes Sylvester determinants at consecutive integers and interpolates up to the product of total degrees, a bound from the resultant's weighted homogeneity. It takes the primitive gcd of the two projections. Writing $(a,b,c)=(L_{23},L_{13},L_{12})$, all 90 gcds admit the factor

$$
s^{16}(s-1)^6(cs^2-(a+c-b)s+a).
$$

It has no roots in the open interval by the strict triangle inequalities. After removing it, 89 of the 90 residual polynomials have degree 12. At $(5,5,4)$ and $\alpha=1$ the degree is 14 with an extra $(4s-5)^2$. Even a common projected root can come from different values of $t$. These degrees do not count real contacts.

For a direct check take $\alpha=1$, $p=(0,0)$, sites $(-13,26),(5,-25),(5,5)$ and charges $(2197,1690,10)$. Then

$$
\lambda=(10,13,13)/36,\quad H=\operatorname{diag}(0,2),\quad
\nabla_p E=(0,11830000),\quad (X,Y)=(13/2,1/2).
$$

The Cartesian adjugate kills this gradient. In barycentrics $\nabla E=(248430000,-354900000)$, so using the same Cartesian adjugate directly on that pair would miss the cusp. Both resultants are nonzero and vanish at $s=5/18$. Thus a unit bivariate gcd coexists with an isolated interior solution, even for scalene integer data.

**Independent enclosures (N1).** For each of the 3–4–5, 5–12–13 and 13–14–15 triangles at $\alpha=1/2,1,2$, rotate the labels cyclically to put each designated vertex second. Solve $bF_1-aF_2=bF_3-cF_2=0$ with squared sides as above. The certificate gives 27 centres in units of $10^{-14}$ and coordinate radii $10^{-12}$ in the positive chart. For each box substitute centre plus radius times $(u,v)$, multiply by $10^{168}$, and call the resulting pair $f$. Its linear part $L$ is invertible. In each component of $L^{-1} f$ the sum of absolute constant and degree-weighted absolute nonlinear coefficients is below $1/10$. Hence $x\mapsto x-L^{-1}f(x)$ takes the closed unit square strictly inside itself and contracts in the maximum norm. These exact checks give one root per box independently of the global covering argument.

## 8. What forces the count?

| Level | Reduction | Scope |
|---|---|---|
| L0 | Charge images have three cusps, physical curves have none. | N0 |
| L1 | The determinant is a regular defining function. Only a null tangency kills the image velocity. | N0 |
| L2 | Inversion and the weights $w_i$ turn the frame into a covariance. | N1 use here |
| L3 | Three orthonormal columns exhaust three rows. The row identity eliminates the transverse coordinate. | N1 reduction |
| L4 | The cubic reduces to $D\sum h_i+4\prod h_i=0$, forcing a unique middle label and two positive parameters. | N1 |
| L5 | The shape Jacobian has one strict sign. Compactness makes the projection proper, and simple connectivity gives one sheet per label. | N1 |

The exact algebra ends with a coefficient sign. The passage from local invertibility to one sheet uses topology. Both are needed for this proof.
