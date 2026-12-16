# What survives the loss of affine independence?

We use the [notation of the study](README.md) and the numbering of [Moran and Cordella](https://arxiv.org/abs/2612.22234). In dimension $D$ the potential is $V_\alpha(p)=\sum q_i\|p-a_i\|^{-2\alpha}$ with positive charges. The [verifier](verify_riesz_simplex_unlocks.py) checks algebra and rational enclosures. The limiting arguments below and the numerical observations have different scopes.

## Why does the same exponent work for every power mean?

Write $m_1=E[y]$, $w=m_1+z_3/z_2$ and $s=z_4-z_2^2-z_3^2/z_2$. For $z_2>0$, $s$ is the mean square residual after projecting $(y-m_1)^2$ onto $1,y-m_1$. Put $f=|M_r''|=|1-r|M_r z_2$. At $r=1$ use the continuous normalisation $f/|1-r|=M_r z_2$ throughout, since the arithmetic mean itself is affine.

The split at $r=1/2$ in (6.3) discards $(2-r)^2\operatorname{Var}_H(y_i+y_j)$ and bounds $(1-2r)(-(1-r)E[y^2]-rm_1^2)$ below by $-\max(1-2r,0)E[y^2]$. Keeping the variance gives

$$
(\log f)''=(1+r)E[y^2]+2(1-r^2)z_2+(2-r)(3-r)s/z_2+(2-r)w^2.
$$

The first two terms equal $(1+r)m_1^2+(1+r)(3-2r)z_2$. This is sharp at every ratio $m_1^2/z_2$ because $P=(p,1-p)$ and $y=(-p,1-p)$ give $w=s=0$. In particular the centred constant improves on $1+r$ for $-1<r<1$.

Since $(\log f)'=-(1+r)m_1-(2-r)w$ and $(1+r)+(2-r)=3$, completing the square removes the shift entirely.

$$
-3f^{1/3}(f^{-1/3})''=(\log f)''-\tfrac13((\log f)')^2
=(1+r)(3-2r)z_2+(2-r)(3-r)s/z_2+\tfrac{(1+r)(2-r)}3 z_3^2/z_2^2=:E_r>0.
$$

The three terms work for $-1<r<3/2$, including attractive Riesz $-1/2<\alpha<0$, geometric mean $r=0$ (giving $3z_2+6s/z_2+2z_3^2/(3z_2^2)$), repulsive Riesz and convex $L_r$ norms. For $-1<r<1$ this strengthens Proposition 7.3 and extends the curvature argument of Lemma 6.2,

$$
-M_r^{(4)}=\tfrac43(M_r''')^2/(-M_r'')+(-M_r'')E_r>0.
$$

For $1<r<3/2$ the fourth derivative is positive. A common shift of all slopes leaves $E_r$ fixed while making $((\log f)')^2$ arbitrarily large, ruling out every $\beta>1/3$. More generally a smooth degree-one mean with nonzero transverse quadratic term has small-dispersion curvature proportional to $(1+m_1t)^{-3}$ by factoring $1+m_1t$ out before Taylor expansion. Its inverse cube root is affine. At $r=-1$ this is exact for two sites. At $3/2$ the symmetric two-site residual vanishes, and $M_2=\sqrt{1+t^2}$ gives $(\log M_2'')''(0)=-3$.

### What fails at finite separation?

The forward implication on $(0,1)$ is infinitesimal. For $r<0$ and $s>0$ the kernel $\sinh((1-r)s)/\sinh s$ exceeds $1-r$ by strict increase of $\sinh x/x$. At zero exponent $K_0=1$. At $r=-1/2$, $k=(4/9,9/4)$ gives excesses $-78125/472392$ in (5.8) and $-3125/15552$ in Lemma 5.2 while the differential argument still works.

Conversely take $h=(-M'')^{-1/3}=\sqrt{1+99t}$, strictly concave. With the endpoint and quadratic data in the [certificate](RIESZ_SIMPLEX_UNLOCKS_CERT.json), the two curvatures are $47590894386/24614263195$ and $-1909709829/624905710$. Their sum is $-3453255742253219919/3076318723599668690$. Thus even this stronger curvature hypothesis alone cannot give the quantitative chord bound. A converse exploiting the full power-mean structure remains OPEN.

## How can a fifth charge create two more minima?

At the rhombus threshold $q_v^*=h^{2d}/(2d-1)$, $V_{yy}=0$ and $V_{xx}=\Delta V=16\alpha^2(\alpha+1)/(2\alpha+1)>0$. Both $(1+y^2)^{-\alpha}$ and $(h\pm y)^{-2\alpha}$ have positive quartic coefficients, giving the supercritical pitchfork. A weight search over $e^{[-2,2]}$ misses a different mechanism at $q_0\sim10^{-3}$.

Adding $\varepsilon$ at a minimum with least eigenvalue $0<\lambda_1<\lambda_2$ balances the quadratic at radius $(2\alpha\varepsilon/\lambda_1)^{1/(2\alpha+2)}$. In the two least-eigenvector directions the limiting curvatures are $2(\alpha+1)\lambda_1$ and $\lambda_j-\lambda_1$, giving two minima by persistence. For an isotropic Hessian the radial curvature stays positive and elimination of the radius leaves the cubic as the first angular term. For $c_1\cos\theta+c_3\cos3\theta$ the derivative factors as $-\sin\theta[c_1+3c_3(4\cos^2\theta-1)]$. Thus $|c_1|<3|c_3|$ gives six simple extrema, three minima.

An equilateral triangle has a pure third harmonic, so a sufficiently small central charge gives three minima for each $\alpha>0$. The planar Morse count $\#\min-\#\mathrm{sad}=1-N$ then requires six saddles if these are all the minima and the critical points are Morse, giving nine equilibria. For the regular $D$-simplex above $\alpha=(D-2)/2$, the central Hessian is positive scalar and the cubic on the sum-zero unit sphere is proportional to $\sum y_i^3$. At a single negative outlier and $D$ equal positive coordinates the constrained Hessian is positive on the variations among the equal coordinates. Permuting gives $D+1=N-1$ minima (reverse signs for a negative coefficient). The tetrahedral witnesses at $\alpha=1,2$ use $64364/12526141509$ and $301564612/6424445035560447$.

For the triangle with vertices $(1,0),(-1/2,\pm\sqrt3/2)$ the Coulomb balance at $(-t,0)$ gives $q_4=t^2[(1-2t)/(1-t+t^2)^{3/2}-(1+t)^{-2}]$. At $19/99$ and $13/133$ the distances are $91/99$ and $127/133$, with opposite signs of $H_{xx}-H_{yy}$ bracketing isotropy. The sampled ratio $|c_1/(3c_3)|$ ranges from 0.032 to 0.521 over $0.1\le\alpha\le5$. Splitting all three wells gave nine minima for seven charges numerically at $\alpha=1/4,1/2,1$. The extrapolation $M_2(N)\ge2N-5$ remains open. We initially found at most two minima in 192 convex tests. The [convex kites](RIESZ_BOUNDARY.md) now give three.

### Two independent five-charge certificates

Use unit weights at $(1,0),(-1/2,\pm b)$ and weights $q_4,q_5$ at zero and $(-t,0)$. In each case $q_5=10^{-6}$.

| $\alpha$ | $b$ | $t$ | $q_4$ | box radius |
|---|---|---|---|---|
| $1/2$ | $866025404/10^9$ | $116442879/10^9$ | $1362794/10^9$ | $10^{-8}$ |
| $1$ | $13/15$ | $11567/65875$ | $7292/5002727$ | $10^{-6}$ |

For each centre $x$ in the verifier take the rational approximate inverse $Y$ from the point Hessian. On each box $X$ the verifier encloses $-Y\nabla V(x)+(I-YH(X))(X-x)$ strictly inside $X-x$, with positive Hessian trace and determinant throughout. The five boxes are pairwise disjoint. Integer square roots enclose Coulomb distances between consecutive grid bounds at precision $10^{-24}$ per endpoint. Thus $M_2(5)\ge5>4$ independently of the limiting construction.

### What must the fiber absorb?

For any non-simplex configuration ($N > D+1$) and ANY two PSD critical points $p_1 \neq p_2$ with $\lambda=\Lambda(p_1), \mu=\Lambda(p_2), \delta=\mu-\lambda, w=p_2-p_1$, Eq. (3.5) + Eq. (5.13) on $\Delta^\circ$ hold, forcing: $\frac{\Delta_{\mathrm{fiber}}(\lambda,\delta)}{d J(\lambda)} + \frac{\Delta_{\mathrm{fiber}}(\mu,\delta)}{d J(\mu)} > d^2\widetilde{F}_{\sup}(p_1)[w,w] + d^2\widetilde{F}_{\sup}(p_2)[w,w] + \frac{2(AB-C)^2}{C(1+A)(B+C)} > 0$ (verified in pure $\mathbb{Q}$ on the tuned square: LHS $= \frac{45775893482730000}{1428495164352739} \approx 32.045 >$ RHS $= \frac{2687100000}{847691621} \approx 3.170$).

Indeed the [weighted orthogonal projection](OPENQ3_Q5_REPORT.md) with weights $R_i/\lambda_i$ splits the tangent into a horizontal lift and an affine kernel of dimension $N-D-1$. Subtracting the squared residual $\Delta_{\rm fiber}/(dJ)$ from the horizontal curvature gives the full curvature at each endpoint. Sum and apply (5.13). For a simplex the residual vanishes, which is impossible. The square uses $y=5/12$, $q_v=1685159/13052377$, horizontal curvature $6260000/7123459$ at each end and chord term $20000/14161$.

On the fiber, $G^{1/r}$ is strictly concave and the denominator is positive affine. The maximum is smooth and interior, with physical inertia at equilibrium. The unrestricted Hölder envelope is $\alpha^{-1}\log V_\alpha$ and its optimiser lies on the prescribed fiber at equilibrium. The fiber minimum on the closure reduces to $\min_{T\ni p} F_T(p)$ over Carathéodory sub-simplices, hence creases at switches and $|t|^r$ cusps at vanishing coordinates.

## Why does every triangle have the same limiting cusp count?

Put $z_k=(a_k-p)/\sqrt{R_k}$, $S_{\rm aniso}=\sum\lambda_k z_k^2$ and let $\Omega$ be the product of the outward unit contact normals $\nu_k$ opposite the vertices. Angle bisection gives $z_k^2=\Omega\bar\nu_k$ at the incenter $I$. Since the barycentric coordinates are side lengths divided by perimeter, polygon closure gives $S_{\rm aniso}(I)=0$. The determinant gap is $\alpha^2/[4(1+\alpha)^2]$.

Differentiate $\sum\lambda_k(a_k-p)/(\bar a_k-\bar p)$ using the affine barycentrics. In tangent lengths $u,v,w$ reduce modulo $(u+v+w)r_{\rm in}^2=uvw$ as in the verifier. This gives the anti-conformal incenter identities

$$
\partial_p S_{\rm aniso}(I)=0,\quad
\partial_{\bar p}S_{\rm aniso}(I)=-\Omega/r_{\rm in},\quad
\det DS_I=-1/r_{\rm in}^2,\quad
Z_3(I)=\sum\lambda_k z_k^3/\sqrt{R_k}=-\Omega/(2r_{\rm in}).
$$

Thus $|S_{\rm aniso}|=r$ has a smooth inverse parametrisation near $I$, with radius $r r_{\rm in}+O(r^2)$. No other branch persists as $r\to0$ since isotropy is unique and the boundary frame has rank one. The null line angle $\psi$ runs once modulo $\pi$. With $\kappa=\sum q_i R_i^{-d}$ the limiting cubic is

$$
\lim_{\alpha\downarrow0}\frac{D^3 V_\alpha(I)[v_\psi^{\otimes3}]}{6\alpha(\alpha+1)\kappa}
=\tfrac23\Re(e^{-3i\psi}Z_3(I))=-\frac{\Re(e^{-3i\psi}\Omega)}{3r_{\rm in}}.
$$

The same limit holds along the inverse curve in $C^1$ by smoothness away from sites. Differentiating force balance shows that the charge map loses the tangent precisely when it lies along the Hessian kernel, equivalently when this directional cubic vanishes on the fold. The limiting zeros $\arg(\Omega)/3+\pi/6+m\pi/3$ are simple, so each persists and there are no others by compactness. These give three ordinary $A_3$ cusps for each fixed triangle at sufficiently small positive $\alpha$. The deltoid is the limiting shape in adapted coordinates. Indeed the rescaled gradient has a linear isotropic term and the gradient of a pure harmonic cubic, hence after rotations and scaling has form $z+\bar z^2/2$, mapping the unit circle to a deltoid. The [orientation and fourth derivative argument](RIESZ_CLASSIFICATION.md) now gives the same cusp count for every triangle at every positive exponent.

## Which simplices have an isotropic point?

At equilibrium $S=\sum\lambda_i n_i n_i^\top$ for unit site directions, and $H=2\alpha\kappa(2dS-I_D)$. Trace one alone permits computing elementary symmetric functions by the Faddeev–LeVerrier recurrence after forming the frame in $O(ND^2)$ instead of enumerating $k$-tuples. The Hessian identity additionally needs equilibrium weights and $J=\sum\lambda_i R_i$.

If $S=I_D/D$, the rows $\sqrt{D\lambda_i}n_i$ form a matrix $B$ with orthonormal columns spanning $u^\perp$ for a positive unit vector $u$ by barycentric balance. Thus $D\lambda_i=1-u_i^2$ and the sites relative to the point are proportional to $u_i B_i/(1-u_i^2)$. Conversely this construction gives balance and isotropy, hence flatness at the harmonic threshold (logarithmic limit in two dimensions). Taking inner products yields

$$
d_{ij}^2=\tfrac c2[(2t_i+1)(2t_j+1)-1],\qquad
t_i=u_i^2/(1-u_i^2),\quad \sum t_i/(1+t_i)=1.
$$

For fixed $c>0$ the off-diagonal products recover each positive factor by ratios of three products. At the regular point, varying $c$ scales all edges while the $D$ independent sum-zero variations give pairwise sums of coordinate increments, an injective map. Thus the family has dimension $D+1$ and codimension $(D-2)(D+1)/2$, respectively 0, 2 and 5 in dimensions 2, 3 and 4.

For a non-isotropic simplex the maximum $\lambda_*$ of the least frame eigenvalue is strictly below $1/D$ by compactness (the least eigenvalue tends to zero on the boundary). Hence $\alpha_{\rm crit}=1/(2\lambda_*)-1>(D-2)/2$. Up to this threshold no minimum exists by the Hessian test and simplex nondegeneracy, even where $\Delta V>0$. For axial lengths $(1,2,5)$ the numerical threshold is about 1.4604. For $(1,1,h)$ the product obstruction reduces to $1-h^2=0$. At $h=1$ the isotropic barycentrics are $(x,(1-x)/3,(1-x)/3,(1-x)/3)$ with $x=(\sqrt{13}-3)/2\approx0.3028$, distinct from the incenter's $\sqrt3/(3+\sqrt3)\approx0.3660$.

## Where did the missing companions go?

In $y=Bx\in u^\perp$ the flat Coulomb cubic simplifies to
$$
P_3(y)=\tfrac53\sum y_i^3/u_i-|y|^2\sum y_i/u_i.
$$
On the $D_{2d}$ wall $u=(a,a,b,b)$ the projected gradient vanishes along both lines through $(\pm A,\mp A,C,-C)$ with $A=\sqrt{3a^2+2b^2}$ and $C=\sqrt{3b^2+2a^2}$ by direct substitution. These directions allow companions to merge with the origin. The nine two-box records in `flat_boxes.json` (5, 8, 11, 13, 14, 20, 36, 38, 75) lie near this wall. A 50-digit Newton search recovered the missing third in all nine, as close as $6.039\times10^{-7}$ in case 36. That gives three observed companions with indices $(+1,+1,+1)$ in 120/120 frames. The exact calculation concerns the wall. The nine recoveries are numerical and do not exclude additional roots.

When nonvanishing on the unit sphere, the quadratic gradient induces an even sphere map. Precomposition by the antipodal map multiplies degree by $(-1)^D$, forcing zero in odd dimensions. Thus in 3D the companion indices sum to $+3$, requiring at least three and an odd count if nondegenerate. The regular tetrahedron is exceptional with three zero lines, quartic resolution of index $+3$ and no companions. In even dimensions the map factors through orientable real projective space, allowing nonzero even degree.

### Ten companions in four dimensions

Here we switch to the distance exponent $\alpha$ of [the classification](RIESZ_CLASSIFICATION.md). The harmonic exponent is $\alpha=D-2=2$, so $s=4=D$. This is power one on squared distance in the earlier sections. At Coulomb $\alpha=1$ only the five vertex rays carry companions.

For five equal charges on a regular unit 4-simplex at $\alpha=2$, $R_i$ is affine decreasing in $\lambda_i$ with common intercept at fixed $p$. Equilibrium requires $\lambda_i R_i^2$ constant. Since $x(a-bx)^2$ has only one turning point on $0<x<a/b$, there are at most two distinct barycentric values. Apart from the origin this leaves only vertex and edge axes. On a vertex axis the nontrivial numerator factor $4(t-1)^2+5$ is positive. On $p=t(v_i+v_j)$ the potential up to scale is

$$
2/(3t^2-3t+2)+3/(3t^2+2t+2).
$$

The derivative numerator is $-30t^2(9t^3-6t^2+13t-3)$. Discriminant $-57375$ and opposite signs at $31/125,249/1000$ isolate the unique real cubic root. The $S_2\times S_3$ Hessian blocks have signs negative radial, positive edge and negative twice on the remaining triangle by rational intervals. Each of the ten companions therefore has Morse index three and degree $-1$. The total degree is $(-1)^4(1-5)=-4$, forcing origin index $+6$.
