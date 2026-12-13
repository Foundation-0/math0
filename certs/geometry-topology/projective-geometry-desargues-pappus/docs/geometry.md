# Rational incidence certificates

## Points, lines and transformations

Use nonzero columns up to multiplication by a nonzero scalar. A line
$\ell$ acts by $\ell^\top P$. For independent $P,Q$ the vector
$P\times Q$ is nonzero and spans the annihilator of their span. The
same argument in the dual space gives the meet. Thus three points lie
on a line exactly when their determinant vanishes. The same rank test
for three lines gives concurrency. No affine division by $z$ is needed.

Write $C(H)$ for the cofactor matrix, with rows the cyclic cross products
of rows of $H$. The polynomial checker expands the identities

$$
(HP)\times(HQ)=C(H)(P\times Q),\qquad
(HP)^\top C(H)\ell=\det(H)P^\top\ell,
$$

$$
\det[HP,HQ,HR]=\det(H)\det[P,Q,R].
$$

For invertible $H$, lines therefore transform by $H^{-\top}$ up to scale.
The checker also expands $(P\times Q)\times(P\times R)=\det[P,Q,R]P$.
All of these are identities in independent indeterminates over the
integers. Clearing denominators allows any rational representatives.

## Ranges and pencils

Write a point on a line as $sU+tV$ for independent $U,V$. For two
parameter pairs put $[i,j]=s_i t_j-t_i s_j$. The ratio is

$$
\lambda=\frac{[A,C][B,D]}{[B,C][A,D]}.
$$

Taking $s_i=1$ recovers the difference formula. The pair $(0,1)$ needs
no special limit. The denominator must be nonzero. Each point scale
occurs once above and once below. A basis change by $G$ multiplies both
products by $\det(G)^2$, an equality expanded by the polynomial checker.
An invertible $H$ sends the basis to $HU,HV$ with exactly the same
parameters. These two facts give invariance for **every** projectivity,
including one that moves points to or from the line at infinity.

Equivalently, each three-dimensional cross product is $[i,j](U\times V)$.
Any nonzero component of $U\times V$ gives a valid two-coordinate
projection. The rational checker tries all usable components before and
after transformation. Joining each point to a fixed vertex off the line
is an injective linear map into the corresponding pencil of lines. The
checker repeats the ratio test in that pencil.

For distinct points choose coordinates $(1,0),(0,1),(1,1),(t,1)$ on
the line. The first two fix the basis directions and rescaling the
basis puts the third at $(1,1)$. Now $\lambda=t$. Cross multiplication
in $\mathbb Z[t]$ assigns each of the 24 permutations to exactly one of

$$
t,\quad 1-t,\quad 1/t,\quad 1/(1-t),\quad (t-1)/t,\quad t/(t-1).
$$

The six fibers are the cosets of the identity and three double
transpositions. This Klein four group is also the kernel of the action
on the three partitions of four labels into pairs. The image has order
six, so $S_4/V_4\cong S_3$. Specialization can identify values. The
harmonic orbit is $\{-1,2,1/2\}$. The remaining possible collision
$t^2-t+1=0$ has no rational solution.

## The harmonic construction

Fix distinct collinear $A,B,C$. Take $E$ off the line, then $F$ on $CE$
distinct from $C,E$. The four lines $AE,BE,AF,BF$ form a complete
quadrilateral. Set

$$
M=AE\cap BF,\qquad N=AF\cap BE,\qquad D=AB\cap MN.
$$

In the basis $A,B,E$ choose lifts so $C=(s,t,0)$ and $F=(s,t,1)$,
where $st\ne0$. Then $M=(s,0,1)$, $N=(0,t,1)$ and $D=(s,-t,0)$
up to scale. The two bracket products are opposites, hence the ratio
is $-1$. The checked symbolic construction also gives a diagonal
determinant of $\pm2st$ for the quadrangle $E,F,M,N$.

## Desargues and its converse

Let $T=(A,B,C)$ and $T'=(A',B',C')$. Put $r_A=A\times A'$ and
$P=(B\times C)\times(B'\times C')$, then define the other two rays
and meets by cycling the indices. With these unscaled lifts,

$$
\det[P,Q,R]=\det(T)\det(T')\det[r_A,r_B,r_C].
$$

The polynomial checker expands both sides in the 18 independent
coordinates and compares every coefficient. Each side has 1,290
nonzero monomials. When both triangles are nondegenerate and all
joins and meets exist, the two incidence conditions are equivalent.

The direct generator chooses $A'=A+aO$ and cyclic variants.
Then $cB-bC$ belongs to both opposite sides because it also equals
$cB'-bC'$. The three meets lie on the line whose covector has
values $(a,b,c)$ on $(A,B,C)$. The converse generator performs the
construction on **lines**, recovering primal vertices by taking pairs
of sides. The checker reconstructs both the center and axis from the
two vertex triples. It compares the meets for the direct records and
the rays for the converse records.

## Pappus

Use the intersection of the two supports as the third basis point.
Away from it take $U_i=(1,0,x_i)$ and $V_i=(0,1,y_i)$. Direct expansion
gives

$$
(U_i\times V_j)\times(V_i\times U_j)
=(y_j-y_i,\ x_j-x_i,\ x_jy_j-x_iy_i).
$$

The three cyclic differences sum to zero. Commutativity enters in
collecting the last coordinate. The unscaled determinant is homogeneous
of degree two in each of the six point lifts. Homogenizing the identity
separately in each parameter extends it to points at the support
intersection. Only constructions with defined joins and meets represent
geometric points. Two resulting meets can coincide in this boundary
case. The checker includes such a configuration.

## Pascal and Brianchon

Let $Q$ be an invertible symmetric matrix with conic $p^\top Qp=0$.
Its tangent at $p$ has coefficients $Qp$. For six ordered points
$P_i$, with indices modulo six, set $L_i=P_i\times P_{i+1}$. Pascal
uses the determinant of $L_i\times L_{i+3}$ for $i=0,1,2$. Starting
instead with $QP_i$ makes each $L_i$ a vertex of the circumscribed
hexagon and the three cross products its opposite-vertex diagonals.

On $xz-y^2=0$ the parametrization is $(u^2,uv,v^2)$. With $u=1$
the points are $(1,t,t^2)$ and tangents are $(t^2,-2t,1)$. Each input
occurs twice in its raw determinant. By multilinearity the degree in
each parameter is at most four. For parameter $i=0,\ldots,5$ use the
five values $i+6j$, $0\le j<5$. The grid separates the six points.
Both determinants vanish on all $5^6=15,625$ tuples. Successive
univariate interpolation makes every coefficient zero. Homogenizing
to degree four in each pair $(u_i,v_i)$ covers infinity too.

Every smooth rational conic with a rational point has this form after
an invertible rational coordinate change. For the associated bilinear
form $B$, choose an isotropic vector $p$ and $r$ with $B(p,r)\ne0$.
Replace $r$ by $r-B(r,r)p/(2B(p,r))$ to make it isotropic. The span
of $p,r$ is nondegenerate, with a one-dimensional orthogonal complement.
In that basis the equation is $\alpha xz+\beta y^2=0$ with both
coefficients nonzero. Rescale one coordinate to get $xz-y^2=0$.
Point and line covariance therefore transport both identities to the
original conic.

For independent witness generation, use chords with coefficients
$(v_i v_j,-u_i v_j-v_i u_j,u_i u_j)$. Restricted to the conic the
corresponding linear form becomes
$(v_i u-u_i v)(v_j u-u_j v)$. The two alternating products of three
chords agree there, so their difference is divisible by $xz-y^2$.
The linear quotient vanishes at every opposite-side meet since both
products vanish there and no such meet lies on the conic. The polar
of each meet joins the poles of the two opposite chords. Those poles
are the corresponding tangent vertices, so the diagonal passes through
the pole of the Pascal line. Verification reconstructs all edges, meets
and diagonals directly.

Fixing the first label and identifying reversed cycles gives $5!/2=60$
orders. The checker independently reduces all 720 permutations modulo
rotation and reversal. Distinct cycles may produce the same line. The
symmetric sextuple with parameters $\infty,0,1,-1,2,-2$ produces 52
lines. All other sextuples in the data produce 60 each.
