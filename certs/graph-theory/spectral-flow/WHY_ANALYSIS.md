# What does the boundary operator remember?

Suppose we could answer every question about a finite random walk. Could
we recover the harmonic one-forms of a surface carrying that walk?

Start with seven vertices and all 21 edges. The graph metric, the
transport problems, every cut and the entire random-walk spectrum are
already fixed. Attach the 14 triangles of the [minimal torus](certs/torus.cert).
Two harmonic one-forms survive. Attach all 35 triangles instead. Every
cycle now bounds, since coning a cycle to any vertex gives a filling.
Even complete knowledge of the walk leaves this choice open.

The common input is a signed incidence map. What survives depends on
which adjacent maps, coefficients and norms we retain.

## Why do harmonic forms measure topology?

Give each simplex an increasing orientation. Deleting its $i$th vertex
contributes sign $(-1)^i$ to its boundary. Deleting two vertices in
opposite orders gives opposite signs, so
$\partial_{k-1}\partial_k=0$. Transposition gives the cochain version
$d_kd_{k-1}=0$ with $d_k=\partial_{k+1}^{\top}$.

With the counting inner product, put $B=\partial_k$ and
$C=\partial_{k+1}$. The two images $\operatorname{im}B^\top$ and
$\operatorname{im}C$ are orthogonal because their cross product contains
$BC$. The energy identity

$$
\langle x,L_kx\rangle
=\|Bx\|_2^2+\|C^\top x\|_2^2,\qquad L_k=B^\top B+CC^\top
$$

identifies their common orthogonal complement with $\ker L_k$.
A closed cochain is orthogonal to $\operatorname{im}C$. Removing its
exact component leaves the unique harmonic representative of its class.
Thus the three components have dimensions
$\operatorname{rank} B,\operatorname{rank} C,\beta_k$.

The producer chooses independent generator rows $U$ and constructs
$U^\top(UU^\top)^{-1}U$. Each verifier tests symmetry, idempotence,
pairwise zero products, the resolution of the identity and the traces.
Fixing all generators and checking dimensions proves the actual image.
The harmonic projector must be killed by $L_k$. On a tetrahedron the two
degree-one image ranks both equal three. Swapping the projectors leaves
their traces and every mutual product intact. The image checks detect it.

Taking alternating sums of the dimensions cancels each boundary rank
twice, giving Euler–Poincaré. An independent local sum in turns gives

$$
\sum_v \left(1-\frac{\deg v}{6}\right)
=V-\frac E3=V-E+F.
$$

The equalities use the degree sum and $3F=2E$. Circle links justify the
equilateral surface interpretation and exclude pinched vertices.

### Why change coefficient fields?

On the [projective plane](certs/rp2.cert), $\partial_1$ has rank five in
both fields. The rank of $\partial_2$ falls from ten to nine modulo two.
Each edge occurs twice, so the all-ones face chain $b$ has even integral
boundary. Let $z=\partial_2b/2$. Over $\mathbb Q$, $b/2$ fills $z$.
An integral filling would force every binary cocycle to pair evenly
with $z$. The supplied cocycle pairs oddly. It follows that $[z]$ has
order exactly two. The rank change accounts for the binary one-cycle
and the top class. The rational positivity argument for harmonic
representatives relies on a sum of squares. Over the binary field the
verifiers compute ranks directly.

## Why does an edge see curvature?

In the edge Laplacian, two incident edges contribute a signed lower
incidence product. A triangular filling through both contributes the
opposite sign. For $e=uv$ with $t$ incident faces, the diagonal is $2+t$.
Of $\deg u+\deg v-2$ possible neighbours in the edge matrix, $2t$ cancel.
Subtracting the absolute off-diagonal row sum leaves

$$
F(e)=4-\deg u-\deg v+3t.
$$

Every surface edge in the corpus has $t=2$. Filling every graph triangle
instead changes this value on the torus and projective plane while leaving
all walk data invariant. The tests compare the independent face count with
the actual $L_1$ residual on all 84 surface edges.

### Why absolute values, and what survives a change of weights?

Write $w_i$ for the squared norm of middle cell $i$, $\ell_s$ for lower
weights and $u_t$ for upper weights. In orthonormal cell bases, the
weighted incidence Laplacian has entries $L_{ij}=\sqrt{w_i w_j}R_{ij}$
where

$$
R_{ij}=\frac{\sum_s \ell_s B_{si} B_{sj}}{w_iw_j}
              +\sum_t\frac{C_{it}C_{jt}}{u_t}.
$$

For the signed connection part choose $H_{ij}=L_{ij}$ off the diagonal
and $H_{ii}=\sum_{j\ne i}|L_{ij}|$. This choice has a concrete reason.

$$
x^\top H x=\sum_{i<j}|L_{ij}|
  (x_i+\operatorname{sgn}(L_{ij})x_j)^2.
$$

It gives the Bochner–Weitzenböck split
$L=H+\operatorname{diag}(F_i/w_i)$ with
$F_i=w_i(L_{ii}-H_{ii})$. This is the weighted Forman convention used
here, extended to signed incidence data by summing the contributions
before taking absolute values. Reversing one cell orientation conjugates
the matrix by a diagonal sign change and preserves the residual. A real
off-diagonal entry can involve a square root even for rational weights.
Factoring square parts leaves sums of squarefree radicals whose coefficients
can be compared exactly. The [weighted square](certs/weighted_square.cert)
has values $9/8,10,-433/8,2671/192$ in cyclic order.

## Why is transport the other side of incidence?

For vertex data $\phi$, $\partial_1^\top\phi$ lists the edge differences.
Unit slope along edges is equivalent to the metric Lipschitz bound by
summing along shortest paths. For two probability distributions and any
coupling with their prescribed marginals,

$$
\sum_x(\mu_x-\nu_x)\phi_x
=\sum_{xy}\pi_{xy}(\phi_x-\phi_y)
\le\sum_{xy}\pi_{xy}d(x,y).
$$

An equality certifies both optima at once. Routing the coupling on
shortest paths gives a flow with boundary $\mu-\nu$ when oriented from
destinations to sources. Conversely any such flow decomposes into paths
and cycles. Remove cycles and match common mass in place. The minimum
edge $\ell^1$ cost therefore equals $W_1$, dual to the bound
$\|\partial_1^\top\phi\|_\infty\le1$.

The producer clears mass denominators, augments along cheapest residual
paths and solves difference constraints for a potential tight on positive
entries. The verifiers need only feasibility and equality. The small-graph
test independently tries every integer potential with increments in
$\{-1,0,1\}$ along a spanning tree. Once one value is anchored, tight
edges at any vertex of the feasible polytope must connect all vertices,
since any disconnected component could otherwise be perturbed. A tight
tree forces integer potentials. The enumeration therefore attains the
continuous optimum.

### Why does the walk convention change sharpness?

Let $P$ average over neighbours, $P_p=pI+(1-p)P$ and
$\mu_x^p=P_p(x,\cdot)$. On an edge define
$\kappa_p=1-W_1(\mu_u^p,\mu_v^p)$. In a cube the ordinary measures occupy
opposite parity classes. Every pair costs at least one, and translating
across the edge coordinate attains one. Hence $\kappa_0=0$ even though
the gap is $2/d$.

For $p\ge1/2$, mix the optimal half-lazy plan with direct transport
$u\to v$ in proportions $2(1-p)$ and $2p-1$. The supplied half-lazy
potential also attains $\phi(u)-\phi(v)=1$, so it certifies this entire
segment. In particular

$$
\kappa_{\rm LLY}=\lim_{p\uparrow1}\frac{\kappa_p}{1-p}
=2\kappa_{1/2}\ge\kappa_0.
$$

The inequality follows by mixing an ordinary optimal plan with direct
transport in equal proportions. In a cube, half-lazy common mass at the
two endpoints totals $1/d$. The remaining mass travels one edge under
the coordinate flip. In $K_n$ only the two centre masses differ and
$W_{1/2}=(n-2)/(2(n-1))$. These give the respective sharp values $2/d$
and $n/(n-1)$.

For any nonconstant eigenfunction of $I-P$ with eigenvalue $\lambda$,
$P_p$ multiplies it by $1-(1-p)\lambda$. Dividing the function by its
largest edge difference gives a feasible potential. On a maximising
edge, the coupling inequality gives

$$
|1-(1-p)\lambda|\le1-\min_e\kappa_p(e).
$$

This yields the ordinary gap estimate and its half-lazy strengthening.
The nonzero spectral gap controls relaxation. A bipartite non-lazy walk
can still oscillate, as its eigenvalue $-1$ for $P$ shows.

## Why do cuts give a quadratic and a linear estimate?

For a set $S$, $\|\partial_1^\top 1_S\|_1$ counts crossing edges.
The quadratic energy of the same indicator gives that count too. Put
$v=\mathrm{vol}(S)$, $M=\mathrm{vol}(V)$ and subtract its degree-weighted
mean. The resulting squared norm is $v(1-v/M)$. Applying the Rayleigh
minimum to a minimising cut with $v\le M/2$ gives $\lambda_1\le2h$.

For the other direction take a first nonconstant eigenfunction with
degree-weighted mean zero. Choose the sign with positive support of
volume at most $M/2$ and truncate at zero to get $g$. Monotonicity and
the unit slope of truncation imply
$\sum_{uv\in E}(g_u-g_v)^2\le\lambda_1\sum_u d_u g_u^2$ by testing the
eigenvalue equation against $g$. Integrating the cut sizes of the
superlevel sets of $g^2$ gives

$$
h\sum_u d_u g_u^2
\le\sum_{uv\in E}|g_u^2-g_v^2|
\le\sqrt{\sum_{uv\in E}(g_u-g_v)^2}
   \sqrt{2\sum_u d_u g_u^2}.
$$

The second factor comes from $(a+b)^2\le2(a^2+b^2)$. Squaring gives
$h^2/2\le\lambda_1$. The implementation checks both bounds independently
of this proof. $I-D^{-1}A$ is similar to the symmetric normalised
Laplacian, so the roots of $\det(xD-D+A)$ suffice even for irregular
graphs. The [endpoint rules](FORMAT.md) preserve equality at repeated roots.

### Which estimates are sharp?

* A shortest balanced arc of $C_n$ cuts two edges, and every nonempty
  proper subset cuts at least two. Thus $h=1/\lfloor n/2\rfloor$.
  Fourier modes give $\lambda_1=1-\cos(2\pi/n)=2\sin^2(\pi/n)$.
  Hence $\lambda_1/h^2\to\pi^2/2$. The exponent is sharp. The constant
  $1/2$ in the lower bound is loose on cycles.
* On $Q_d$, characters of subsets of coordinates give eigenvalues
  $2j/d$ of multiplicity $\binom dj$. A coordinate half has ratio $1/d$.
  The upper inequality gives the matching lower bound on $h$, whence
  $\lambda_1=2h$. The cubes themselves have vanishing conductance as
  $d$ increases. Even complete graphs also attain $2h$ and keep
  conductance bounded away from zero.
* Join two $m$-cliques by one edge. Each clique has volume
  $b+1$ with $b=m(m-1)$. Connectivity gives $h=1/(b+1)$.
  The bridge potential takes values $2,1,0,-1$ from one interior through
  the endpoints to the other interior. For the ordinary walk, move one
  unit of mass $1/m$ from the left interior to the left endpoint and an
  equal mass from the right endpoint to the right interior. The remaining
  $m-2$ units each travel three edges. The potential witnesses the cost
  $3-4/m$, hence bridge curvature $-2+4/m<0$ for $m\ge3$. Mixing with
  direct transport preserves equality for every idleness.

In the barbell's antisymmetric subspace write $a,c$ for the left
interior and bridge amplitudes. Then
$\lambda a=(a-c)/(m-1)$ and
$m\lambda c=(m+1)c-(m-1)a$. Their determinant gives

$$
b\lambda^2-(m^2+m-1)\lambda+2=0.
$$

The smaller root lies between zero and $1/(m-1)$ by substitution.
The symmetric nonconstant mode has eigenvalue $(b+1)/b$, and interior
differences have eigenvalue $m/(m-1)$. Thus this smaller root is the
gap. For $m=8$ it solves $56x^2-71x+2=0$ inside
$[29/1024,15/512]$. As $m$ grows, $2h\to0$ forces the gap to zero.
A negative edge alone cannot predict the gap. The Heawood graph also
has negative curvature and a gap of $1-\sqrt2/3$.

## Where the explanation stops

The finite data determine signed incidence, positive inner products,
the coefficient field and a transport cost. Change the filling with
the metric fixed and the harmonic spaces can change. Change the field
with the filling fixed and torsion becomes visible. Change the walk
with the graph fixed and the contraction factor can change. These are
separate operations with explicit counterexamples to their interchange.
Further identification requires additional geometric assumptions.

**N0** covers the underlying identities, examples, bounds and family
arguments. **N1** is a candidate engineering contribution limited to
the joint witness format, independent implementations and paired
negative controls. No external priority search was performed. The
finite programs test the stated instances. The infinite-family
conclusions rely on the derivations above.
