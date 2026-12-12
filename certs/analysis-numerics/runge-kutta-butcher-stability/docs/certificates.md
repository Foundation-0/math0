# Exact RK identities

## Tree factorials and elementary weights

Write $t=[t_1,\ldots,t_m]$ for a root and its unordered children. The leaf
has no children. If $m_u$ children have shape $u$, set

$$
|t|=1+\sum_j |t_j|,\qquad
\gamma(t)=|t|\prod_j\gamma(t_j),\qquad
\sigma(t)=\prod_u m_u!\prod_j\sigma(t_j).
$$

For a consistent set of nodes $c=A\mathbf1$, use stage weights

$$
F_i(t)=\prod_j\sum_k a_{ik} F_k(t_j),\qquad
\Phi(t)=\sum_i b_i F_i(t).
$$

Empty products are one. With this convention, the exact and numerical
B-series coefficients are $1/(\sigma\gamma)$ and $\Phi/\sigma$. Matching
all trees through order $p$ gives the classical conditions for smooth
systems. A single failure at $p+1$ proves the stated order is exact.
See [Butcher and Sanz-Serna on tree order conditions](https://sanzserna.org/wp-content/uploads/1996/01/300_butcher.pdf).

Here $C=\operatorname{diag}(c)$, powers of $c$ are componentwise, and
each expression in the middle column is multiplied on the left by $b^\top$.

| Order | Stage vectors | Required values in the same order |
|---|---|---|
| 1 | $\mathbf1$ | $1$ |
| 2 | $c$ | $1/2$ |
| 3 | $Ac, c^2$ | $1/6,1/3$ |
| 4 | $A^2c, A c^2, CAc, c^3$ | $1/24,1/12,1/8,1/4$ |
| 5 | $A^3c, A^2c^2, ACAc, CA^2c$ | $1/120,1/60,1/40,1/30$ |
| 5 | $Ac^3, CAc^2, (Ac)^2, C^2Ac, c^4$ | $1/20,1/15,1/20,1/10,1/5$ |

For example, $CA^2c$ has child orders 1 and 3, so its density is
$5\cdot1\cdot6=30$. The unary root in $ACAc$ multiplies the
four-node density 8 by 5, giving 40.

[The producer](../generate.py) builds multisets and forms stage vectors.
[The checker](../verify.py) grafts a leaf at every vertex, sorts sibling
strings, and deduplicates. Deleting a leaf proves completeness inductively.
For the weight, it sums over stage labels on all vertices, multiplying
$b$ at the root and one $a_{ij}$ on each parent-child edge. This gives
the same quantity by distributivity. For implicit collocation tableaux
it checks all moments of degree $0$ through $s-1$ against the exact
integrals on $[0,c_i]$ and $[0,1]$. Distinct nodes make the weights unique.

## Stability function

The test equation $y'=\lambda y$ gives, with $z=h\lambda$,

$$
R(z)=1+zb^\top(I-zA)^{-1}\mathbf1
=\frac{\det(I-zA+z\mathbf1 b^\top)}{\det(I-zA)}.
$$

The second equality follows from the determinant lemma. Both degrees
are at most $s$. The producer forms $r_0=1$ and $r_j=b^\top A^{j-1}\mathbf1$
through $j=2s$ by the Neumann series. For increasing denominator degrees,
it solves $[z^j]QR=0$ for $s<j\le 2s$ with $Q(0)=1$ and takes the low
coefficients of $QR$ as $P$. The cross-product difference has degree at
most $2s$ and a zero of multiplicity at least $2s+1$, so it is identically
zero. Minimal denominator degree removes any common factors.

The checker independently expands both polynomial determinants by
column subsets. For these tableaux the determinants already equal the
reduced $P,Q$. The checker divides the series exactly and compares every
coefficient through $p$ with $1/j!$. For degrees $m+n=p$ it also checks
the closed-form Padé coefficients. The two Dormand–Prince updates have
higher polynomial degrees than their orders.

For the six implicit formulas, $Q(-z)$ has degree one or two and strictly
positive coefficients. The linear root is negative. In degree two the
roots have negative sum and positive product, so both have negative real
part. Thus all poles of $R$ have positive real part. The checker forms
$E(y)=|Q(iy)|^2-|P(iy)|^2$ and verifies nonnegative coefficients in $y^2$.
This is a sufficient positivity test for the examples. It gives
$|R(iy)|\le1$. The proper rational function has $|R(\infty)|\le1$.
On left half-disks the maximum modulus principle now gives
$|R|\le1$ by letting the radius tend to infinity. L-stability additionally
requires $R(\infty)=0$.

### Explicit obstruction and RK4 endpoint

Strict triangularity gives $A^s=0$, so $R$ is a polynomial of degree
at most $s$. Consistency makes $R'(0)=1$, hence the degree $k$ is
positive. For $x\ge1$ and polynomial coefficients $r_j$,

$$
|R(-x)|\ge x^{k-1}\left(|r_k|x-\sum_{j<k}|r_j|\right).
$$

This tends to infinity and supplies a finite rational obstruction for
each tableau. At $z=-3$, forward Euler gives $-2$ and RK4 gives $11/8$.
For RK4,

$$
24R(-x)=(x^2-2x)^2+8(x-3/2)^2+6,\qquad
24(R(-x)-1)=x(x^3-4x^2+12x-24).
$$

The cubic has positive derivative everywhere. Its sign changes between
the exact rationals $2.785293563405$ and $2.785293563406$. Denote its
root by $\alpha$. The real stability interval is $[-\alpha,0]$, with
strict decay on the interior.

## Quadratic invariants and contractivity

Write $Y_i=y+h\sum_j a_{ij}k_j$, $k_i=f(Y_i)$ and
$y_+=y+h\sum_i b_i k_i$. Set $B=\operatorname{diag}(b)$,
$M=BA+A^\top B-bb^\top$. For a symmetric matrix $S$ and $I(y)=y^\top S y$,
expand the square and replace $y$ by the corresponding stage expression
in each linear term. Symmetrizing the double sum gives

$$
I(y_+)-I(y)=2h\sum_i b_i Y_i^\top S k_i
 -h^2\sum_{i,j}M_{ij} k_i^\top S k_j.
$$

If $I$ is a first integral, the first sum vanishes. Thus $M=0$ preserves
every quadratic first integral for any solved step. For a Hamiltonian
vector field with constant symplectic matrix $J$, the Jacobian $D$ obeys
$D^\top J+JD=0$. Two variations $u,v$ along a solution then preserve
$u^\top Jv$, a quadratic form on the pair. Differentiating the RK stage
equations gives exactly the RK stages for the variations, so the same
identity proves symplecticity wherever the stage map is differentiable.
See [Sanz-Serna's treatment of the Cooper condition](https://arxiv.org/abs/1503.04021).

For any consistent explicit RK method, $M_{ii}=-b_i^2$. Vanishing of
every diagonal entry would force $b=0$ in contradiction to $b^\top\mathbf1=1$.

### Oscillator

For $J(q,p)=(p,-q)$ we have $J^2=-I$. Write
$P(ih)\overline{Q(ih)}=u(h)+i v(h)$ and $d(h)=|Q(ih)|^2$.
Polynomial substitution gives $R(hJ)=(uI+vJ)/d$. For midpoint and
two-stage Gauss, the checker verifies coefficient by coefficient that
$u^2+v^2=d^2$ and that $d$ has positive constant term and nonnegative
even powers only. Hence

$$
q_+^2+p_+^2=\frac{(uq+vp)^2+(up-vq)^2}{d^2}=q^2+p^2
$$

for every rational step size, including zero and negative steps. This
polynomial identity also holds for real steps. The additional trajectories
exercise rational evaluation and iteration.

### B-stability

Apply the same expansion with $S=I$ to differences of two numerical
solutions at the same time. For dissipative $f$, the inner products
$\langle Y_i-\widetilde Y_i,k_i-\widetilde k_i\rangle$ are nonpositive.
If $b_i\ge0$ and $M$ is positive semidefinite, the second sum before
its minus sign is nonnegative by applying $M$ to each coordinate.
Thus the step is contractive for $h>0$ whenever the stage equations
are solved. The checker tests all principal minors for nonnegativity,
including singular matrices. This proves B-stability for backward Euler,
implicit midpoint, Radau IIA and Gauss.

A direct witness separates the other two implicit methods. Take
$f(y)=-18\max(y,0)$, a dissipative Lipschitz function, and $h=1$.
The zero solution stays zero. Starting at one, both methods have slopes
$(-18,0,\ldots,0)$. The last stage equals the update. All slopes are
nonpositive, so the last stage is at most $1-18b_1$, negative for both
methods. Thus the last slope vanishes. Lobatto's middle stage is then
at most $1-18\cdot5/24=-11/4$. The outputs are $-8$ for trapezoidal and
$-2$ for Lobatto IIIA. Both increase the distance. For explicit methods
the negative-real-axis witnesses already disprove contractivity.
