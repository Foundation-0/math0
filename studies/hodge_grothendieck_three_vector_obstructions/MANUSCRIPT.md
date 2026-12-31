# Spectral tests, framed recovery and exact positivity examples

## Abstract

A trace congruence excludes a formal Seidel spectrum, while a second spectrum
passes the spectral tests considered here. For symmetric tables, the
background changes when positivity separates two tables with identical line
sums. In the Albert algebra, an associator evaluation and a framed
associative evaluation recover a sign on the same three directions.

Vector 1 is PARTIAL. The passing spectrum has undecided realizability
here. Feasibility of the degree-three moment test for the excluded
formal spectrum is not certified in this bundle; an independent numerical
check of the full test using #543 moments is described below.

The common question is what information a specified test retains. Full
second-moment saturation forces Seidel signs for a real symmetric matrix
with zero diagonal and $|S'_{ij}|\le1$. Framed
extension recovery, positivity of tables and sign recovery for octonion
forms each require their own hypotheses.

## Vector 1. Seidel tests

Let $S$ be a symmetric matrix with zero diagonal and off-diagonal entries
in $\{-1,1\}$. Write $n=75$ for the order and use angle $1/7$.
The Gram matrix $I+S/7$ has rank $d$, so $-7$ has multiplicity
at least $n-d$ in $S$.

**Tier 1.** If an eigenvalue $\lambda$ has multiplicity $m$, the other
eigenvalues sum to $-m\lambda$ and have sum of squares
$n(n-1)-m\lambda^2$. Cauchy-Schwarz gives
$m(\lambda^2+n-1)\le n(n-1)$. This is the classical relative bound in
Seidel form [1]. The bound forces $d\ge30$.

**Tier 2.** Let $T^-$ count unordered triples $i<j<k$ with
$S_{ij}S_{jk}S_{ki}=-1$. Each triple occurs six times in the trace, so
$\operatorname{tr}(S^3)=n(n-1)(n-2)-12T^-$.
For $n\equiv3\pmod4$ the cube trace is $2\bmod4$. It is a spectral
statistic and gives an elementary necessary congruence.

The formal spectrum with multiplicities $(-7,45),(9,9),(11,20),(14,1)$
passes Tiers 1 and 2. Its realizability is undecided here. The formal
characteristic polynomial $(x+7)^{45}(x^2-21x+109)^{15}$ has zero trace
and second power sum $5550$. Its cube trace is $3\bmod4$, which excludes
it for Seidel matrices of this order.

**Tier 3.** Let $q_{ij}$ count indices $k\ne i,j$ with
$S_{ik}S_{jk}=-1$. Then $(S^2)_{ij}=n-2-2q_{ij}$. For $n=75$,
$77I+4S-S^2\equiv3J\pmod4$ is equivalent to even $q_{ij}$ for all
$i\ne j$, where $J$ has every entry equal to one.

Take the graph with edge $ij$ when $S_{ij}=-1$. Switching vertices
multiplies the corresponding rows and columns by
$-1$. At odd order, switching the odd-degree vertices makes every
degree even. Indeed, their number is even. Vertices inside the switching
set have an odd number of potential edges to its complement, and
vertices outside have an even number.

In this representative every $q_{ij}$ is even, since its parity is the
sum of the graph degrees at $i,j$ modulo two. The condition is
representative-dependent and gives no additional spectral exclusion by
itself.

For a real symmetric $S'$ with zero diagonal and
$|S'_{ij}|\le1$, $\operatorname{tr}((S')^2)$ is the sum of the
off-diagonal squares. Equality with $n(n-1)=5550$ forces every square
to be one. Tier 2 therefore applies to every such matrix at saturation.

### The open moment test

Let $E=\{\{i,j\}:1\le i<j\le75\}$. The unknowns are rational moments
$y_U$ for $U\subseteq E$ with $|U|\le6$. Write $x_U=\prod_{e\in U}x_e$
and extend $L(x_U)=y_U$ by real linearity, reducing products by $x_e^2=1$
before applying $L$. Use $S(x)_{ij}=x_{\{i,j\}}$ off the diagonal and zero on it.

Let $\lambda$ range over $-7,(21-\sqrt5)/2,(21+\sqrt5)/2$ with respective
multiplicities $m_\lambda=45,15,15$. Set $p(z)=(z+7)(z^2-21z+109)$.
The matrix polynomial
$P_\lambda=\prod_{\mu\ne\lambda}(S(x)-\mu I)/(\lambda-\mu)$
would project onto the $\lambda$-eigenspace when $p(S(x))=0$.

- Normalize $y_\varnothing=1$ and require the moment matrix
  $(y_{U\triangle V})_{|U|,|V|\le3}$ to be positive semidefinite, where
  $U\triangle V$ is symmetric difference.

- For each of $I+S(x)/7$ and the three $P_\lambda$, denoted by $F$, require
  the matrix with entries $L(x_Ux_V F_{ij})$ to be positive semidefinite.
  Its rows and columns are $(i,U)$ and $(j,V)$ with $|U|,|V|\le2$.

- Impose $L(x_U p(S(x))_{ij})=0$ for all $i,j$ and $|U|\le3$. Impose
  $L(x_U(\operatorname{tr}P_\lambda-m_\lambda))=0$ for $|U|\le4$ and
  $L(\operatorname{tr}(S(x)^k))=\sum_\lambda m_\lambda\lambda^k$
  for $1\le k\le6$.

The question is whether this finite system has a rational solution.
Its cubic trace is fixed at $20475$, which would give the noninteger
triangle count $(75\cdot74\cdot73-20475)/12$. A solution would show that
these truncated positivity and spectral tests can admit the excluded
spectrum. A single sign assignment would give an integer count, so any
feasible moments would have to go beyond evaluation at one matrix.

The passing spectrum is a separate realizability question. The open
moment test concerns the excluded spectrum and asks only for moments.

**Companion computation.** The [seven-label study #543](https://github.com/Foundation-0/math0/blob/34f02f1cf3fc7df0b4e2b5caf654d1aad7a01738/studies/witt_carry_minimality_and_separation/README.md) covers the linear cubic conditions but not these full moment matrices and localizers. The [independent review](https://github.com/Foundation-0/math0/pull/544#pullrequestreview-6575977854) separately tested this full system using its rational moments: linear conditions held exactly, the boundary-empty Johnson block was checked exactly, and all other PSD blocks passed double-precision eigenvalue checks. This is numerical evidence, not an exact PSD certificate; no higher-degree conclusion or realization of the excluded spectrum follows. The code and moment table are supplied in that review, not in this bundle.

The [companion #540](https://github.com/Foundation-0/math0/blob/052df9f22cec0054aa62daf3bf3917925bd0c2bf/studies/hodge_grothendieck_frontier/MANUSCRIPT.md) addresses related Hodge positivity and extension invariants, integral Albert lattice constraints and the conditional nef-arc obstruction from #531. The present study treats the specified Seidel spectrum, framed examples and numerical Coxeter geometry rather than extending that geometric obstruction.

The Gram determinant rows use all sign assignments on three or four
chosen vertices. Three separately declared integer inputs (not identified as denominators of particular moments in this bundle) are $18033911$, $45395707$
and $226978535$. All contain $7^5$. The last two are divisible by the
local triangle count $\binom{74}{2}=2701$. The first is $7^5\cdot29\cdot37$.

## Vector 2. Framing, regulator forms and table positivity

### Target 2A. Framed semilinear extensions

Let $R=(\mathbb Z/3^k\mathbb Z)[i]$, $k\ge1$, with conjugation
$\sigma$. Use a free rank-two $R$-module with a specified submodule
$Re_1$, quotient generated by the image of $e_2$, and semilinear map
$F_c(x)=U_c\sigma(x)$, where $U_c=\begin{pmatrix}1&c\\0&1\end{pmatrix}$
and $c\in R$. The induced maps on the two rank-one pieces are both
$\sigma$.

An isomorphism preserves the submodule and intertwines the semilinear maps.
A frame fixes the generators of the submodule and the quotient, while
allowing a different lift of the quotient generator. In an upper triangular
change of basis $B_0=\begin{pmatrix}a&b\\0&d\end{pmatrix}$,
the new matrix is $B_0^{-1}U_c\sigma(B_0)$.

Within the normalized family $a,d$ are fixed units under $\sigma$.
The new upper entry is $a^{-1}(cd+\sigma(b)-b)$. Consequently a framed
object determines $[c]$ in $R/(\sigma-1)R$. Since
$(\sigma-1)R=i(\mathbb Z/3^k\mathbb Z)$, that class is $\Re(c)$.
The off-diagonal entry of the framed Gram
$\begin{pmatrix}0&\tau\\\tau&0\end{pmatrix}$ is
$\tau=\operatorname{Tr}_{R/R^\sigma}(c)=2[c]$, which recovers the class.

The determinant of this Gram is $-4[c]^2$ and is the same for
classes $1,2$ modulo three. The unframed filtered object recovers $[c]$
only up to units. Over $\mathbb F_9$, the fixed-unit gauge
$\operatorname{diag}(1,2)$ sends $c=1$ to $c=2$.

Starting from $c=1$, the gauge $\operatorname{diag}(1,-i)$ produces off-diagonal entry $i$
and lower diagonal entry $-1$, so it leaves the normalized family.
The normalized cases $c=1$ and $c=i$ have different fixed-vector counts.

### Target 2B. Local positivity and a Gram form counterexample

For $G=\begin{pmatrix}a&b\\b&c\end{pmatrix}$ over $\mathbb Q$,
completing the square gives positive definiteness precisely when
$a>0$ and $ac-b^2>0$. The verifiers sweep all symmetric integer
matrices with entries from $-3$ through $3$.

Let $Q$ and $C_F$ be positive definite forms and let $\Phi$ commute with
$C_F$. If $\Phi^TQ\Phi=qQ$, evaluating at an eigenvector for a rational
eigenvalue $\lambda$ gives $\lambda^2=q$.

In these examples the regulator form is the symmetric Gram matrix $G$,
which has positive diagonal and
obeys $\Phi^TG\Phi=qG$. Its determinant is negative in all three examples.
The certificate stores $(\Phi,G,q,Q,C_F)$ under
`independently_computed.2.rank_two.examples`.

**Determinant versus entry-size minimum.** The smallest possible absolute value of a negative integer
determinant is one and a nonscalar example attains it. Ordering the
Gram matrices first by maximum absolute entry gives a different
minimum. The certificate includes a witness for each ordering and checks
the smaller entry boxes with positive diagonal.

For the elliptic curve $y^2+y=x^3+x^2-2x$ over $\mathbb Q$, both programs
derive $c_4,c_6$, the discriminant and the $j$-invariant from these
coefficients. For the short equation $Y^2=X^3+pX+r$ obtained by completing
the square and shifting $x$, $c_4=-48p$ and $c_6=-864r$.

### Target 2C. Two tables at each width

Use zero-based indices $i,j$. The coefficient table of
$$
 H(x,y)=(1-x)(1-y)(1-xy)(x-y)^2
$$
gives the first signed table. Multiplying $H$ by
$(1-x^2y)(1-xy^2)$ gives the second. Width means the largest exponent of
either variable, so a table of width $w$ has $w+1$ rows and columns.
Split each coefficient into its positive and negative parts
$D=D^+-D^-$.

For a direction $(u,v)$, a line sum adds entries with the same $vi-uj$.
Each factor makes that projection of $D$ vanish for its associated
direction. Thus the parts have identical line sums in the axial and
diagonal directions, and in the two added directions for the larger table.
They are symmetric and have equal mass and centroids.

The background is $bM$ at a nonnegative integer scale $b$, with
$M_{ij}=\binom{i+j+2}{i+1}$. The total table is $T=bM+D^\pm$.
The certificate field `independently_computed.2.flags` contains the full $D^+,D^-$ and every
background matrix, with margins, centroids and leading minors.

**Strict $\mathrm{Hdg}_1$.** Every two-by-two minor with increasing row
and column indices is positive. Every adjacent row and column gap
$T_{ij}^2-T_{i,j-1}T_{i,j+1}$ and its transpose counterpart is positive.

**PolPos-R1.** Require strict $\mathrm{Hdg}_1$ and positive definiteness of
$T$ and of its restriction to the sum-zero subspace. The latter follows
from positive definiteness. Its matrices in the basis $e_i-e_{i+1}$
are also computed. When only $D^-$ passes, the test separates the tables.
Once both pass, their distinct entries give the same verdict.

**PolPos-R2.** Require strict $\mathrm{Hdg}_1$, full signature
$(1,n-1,0)$, and a negative definite sum-zero restriction, where $n$
is the number of rows and the signature lists positive, negative and zero
dimensions.

For these symmetric nonnegative tables, strict
$\mathrm{Hdg}_1$ already forces the first principal two-by-two block
to be positive definite. Its determinant is positive and its first entry
must be positive. This excludes the R2 signature at every scale.

**Proof for all scales.** Each minor or gap is a polynomial in $b$. The
strict gaps have degree at most two, and a leading minor of order $r$
has degree at most $r$. The primary program interpolates using forward
differences. At an integer $B$, $p(B)>0$ and nonnegative higher forward
differences imply $p(B+h)>0$ for all integers $h\ge0$ by the binomial
expansion of $p(B+h)$.

The second program expands the determinants by subsets of columns.
It shifts the resulting ordinary polynomials to a scale where all
coefficients are positive. Each program searches the finite range through
its own bound and verifies that the passing scales form a tail.
For symmetric $M$, positive definiteness also persists by adding
$(b-B)M$ for any $b\ge B$.

The alternate shift-three array $M'_{ij}=\binom{i+j+3}{i+2}$ is
nonsymmetric. Its recorded windows come from strict $\mathrm{Hdg}_1$
and the leading-minor tests on $T$ and its adjacent-difference
restriction. They are windows for that algebraic test. For the actual
quadratic form, use the symmetric part, implemented as
$b(M'+(M')^T)+2D^\pm$. The resulting positivity windows are also given.

**Obstruction count conventions.** For $bI$, the first count in each obstruction pair covers
all failed gap polynomials constant in $b$. The second counts only
failures involving exclusively off-diagonal entries, including both
minors and log-concavity gaps. Each table has such an obstruction.

The classical rectangular-grid line-sum kernel is due to Hajdu and
Tijdeman [2]. The symmetric examples and these positivity tests are the
scope here.

## Vector 3. The Coxeter cone and the Albert algebra

### Target 3A. Roots, rays and facets

Write $e_0,\ldots,e_7$ for the standard octonion basis with $e_0=1$.
For $i>0$, $e_i^2=-e_0$. Use the oriented Fano triples
$$
(1,2,3),\ (1,4,5),\ (1,7,6),\ (2,4,6),\ (2,5,7),\ (3,4,7),\ (3,6,5).
$$
For every listed triple $(i,j,k)$ and each cyclic rotation,
$e_i e_j=e_k$ and $e_j e_i=-e_k$. These rules with the unit $e_0$
specify all basis products.

The independent program uses repeated Cayley-Dickson doubling,
$(a,b)(c,d)=(ac-\bar d b,\ da+b\bar c)$, starting with scalars.
The bar fixes the scalar coordinate and negates the imaginary coordinates.
The Coxeter units are the vectors $w/2$ with $\|w\|^2=4$, where the
coordinate parities lie in the affine binary hyperplane code with the
first two labels swapped. Their product stays in this set.

Let $\mathcal P$ be the convex hull of the units. In the space with three diagonal
coordinates and three octonion slots, the cone $K$ has diagonal axes
and rays with a unit in slot $i$ and diagonal entries one at each
$j\ne i$.

Opposite units span each off-diagonal slot together with
the axes. The zero in the $i$-th diagonal excludes the other two slots in
any nonnegative decomposition of a unit ray. Each unit is an extreme
point of $\mathcal P$, since all units have equal Euclidean norm.

A dual vector has diagonal coordinates $\alpha_i\ge0$ and octonion slots
$z_i\in(\alpha_j+\alpha_k)\mathcal P^\circ$ for $\{i,j,k\}=\{0,1,2\}$.
Here $\mathcal P^\circ=\{z\mid\langle z,u\rangle\le1\ \forall u\in \mathcal P\}$.
The polar is centrally symmetric, so the inequalities with the opposite
sign are equivalent. Convexity splits every such vector into a sum with
one nonzero diagonal coordinate per summand.

For a single diagonal coordinate equal to one, the two free slots range
independently over $\mathcal P^\circ$. The extreme rays then correspond to pairs
of polar vertices. With $f$ polar vertices, the facet count is $3f^2$.

The polar seeds are $b_*=e_2+e_3$ and
$v_*=e_0+\tfrac13(e_1+\cdots+e_7)$. The programs check feasibility and
active rank at each seed. Reflection orbits give $2160$ vertices with
$14$ active units each, and $17280$ with $8$ each.

Coxeter identifies the unit hull with $4_{21}$ and gives its $2160$
cross-polytope and $17280$ simplex facets [3, section 3.8, pp. 36-37].
Polarity and these counts make the two computed orbits exhaustive.
The programs construct the orbits and their incidences. The classification
supplies the completeness step. The three cone facet types follow by
taking unordered pairs of orbit types under $W(E_8)^3\rtimes S_3$.

In the declared octonion basis the reduced coordinate denominators are
$\{1,2\}$ in the first orbit and $\{1,3\}$ in the second. The set of prime
factors of nonzero reduced numerators across both orbits is $\{2\}$.
Neither denominator set contains a multiple of $5$. An integral
unimodular change preserves the per-orbit bounds on denominators.
The numerator statement refers to the declared basis.

#### A chosen basis of 27 facet normals

Use columns in the order of the three diagonals, then slots $0,1,2$ in
octonion basis order. For each $s=0,1,2$ in order, put $j=(s+1)\bmod3$
and let $k$ be the third index. Start with a dual vector with diagonal
$\alpha_j=1$, the other diagonals zero, and slots $s,j,k$ equal to
$v,0,b_*$. For each $s$, first use $v=b_*$, then the eight choices
$v_i$ in index order.

- For $i=2,3$, negate coordinate $i$ of $b_*$ to obtain $v_i$.
- At $(s,i)=(0,0),(0,1)$ use respectively $v_*$ and
  $e_1+\tfrac13(-e_0+e_2+\cdots+e_7)$.
- At the remaining indices use $v_i=e_2+e_i$.

Each row is the resulting dual vector multiplied by its least positive
integer denominator. This gives a factor of $3$ on the two exceptional
rows and $1$ on the other $25$. The rows are primitive. The certificate
stores them in order at `independently_computed.3.coxeter.normals`.
Both programs verify supporting inequalities against all rays and
rank $26$ for the incident rays of each row.

Subtracting the scaled base row in each slot group leaves an
eight-dimensional difference block. Its determinant has magnitude $40$
in slot $0$ and $4$ in each other slot. The signed determinant in the
declared row and column order is $640=2^7\cdot5$. Replacing the two
exceptional choices by $e_2+e_0,e_2+e_1$ gives a basis with determinant
$64$. The factor $5$ here comes from the chosen rows and their scales.

### Target 3B. A specified evaluation of the two forms

For imaginary octonions, set
$\phi(u,v,w)=\langle u,vw\rangle$ and
$\psi(a,b,c,d)=\tfrac12\langle (ab)c-a(bc),d\rangle$.
Start from the ordered quartet $(e_1,e_2,e_4,e_6)$. Move one of the last
three vectors by adding $t e_3,t e_5,t e_7$, respectively. These are
coordinates $6,16,26$ of the Albert point when numbering from zero,
with the diagonal first and the three slots in order.

The four triple evaluations of $\phi$ on each quartet are constant
in $t$. This evaluation fails to recover the sign of $t$. The associator
reading $-4\psi$ separates the two signs when $t\ne0$.
The framed reading $-4\sum_{j\in\{2,4,6\}}\phi(e_1,e_d,e_j)$ gives the
same slopes for $d=3,5,7$. Both conclusions refer to this family.

### Cubic conventions and the chart table

Use a Hermitian octonion matrix $X$ with upper slots $x_0=X_{12}$,
$x_1=X_{02}$, $x_2=X_{01}$ and diagonal $d_0,d_1,d_2$.
Its cubic norm has diagonal part
$d_0d_1d_2-\sum_i d_i\|x_i\|^2$ and triple term
$2\Re((x_2x_0)\overline{x_1})$ [4].
The older convention used $2\Re((x_0x_1)x_2)$.

The trace pairing $\langle X,Y\rangle_{\mathrm{tr}}$ adds the Euclidean
pairing on diagonals and twice the Euclidean pairing on slots. For each
cubic $N$ define $X^\#$ by
$\langle X^\#,Y\rangle_{\mathrm{tr}}=\left.\frac{d}{dh}N(X+hY)\right|_{h=0}$.

Conjugating the middle slot is a linear isometry for the trace pairing.
By cyclic invariance of the real part of the triple product, it carries
the two cubics into each other. It fixes diagonal points. Their Hessians
at the same diagonal point are therefore congruent and have equal rank.

The older cubic is incompatible with the Jordan product in these fixed
coordinates. At diagonal zero and slots $(e_1,e_2,e_3)$ it gives $-2$,
while the Albert norm gives $2$. For the gradient adjoint $X^\#$,
the identity $X\circ X^\#=N(X)\mathbf 1$ holds for the Albert value at
this point and fails for the older convention.

For each cubic set $X\times Y=(X+Y)^\#-X^\#-Y^\#$ and
$\mathrm{star}(X,Y)=\tfrac12\operatorname{tr}(X\times Y)\mathbf1-X\times Y$.
Let $A$ have diagonal $(1,0,-1)$ and zero slots. Let $B$ have zero
diagonal and slots $(e_0,e_0,e_1)$. Let $C$ have zero diagonal and
slots $(e_2,e_4,e_6)$, with the perturbations above.

The chart is
$(\mathbf1,A,B,C,\mathrm{star}(A,B),\mathrm{star}(B,C),\mathrm{star}(C,A))$.
Each table entry is the polarized cubic on a triple of chart vectors,
using lexicographic order on nondecreasing triples of indices.
The chart is affine in $t$ on each direction, giving a degree bound
of three for each entry before calculation.

The certificate gives both complete tables as `constant` and `quadratic`
arrays under `independently_computed.3.g2_albert.tables.albert`
and `independently_computed.3.g2_albert.tables.unconjugated`. In each
direction the full value is the constant array plus its quadratic array
times $t^2$. The exact expansions explain the reflection invariance and
record the changes in values between conventions.

The numerical table gives the constant term on the triple $(C,C,C)$ for each cubic.

### Target 3C. Skew forms

In odd dimension over $\mathbb Q$, transposition fixes the determinant
while negation reverses its sign. A skew matrix therefore has determinant
zero. Its rank is even, by splitting off alternating pairs until the
remaining form vanishes.

For a corank-one example, split the Albert space into the identity line
and the trace-zero hyperplane. Use the ordered trace-zero basis
$e_{\mathrm{diag},0}-e_{\mathrm{diag},2}$,
$e_{\mathrm{diag},1}-e_{\mathrm{diag},2}$, then the slot coordinates.

Pair successive coordinates by alternating unit blocks and multiply by
three. Extend by zero on the identity line. The certificate gives its
integral matrix in the original coordinates and determinant on the specified
hyperplane basis.

For Freudenthal coordinates $(a,X,Y,b)$ use
$$
\omega((a,X,Y,b),(a',X',Y',b'))=ab'-a'b+
\langle X,Y'\rangle_{\mathrm{tr}}-\langle X',Y\rangle_{\mathrm{tr}}.
$$
This gives a skew block for each basis coordinate and one for the scalars.

The Hessian ranks use the diagonal points with first one, first two, or
all three diagonal entries equal to one, and all other coordinates zero.

## Recomputed numerical results

<!-- RESULTS-START -->

| Computation | Exact value |
|---|---|
| Seidel multiplicity bound and minimum dimension | `[45, 30]` |
| Seidel passing trace cube and negative triangles | `[20490, 32055]` |
| Seidel excluded trace cube and residue | `[20475, 3]` |
| Gram triple numerators and denominator | `[[320, 324], 343]` |
| Gram quadruple numerators, counts and denominator | `[[2048, 2112, 2160], [8, 48, 8], 2401]` |
| Sylvester cases and positive forms | `[343, 31]` |
| Regulator determinants | `[-3, -2, -1]` |
| Elliptic curve invariants (c4, c6, discriminant, j) | `[112, -856, 389, "1404928/389"]` |
| Coxeter units, products, rays and ray rank | `[240, 57600, 723, 27]` |
| Polar orbit sizes and incidences per vertex | `[[2160, 17280], [14, 8]]` |
| Polar incidences per unit and in total | `[702, 168480]` |
| Facets from constructed polar vertices, by pair and in total | `[[13996800, 223948800, 895795200], 1133740800]` |
| Chosen normal rows, determinant and prime factors | `[27, 640, [2, 2, 2, 2, 2, 2, 2, 5]]` |
| Associator slopes and both sign readings | `[[-1, -1, 1], [4, 4, -4], [4, 4, -4]]` |
| Chart size, degree and moved counts | `[84, 2, [12, 3, 12]]` |
| Chart constant for the C triple, Albert and older cubic | `[12, -12]` |
| Hessian ranks | `[10, 18, 27]` |
| Skew rank and restricted determinant | `[26, 2541865828329]` |
| Freudenthal dimension and determinant | `[56, 281474976710656]` |
| Width 4 Pascal window and both-pass scale | `[[10, 69], 70]` |
| Width 4 shift-three leading-minor window and both-pass scale | `[[7, 77], 78]` |
| Width 4 shift-three quadratic-form window and both-pass scale | `[[9, 146], 147]` |
| Width 4 diagonal-background obstruction counts | `[[84, 36], [84, 36]]` |
| Width 7 Pascal window and both-pass scale | `[[101, 523], 524]` |
| Width 7 shift-three leading-minor window and both-pass scale | `[[84, 703], 704]` |
| Width 7 shift-three quadratic-form window and both-pass scale | `[[130, 1771], 1772]` |
| Width 7 diagonal-background obstruction counts | `[[736, 446], [736, 446]]` |

<!-- RESULTS-END -->

## References

[1] P. Lemmens and J. J. Seidel, *Equiangular lines*, Journal of Algebra 24
(1973), 494-512. [Article](https://doi.org/10.1016/0021-8693(73)90123-3)

[2] L. Hajdu and R. Tijdeman, *Algebraic aspects of discrete tomography*,
Journal fur die reine und angewandte Mathematik 534 (2001), 119-128,
Theorem 1 and Remark 1. [Publication record](https://tudoster.unideb.hu/en/publikacio/BIBFORM109840)

[3] H. S. M. Coxeter, *Regular and semi-regular polytopes. III*,
Mathematische Zeitschrift 200 (1988), 3-45, section 3.8, pp. 36-37.
[Article](https://roice3.org/ruen/Regular_and_Semi-Regular_Polytopes_III.pdf#page=34)

[4] J. C. Baez, *The Octonions*, Bulletin of the American Mathematical
Society 39 (2002), 145-205, section 3.4.
[Albert determinant](https://arxiv.org/abs/math/0105155)
