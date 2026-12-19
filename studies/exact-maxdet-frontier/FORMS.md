# From sign columns to rational obstructions

## 1. Which Grams are admissible?

Write $X$ for an $n$ by $n$ sign matrix, $G=X^TX$, $J$ for an all-ones
matrix of the indicated shape. Only nonsingular matrices can maximize
the absolute determinant because nonsingular examples exist (use $J-2I$
for $n>2$). Their Grams are positive definite symmetric integral matrices
with diagonal $n$, $|G_{ij}|<n$ off the diagonal, and
$\det G=(\det X)^2$. Subtracting the first row after making the first column
positive gives $2^{n-1}\mid\det X$.

There is also an exact converse test. Switch rows to make column zero
positive and put $B=(J-X)/2$ on the remaining columns. Write
$w_j=(n-G_{0j})/2$, including $w_0=0$. Then
$$
 B^T\mathbf1=w,\qquad
 (B^TB)_{ij}=(G_{ij}-G_{0i}-G_{0j}+n)/4
 \quad (i,j>0),
$$
where the first equation omits coordinate zero. A binary $n$ by $n-1$
matrix satisfying these equations exists **if and only if** the candidate
is a sign Gram. The reconstruction is $[\mathbf1\mid J-2B]$.
Equivalently, find nonnegative integer multiplicities of binary row
patterns with total $n$ and the prescribed first and second moments.
Individual intersections must lie between $\max(0,w_i+w_j-n)$ and
$\min(w_i,w_j)$. Pairwise feasibility alone misses simultaneous constraints.

## 2. Why four residues?

Let $b_i$ mark negative entries of the original column and let $w_i$ be
its weight. The single identity behind the congruences is
$$
 G_{ij}=n-2(w_i+w_j)+4 b_i^Tb_j
       \equiv n-1+(-1)^{w_i+w_j}\pmod4.
$$
In particular $G_{ij}\equiv n\bmod2$. For odd $n$ negating a column
flips its weight parity, so all weights may be made even. For even $n$
column switches preserve parity and row switches toggle all parities
together. Thus $G\equiv nJ\bmod4$ holds within parity classes, globally
only when all columns have the same parity. At $n=2$ the order-two
Hadamard Gram is already a counterexample to the unconditional formula.

The square-root divisibility check is redundant on this normalized class.
Subtract one fixed Gram row from the others in each nonempty parity class.
With a single class the determinant gains a factor $4^{n-1}$. With two
classes it gains $4^{n-2}$ and each of the two untouched even rows
contributes a further factor two. A square determinant therefore always
passes. Checking it explicitly still detects an invalid implementation.

For odd orders the even-weight normalization can be applied on both
axes. After fixing columns, the number of odd rows is even by double
counting, so flipping those rows preserves column parities. The row and
column products obey the same identity on the two axes. For even orders
the numbers of odd columns and odd rows agree modulo two.

Why does this congruence change the determinant? At fixed trace the
arithmetic-geometric mean inequality favors equal eigenvalues. The
permitted inner products control which deviations from the scalar matrix
are possible. The following are the four successive optimization problems
for the corresponding residue, with $n>3$.

| $n\bmod4$ | Smallest permitted magnitudes after normalization | Extremal relaxed Gram |
|---|---|---|
| 0 | Zero is possible in a single parity class | $nI$ |
| 1 | All $+1$ off diagonal is allowed | $(n-1)I+J$ |
| 2 | Within classes at least two, across classes zero possible | Two copies of $(n-2)I+2J$ of size $n/2$ |
| 3 | All $-1$ is possible but the next entry $+3$ can improve the determinant | $(n-3)I+4\operatorname{diag}(J_{r_i})-J$ |

For zero use Hadamard's inequality. For one, apply the first two moment
bound in [the even-order proof](BOUNDS.md) with minimum magnitude one.
Equality in interpolation forces the two specified eigenvalues, so
$G-(n-1)I$ is rank one with diagonal one. Its signs are fixed by
normalization. This gives the Barba bound
$\sqrt{2n-1}(n-1)^{(n-1)/2}$. The same argument within classes plus
Fischer gives the third row, up to switches. In the final row the
all-positive rank-one extremizer at magnitude one is forbidden by the
negative sign of a triangle. The [duplication argument](ODD.md) shows
why threes form cliques at the maximum. Balancing is checked by enumerating
all partitions for the five orders here. The small-order proof uses
$a=n-3\ge8$. See also the [general theorem and its history](https://arxiv.org/abs/2104.06756).

## 3. Removing the within-cell contrasts

For cells of sizes $r_i$ put $Z_{ji}=1$ if vertex $j$ belongs to cell
$i$, zero otherwise, and $W=Z^TZ=\operatorname{diag}(r_i)$. In
$G=aI+ZBZ^T$ with $s$ cells the cell-wise sum-zero spaces have eigenvalue
$a$. The action on cell-constant vectors is $aI_s+BW$. Thus
$$
 \det G=a^{n-s}\det(aI_s+BW).
$$
The formula works for any symmetric cell couplings, in particular
arbitrary $0,\pm2$ across subcells. The congruence restricts zero to
opposite parity classes at even orders two modulo four, and $\pm2$ to
the same class. For two cells of sizes $p,q$, coefficient matrix
$\left(\begin{smallmatrix}u&z\\z&v\end{smallmatrix}\right)$,
the last determinant is $(a+pu)(a+qv)-pqz^2$. Standard split Grams
take $a=n-2$, $u=v=2$, $z=0$. In the odd block case the matrix determinant
lemma with $B=4I-J$ gives
$$
 \det G=a^{n-s}\prod_i(a+4r_i)
              \left(1-\sum_i\frac{r_i}{a+4r_i}\right).
$$

Similarity on the cell space is insufficient for computing rational
invariants. Use congruence instead. In a cell of size $r$, the contrasts
with $j$ initial ones followed by $-j$ and then zeros, $1\le j<r$,
are orthogonal with values $aj(j+1)$. The remaining indicator basis
gives the symmetric form $aW+WBW$, whose determinant divided by
$\prod r_i$ equals the smaller determinant above. The producer merges
identical rows of $G-aI$ even after edits, then uses rational Schur
pivots on this last form. For pure odd blocks one can adjoin a last
coordinate with unit diagonal to $\operatorname{diag}(aI+4J)$,
coupled to every coordinate by one. Eliminating it first gives
$G\perp\langle1\rangle$. Eliminating it last adds the scalar in
parentheses to the direct block form. This changes neither the Hasse
invariant nor the determinant of $G$.

## 4. Which algebraic losses survive change of basis?

A sign realization is an isometry to the identity over the rationals.
For an integral positive definite Gram, rational congruence to $I_n$
is equivalent to a square determinant and $S_p=+1$ at all primes
dividing $2\det G$. This uses quadratic form classification and
[Hasse–Minkowski](https://www-fourier.univ-grenoble-alpes.fr/~peters/Books/QuadraticForms/QuadForms.pdf),
including the real signature, already fixed by positivity. At any
remaining odd prime the Gram has unit determinant over the local
integers. A unit-norm vector exists modulo that prime by polarization.
Split it off and repeat, giving a diagonal of units and trivial invariant.

For a rational diagonal $t_i$ use
$S_p=\prod_{i<j}(t_i,t_j)_p$. With $x=p^e u$, $y=p^f v$ and units $u,v$,
the formulas are
$$
 (x,y)_p=(-1)^{ef(p-1)/2}(u/p)^f(v/p)^e\quad(p\text{ odd}),
$$
using Legendre symbols, and
$$
 (x,y)_2=(-1)^{(u-1)(v-1)/4+e(v^2-1)/8+f(u^2-1)/8}.
$$
Multiply by squares to clear denominators. Leading or trailing principal
minor ratios provide another diagonalization, since each Schur pivot
is $D_i/D_{i-1}$ with $D_0=1$. The three implementations use a product
prefix, a square-class histogram and bit masks over all pairs, respectively.
The even number of negative places also checks reciprocity. Composite
factors cannot hide an obstruction. Trial division produces the support,
and both readers require complete removal of $2\det G$ by distinct
certified primes. They use the [twelve-base bound](https://arxiv.org/abs/1509.00864)
only below $2^{64}$.

These invariants explain the different first failures.

* At residue zero the scalar form is rationally congruent to $I_n$.
  A four-square representation of $n$ gives a four-dimensional matrix
  of norm multiplier $n$ by quaternion multiplication. Repeat it $n/4$
  times.
* For Barba the determinant forces $b=2n-1$ square. This is sufficient
  for **rational** congruence. Put $a=n-1$. Splitting off the constant
  vector replaces $\langle an\rangle$ in $aI_n$ by $\langle bn\rangle$.
  Since $4\mid n-1$, four-square multiplication reduces the first
  $n-1$ scalar entries to ones. Also $\langle a,1\rangle$ is congruent
  to $\langle n,an\rangle$ via the vectors $(1,1),(1,-a)$.
  Witt cancellation gives the assertion when $b$ is a square.
* At residue two the determinant is already a square. Put $h=n/2$,
  $a=n-2$, $b=2n-2$. Splitting off the two cell indicators replaces
  $\langle ah,ah\rangle$ in $aI_n$ by $\langle bh,bh\rangle$. Both
  pairs have square determinant, so cross symbols are trivial. As
  $h$ is odd, bimultiplicativity and $(t,t)_p=(t,-1)_p$ reduce the
  invariant to $(a,-1)_p(ah,-1)_p(bh,-1)_p=(b,-1)_p$.
  The odd-prime obstructions are exactly odd valuations at primes
  three modulo four. Positive $b$ then passes at two by reciprocity
  if all odd tests pass. This is the two-square criterion for $n-1$,
  unchanged by multiplication by two. At 22, 34 and 58 the bad places
  are respectively $\{3,7\},\{3,11\},\{3,19\}$.
* At residue three the constant spaces interact through the negative
  rank-one update. At order 15 the partitions $(6,3,2,2,2)$ and
  $(4,4,4,3)$ have the same determinant. The former fails at 3 and 5
  and the latter is realized. No determinant-only test separates them.

## 5. Where the implications stop

For a square sign factor $X$, $XG^{-1}X^T=I$. Pure odd blocks allow a
second test that uses only integer weights. Write $s_i,t_i$ for sums on
each cell of two sign rows $v,w$, $b_i=a+4r_i$, $h=1-\sum_i r_i/b_i$.
Then
$$
 avG^{-1}w^T = v w^T-4\sum_i s_i t_i/b_i
          +a(\sum_i s_i/b_i)(\sum_i t_i/b_i)/h .
$$
A row type must attain one for the inverse norm. A companion must give
zero for the inverse pairing. Within a cell the possible ordinary dots
run from $|s_i+t_i|-r_i$ to $r_i-|s_i-t_i|$ in steps of four by binary
intersection. Two distinct rows cannot be equal or opposite. Over all
rows the sums of $s_i^2$ must be $r_i(a+3r_i)$ and the sum of squared
whole-row sums must be $\sum r_i b_i-n^2$. Grouping equal sizes makes
these constraints permutation invariant. The programs compare each
target to $n$ times the extremal compatible type values. At order 23
the [stronger row tests](OBSTRUCTION.md) include reductions modulo three.

The falsifiable distinction is that rational isometry is exact for
rational factorizations, while a sign factorization requires the binary
moment system in step 1. An example is the partition $(5,5,5,5,1,1,1)$
at order 23, rationally isometric to the identity and impossible for
signs. The even-order examples also pass all local tests and fail a
dual support condition. This is the stopping point. The mod-four
identity controls the relaxed geometry, the local invariants classify
the rational form, and neither recovers the required integral cube
coordinates. No lattice local-global sufficiency is assumed.

### A check against rectangular completion

Here is the precise interface to the earlier completion problem. Let $M(m)$
be the maximum number of sign rows at width $m$ with mutual dots of magnitude
at most two. Assume the separate completion theorem at $4\mid m$, $m\ge8$,
which gives $M(m)\le m+1$ and characterizes equality by a Barba completion
at order $m+1$. The above square condition then forces
$2m+1=(2t+1)^2$, or $m=2t(t+1)$. If $m=2h^d$ for a Hadamard order
$h\ge2$ and $d\ge2$, the consecutive positive coprime factors $t,t+1$
would each be perfect $d$th powers, which cannot differ by one. A
Hadamard tensor product of order $2h^d$ supplies the matching lower bound.
Thus the arithmetic test and the external completion theorem together
recover $M(2h^d)=2h^d$. The square-matrix bounds in this repository are
independent of the rectangular completion theorem.
