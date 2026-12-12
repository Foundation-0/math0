# Point counts from polynomial identities

The search builds linear systems over the prime field before enumerating any
points. The replay in `curvecheck.py` tries every pair on every twist. Counts
refer to smooth projective models. Coefficient vectors start at degree zero.

For a nonzero polynomial $P$, the Hasse derivative $D^{(m)}P(X)$ is the
coefficient of $T^m$ in $P(X+T)$. On $X^i$ it gives
$\binom{i}{m}X^{i-m}$ for $i\ge m$ and zero otherwise. If the first $M$
coefficients vanish at each of $n$ distinct arguments, the corresponding
linear factors to power $M$ divide $P$, hence $n\le\lfloor\deg P/M\rfloor$.
Repeated ordinary differentiation multiplies the Hasse derivative by $m!$.
Already $X^p$ has ordinary derivative zero and $D^{(p)}X^p=1$.

## Square covers

`square(p, g, f=None, max_shift=7)` accepts squarefree $f$ of degree
$d=2g+1$ over an odd prime field with $p\le127$. The sweep uses $X^d-X$.
The double cover ramifies at the $d$ roots and infinity, so Riemann–Hurwitz
gives genus $g$. Write $r=\deg\gcd(f,X^p-X)$ and $h=(p-1)/2$.
For $s=1,-1$, let $n_s$ count arguments where $f(x)^h=s$. Each gives two
points on $y^2=\delta f(x)$ with $\delta^h=s$. The $r$ rational roots and
the single point at infinity occur on both twists. Thus $n_++n_-=p-r$.
Bounds $L_s$ on $n_s$ give the projective interval

$$
1+r+2\max(0,p-r-L_-)\le N\le 1+r+2L_+.
$$

Subtracting $p+1$ gives the corresponding bounds on the quadratic
character sum. The computation keeps the two signs separate.

### A kernel with a Frobenius shift

Set $e=h+1$. Choose $U,V$ over the prime field of $X$-degree at most $A$
and $Z$-degrees at most $B,C$ respectively. Impose the identity

$$
U(X,Z) + V(X,Z) f(Z)^e / f(X)^e \equiv 0 \pmod{(Z-X)^M}
$$

in $\mathbb F_p(X)[Z]$ with $M\le p$. For a column $X^a Z^b$ from block
$j=0,1$, the $m$th Hasse jet at $Z=X$ multiplied by $f(X)^m$ is
$X^a H_m(X)$. Differentiating with respect to **Z** gives

$$
H_0=X^b,\qquad (m+1)H_{m+1}=fH'_m+(je-m)f'H_m.
$$

Only integers below $M$ are inverted. Every coefficient of these polynomials
for $0\le m<M$ is a row in the system. When every exponent of $f$ is
$1\bmod k$, powers in this column stay congruent to $a+b\bmod k$.
Elimination works independently in each residue class. Increasing $a$ by
one multiplies a reduced column and its recorded combination by $X$,
a triangular change of basis that preserves the first dependence.
Each byte in the packed solver holds a residue. It reduces after each
scaled addition, so $2(p-1)<256$ prevents carries.

Substitute $Z=X^p$. At $x$ with $f(x)^h=s$, the denominator is a unit and

$$
\frac{f(X^p)^e}{f(X)^e}
=f(X)^h\,(f(X)^h)^p
\equiv s f(X)^h \pmod{(X-x)^p}.
$$

As $X^p-X$ has a simple zero at $x$, the auxiliary
$U(X,X^p)+y^{p-1}V(X,X^p)$ on the twist reduces to a polynomial
$P_s=U(X,X^p)+s f(X)^h V(X,X^p)$ of order at least $M$ there.
Each sparse term `[a,b,j,c]` contributes $c X^{a+pb}s^j f(X)^{hj}$.
The implementation rejects zero specializations, then divides out every
factor supported on $f=0$ for the searched kernels. These factors are
units at each selected point. The degree bound uses the final quotient.

### Baselines, optimization and obstructions

* `raw` uses the first two diagonal jets with
  $U=2f+(Z-X)f'$, $V=-2f$, $M=2$, before any factor removal. This fixed
  first-order Taylor choice gives degree $d(p+1)/2$.
* `plain` drops the $y^{p-1}$ block. A polynomial forced to vanish on all
  nonbranch arguments needs degree at least $M(p-r)$, attained by powers
  of $(X^p-X)/\gcd(f,X^p-X)$. Its exact interval radius is $p-r$.
* `best` includes both baselines and searches $g\le B\le\min(7,p-1)$
  by default, $C\in\{B-g-1,B-g\}\cap\mathbb Z_{\ge0}$ and
  $B+1\le M\le\min(p,B+C+1)$. It takes the first kernel relation in
  increasing $A<p$ per triple and minimizes the integer bound, breaking
  ties by degree. This optimizes a finite candidate set. Other kernel
  combinations and larger boxes can change the result.

There is a rank obstruction even in the shifted family. If $B<e$ and
$e+C<p$, the $B+C+2$ functions $Z^b$ and $Z^b f(Z)^e$ have a nonzero
Hasse Wronskian. Translate the monomial bases to a simple root of $f$ over
the algebraic closure. The orders are $0,\ldots,B,e,\ldots,e+C$, distinct
modulo $p$. In the determinant of consecutive jets starting at order zero,
the lowest possible coefficient is the product of the leading coefficients
times the determinant of the binomials in those orders. The latter is
Vandermonde divided by the product of the row factorials, a unit.
Evaluating at the indeterminate $X$ and rescaling columns by units preserves
rank, so $M\le B+C+1$. For either searched value of $C$, the degree budget
$D=A+\max(pB,pC+dh)$ therefore satisfies

$$
2D/M-p\ \ge\ (2A+pg-d)/M .
$$

This quantifies the cost **before** specialization, factor removal and
integer rounding. It does not give a universal genus-dependent loss for all
Stepanov constructions. At $p=89$, $g=2$, $(A,B,C,M)=(59,7,4,11)$,
the negative specialization vanishes identically while the positive one
gives $n_+\le34$ after removal. The accepted pair gives $54\le N\le74$.
The `collapsed` records preserve the discarded relations for replay.
For background on Frobenius and nonvanishing in the full method see
[Tao, §9.1](https://terrytao.wordpress.com/wp-content/uploads/2021/05/expander-book.pdf#page=209).

## Artin–Schreier covers

Consider $y^p-y=X^2-t/2$ over $q=p^2$ for $t\in\mathbb F_p$.
There is one point over infinity since the pole order two is coprime to
$p$. The [Artin–Schreier genus formula](https://arxiv.org/abs/math/0105005)
gives $(p-1)/2$. The map $y\mapsto y^p-y$ has kernel of size $p$
and trace-zero image. Consequently $n_t$ arguments with
$x^2+(x^p)^2=t$ give $1+pn_t$ points. For bounds $L_t$ on these classes,
the count at $t=0$ lies between $1+p\max(0,q-\sum_{t\ne0}L_t)$
and $1+p L_0$.

The unshifted witness is $X^q-X$. The raw witness
$(X^{2p}+X^2-t)^p$ has order at least $p$. The kernel search writes the
monomials in increasing degree as $X^a Y^b Z^c$, where $a,b<p$,
$Y=X^p$, $Z=X^q$. On the curve $Y^2=y^q-y^p+t/2$.
At a rational argument, substitute $X+T,Y+T^p,X+T^q$ and reduce each jet
using only $Y^2=t-X^2$. This gives linear constraints over the prime field
with rows indexed by the jet order, parity of the remaining $Y$ power
and exponent of $X$. For $M=1,\ldots,p+1$ the search tests degrees through
$2pM$, the raw degree per order times $M$. The $T^p$ term matters at
$M=p+1$. A dependence gives a nonzero polynomial since distinct input
degrees remain distinct after Frobenius specialization.

### Splitting the trace conic

The output retains this first search as `kernel` with interval `before_split`.
For a second construction choose $i^2=-1$ in the quadratic field. Set
$u=x+i x^p$, $v=x-i x^p$, so $uv=t$ and $u+v=2x$. Frobenius can
act in two ways.

* If $i^p=i$, then $u^p=iv$ and $v^p=-iu$. Thus $u^{p+1}+v^{p+1}=0$.
  When $t=0$ both factors vanish, so $X$ suffices.
* If $i^p=-i$, then $u^p=-iu$ and $v^p=iv$. When $t\ne0$ this gives
  $u^{p-1}+v^{p-1}=0$. For $t=0$, remove one factor of $X$ from
  $X^{2p}+X^2$, retaining a zero at the origin.

For nonzero $t$ the recurrence $D_0=2$, $D_1=2X$,
$D_n=2XD_{n-1}-tD_{n-2}$ gives $D_n(x)=u^n+v^n$. Its leading
coefficient is $2^n$. These degree bounds sum to exactly $q$ across
the $p$ twists, forcing equality in each without enumeration.
The optimized witness retains a kernel on ties. In particular the
kernel alone gives $[1,46]$ at $p=5$ and splitting gives $[6,6]$.

## Comparisons and replay

For each searched square kernel, `budget` is $D$ above and `wronskian`
is the binomial determinant modulo $p$, after removing leading units.
It is null outside the distinct-order hypothesis. The checker recomputes
all diagonal jets by expanding the cleared identity, reconstructs the
specialization, and checks divisibility at the branch locus. For both
families it then tests each fibre by counting all solutions in $y$.
Successive synthetic divisions by $X-x$ give the actual orders at the
selected arguments. This is a local parameter there. The `orders` lists
store minima and use null for empty classes. The bound uses the requested
multiplicity even if the observed minimum is higher.

The integer radii are $\lfloor2g\sqrt q\rfloor$ for Hasse–Weil and
$g\lfloor2\sqrt q\rfloor$ for Serre. We keep their full symmetric
intervals, including negative endpoints. For Ihara, write $T=N-q-1$.
Cauchy applied to the $g$ paired Frobenius traces gives
$N\le N_2\le q^2+1+2gq-T^2/g$, where $N_2$ counts points over the
quadratic extension of the base. Solve $T(T+g)\le gq(q-1+2g)$ for
the upper endpoint. By [Auer, §7, equations (8)–(11)](https://webdoc.sub.gwdg.de/ebook/dissts/Oldenburg/Auer1999.pdf#page=49),
Oesterlé agrees with Weil for $2g\le q-\sqrt q$ and then with Ihara up
to $2g^2\le q(q-1)^2$. The driver rejects larger genera. Only $(q,g)=(7,3)$
on this grid improves the Serre upper endpoint this way, from 23 to 22.
No comparison bound is used to clip a Stepanov interval.
