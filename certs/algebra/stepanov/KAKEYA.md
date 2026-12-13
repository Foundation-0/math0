# From jets to missing directions

A Kakeya set $K\subseteq\mathbb F_q^n$ contains some translate of every
one-dimensional subspace. Each record bounds **every** such set and gives
two examples. One set has one fewer point than the derived cutoff and comes
with a polynomial that exhibits a missing direction. The other contains a
line in every direction. A nonzero polynomial from the proof space vanishing
to the required order on the second example would contradict the theorem.

| $(q,n)$ | Total degree, $m=1,2,4$ | Projective charts, $m=1,2,4$ | Kakeya example |
|---|---|---|---:|
| $(3,5)$ | 21, 10, 15 | 21, 34, 35 | 74 |
| $(5,4)$ | 70, 26, 39 | 70, 112, 114 | 173 |
| $(7,4)$ | 210, 66, 111 | 210, 374, 387 | 553 |

## Interpolation and line restriction

A jet is a coefficient $D^\beta P(x)=[Z^\beta]P(x+Z)$. Multiplicity
at least $m$ means all jets with $|\beta|<m$ vanish. This costs at most
$J=\binom{n+m-1}{n}$ linear conditions per point. In a monomial space
of dimension $N>J|K|$, exact elimination gives a nonzero solution $P$.
Write $d$ for its degree and $H$ for the homogeneous part of degree $d$.
A nonempty $K$ forces $d\ge m$ by translation.

For $w=|\beta|<m$, each term of the Taylor expansion at a point of $K$
starts in degree at least $m$. Applying $D^\beta$ lowers that by at most
$w$. Hence $D^\beta P(a+Tb)$ has multiplicity at least $m-w$ at
every parameter of the line lying in $K$. Its coefficient of $T^{d-w}$
is $D^\beta H(b)$, even if taking the derivative lowered the degree
further. Consequently

$$
D^\beta H(b)\ne0 \quad\Longrightarrow\quad
|K\cap(a+\mathbb F_q b)|\le\left\lfloor\frac{d-w}{m-w}\right\rfloor
\qquad (b\ne0).
$$

A full line forces this jet of $H$ to vanish whenever
$d+(q-1)w<mq$. This is the univariate degree budget behind both the
incidence check and the universal bound.

## Total degree

Following [Dvir, Kopparty, Saraf and Sudan, §3](https://arxiv.org/abs/0901.2529),
choose a direction multiplicity $1\le t\le m$ and take all monomials
through degree

$$
D=\min(qt,qm-(q-1)(t-1))-1.
$$

The line argument gives order $t$ everywhere for $H$, including at zero
by homogeneity and $d\ge m$. The grid argument below rules this out
since $d<qt$. Thus $|K|\ge\lceil\binom{n+D}{n}/J\rceil$.
The fields `dkss_degree` and `dkss_order` maximize $(D,t)$
lexicographically. `dkss_bound` stores the resulting integer lower bound.
At $m=1$ this gives $\binom{n+q-1}{n}$. Higher orders cost more equations
and the finite bound can decrease. Taking $t=qk$ and $m=(2q-1)k$ as
$k\to\infty$ yields $(q^2/(2q-1))^n>(q/2)^n$ by leading coefficients.
`dkss_limit` is its ceiling.

## A larger space using projective charts

Include the constant. For a nonconstant $X^\alpha$ let $j$ be the last
index with $\alpha_j>0$. Include the monomial if

$$
|\alpha|+(q-1)\sum_{i<j}\lfloor\alpha_i/q\rfloor < mq.
$$

Within the top form choose the **smallest** last index $j$ occurring.
Set $X_j=1$ and later coordinates to zero. Terms with larger last index
disappear, and surviving terms stay distinct because their common degree
determines the missing exponent. This gives a nonzero polynomial $G$
in $j-1$ coordinates. Write $s=\lfloor(mq-1-d)/(q-1)\rfloor$.
Every exponent vector $u$ of $G$ satisfies
$\sum_i\lfloor u_i/q\rfloor\le s$. All its jets through order $s$
must vanish throughout the affine grid by applying the line argument to
directions $(x,1,0,\ldots,0)$. Here $s<m$ follows from $d\ge m$.

**Grid argument.** In any dimension the monomials satisfying this last
quotient bound have a triangular change of basis to

$$
X^r\prod_i (X_i^q-X_i)^{k_i},\qquad 0\le r_i<q,\quad |k|\le s.
$$

The leading exponents are exactly $r+qk$, with all other terms of
smaller degree and coordinatewise no larger. Group this expansion by $k$
and pick a nonzero coefficient polynomial $A_k(X)$ of least $|k|$.
At a grid point $x$, the Frobenius identity gives
$(x_i+Z_i)^q-(x_i+Z_i)=Z_i^q-Z_i$. The jet indexed by $k$ equals
$(-1)^{|k|}A_k(x)$. A nonzero polynomial of individual degrees below $q$
cannot vanish on the entire grid, by repeated univariate root counting.
This proves the contradiction, including the zero-variable case.
The same argument with $s=t-1$ works for the total-degree space above.

With $N$ the resulting count, `lower` is $\lceil N/J\rceil$.
Python enumerates exponents degree by degree. C checks every entry in
`layers` by separately counting sums of quotients and remainders.
For fixed $q,n$ the chart $j=n$ alone recovers the
[Bukh–Chao lower bound](https://arxiv.org/abs/2108.00074) in the limit.
For each of $q^{n-1}$ remainders $r$ the allowed $k$ and $e=\alpha_n\ge1$
satisfy $(2q-1)|k|+e<mq-|r|$. After scaling by $1/m$ the lattice
count divided by $m^n$ tends by Riemann sums to the simplex volume
$q^n/(n!(2q-1)^{n-1})$. Other charts have dimension $O(m^{n-1})$.
Since $J\sim m^n/n!$, the ratio tends to $q^n/(2-1/q)^{n-1}$.
The table reports finite counts. Monotonicity for general parameters
is unnecessary.

## Replaying the examples

- `points` is a sorted list of `lower` minus one distinct vectors.
  The generator projects onto two coordinates and solves the smaller
  interpolation system there. `terms` lists nonzero coefficients followed
  by exponent vectors in lexicographic order. The checkers validate the
  support, exact degree and every required jet. Python groups identical
  projections onto active variables. C expands each translated monomial
  by recurrence at every point.
- At $m=4$ the generator multiplies an order-three interpolant by
  $X_1^q X_2-X_1 X_2^q$, forcing the top form to vanish as a function.
  For $(q,n)=(3,5)$ the witness is
  $(X_2-1)^3(X_1^3 X_2-X_1 X_2^3)$ of degree seven. Its top form's
  first $X_2$ jet at $(1,1,0,0,0)$ is one. Adding $(X_2-1)^3$
  preserves all jets of orders zero through two on these points but
  breaks order three. This fault tests the characteristic directly.
- `direction`, `derivative` and `value` give $b,\beta,D^\beta H(b)\ne0$.
  Entry $i$ of `incidences` counts parallel lines meeting `points`
  in exactly $i$ points. Both verifiers enforce the incidence bound.
- Each row of `lines` concatenates a direction $b$ normalized to have
  last nonzero entry $b_j=1$ and an offset $a$ with $a_i=b_i^2$ for
  $i<j$, zero elsewhere. Directions run by increasing $j$ and then by
  lexicographic prefix. Both verifiers reconstruct all lines and check
  their union cardinality `size`.

For related polynomial spaces see the affine multiplicity footprint in
[Geil and Martínez-Peñas](https://arxiv.org/abs/1707.01354) and projective
reduction in [Beelen, Datta and Ghorpade](https://arxiv.org/abs/1801.09139).
The line construction specialises the graph construction of
[Kopparty, Lev, Saraf and Sudan, Lemma 17](https://arxiv.org/abs/1003.3736)
to the squaring function.

The proof holds over prime powers. The executable Kakeya profile uses
$q\in\{3,5,7\}$, $2\le n\le5$, $q^n\le2500$, $m\in\{1,2,4\}$ and
at most 128 nonzero terms per example.
