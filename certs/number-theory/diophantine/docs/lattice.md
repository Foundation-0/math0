# What a reduced basis can certify

The lattice search returns a matrix $U$ of integer row operations and
$R=UB$. A verifier may accept a different sequence of operations or a
different reduced basis. The invariant is the row lattice. Checking that
$\det U=\pm1$ proves equality in both directions, including when $B$ is
rectangular. Rational input rows can be multiplied by one common positive
denominator without changing the reduction tests.

## Exact reduction

Use zero-based row indices and let $b_i$ be row $i$ of $R$. Write
$b_i^*$ for its orthogonalization against the preceding rows, with
$s_i=\langle b_i^*,b_i^*\rangle$ and
$\mu_{ij}=\langle b_i,b_j^*\rangle/s_j$ for $j<i$. Python computes these
quantities as fractions. The search subtracts nearest multiples in descending
$j$ order, rounding half-integers to even, then swaps adjacent rows when
the second test below fails. Verification recomputes every projection
from the submitted rows and requires $s_i>0$ as well as

$$
  2|\mu_{ij}|\le 1,\qquad
  \delta s_{i-1} \le s_i+\mu_{i,i-1}^2s_{i-1}.
$$

The C verifier forms $G=RR^t$ and computes the leading Gram determinants
$D_i$ of order $i$, with $D_0=1$. The orthogonalization has unit triangular
transition, so $D_{i+1}=D_i s_i$. Let $H_{ij}$ be the determinant defining
$D_{j+1}$ after replacing its last column by the first $j+1$ entries of
column $i$ of $G$. Solving for the projection of $b_i$ onto the first
$j+1$ rows gives last coefficient $H_{ij}/D_{j+1}$ by Cramer's rule.
It equals $\mu_{ij}$ since the earlier rows have no $b_j^*$ component.
For $\delta=u/v$, C therefore checks

$$
  D_i>0,\qquad 2|H_{ij}|\le D_{j+1},\qquad
  u D_i^2 \le v(D_{i+1}D_{i-1}+H_{i,i-1}^2).
$$

Both languages use the Bareiss determinant with exact division, pivoting
on rows in Python and columns in C. The diagonal rows $(8,0),(0,7)$
pass at $3/4$ and fail at $99/100$ because $49/64$ is between them.
The rows $(2,0,0),(1,1,1)$ attain equality in **both** inequalities at
$3/4$. Changing only the parameter in either record gives a genuine
Lovász failure with the same unimodular matrix.

## Relations of degree four

Let $\alpha=\sqrt a+\sqrt b$ and $T=100000$. Adjoin to the identity of
order five a column whose entries are $\lfloor T\alpha^j\rfloor$,
$0\le j\le4$. To take floors, write
$\alpha^{2j}=x_j+y_j\sqrt{ab}$ using the recurrence from multiplication
by $a+b+2\sqrt{ab}$. Python computes

$$
  \left\lfloor\sqrt{T^2 x_j+
    \left\lfloor\sqrt{T^4 y_j^2 ab}\right\rfloor}\right\rfloor.
$$

This nesting is exact because integer squares are integers. C checks both
endpoints of each proposed floor by squaring nonnegative quantities,
first comparing the rational part before squaring the remaining radical.

A short row gives coefficients $c_0,\ldots,c_4$ in $U$. The final
coordinate of the reduced row measures a rounded residual. For instance,
for $(2,3)$ this residual is **9** even though the relation is exact.
Python evaluates $\sum c_j\alpha^j$ by Horner's rule in the basis
$1,\sqrt a,\sqrt b,\sqrt{ab}$. C expands the four coordinates directly.
Both require all four coordinates to vanish and $c_4=1$.

| $a,b$ | Monic polynomial found | Rounded residual |
|---|---|---:|
| $2,3$ | $X^4-10X^2+1$ | 9 |
| $2,5$ | $X^4-14X^2+9$ | 7 |
| $3,5$ | $X^4-16X^2+4$ | 10 |

Why are these minimal? Both checkers exclude squares among $a,b,ab$.
If $\sqrt b=r+s\sqrt a$ for rationals $r,s$, squaring forces $rs=0$,
which makes $b$ or $ab$ a square. Thus the field has degree four. Since
$\sqrt a-\sqrt b=(a-b)/\alpha$, both radicals belong to $\mathbb Q(\alpha)$.
Consequently every monic degree-four annihilator is the minimal polynomial.
This argument applies to the encoded family, without assuming the ability
to recognize arbitrary algebraic numbers from numerical approximations.

## Simultaneous witnesses

For $d$ radicands $a_j$, use the first row
$(1,\lfloor T\sqrt{a_1}\rfloor,\ldots,\lfloor T\sqrt{a_d}\rfloor)$
and rows $-T e_j$ on the remaining coordinates. From a row
$(q,p_1,\ldots,p_d)$ of $U$, obtain a Dirichlet-type bound and its
adjacent failure for **that same row**. Put $e=\max_j|q\sqrt{a_j}-p_j|$.
The assertions are

$$
   1\le q\le k^d,\qquad \frac1{k+1}\le e<\frac1k .
$$

With $q,p_j,k$ positive, each strict upper bound is equivalent to
$(kp_j-1)^2<a_j(kq)^2<(kp_j+1)^2$. At least one comparison must fail for
$k+1$. This certifies the strongest reciprocal integer threshold for the
specified vector. It makes no claim about optimality among all denominators.

| Radicands | $T$ | $q$ | Numerators | $k$ |
|---|---:|---:|---|---:|
| 2, 3 | 10000 | 41 | 58, 71 | 57 |
| 3, 5 | 10000 | 250 | 433, 559 | 58 |
| 2, 3, 5 | 512 | 34 | 48, 59, 76 | 9 |
| 2, 3, 5, 7 | 100 | 22 | 31, 38, 49, 58 | 4 |

The second vector gives a zero residual in both *rounded* lattice
coordinates. Its finite value of $k$ illustrates why the verifiers return
to the original radicals.

## Record format and bounds

Each line begins with `lattice mode n m u v` followed by the entries of
$B$ ($n\times m$), $U$ ($n\times n$) and $R$ ($n\times m$), each in
row-major order. The pair $(u,v)$ is $(3,4)$ or $(99,100)$.

| Mode | Suffix | Meaning |
|---|---|---|
| 0 | empty | General reduced basis |
| 1 | `T i a b` | Row $i$ of $U$ gives the monic relation, $n=5,m=6$ |
| 2 | `T i k a1 ... ad` | Row $i$ gives the simultaneous witness, $n=m=d+1$ |

Rows start at zero. Scales satisfy $1\le T\le10^5$, thresholds
$1\le k\le1000$, and $2\le d\le4$. Radicands are strictly increasing
nonsquares in $[2,7]$ with the extra degree check in mode 1.
Recomputing the embedding ties all parameters to the exact original basis.

For all modes $2\le n\le5$ and $n\le m\le6$. Absolute entries of
$B,R$ are at most $10^8$ and those of $U$ at most $10^4$.
The product of squared row norms of $R$ must be at most $10^{17}$.
By the Gram determinant inequality every Gram minor is then bounded by
$10^{17}$, since the squared norms are positive integers. Even a sum of
two products of such minors times 100 fits a signed 128-bit integer.
For $U$, Bareiss products involve minors of order at most four, bounded by
$(2\cdot10^4)^4$ by Hadamard's inequality. These bounds specify the
certificate domain separately from the arbitrary-precision Python search.
