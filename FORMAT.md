# Methods and record format

Version 1 specifies a fixed set of finite computations. Both implementations
determine the record order and field counts from these models. No length in
the input determines an allocation. Python compares bounded reads with
regenerated lines. C consumes tokens, reconstructs products and identities,
and range-checks supplied values before using them as indices.

Every line is an uppercase ASCII tag followed by one or more signed decimal
integers. Each integer has exactly one preceding space. Zero is `0`, and only
negative integers have a sign. Leading zeros, blank lines, carriage returns
and any bytes after the last LF are invalid. All indices start at zero
except group IDs in the first section, permutation letters and tableau labels.

The file starts with `CERT 1` and ends with `END 2586`. The latter counts all
preceding lines including the header. The intervening sections contain 752,
1,778 and 55 records. Arrays in the descriptions below occupy consecutive
integer fields with no punctuation.

## Groups

| ID | Model | Field code |
| ---: | --- | ---: |
| 1 | S₃ | 0 |
| 2 | D₈ | 0 |
| 3 | Q₈ | 0 |
| 4 | A₄ | 1 |
| 5 | S₄ | 0 |
| 6 | A₅ | 2 |
| 7 | S₅ | 0 |
| 8 | GL(3,2) | 3 |
| 9 | C₄ | 4 |

Permutation indices use lexicographic order on image tuples, restricted
to even permutations for alternating groups. Products act right to left.
For D₈ and Q₈ the index $a+4b$ denotes $x^a y^b$, where $x^4=1$ and
$yx=x^{-1}y$. The square of $y$ is respectively $1$ or $x^2$. Python uses
these normal forms. C uses permutations of the square and left multiplication
on signed quaternion units. C₄ has additive indices modulo four.

Binary matrices are ordered by their three row masks, each with bit zero
for column zero. Python tests the action on eight vectors. C uses the
seven nonzero vectors. The identity has index zero in every group.
Classes are sorted by size and then by least member. The records within
each group appear in the following order.

| Tag | Fields |
| --- | --- |
| `GROUP` | ID, order $m$, class count $k$, center order, field code |
| `GPOWER` | $m$ indices of squares in element order |
| `GMULT` | element $x$, then the $m$ products $xy$ in order of $y$ |
| `GCLASS` | class index, size, ascending member indices |
| `GCHAR` | row index, then $k$ pairs $(a,b)$ for $a+bu$ |
| `GCONST` | class indices $i,j$, then all $k$ coefficients of the class-sum product |
| `GFS` | indicators in row order, then the count of elements squaring to the identity |
| `GISOM` | only for group 8, the 168 images of the projective representatives |

For code 0, $b=0$. Codes 1 through 4 use, in order, a primitive cube root of
unity, $(1+\sqrt5)/2$, $(1+\sqrt{-7})/2$ and $i$. The corresponding equations
are $u^2=-u-1$, $u^2=u+1$, $u^2=u-2$ and $u^2=-1$. Complex conjugation
fixes both coefficients in the real field. Rows have increasing degree,
with ties broken by descending lexicographic order of the coefficient
tuples. The trivial character comes first.

For `GISOM` choose the lexicographically lesser of the two row-major matrix
tuples $A,-A$ over residues 0 through 6 for each determinant-one pair.
List representatives in increasing order. The transformations $z\mapsto-1/z$
and $z\mapsto z+1$ have images 1 and 33. Python finds the correspondence by
extending these generators on the eight points of the projective line,
counts both lifts of each action and checks the homomorphism. C verifies
the bijection by direct matrix products modulo sign and checks generation.

### Recovering and validating characters

Write $K_j$ for a class sum. A product coefficient $N_{ab}^c$ counts pairs
$x\in C_a,y\in C_b$ with $xy=z$ for one fixed $z\in C_c$. Both implementations
check the counts for every choice of $z$.

Python constructs the multiplication matrix of $Z=\sum_j j^r K_j$, trying
positive exponents until its characteristic polynomial $P$ has simple
roots. Faddeev–LeVerrier gives integer coefficients with exact divisions.
An eigenvalue has absolute value at most $\sum_j j^r |C_j|$, since each
group element acts unitarily in the regular representation. The search
removes integer roots in this interval. In these examples at most one
quadratic pair remains. The quadratic discriminant divided by the basis
discriminant must be a positive integer square.

For each root $\alpha$, evaluating the polynomial quotient
$P(X)/(X-\alpha)$ at $Z$ and dividing by $P'(\alpha)$ gives a primitive
central idempotent $e$. Its identity coefficient is $d^2/|G|$. Dividing
the coefficient at $g$ by the identity coefficient, conjugating and
multiplying by $d$ recovers $\chi(g)$. The implementation cancels common
denominators before division in the integral basis.

C reads the proposed rows. It checks the degree data, inverse classes,
two Schur relations and the formula

$$
N_{ab}^c=\frac{|C_a||C_b|}{|G|}
\sum_i \frac{\chi_i(C_a)\chi_i(C_b)\overline{\chi_i(C_c)}}{d_i}.
$$

Python uses the least common multiple of the degrees to clear the inner
denominators. C uses the group order. The checks identify the characters
by the center of the complex group algebra. Indeed, multiplying the formula
by $|C_c|\chi_j(C_c)/d_j$ and summing over $c$ gives multiplicativity of
$K_a\mapsto |C_a|\chi_j(C_a)/d_j$ by row orthogonality. There are $k$
distinct such maps, one for each simple summand. Positive degree and row
norm one fix the scaling of each irreducible character. The indicator check
then averages each row on the actual squares.

## Symmetric groups

For each $n=1,\ldots,8$ the partitions and cycle types have descending
lexicographic order. The identity column is last. Let $p$ be the partition
count. All cells are listed left to right and top to bottom.

| Tag | Fields |
| --- | --- |
| `YHOOK` | $n$, index, number of parts, parts, $n$ hooks, degree, size of the class with that cycle type |
| `YSUM` | $n$, $p$, sum of squared degrees, sum of degrees |
| `YCHAR` | $n$, row index, $p$ values in cycle-type order |
| `YKRON` | $n$, indices $i,j$, $p$ multiplicities in partition order |
| `YRSK` | only for $n=6$, lexicographic rank, shape index, six letters each for the permutation, insertion tableau and recording tableau |

For each family, rows and ordered pairs run in increasing index order.
The class size is $n!/\prod_j j^{m_j}m_j!$ where $m_j$ counts parts of
size $j$. Python enumerates self-inverse permutations. C sums the classes
with parts at most two and checks the recurrence
$I_n=I_{n-1}+(n-1)I_{n-2}$ with $I_0=I_1=1$.

Python removes the longest cycle first by enumerating connected skew
diagrams with no two-by-two square. C processes the shortest cycle first
by sliding a beta number into a vacancy. The sign is the parity of the
number of rows minus one, or equivalently of the crossed beads. Both
check the weighted triple product divided by $n!$ for every ordered
triple of rows.

Python uses row insertion and reverse bumping and checks that permutation
inversion exchanges the two tableaux. C builds a growth diagram from a
permutation matrix, reads the tableaux as boundary chains and reverses
the local rule to recover every permutation entry. Invertibility on each
word gives injectivity. The shape counts and the hook degrees give the
full codomain size.

## Molien series

Model IDs 0 through 7 follow the action order in the README. Each model
has a block in the following order. The final two record types occur
only for the indicated actions.

| Tag | Fields |
| --- | --- |
| `MGROUP` | ID, order, dimension $r$, pseudoreflection count, order they generate, $r$ primary degrees, number of secondary degrees, secondary degrees including zero |
| `MDET` | ID, multiplicity, $r+1$ coefficient pairs of $\det(I-tg)$ in increasing powers of $t$ |
| `MSERIES` | ID, 17 coefficients starting at degree zero |
| `MALT` | ID 5, four coordinates summing to zero, $e_2,e_3,e_4,\Delta$, Jacobian determinant |
| `MFORM` | ID 7, degree $d$, coefficients of $x^{d-k}y^k$ for $k=0,\ldots,d$ |

The determinant pairs use $u^2=u+1$. They are sorted lexicographically
by polynomial and have zero second component outside the pentagon model.
Python closes explicit matrix generators and expands determinants by
permutations. C uses signed cycles, the planar trace recurrence and
norm-one Hurwitz quaternions. In the binary action both use twice the
matrix entries, with the scale removed exactly.

Let $s$ count distinct determinants, $D$ be the sum of primary degrees
and $h$ the largest secondary degree. After clearing denominators by the
product of the distinct determinants and the primary denominator, the
difference between the group average and the claimed series has numerator
of degree at most $rs+\max(D-r,h)$. All denominators have constant term one.
Python checks every coefficient through this bound or degree 16, whichever
is greater. C cross-multiplies polynomials and separately performs long
division to obtain the 17 coefficients.

For A₄ the elementary symmetric functions $e_2,e_3,e_4$ on the sum-zero
hyperplane have Jacobian 1008 at $(1,2,3,-6)$. The product
$\Delta=\prod_{i<j}(x_i-x_j)$ changes sign under odd permutations. Thus
$1,\Delta$ are independent over the polynomial algebra in the primaries.
The verifiers also check the quartic discriminant identity for $\Delta^2$.
Equality of Hilbert series gives the full free module decomposition over
the primaries. For C₄ the analogous description in eigenvectors $u,v$
of weights $1,-1$ modulo four uses $uv,u^4+v^4$ and secondary $u^4-v^4$.

For the binary tetrahedral group, the three forms are

$$
F=xy(x^4-y^4),\qquad H=x^8+14x^4y^4+y^8,
$$
$$
T=x^{12}-33x^8y^4-33x^4y^8+y^{12}.
$$

Python checks identities by interpolation of homogeneous forms, and C
compares coefficients after substitution. The Jacobian of $F,H$ at $(1,0)$
is nonzero. The relation $T^2=H^3-108F^4$ makes $T$ integral over
$\mathbb C[F,H]$. If $T$ lay in its fraction field it would belong to
this integrally closed polynomial ring. Its degree would then force it
to be a multiple of $F^2$, impossible at $(1,0)$. Thus $1,T$ are independent
over the primaries and the verified Hilbert series gives generation.
