# Slice certificates for three-term progressions

Let $A$ be a subset of $V=\mathbb F_p^n$ with $p=3$ or $5$.
A slice of a three-variable function is a product of a function of one
argument and a function of the remaining two. Slice rank is the least
number of such summands, allowing the distinguished argument to vary.

## The two sides of the bound

Over $\mathbb F_p$ the polynomial

$$
T(x,y,z)=\prod_{j=0}^{n-1} \left(1-(x_j-2y_j+z_j)^{p-1}\right)
$$

is the indicator of $x+z=2y$. The coefficient $-2$ matters over
$\mathbb F_5$. If $A$ contains no nonconstant three-term progression,
the restriction to $A^3$ is the diagonal tensor with ones on the diagonal.

**Lower bound.** Its slice rank is exactly $|A|$. One summand per diagonal
entry gives the upper direction. For the converse, let $r_x,r_y,r_z$ count
the slices along each axis. The orthogonal complement of the $x$ factors
has dimension at least $|A|-r_x$. By choosing pivot columns of a basis
matrix one can prescribe ones in that many coordinates of a vector $h$
in the complement. Contracting against $h(x)$ kills the $x$ slices.
The remaining matrix has rank at most $r_y+r_z$ but is diagonal with at
least $|A|-r_x$ nonzero entries.

**Upper bound.** Every monomial has individual exponents at most $p-1$
and total degree at most $D=(p-1)n$. Write $M(t)$ for the number of
exponent vectors in $\{0,\ldots,p-1\}^n$ of sum at most $t$. The usual
uniform cut at $\lfloor D/3\rfloor$ gives $3M(\lfloor D/3\rfloor)$
slices at most. The certificate uses the integer cuts

$$
t_i=\lfloor (D-i)/3\rfloor,\quad i=0,1,2.
$$

Their sum is $D-2$. Each monomial qualifies on at least one axis, since
otherwise its degree would be at least $D+1$. Assign it to the **first**
qualifying axis. Factor out that axis's monomial and group by axis and
exponent vector. Restriction preserves this decomposition, giving

$$
|A|\le \operatorname{srank}(T)\le M(t_0)+M(t_1)+M(t_2).
$$

Every key counted here occurs. Fix an admitted vector on axis $i$.
Complete every coordinate to total degree $p-1$. There are at least
$D-t_i$ units to distribute over the other axes. First allocate
$t_j+1$ units to each earlier axis $j<i$ and assign the rest to any
other axis. The cuts guarantee enough units, and each coordinate allows
any split of its remaining degree. All these local multinomial terms
have nonzero coefficients modulo $p$. This counts slices in the given
decomposition. Only the diagonal restriction carries a claim of minimality.

The shared ingredient with interpolation is dimension counting for
finite-field polynomials. This argument uses a zero indicator and
a diagonal rank obstruction. It requires no high-order vanishing assumption.

## Reading and checking the data

Each `slices` entry is `[i,e,terms]`. An exponent vector $a$ has code
$\sum_j a_jp^j$. The distinguished factor is the monomial of code `e`
on axis `i` (numbered from zero). Each `[a,b,c]` in `terms` contributes
coefficient `c` times the monomials of codes `a,b` on the remaining axes
in increasing order. Slices and terms have strictly increasing key pairs.
`points` lists the example set in lexicographic order.

The Python verifier expands the indicator by repeated multiplication
and removes each supplied monomial exactly once. The C verifier evaluates
the factorization on **every** triple of ambient vectors, checks the
indicator, and checks diagonality on the supplied set. Individual
degrees below $p$ make evaluation injective by iterating the univariate
root bound. The verifiers count the allowed vectors independently by
inclusion-exclusion and coefficient convolution.

A `power` block specifies an exact tensor power by its dimension $N=kn$.
The example is $A^k$. The indicator is a product of $k$ copies on
disjoint coordinates, and its restriction is diagonal of rank $|A|^k$.
To recover the larger factorization, choose one term from each base copy,
concatenate the exponent vectors axis by axis, and multiply coefficients
modulo $p$. Regroup by the first qualifying axis **at dimension $N$**.
The coverage proof above and the checked counts certify this compressed
description without expanding all products. No multiplicativity of
general slice rank is assumed.

## Reproducible examples

The base sets are graphs $u\mapsto\sum_j u_j^2$ on $\mathbb F_3^2$
and $\mathbb F_5$. A midpoint triple in the graph with step $v$ forces
$2\sum_j v_j^2=0$, hence $v=0$ in these two spaces. The verifiers also
check the examples directly.

| $p$ | Dimension | Ambient size | Explicit terms | Diagonal rank | Uniform cut | Integer cuts |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 3 | 27 | 343 | 9 | 30 | 18 |
| 5 | 2 | 25 | 256 | 5 | 18 | 18 |
| 3 | 12 | 531,441 | compressed | 6,561 | 173,160 | 116,532 |
| 5 | 12 | 244,140,625 | compressed | 15,625 | 46,257,549 | 35,483,775 |

The polynomial method originates here with
[Croot, Lev and Pach](https://arxiv.org/abs/1605.01506).
For the finite-field bound see
[Ellenberg and Gijswijt](https://arxiv.org/abs/1605.09223)
and for the diagonal argument see
[Tao's symmetric formulation](https://terrytao.wordpress.com/2016/05/18/a-symmetric-formulation-of-the-croot-lev-pach-ellenberg-gijswijt-capset-bound/).
