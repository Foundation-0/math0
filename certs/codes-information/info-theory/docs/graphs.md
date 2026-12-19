# Zero-error capacity

For distinct vertices of a confusability graph, an edge means that two
inputs can produce a common output. Words are confusable precisely when
each coordinate is equal or adjacent. Write $G^{\boxtimes m}$ for this
strong power and $\Theta(G)=\sup_{m\ge1}\alpha(G^{\boxtimes m})^{1/m}$.

## Finite graph certificates

Each `sandwich` payload gives the order $n$, a claimed independence
number $a$, the $a$ chosen vertices and one color per vertex. Vertices and
colors start at zero. Cycles have consecutive edges modulo $n$. In
$K_{p,q}$ the first $p$ vertices form one part. The independent set is
checked pairwise, and every color class must be a clique. With $a$ colors
this proves that both the independence number and the minimum clique
cover size are $a$. Cartesian products of the chosen vertices give
$a^m$ independent words. Color tuples partition the strong power into
$a^m$ cliques. Thus every power attains the bound.

| Record | Graph | Capacity |
| --- | --- | ---: |
| `c4` | $C_4$ | 2 |
| `c6` | $C_6$ | 3 |
| `k23` | $K_{2,3}$ | 3 |
| `k35` | $K_{3,5}$ | 5 |

The `pentagon c5` payload uses three colors and appends five vertices of
the strong square, each encoded as $5x+y$. Checking the subsets of $C_5$
rules out both an independent triple and a triangle. The supplied pair
and cover therefore give $\alpha=2$ and minimum clique cover size 3.
The five words $(i,2i\bmod 5)$ are tested pairwise for a distinguishing
coordinate. This gives $\Theta(C_5)\ge\sqrt 5$.

## Two Lovász bounds

We use the [Lovász bound on Shannon capacity](https://people.orie.cornell.edu/miketodd/orie6327/lovshannon.pdf)
in the following form. Let $J$ be the all-ones matrix. Check that $K$
has diagonal ones and zeros at distinct nonadjacent vertices, and that

$$tK-J=LDL^\top\succeq0,\qquad t>0.$$

The equivalent eigenvalue dual is $tI-M\succeq0$ with
$M=J+t(I-K)$. In this convention **$M$ has ones on nonedges**. Zeros
there belong to the Gram matrix $K$. An upper bound on the largest
eigenvalue of a matrix with zeros on nonedges and diagonal ones would
allow the identity matrix for every graph.

For the all-powers argument, expand $(tK)^{\otimes m}$ as a tensor
power of $J+LDL^\top$. Removing the all-$J$ term leaves a sum of positive
semidefinite matrices. Restrict to any independent set of size $s$ in
the strong power. Distinct words have a coordinate where $K$ vanishes,
so this restriction gives $t^m I_s-J_s\succeq0$. Testing the all-ones
vector gives $s\le t^m$.

Each `theta` record contains 41 field elements, each stored as two
rationals $(a,b)$ denoting $a+b\sqrt5$. They encode $t$, all 25 entries
of $K$, five diagonal entries of $D$, and the ten strictly lower entries
of unit lower triangular $L$, in row order. The verifier checks every
entry of the factorization. It resolves the signs of the pivots by
comparing $a^2$ with $5b^2$ when $a$ and $b$ have opposite signs. Entries
below zero pivots must vanish. Since $L$ is invertible, the number of
positive pivots is the rank.

The generator sets $K_{ij}=(5-t)/(2t)$ on edges. For `c5exact` the
verified $t$ is the positive root of $t^2=5$. The pivots are
$\sqrt5-1,\sqrt5/2,0,0,0$. This upper bound and the five words prove
$\Theta(C_5)=\sqrt5$ and $\alpha(C_5^{\boxtimes 2})=5$.
For `c5outer`, $t=559017/250000$ and the slack has rank four. Every
field element in this second witness is rational. Its bound is strictly
weaker and provides a separate check close to the boundary.
