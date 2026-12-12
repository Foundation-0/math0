# A finite upper bound for each odd order

Write $a=n-3$. Work in the finite class of positive definite integral
symmetric matrices with diagonal $n$ and off-diagonal entries $-1\bmod4$.
A block matrix here means a disjoint union of cliques with edges $3$ and
all other pairs $-1$. The sign condition is imposed only after generating
the high determinants. Squareness, in particular, would be unsafe to
impose on ancestors of a candidate.

The replacement argument below starts from Ehlich's duplication step.
See [Browne et al., §6](https://arxiv.org/abs/2104.06756) and
[Brent et al., Appendix](https://arxiv.org/abs/1112.4160). We use an
explicit bound on the change and enumerate the possible reverse moves.

## Theorem and cutoffs

For each order in the first column, every square sign determinant divided
in absolute value by $2^{n-1}$ is at most $c$ in the third column.
The first two numerical columns concern sign determinant units.
The final three counts concern the Gram search.

| $n$ | Rounded Ehlich | $c$ | Nonblock borders above $T$ | Square borders above $T$ | Distinct nonblock determinants above $C$ |
|---:|---:|---:|---:|---:|---:|
|11|338|320|83|5|24|
|15|26284|25515|921|0|94|
|19|3499393|3411968|5490|26|1837|
|23|711034613|698900000|31371|46|4001|
|27|204790288427|202300000000|137853|121|6747|

The chosen cutoff $C=(2^{n-1}c)^2$ is a proof parameter. For each class
of order $m\le n$ with diagonal still $n$, write $D_m$ for its maximum
determinant. Define $T=aD_{n-1}$. Both programs check $C>T$.
They derive $D_m$ from the block formula, justified next.

## 1. Duplication with a strict gain

Isolate two vertices joined by $c_0$ and let the rest be $R$. Their
columns into $R$ are $v,w$. Write
$$
 A=v^TR^{-1}v,\quad B=w^TR^{-1}w,\quad L=v^TR^{-1}w,\quad
 A\le B,\quad \Delta=B-A.
$$
Order the two vertices to achieve this inequality. Take these losses to
be zero for an empty remainder. When $g=\det G>aD_{m-1}$, both losses
are less than three. Indeed conditioning on the rest costs at most
$n-B$ on the second vertex, so $g\le (n-B)D_{m-1}$.
Replace $w$ by $v$ and set the mutual entry to $3$, obtaining $J$
with determinant $d$. Its two last Schur eigenvalues are $a,n+3-2A>0$.
The exact identities are
$$
 d/\det R=(n-A)^2-(3-A)^2,\qquad
 (d-g)/\det R=(n-A)\Delta+(c_0-L)^2-(3-A)^2.
$$
If $c_0=3$ and $v\ne w$, set $b=(v-w)^TR^{-1}(v-w)>0$.
Then $c_0-L=3-A+(b-\Delta)/2$. Consequently
$$
 (d-g)/\det R=(3-A)b+b^2/4+(a-b/2)\Delta+\Delta^2/4
 \ \ge\ (3-A)b+b^2/4 .
$$
Here $b\le(\sqrt A+\sqrt B)^2<12$ and $a\ge8$.

If $|c_0|\ge5$, the inequality $|L|\le (A+B)/2$ gives
$|c_0-L|\ge 3-A+(4-\Delta)/2$. The same lower bound holds with $b=4$.
For $|c_0|\ge7$ we may use $b=8$. Every nonblock has one of these
defects, since otherwise each edge of value three joins vertices with
identical external neighborhoods, making each component a clique.

To justify the threshold for maxima, $D_1=n>aD_0$ with $D_0=1$.
Duplicating one vertex of a maximizer of size $m-1$ gives determinant
$2aD_{m-1}-a^2\det R>aD_{m-1}$ by induction. Its Schur complement
is positive as above. Hence any unrestricted maximizer must be a block
matrix by strict gain. Enumerating partitions at sizes $n,n-1$ suffices.

## 2. A one-column exhaustive search

Call a nonblock a border if deleting some vertex leaves a block matrix.
The maximum nonblock determinant above $T$ must be attained at a border.
Otherwise duplication increases it, and the result is still nonblock
because the unchanged deletion minor was nonblock.

Let $M$ be a block matrix of order $n-1$, with partition $r$, and take
the final column $z$ into $M$. Set $b_i=a+4r_i$, $L_0=\operatorname{lcm} b_i$,
$f_i=L_0/b_i$, $h=L_0-\sum_i r_i f_i>0$. For each block put
$s_i=\sum z_j$, $q_i=\sum z_j^2$. Inverting the blocks and the negative
rank-one term gives
$$
 \det G=\det M(n-Q),\qquad
 Q=z^TM^{-1}z=
 \frac{h\sum_i f_i(b_i q_i-4s_i^2)+a(\sum_i f_i s_i)^2}{a h L_0}.
$$
Above $T$, $Q<3$ forces $z_j^2\le nQ<3n$ by Cauchy. List every multiset
of entries $-1\bmod4$ in this range in each cell, ordered among equal
cells. Partial costs are bounded below by dropping the last square and
using the smallest remaining cell costs. Exclude precisely the pure
block cases, namely all $-1$ or one entire cell of threes and the rest
$-1$. A border with different choices of distinguished vertex may occur
more than once. Let $U$ be the largest determinant found. The exact
$D_n,D_{n-1},U$ are in `data/borders.txt` followed by both counts.

## 3. Excluding large entries above $C$

In size $n$ write $M_0$ for the common deletion determinant of a twin
pair in $J$. Then
$$
 (3-A)\det R=d/a-M_0\ge(d-T)/a,\qquad
 \det R\ge d/(n^2-9).
$$
Thus, for any valid lower bound $b$ in step 1,
$$
 g\le F(d,b)=d-b(d-T)/a-b^2d/(4(n^2-9)).
$$
The expression decreases with $b$ for $d>T$ and increases with $d$
for the lower bounds used here, which are at most $4+4(n-2)/(4n-9)$.
Indeed $b(k)\le16(n-2)/(4n-9)<b_*<6$ for $k\le n-2$, so the
slope in $d$ exceeds $1-6/8-36/(4\cdot112)>0$.
For the $|c_0|\ge7$ argument we may decrease eight to this last number.

The border scan directly checks that no border above $C$ has a large
entry. If there is any other such matrix, take a largest one among
those with large entries and duplicate at a large pair. Its parent
$J$ is nonblock, has larger determinant and therefore has only ordinary
entries. In particular $R$ has off-diagonal magnitudes at most three.
For the remaining case $c_0=-5$ put $S=(v+w)^TR^{-1}(v+w)$.
Every entry of $v+w$ is two modulo four. The maximum absolute row sum
of $R$ gives
$$
 S\ge4(n-2)/(4n-9),\qquad
 |c_0-L|=3-A+(4+S-\Delta)/2 .
$$
Use $b_*=4+4(n-2)/(4n-9)$ in step 1, noting $a>b_*/2$.
Since $d\le U$, both programs check $F(U,b_*)\le C$, a contradiction.

## 4. Reversing all necessary duplications

For a remaining nonblock outside the border list, pick a three-edge
whose endpoints have the greatest number $k$ of disagreements away
from the pair. Then $1\le k\le n-2$. The difference vector has $k$
entries of magnitude four. Restricting the variational formula
$u^TR^{-1}u=\max_y(2y^Tu-y^TRy)$ to their support gives
$b\ge16k/(n+3(k-1))$ by the row sum bound. Apply step 1. Its improving
parent $J$ is a nonblock with a twin pair. The strict increase always
terminates in the border list.

Starting from all borders above $C$, visit every twin class of size at
least two. Choose a pair $i,j$ within that class. Reverse the step by
toggling the adjacencies of $i$ to any $k$ other vertices excluding $j$.
Permutations of the remaining members of each twin class preserve $J$
and fix $i,j$, so one subset per vector of counts suffices. Discard a
branch if $F(d,b)\le C$. Python also uses the stronger inequality with
$d/a-M_0$ and $(2aM_0-d)/a^2$ for the two exact minor factors. Require
the child's largest edge disagreement to be at most $k$ and its
determinant to lie strictly between $C$ and $d$. Its unchanged principal
minor is positive definite so its positive determinant suffices.
These are necessary tests. No sign-factor test can discard a parent.
Every required child is reached by induction on the decreasing finite
list of determinant values. Duplicate removal in Python uses literal
permuted adjacency matrices. C uses an exact adjacency bijection after
hash lookup.

For $P=\operatorname{adj}J$ and changes $y$ at vertex $i$, $y_i=0$,
the determinant lemma gives the new determinant
$$
 ((d+e_i^TPy)^2-P_{ii}y^TPy)/d.
$$
On a twin class, $P$ is constant apart from $d/a$ times the identity.
Hence this is quadratic in the counts. C adds the exact marginal change
of each toggle. Python bounds the remaining polynomial by dropping
negative terms, keeping the current linear slopes where positive after
adding the positive quadratic bounds. More explicitly each future cross
term $2q_{ij}x_ix_j$ for $i<j$ is bounded by $2\max(q_{ij},0)x_i m_j$
and each square by $\max(q_{ii},0)x_i m_i$, with $0\le x_i\le m_i$.
The resulting linear terms are maximized separately on these intervals.

## 5. Testing the surviving square determinants

The programs agree on all 12,703 distinct nonblock determinant values,
including nonsquares. Each matrix requires its own local tests even
when two determinants coincide. The pure block list is checked separately.
Above $C$ the nonblock square roots in scaled units are as follows.

| Order | All square values | Values with a rational survivor |
|---:|---|---|
| 11 | 324 | none |
| 15 | none | none |
| 19 | 3424256, 3424512, 3440640 | 3424256, 3440640 |
| 23 | 700000000, 700312500, 702421875, 703125000 | 700312500, 703125000 |
| 27 | 202460912640, 202974875136, 203166351360 | none |

For each remaining Gram, $XG^{-1}X^T=I$ is necessary. For a sign row
$x$ this gives $x^T E x=-3d_0$ with $E=d_0(aG^{-1}-I)$ integral.
Equal columns of $E$ reduce this to an enumeration of cell sums.
A separating score uses two integral vectors $u,v$. If every possible
row has $(xu)(xv)$ in $[l,h]$, then $nl\le u^TGv\le nh$.
All surviving cases above the cut violate such an interval, including
the additional pure blocks. The C audit checks the inverse identity by
multiplication and enumerates all $2^{n-1}$ rows with the final sign
fixed, updating the quadratic form in Gray order. See
[the hand calculation](OBSTRUCTION.md) for the four shapes at 703125000.
These eliminations and the sign witnesses close orders 15 and 19.
