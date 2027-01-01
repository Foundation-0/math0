# Restoring the zero translations

Let $q$ be a prime power and $1\le r\le q/2$. On $n=q^2+r$ letters we obtain

$$
M(n,n-1)\ge (q-1)(q^2-1)+r.
$$

Here $M(n,d)$ is the maximum number of permutations of $n$ letters with pairwise Hamming distance at least $d$. Two different rows in our construction agree in at most one column.

## The plane and the extra columns

Use the plane over the field of order $q$, together with $r$ extra letters. For each nonzero scalar $a$ and vector $b=(B,C)$ start with the bijection

$$
f_{a,b}(x,y)=(ax+B,\ a(y-a)+C+a).
$$

First take $b\ne0$. Choose $2r$ distinct field elements $s_j,t_j$, indexed by the extra letters. On the line of slope $s_j$ through $(0,a)$, choose the point $P_j$ whose image $Q_j$ lies on the line of slope $t_j$ through the same center. Its first coordinate $u$ solves

$$
a(t_j-s_j)u=C-t_j B.
$$

The coefficient is nonzero. If two choices coincided, both their common input and common output would have to be the center, forcing $b=0$. Replace the entry at each $P_j$ by letter $j$ and put $Q_j$ in column $j$. The chosen points are distinct, so the resulting row is a permutation.

## Recovering another r rows

At offset zero all chosen points coincide. Keep the entire plane permutation for each of $r$ distinct nonzero scalars instead. Number these scalars from $i=0$ to $r-1$. In row $i$, put the extra letter $(i+j)\bmod r$ in extra column $j$. Every such column has distinct images across the restored rows.

For example, at length 85 the eight scalar blocks each give 80 rows with nonzero offsets. Four more rows keep the plane intact and rotate the last four letters. The total is 644.

## Bounding agreements

With different scalars, equality of two original images determines both coordinates uniquely, since the difference of scalars is invertible. No additional agreement can come from moving a letter. For a fixed $j$ the input lines have different intercepts, as do the output lines. Hence two modified rows cannot put the same extra letter in one old column or the same old letter in one extra column.

With the same scalar and different offsets the original rows disagree everywhere. Let $(U,V)$ be the difference of offsets. If both rows insert $j$ at the same point, their images there differ by $(U,V)$ on the output line, giving $V=t_jU$. If they agree in extra column $j$, the input points differ by $-(U,V)/a$ on the input line, giving $V=s_jU$.

Since $(U,V)\ne0$, at most one of the $2r$ slope equations can hold. Each equation concerns a single possible agreement. This proves the claim for two modified rows.

A restored row and a modified row can agree only at an unchanged plane entry. Two restored rows have different scalars and disjoint cyclic shifts. The original affine comparison therefore suffices in both cases. Positive distance also proves that all counted rows are distinct.

## Coordinates in the files

Use residues for orders 19 and 23. At order 9, the label $3u+v$ denotes $uX+v$ modulo $X^2+1$ over the ternary field. At order 16 the bits give coefficients in increasing degree modulo $X^4+X+1$ over the binary field.

The plane point $(x,y)$ has label $qx+y$. Extra letter $j$ has label $q^2+j$. The labels of the two slopes are $j$ and $r+j$. Enumerate scalars from 1 to $q-1$ and nonzero offsets by increasing plane label. After each of the first $r$ blocks insert the restored row with shift $a-1$, using the integer label of $a$.
