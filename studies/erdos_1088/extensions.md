# Which points can be added to the weight-five layer?

Write $H=\mathbf 1^\perp\subset\mathbb R^D$ and take the complete centred layer

$$
X=\left\{v_A=\mathbf 1_A-\frac5D\mathbf 1 \ :\ A\subseteq [D],\ |A|=5\right\}.
$$

**Theorem.** Suppose $D\ge122$ and $x\in H\setminus X$. Then $X\cup\{x\}$ contains no four points with six distinct distances if and only if

$$
x=t\left(e_i-\frac1D\mathbf 1\right)
$$

for some $i\in[D]$ and $t\in\mathbb R$.

Use half the squared distance as the edge label. Within $X$ the label is $5-|A\cap B|$, so the five labels in $I=\{1,2,3,4,5\}$ already preclude a rainbow quadruple. A point on one of the indicated lines sees only two possible labels into $X$, depending on whether $i\in A$. This proves sufficiency.

The converse turns on how much freedom we have to change the three edges of a triangle in $X$ while keeping all three labels to $x$ fixed.

## Equal coordinates

Assume the enlarged set has no rainbow quadruple. Let $m$ be the largest multiplicity of a coordinate value of $x$. Then $m\ge15$. Indeed, choose three five-sets with one common element, $2,1,0$ elements belonging to exactly the respective pairs, and the remaining elements private to their sets. Their labels are $2,3,4$ and each set has at least one private element. Leave one private element in each set unassigned. The label from $x$ to $v_A$ is a constant minus $\sum_{i\in A}x_i$. If $m\le14$, at each successive choice at most $5\cdot14$ coordinates give one of the three triangle labels or a previously chosen label to $x$. At most ten coordinates have already been used. This leaves a choice each time and gives a rainbow quadruple.

Subtract a most frequent coordinate value from every entry of $x$ to obtain $u$. Write $U=\sum_i u_i$, $S=\sum_i u_i^2$ and $k=D-m$. Thus $u$ has $k$ nonzero entries and $x=u-(U/D)\mathbf 1$. Projection onto $H$ gives

$$
\frac12\|x-v_A\|^2=h-\sum_{i\in A}u_i,\qquad
h=\frac12\left(5+S-\frac{(5-U)^2}{D}\right).
$$

If $k\le1$ we have the stated form. Suppose $k\ge2$.

## Completing the triangles

Call the nonzero positions chosen for a five-set its pattern. Number any two nonzero positions $1,2$. Take any three distinct patterns from $\varnothing,\{1\},\{2\},\{1,2\}$. We will also need the triple $\varnothing,\{1\},\{1,2,3\}$ when a third position is available.

For each such triple we can realise all seven triples of distinct labels in $I$ satisfying the triangle inequality. Here the inequality concerns half the Hamming distance between the indicators. In the table, $0$ means the empty pattern and a string of positive digits lists a pattern's members. For patterns $A,B,C$ in column order, an entry $abc$ gives the labels on the completed pairs $BC,AC,AB$, respectively.

| Labels | 0, 1, 2 | 0, 1, 12 | 0, 2, 12 | 1, 2, 12 | 0, 1, 123 |
| --- | --- | --- | --- | --- | --- |
| 123 | 312 | 132 | 132 | 123 | 231 |
| 134 | 413 | 143 | 143 | 134 | 341 |
| 145 | 514 | 154 | 154 | 145 | 451 |
| 234 | 234 | 234 | 234 | 234 | 243 |
| 235 | 523 | 253 | 253 | 235 | 253 |
| 245 | 245 | 245 | 245 | 245 | 254 |
| 345 | 345 | 345 | 345 | 345 | 345 |

To check an entry, let $p,q,r$ be $5-|A|,5-|B|,5-|C|$, and put

$$
i=5-a-|B\cap C|,\qquad j=5-b-|A\cap C|,\qquad l=5-c-|A\cap B|.
$$

Each entry satisfies

$$
w=\max(0,i+j-r,i+l-q,j+l-p)\le\min(i,j,l).
$$

Use $w$ zero positions common to all three sets, then $i-w,j-w,l-w$ additional zero positions exclusive to the respective pairs, and complete each set privately. The inequality makes all counts nonnegative and fifteen zero positions suffice.

Consequently, if the three labels to $x$ are distinct, at least two belong to $I$. Otherwise we could choose a row avoiding them. If exactly two belong to $I$, they must form one of

$$
\{3,5\},\quad\{3,4\},\quad\{2,4\},
$$

the complements of $124,125,135$. These three pairs form a path.

## Integrality

If two nonzero entries $a,b$ have different absolute values, the four labels $h,h-a,h-b,h-a-b$ are distinct. All four lie in $I$, because any three are covered by the table, and having exactly three in $I$ would require all three pairs among them to lie on the path above. Applying this to every pair of unequal magnitudes shows that $h$ and all entries are integers, with $h\le5$.

Suppose instead that all nonzero entries have magnitude $a>0$. Any two give three distinct labels in arithmetic progression with step $a$, two of which belong to $I$. Hence $2a$ is integral. If $a$ is a strict half-integer, the endpoints must lie in $I$ and the midpoint is a strict half-integer. The endpoints therefore form one of the three pairs above. Their difference $2a$ is odd, forcing $a=1/2$. Two equal entries make $h$ an endpoint and two opposite entries make it the midpoint. With $k\ge3$ this rules out mixed signs. With all signs equal, writing $b$ for the common signed entry, the last column of the table applies to $h,h-b,h-3b$, of which the last two are strict half-integers. This is impossible. With $k=2$, $2h$ is integral while $5+2a^2$ is a strict half-integer and $(5-U)^2/D\le36/D<1/2$, also impossible.

Thus $a$ and $h$ are integers. If $h>5$, opposite signs are impossible since both $h$ and $h+a$ would lie outside $I$. The entries must be positive because negative entries give three labels above five. Now $h-a,h-2a$ form one of the three pairs above, so $a\le2$ and $h\le7$.

## Recovering a point of the layer

In every case some label to $x$ belongs to $I$. Hence $\|x\|^2\le(\sqrt{10}+\sqrt5)^2<30$. Every coordinate has at least $D-m$ unequal partners. Their differences are nonzero integers, so

$$
\|x\|^2=\frac1D\sum_{i<j}(u_i-u_j)^2\ge\frac{D-m}{2}.
$$

It follows that $k\le59$. By Cauchy–Schwarz, $\|x\|^2=S-U^2/D\ge(1-k/D)S$, giving $S<60$. Also $|U|\le S$ by integrality.

If $h\le5$, then $122(S-5)\le(5+S)^2$ whenever $S\ge6$. This fails throughout $[6,59]$ by convexity of the right side minus the left and negativity at both endpoints. Hence $S\le5$. If $h>5$, we have $1\le U\le S$ and $h\le7$. For $10\le S\le59$ this gives $122(S-9)\le(5-U)^2\le(S-5)^2$, again impossible by the same endpoint check. Thus in this case $S\le9$.

In either case $(5-U)^2/D$ is an integer strictly below one, so $U=5$. If $S\le5$, equality in $U\le S$ forces each nonzero entry to be one. In the remaining case the nonzero entries are equal positive integers summing to five and $k\ge2$, again forcing five ones. This puts $x$ in $X$, a contradiction.

The conclusion constrains every point of any larger rainbow-free set containing $X$. Compatibility among points on the lines is a further condition.
