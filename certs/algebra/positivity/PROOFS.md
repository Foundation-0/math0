# Three pairs of rational certificates

Each pair proves that $p$ is globally nonnegative and lies outside the
polynomial SOS cone. We give the sparse functional $\ell$ and an identity
for $Np$ with $N=1+\sum x_i^2$. The last homogeneous coordinate is one.
The formulas below use $X=x^2$, $Y=y^2$, and $Z=z^2$ when $z$ is present.
All unlisted functional values vanish.

The [constructors](positivity/classics.py) return coefficient dictionaries.
Both verifiers expand the identities. The [unit tests](tests/test_algebra.py)
also recompute all $3(2^{10}-1)=3069$ nonempty principal minors by
cofactor expansion, independently of either elimination procedure.

## Motzkin

$$
p=X^2Y+XY^2-3XY+1.
$$

Take equal values under interchange of $X,Y$.

| Argument | $1$ | $X$ | $X^2$ | $XY$ | $X^3$ | $X^2Y$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $\ell$ | 4 | 6 | 13 | 5 | 69 | 5 |

The pairing is $5+5-15+4=-1$. Sign parity splits the cubic moment
matrix into a block on $(1,X,Y)$, a block on $(x,x^3,xY)$, its
interchanged copy, and the scalar $5$ on $xy$. The two block types are

$$
\begin{pmatrix}4&6&6\\6&13&5\\6&5&13\end{pmatrix},
\qquad
\begin{pmatrix}6&13&5\\13&69&5\\5&5&5\end{pmatrix}.
$$

Eliminating the first pivot in the left block leaves
$\left(\begin{smallmatrix}4&-4\\-4&4\end{smallmatrix}\right)$.
Eliminating the last pivot in the right block leaves
$(1,8)^\top(1,8)$. Both blocks have rank two, giving total rank seven.

For $a=X-1$, $b=Y-1$, subtracting the first three terms on the right
below leaves $XY(a^2+ab+b^2)$. Diagonalizing in $a\pm b$ gives

$$
Np=(XY-1)^2+(xb)^2+(ya)^2+
\frac14[xy(a-b)]^2+\frac34[xy(a+b)]^2.
$$

## Robinson

For this example use homogeneous squares $X,Y,Z$ and set $z=1$
after expansion. Sum over ordered distinct choices in the middle term.

$$
p=X^3+Y^3+Z^3-\sum_{U\ne V\in\{X,Y,Z\}}U^2 V+3XYZ.
$$

For each affine monomial of degree at most six, insert enough $z$ factors
to give degree six. Give cubes $U^3$ value 8, mixed terms $U^2V$ value 6
and $XYZ$ value 3. Then $\ell(p)=24-36+9=-3$. The cubic moment matrix
has three copies of the following block, typified by $(x^3,xY,xZ)$,
and the scalar 3 on $xyz$.

$$
\begin{pmatrix}8&6&6\\6&6&3\\6&3&6\end{pmatrix}.
$$

Its first pivot leaves $\frac32\left(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\right)$,
so the total rank is seven. With $H_X=X^2+YZ$ and cyclic permutations,
the norm identity is

$$
(X+Y+Z)p=\sum_{\mathrm{cyc}}[xy(X-Y)]^2+
\tfrac12\sum_{\mathrm{cyc}}(H_X-H_Y)^2.
$$

The six displayed squares have Gram rank five because the three
differences telescope.

## Choi–Lam

$$
p=XY+YZ+ZX+1-4xyz.
$$

Take value 1 at the constant, 2 at $xyz$ and each permutation of
$X$ or $XY$, and 8 at each permutation of $X^2$.
Then $\ell(p)=6+1-8=-1$.
Each of $(xy,z),(yz,x),(zx,y)$ gives a constant block with every
entry 2. On $(1,X,Y,Z)$, eliminating the unit pivot leaves
$6I_3-2\mathbf1\mathbf1^\top$, of rank two. The total rank is six.

For $(a,b,c,d)=(xY,xZ,x,yz)$ define
$F=\frac13(a-b)^2+\frac16(2a+2b-c-3d)^2+\frac56(c-d)^2$.
The ten-square identity is

$$
Np=(1-xyz)^2+\sum_{\mathrm{cyc}(x,y,z)} F.
$$

The cancellation at $(1,1,1)$ explains the zero sum of coefficients
in each linear combination inside $F$. All three examples have
$N>0$ everywhere on the affine chart. Their negative pairings rule out
$r=0$, so $r=1$ is minimal for these norm lifts.
