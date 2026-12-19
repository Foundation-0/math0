# Representability witnesses

The ground elements are numbered from zero. A string such as `046` denotes
the set $\{0,4,6\}$, encoded as $2^0+2^4+2^6=81$. The rows `fields.NAME`
use field order $\mathbb F_2,\mathbb F_3,\mathbb F_5,\mathbb F_7,\mathbb Q$.
A `matrix.NAME` row gives the number of rows, the number of columns and
then the signed integer entries in row-major order. Reduce these integers
in each indicated prime field. Columns retain their original labels.

| Example | Fields admitting a representation among these five |
|---|---|
| `U24` | $\mathbb F_3,\mathbb F_5,\mathbb F_7,\mathbb Q$ |
| `U25`, `U35` | $\mathbb F_5,\mathbb F_7,\mathbb Q$ |
| `F7`, `F7dual` | $\mathbb F_2$ |
| `F7m`, `F7mdual` | $\mathbb F_3,\mathbb F_5,\mathbb F_7,\mathbb Q$ |
| `Pappus` | $\mathbb F_7,\mathbb Q$ |
| `K3`, `figure8`, `K4`, `K5`, `K33`, `K33dual`, `R10` | All five |
| `nonPappus`, `Vamos`, `sum` | None |

The 57 positive entries require 18,360 subset-rank comparisons per
implementation, including the empty sets. Python inserts columns by
fraction-free elimination. C finds independent column sets by square
minors and propagates the largest independent size to supersets. Rejecting
one matrix only rules out that matrix. The negative entries use the
arguments below.

## Lines, duals and minors

In rank two the possible nonzero directions over $\mathbb F_p$ are
$(0,1)$ and $(1,t)$ for $t\in\mathbb F_p$. A simple rank-two matroid
therefore has at most $p+1$ elements. For $U_{2,n}$ take the coordinate
vectors followed by $(1,t)$ for $1\le t\le n-2$. These directions are
distinct exactly in the fields indicated above.

If $[I\mid D]$ represents $M$, the rows of $[-D^\top\mid I]$ form
a basis of its kernel. A complementary set of columns is invertible
in the second matrix exactly when the corresponding set in the first
is invertible. Indeed, the projection of the kernel to the complementary
coordinates is bijective exactly when the first set of columns has no
nontrivial dependency. Thus duality preserves representability in both
directions, in particular for $U_{3,5}=U_{2,5}^*$ and the Fano examples.

A deletion discards columns. Contracting $C$ maps the remaining columns
to the quotient by the span of $C$, giving rank $r(S\cup C)-r(C)$.
Consequently every represented matroid has all its minors represented
over the same field. Each `u24.NAME` row supplies decimal masks for
$C,D$ followed by all 16 ranks on the survivors in increasing label order.
These ranks equal those of $U_{2,4}$, which has four directions and hence
excludes a binary representation.

| Name | Contract mask | Delete mask |
|---|---:|---:|
| `U25` | 0 | 16 |
| `U35` | 1 | 0 |
| `F7m` | 8 | 66 |
| `F7mdual` | 3 | 32 |
| `Pappus` | 1 | 452 |
| `nonPappus` | 1 | 452 |
| `Vamos` | 5 | 136 |
| `sum` | 1024 | 8575 |

## A characteristic forced by seven points

Both $F_7$ and $F_7^-$ have the six dependent triples
`013 024 056 125 146 236`. Only $F_7$ also has `345`.
In either representation the points `0 1 2 6` form a projective
frame. After a change of coordinates the first three are the coordinate
directions. Point 6 has three nonzero coordinates because each triple
in the frame is independent. Rescaling makes its coordinates $(1,1,1)$.

The six required incidences now force points 3, 4 and 5. For example,
point 3 lies on both `01` and `26`, hence has direction $(1,1,0)$.
The other intersections are `02` with `16` and `12` with `06`.
The resulting column matrix is

$$
\begin{pmatrix}
1&0&0&1&1&0&1\\
0&1&0&1&0&1&1\\
0&0&1&0&1&1&1
\end{pmatrix}.
$$

Its minor on `345` equals $-2$. All other full minors are $0$ or
$\pm1$, as checked by enumeration. The bases therefore give $F_7$
exactly in characteristic two and $F_7^-$ in every other characteristic.
In `sum` the low seven bits give $F_7$ and the high seven give $F_7^-$.
Deleting masks 16256 and 127 recovers these incompatible restrictions,
so no field represents their direct sum.

## A projective identity for Pappus

Both examples start with the eight triples
`012 345 046 136 057 237 158 248`. The two initial lines carry
$A_0,A_1,A_2$ and $B_0,B_1,B_2$, respectively. Their intersection
is unmarked. Choose its direction as $(0,0,1)$ and that of $A_0,B_0$
as $(0,1,0),(1,0,0)$. The directions of $A_1,B_1$ fix the two
remaining scales independently, giving

$$
A_i=(0,1,x_i),\quad B_i=(1,0,y_i),\qquad
x=(0,1,a),\quad y=(0,1,b),\qquad a,b\notin\{0,1\}.
$$

Rank checks ensure the initial points are distinct and every required
pair of lines meets in a unique projective point. Intersecting $A_iB_j$
with $A_jB_i$ for $ij=01,02,12$ forces representatives

$$
P_6=(1,1,1),\qquad P_7=(a,b,ab),\qquad
P_8=(a-1,b-1,ab-1).
$$

These are nonzero for all allowed $a,b$. Over a commutative field
$P_8=P_7-P_6$, so the triple `678` is dependent. The non-Pappus
matroid requires it to be independent. Python derives the intersection
coordinates in $\mathbb Z[a,b]$. C checks the incidence and collinearity
determinants on a $4\times4$ integer grid. Each determinant has degree
at most three in each variable, so interpolation over $\mathbb Q$
proves the integral polynomial identities before any field reduction.

For Pappus itself, the finite search ranges over every pair
$(a,b)\in(\mathbb F_p\setminus\{0,1\})^2$. The 0, 1 and 9 possibilities
at $p=2,3,5$ yield no exact rank match. The choice $(2,3)$ gives the
correct ranks over both $\mathbb F_7$ and $\mathbb Q$. The search
statements apply to the prime fields specified here.

## Signed matrices and regularity

Order graph edges lexicographically. The figure-eight Tait graph has
edges `01 01 02 12`, and the parts of $K_{3,3}$ are `012` and `345`.
Give each edge a $+1$ at its smaller endpoint and a $-1$ at the other,
then omit the last vertex row. An oriented cycle supplies a dependency.
A forest is independent by removing leaves, choosing a leaf with a
retained row. This represents the rank given by vertices minus connected
components over every field. The four fundamental cycles of the spanning
tree `03 04 05 13 23` supply the rows for `K33dual`.

For $R_{10}$ start with the binary matrix $[I_5\mid I_5+A(C_5)]$.
The two rank constructions use the sizes of binary spans and of
restricted kernels, respectively. Sign the second diagonal negatively
to obtain $[I_5\mid A(C_5)-I_5]$. The table counts **all** nonempty
square submatrices of each displayed signing, including singular ones.

| Name | Total | Determinant −1 | Determinant 0 | Determinant +1 | Eulerian |
|---|---:|---:|---:|---:|---:|
| `K4` | 83 | 11 | 34 | 38 | 10 |
| `K5` | 1000 | 138 | 569 | 293 | 49 |
| `R10` | 3002 | 512 | 1920 | 570 | 100 |

For Camion's criterion an Eulerian square has even support size in each
row and column. The sum of its signed entries must be divisible by four.
Both implementations check this condition as well as the determinant
histogram. Every nonzero minor is a unit, so reduction to any field
preserves every subset rank. This proves regularity.

## The Vámos obstruction

Let $A,B,C,D$ be the pairs `01 23 45 67`. Write $AB$ for their union
and use the same convention for larger unions. Start from $U_{4,8}$
and lower the ranks of $AB,AC,AD,BC,BD$ from four to three. Every
one-element deletion from each of these sets has rank three and every
one-element extension has rank four. Thus they are circuit-hyperplanes,
leaving $\binom84-5=65$ bases.

For a linear representation let $U_S$ denote the span of $S$ and
$X=U_A\cap U_B$. Map $X$ into the direct sum of the quotients by
$U_C$ and $U_D$ via the two natural projections. The kernel lies in
$U_C\cap U_D$. The image in the first factor lies in the intersection
of the projected spans of $A,B$, of dimension

$$
r(AC)+r(BC)-r(C)-r(ABC).
$$

The second factor gives the analogous bound with $D$. Summing these
bounds and the kernel bound, then substituting
$\dim X=r(A)+r(B)-r(AB)$, gives Ingleton's inequality

$$
r(A)+r(B)+r(ABC)+r(ABD)+r(CD)
\le r(AB)+r(AC)+r(AD)+r(BC)+r(BD).
$$

The integer witness is $2+2+4+4+4=16>15=3+3+3+3+3$.
The dimension argument works in every characteristic.

### Relaxing one set

In a separate control, raise just the rank of $AB$ from 3 to 4.
The same inequality now has equality. The control has 66 bases and
a rational representation, given by the columns of

$$
\begin{pmatrix}
1&1&0&0&1&1&0&0\\
1&2&0&0&0&0&1&1\\
0&0&1&1&1&2&0&0\\
0&0&1&2&0&0&5&6
\end{pmatrix}.
$$

Each pair spans a projective line. The first two lines are skew and
the other two meet both. Every one of the 256 subset ranks is checked
against the modified rank function. The direct matrix check is essential
because equality in one Ingleton inequality alone gives no sufficiency
criterion.
