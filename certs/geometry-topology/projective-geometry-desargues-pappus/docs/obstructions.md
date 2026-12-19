# Exact obstructions

The nine records in `data/obstructions.jsonl` give explicit coordinates,
incidence lists and arithmetic witnesses. The verifier reconstructs the
geometry from those records.

## A noncommuting pair violates Pappus

Use columns over a division ring, scaled on the right. A row acts on the
left and can be scaled on the left. In the Hamilton algebra over the
rationals, every nonzero element has inverse $\bar q/(q\bar q)$ since
$q\bar q$ is the sum of four rational squares. The verifier uses column
elimination for joins. Conjugate transpose interchanges joins and meets
since $\overline{xy}=\bar y\bar x$. For either kind of vector it scales
the first nonzero coordinate to one.

Let $a,b$ be any noncommuting pair. On $y=0$ and $x=0$ take

$$
\begin{aligned}
 A  &= (1,0,0), & B  &= (1,0,1), & C  &= (a,0,1), \\
 A' &= (0,1,0), & B' &= (0,1,1), & C' &= (0,b,1).
\end{aligned}
$$

The first and last cross intersections are $X=(1,1,1)$ and $Z=(a,b,1)$.
The middle intersection $Y=BC'\cap B'C$ obeys
$x+b^{-1}y=z$ and $a^{-1}x+y=z$. If $z=0$, these imply $abx=x$,
impossible since $ab\ne 1$ and $x$ cannot vanish. Set $z=1$. If $Y$
lay on $XZ$, its coordinates would be $x=1+(a-1)t$, $y=1+(b-1)t$.
Substitution gives

$$
(ba-1)t=-1=(ab-1)t.
$$

Right cancellation forces $ba=ab$. Thus Pappus for all such configurations
forces commutativity.

The witness takes $a=i$, $b=j$, with $ij=k$ and $ji=-k$. Its middle
intersection is $(1+i+j-k,1+i+j+k,2)$. On the normalized point
$Z=(1,k,-i)$, the normalized row through $X,Y$ evaluates to **$1-j$**.

For Desargues take the coordinate basis $e_1,e_2,e_3$, the center
$O=(1,1,1)$ and the second triangle $e_1+Oi,e_2+Oj,e_3+Ok$.
The opposite side intersections are $(0,-j,k),(i,0,-k),(-i,j,0)$.
The row $(i,j,k)$ annihilates each of them. The checker reconstructs
the three rays, both triangles and all three meets, including tests for
coincidence and degeneracy.

The argument works over any division ring. When the center is distinct
from the vertices and corresponding vertices are distinct, scale the
second triangle on the right to write $A'=A+Oa$ and cyclic variants.
Then $B'b^{-1}-C'c^{-1}=Bb^{-1}-Cc^{-1}$ represents the meet of the
two corresponding sides. The three cyclic differences sum to zero.
No factors have been commuted.

## The characteristic-two obstruction

Any complete quadrangle over a field is projectively equivalent to
$e_1,e_2,e_3,(1,1,1)$. Express the fourth point in the basis formed
by the first three. Every coefficient is nonzero because no three
vertices are collinear. Absorb these coefficients into the basis
vectors. In this frame the diagonal points are

$$
(1,1,0),\qquad (0,1,1),\qquad (1,0,1).
$$

Their determinant is 2. Incidence survives both coordinate changes
and point rescaling, so the three are collinear exactly in characteristic
two.

The generator completes affine planes with a line at infinity. The
verifier checks the field laws, partitions all nonzero triples into
scalar orbits and computes every incidence by a dot product. In order
four the generator uses powers of a primitive cube root. The verifier
uses binary polynomials modulo $T^2+T+1$. For the incidence matrix $A$
with lines as rows, integer intersection counts check both
$AA^\top=A^\top A=qI+J$, with $J$ the all-ones matrix. Unique joins
and meets from these counts give the following exhaustive enumeration.

| Order | Points and lines each | Complete quadrangles | Collinear diagonals |
| ---: | ---: | ---: | ---: |
| 2 | 7 | 7 | 7 |
| 3 | 13 | 234 | 0 |
| 4 | 21 | 2,520 | 2,520 |
| 5 | 31 | 15,500 | 0 |
| 7 | 57 | 234,612 | 0 |

The expected count is $|\mathrm{PGL}_3(q)|/24$. Each ordered quadrangle
determines a unique projective frame and each unordered one has 24
orderings.

## Orders 6 and 14

The [Bruck–Ryser theorem for planes](https://doi.org/10.4153/CJM-1949-009-2)
excludes these orders. Here is a rational quadratic form argument with
the required matrix certificates for both cases.

Suppose an incidence matrix $A$ exists at order $n$ and put $v=n^2+n+1$.
It has row and column sums $n+1$ and $A^\top A=nI_v+J$. On the
sum-zero subspace $W$ of $\mathbb Q^v$, the invertible map $A$ preserves
$W$ and multiplies the squared norm by $n$. Write $\simeq$ for rational
isometry. Then $W\simeq nW$ and the unit form of dimension $v$ splits
orthogonally as $W\oplus\langle v\rangle$ along the all-ones vector.

Since $n\equiv 1,2\pmod 4$, the dimension $v+1$ is divisible by four.
For each excluded order the verifier checks an integer $4\times4$ matrix
$M$ with $M^\top M=nI_4$. Repeating this block gives

$$
W\oplus\langle v,1\rangle
\simeq I_{v+1}
\simeq n I_{v+1}
\simeq W\oplus\langle nv,n\rangle .
$$

Cancel the common positive definite summand one orthogonal basis vector
at a time. If its image $u$ differs from the target vector $w$, reflection
in the hyperplane perpendicular to $u-w$ takes $u$ to $w$ and has rational
coefficients. Restrict to the orthogonal complements and continue.

Thus $n=x^2+vy^2$ for rational $x,y$. Since $v+n=(n+1)^2$,

$$
n=\frac{x^2+((n+1)y)^2}{1+y^2}.
$$

For $n=6,14$ respectively the certificates give $p=3,7$ with
$p\equiv3\pmod4$ and $v_p(n)=1$. The verifier enumerates all residue
pairs modulo $p$. Only $(0,0)$ gives a zero sum of squares. Hence every
nonzero integer sum of two squares has even $p$-valuation by removing
common factors of $p$. Clearing denominators gives the same conclusion
for rational arguments and for the quotient above. This contradicts
$v_p(n)=1$. The verifier also exhausts the integer squares up to $n$.
The contradiction excludes **every** projective plane of those orders.
