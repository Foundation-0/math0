# Even orders with two parity classes

The following finite bounds apply to **every** square sign matrix of each order.
All values in the table are divided by $2^{n-1}$.

| $n$ | Ehlich–Wojtas | Gram relaxation | After both Grams |
|---|---:|---:|---:|
| 22 | 205078125 | 199218750 | 198828124 |
| 34 | 9288674231451648 | 9222703533785088 | 9165528929140735 |
| 58 | 7038171654401132342095097565806592 | $\le 7005412531054474726467730480824319$ | 7005412531054474726467730480824319 |

The relaxation maximizes $\sqrt{\det G}$ over positive definite integral Gram
candidates of diagonal $n$ with the two parity classes below, rationally
congruent to the identity and with $2^{n-1}\mid\sqrt{\det G}$. Its first
two values are exact. The last column gives upper bounds. These are local
results of this calculation, with no claim to priority or optimality for sign matrices.

## Reduction and cut

Let $d=n-2$, $h=n/2$. Column weights modulo two split $X^TX$ into blocks
of sizes $p\ge q$ with $p+q=n$. Off-diagonal entries within a block are
$2\bmod 4$ and cross entries are $0\bmod 4$. Switching signs preserves
these constraints. Write
$$
B(m,z)=(n-z)^{m-1}(n+(m-1)z),\qquad B(m)=B(m,2),\qquad B(0)=1.
$$
A diagonal block $A$ of size $m\ge2$ has $\det A\le B(m,z)$ where
$z^2=\sum_{i\ne j}A_{ij}^2/[m(m-1)]$. Indeed its eigenvalues have the
first two power sums of $m-1$ copies of $a=n-z$ and one of
$b=n+(m-1)z$. Cauchy's inequality on the other $m-1$ eigenvalues bounds
the largest by $b$, and $a>0$ by positive definiteness. The quadratic
interpolating $\log$ at $a,a,b$ (value, derivative, value) majorizes it
on $(0,b]$ by the positive third derivative. Summing proves the claim.
$B(m,z)$ decreases on $[2,n)$ by differentiation. Thus Fischer's
inequality gives $\det G\le B(p)B(q)\le B(h)^2$.

We cover $\det G\ge L$ where
$$
L=\big((2n-2)d^{h-1}-64(h-3)d^{h-3}\big)^2 .
$$
This convenient cut includes the case of two equal blocks each having
two negative edges meeting at one vertex. Both verifiers directly evaluate
that case. Discard splits with $B(p)B(q)<L$. The surviving splits have
$p=h,\ldots,h+5$ and $q\ge6$. Write $U=B(p)B(q)/L-1$.
All comparisons in the reducer use integers and fractions.

## Large within-block entries

If a block contains two distinct unordered pairs of magnitude at least
six, or one of magnitude at least ten, use
$z^2\ge4+128/[m(m-1)]$. Rounding the resulting lower bound on $z$ down
to a multiple of $2^{-24}$ still gives $(1+U)B(m,z)<B(m)$ in every
surviving split.

Suppose exactly one unordered pair has magnitude six and all others
have magnitude two. The following extension bound handles its signs.
Take a principal core $C$ containing the pair, with $r\ge1$ remaining
vertices. Put $A_0=\det C$ and let $A_1$ be the largest determinant
after adjoining one vertex with diagonal $n$ and couplings in
$\{\pm2\}$. Set $c=A_1/A_0-d$. Then
$$
\det A\le A_0 d^{r-1}(d+rc)
$$
for the cores used here. To see this, let $H=W^TC^{-1}W$ for the
coupling matrix $W$. Each diagonal $H_{ii}=2-c+e_i$ has $e_i\ge0$
by the bordering formula. In the Schur complement $S$, the diagonal is
$d+c-e_i$ and $|S_{ij}|\ge c-(e_i+e_j)/2$ by
$|H_{ij}|\le(H_{ii}+H_{jj})/2$. Setting $E=\sum e_i$, we have
$$
\operatorname{tr}(S-dI)=rc-E,\qquad
\operatorname{tr}((S-dI)^2)\ge r^2 c^2-2rcE .
$$
The second estimate follows from $y^2\ge c^2-2ct$ if $|y|\ge c-t$
and $c,t\ge0$.

The small core calculations check $0\le c\le2$, so $0\le x=rc/d\le2$.
For $c=0$ the trace bound suffices. If the largest eigenvalue of $S$ is
at least $b=d+rc$, the arithmetic-geometric mean bound on the others
gives $\det S\le b d^{r-1}$, since their total plus the largest is at
most $b+(r-1)d$ and $b$ is at least the mean. For $r=1$ use the trace.
Otherwise majorize $\log y$ on $(0,b]$ by
$$
\log d +(y-d)/d-Q(y-d)^2,\qquad
Q=(x-\log(1+x))/(rc)^2 .
$$
The two trace estimates give
$\log\det S\le (r-1)\log d+\log b-E(1/d-2rcQ)$.
The last coefficient is positive since $\log(1+x)>x/2$ on $0<x\le2$
by concavity and $\log 3>1$.

Switch the six positive and its first endpoint's other incidences positive.
If a triangle containing the six is negative, take the three-vertex core
with one negative two. Otherwise both endpoints have positive incidences
throughout. Any remaining negative edge then gives a four-vertex core
with a negative two disjoint from the six. For both cores the extension
bound times $1+U$ is strictly below $B(m)$, checked by permutation expansions
through size five. The two-vertex core bounds the remaining all-positive
case and excludes any nonzero cross entry there by the factor $1-16/n^2$
proved below. The reducer retains the all-positive case whenever needed.

## Signed blocks of magnitude two

For $m$ vertices count negative triangles $T$ by sign product.
Let $t_{ij}$ count negative triangles containing the pair $ij$ and put
$V=\sum_{i<j}t_{ij}^2$. With $a=d$, $b=d+2m$, $R=d+m$, put
$$
w=96\sum_{j=0}^{2}\frac{(j+1)m^{2j}}{(3+2j)R^{3+2j}},
\qquad v=\frac{32}{(d+6m/5)^4},\qquad F=wT+vV .
$$
Then
$$
\log\frac{B(m)}{\det A}\ge F,\qquad
\det A\le\frac{B(m)}{1+F+F^2/2}.
$$

Here are details of the remainder estimate. For an eigenvalue $y$ the
difference between the quadratic majorant at $a,a,b$ and $\log y$ is
$$
(y-a)^2(b-y)\int_0^\infty
\frac{du}{(u+a)^2(u+b)(u+y)} .
$$
This follows by interpolating the rational integrand of
$\log y=\int_0^\infty((u+1)^{-1}-(u+y)^{-1})\,du$.
Use $1/(u+y)\ge 1/(u+b)+(b-y)/(u+b)^2$.
The first integral is at least $w/96$ by retaining the first three
terms of $(1-m^2/(u+R)^2)^{-2}/(u+R)^4$. The second is at least
$1/[4(d+6m/5)^4]$ by arithmetic-geometric mean on two factors $u+a$
and three $u+b$. Now
$$
\sum_y(y-a)^2(b-y)=96T,\qquad
\sum_y(y-a)^2(b-y)^2=128V .
$$
In the first identity only the cubic trace changes from the all-positive
block, with six ordered walks losing sixteen each per negative triangle.
For the second, $(A-aI)(bI-A)$ has diagonal zero and off-diagonal
$8\,\operatorname{sgn}(A_{ij})t_{ij}$. Take its squared Frobenius norm.

Choose a switching minimizing the number $e$ of negative edges. Its
negative degrees $d_i$ are at most $(m-1)/2$ by single-vertex switching.
Making all edges at a vertex positive leaves as many negative edges as
negative triangles at that vertex. Averaging gives $me\le3T$.
Counting triangles by the number of negative edges gives
$T=me-\sum d_i^2+4N_3$ with $N_3$ the all-negative triangle count.
Thus $T\le\lfloor U/w\rfloor$ bounds $e$ and permits discarding
degree sequences whose lower bound already exceeds that limit.

The reducer lists nonincreasing positive degrees of sum $2e$, with
isolates implicit, and chooses the neighbors in each successive upper
row. Vertices tied in degree and all earlier incidences are interchangeable,
so one can select an initial segment of each tied group. The integer
color starts at the degree and appends one incidence bit per step.
The symmetric difference of negative neighborhoods counts $t_{ij}$
for a positive pair. For a negative pair subtract its size from $m$
as the two endpoints also lie in that difference. The implementation
keeps possible isomorphic duplicates. Pairing both blocks uses the product
of their determinant bounds, omitting reversed pairs when $p=q$.

## Cross entries

The ratio $\rho=\det G/(\det A\det B)$ for diagonal blocks $A,B$ can
only increase on restricting to principal subsets in each class. Adding
a vertex multiplies it by a quotient of Schur complements. The numerator
minimizes a positive quadratic form with more free coordinates than the
denominator. A single cross entry $u$ gives $\rho\le1-u^2/n^2$,
excluding $|u|\ge8$ and handling the large-entry case above.

We can now assume all internal magnitudes equal two. If at least three
nonzero crosses remain, take their endpoints, at most three per class.
For that submatrix with cross part $C$ set $Z=A^{-1/2}CB^{-1/2}$.
Both diagonal blocks have largest eigenvalue at most $n+4$ by row sums,
so $\|Z\|_F^2\ge48/(n+4)^2$. For squared singular values $s_i<1$,
$\rho\le\prod(1-s_i)\le1/(1+\sum s_i)$.
Two disjoint crosses alone give a two-by-two matching on each side.
Here $\sum s_i\ge 32/(n^2-4)$ by direct inversion of the diagonal
blocks and $\prod s_i=256/(n^2-4)^2$. Both bounds exclude the cut.

For two crosses sharing an endpoint the one-by-two restriction gives
$\rho\le1-32/[n(n+2)]$ by the largest eigenvalue on the two-vertex side.
The reducer checks that this only needs consideration for all-positive
blocks, then tries both relative signs and both orientations. For a
single cross, switch an entire block to choose $+4$ and try every active
endpoint and one representative of the interchangeable isolated vertices
on each side.

## Certificates and the second Gram

Run both certificate verifiers first, then run `bounds.py` on the same
Gram file. Its 1,034 required records cover the cut by the inequalities
above. Each must appear exactly once. A sign witness has two Grams,
$G=X^TX$ and $H=XX^T$, satisfying $XG=HX$ and having equal determinant.
Row and column operations by signed permutations can put each Gram into
its representative independently. After the arithmetic sieve, each
surviving order and determinant has a unique representative in the cover.

| $n$ | Split | Negative edges | Scaled square root |
|---|---|---|---:|
| 22 | 14,8 | Two meeting in the first block | 199218750 |
| 22 | 11,11 | Two meeting in each | 198828125 |
| 34 | 17,17 | One in each | 9222703533785088 |
| 34 | 21,13 | One in the first | 9183121115185152 |
| 34 | 17,17 | Two meeting in each | 9165528929140736 |

All five have zero cross entries. For one negative edge per affected
block, the difference of its endpoint vectors is an eigenvector of
eigenvalue $n+2$. The corresponding eigenspace on the other side is
supported on at most four coordinates. Indeed in an affected block
of size $m$ with coordinate sum $s$, the ordinary coordinates equal
$s/2$ and the two endpoints sum to $s/2$. Hence $s=(m-1)s/2$ forces $s=0$ for $m>3$.
An unaffected block has no such eigenvalue. Yet applying $X$ to the
difference gives entries $0,\pm2$ with squared norm $2(n+2)$ and
support $(n+2)/2>4$.

For two meeting negative edges the columns of $G-dI$ span the vectors
constant on the center, two leaves, and ordinary vertices in that block.
The three-by-three sign pattern on these groups has nonzero determinant.
An unaffected block contributes its constant vectors. The same holds
for $H-dI$, so $X$ takes the center indicator and the leaf indicator
to class-constant vectors. Their pointwise product divided by two is
in $\{0,\pm1\}$, has support $(n+2)/2$ from the squared norm of the
leaf image, and must sum to $-2$ from their Gram pairing.
The final check enumerates these class weights and finds no solution.

Thus $\det G<L$ for sign matrices. Taking the integer square root of
$L-1$ and dividing down by $2^{n-1}$ gives the stated upper bounds.
