# Proofs and certificate conventions

## Three symmetric sequences

Write $E(t)=\prod_i(1+x_it)$, $D(t)=E(-t)$ and
$H(t)=\prod_i(1-x_it)^{-1}$. The coefficients of $E$ and $H$ are
$e_k$ and $h_k$. Choosing a term from each factor selects a subset in
$E$ and a multiset in $H$. Set $e_0=h_0=1$, $p_0=n$ and $p_k=\sum_i x_i^k$.
Both $e$ and $h$ vanish at negative indices. Also $e_k=0$ for $k>n$.

In formal series,
$$
D H=1,\qquad -tD'H=\sum_{k\ge1}p_k t^k=tH'D.
$$
Multiplication by $D$ or $H$ and comparison of coefficients gives
$$
k e_k=\sum_{i=1}^k (-1)^{i-1}e_{k-i}p_i,\qquad
k h_k=\sum_{i=1}^k h_{k-i}p_i,\qquad
\sum_{i=0}^k(-1)^i e_i h_{k-i}=\delta_{k0}.
$$

In [symmetric.py](symmetric.py), `direct` clears denominators, enumerates
subsets and multisets and sums powers. `formal` multiplies linear factors,
inverts the series and uses its logarithmic derivative. [tuples.jsonl](data/tuples.jsonl)
records the values in ascending degree order, including degree zero.

[bases.py](bases.py) also checks polynomial identities before evaluation.
For a fixed monomial with sorted positive exponents $\mu$, multiplication by
$e_i$ removes a unit from each of $i$ distinct positions in the target.
Multiplication by $p_i$ removes $i$ units from one position. Equal exponents
occupy labelled positions, so multiplicities survive sorting the remainder.
The direct $h_k$ coefficient is one. The direct $e_k$ coefficient is one
exactly on squarefree monomials and $p_k$ for $k>0$ is supported on pure powers.
These rules check series inversion, the logarithmic derivative and all three
convolutions. The orbit sizes in [identities.jsonl](data/identities.jsonl)
sum to the number of weak compositions of each degree into $n$ slots. This
covers every specialization in the stated degree and variable ranges.

## Matrices

For $P_A(t)=\det(tI-A)=\sum_{k=0}^n c_k t^{n-k}$, triangularization over a
splitting field gives $p_j=\operatorname{tr}(A^j)$ and
$c_k=(-1)^k e_k(\lambda)$. Thus
$k c_k=-\sum_{j=1}^k c_{k-j}p_j$ with $c_0=1$, including for defective matrices.

[matrices.py](matrices.py) expands the determinant row by row. A mask
records the used columns. Selecting column $j$ adds one inversion for each
earlier column larger than $j$. A separate construction multiplies full
matrices and applies the trace recurrence. Horner evaluation checks every
entry of $P_A(A)$, with no eigenvalue approximation. In
[matrices.jsonl](data/matrices.jsonl) characteristic coefficients descend
from the leading one and traces begin with $\operatorname{tr}(I)$.

## Newton and Maclaurin inequalities

For real $x_i$ set $S_i=e_i/\binom ni$. For $1\le k<n$ put $r=k+1$.
Differentiate $\prod_i(t+x_i)$ exactly $n-r$ times, then make it monic.
The resulting $g(t)=\sum_{i=0}^r\binom ri S_i t^{r-i}$ has only real
roots by Rolle's theorem, counting multiplicities. Write
$g(t)=\prod_{j=1}^r(t+y_j)$ and $u_j=\prod_{\ell\ne j}y_\ell$. Then
$\sum_j u_j=r S_k$ and
$\sum_{i<j}u_i u_j=\binom r2 S_{k+1}S_{k-1}$. Consequently
$$
 S_k^2-S_{k-1}S_{k+1}
 =\frac{\sum_{i<j}(u_i-u_j)^2}{r^2(r-1)}\ge0.
$$
This argument also covers zeros and mixed signs. If all $x_i>0$ then all
$y_j>0$, so equality implies all $y_j$ coincide. Comparing the first two
coefficients gives $S_1^2=S_2$. The same sum-of-squares formula for the
original polynomial, or direct expansion, gives
$n^2(n-1)(S_1^2-S_2)=\sum_{i<j}(x_i-x_j)^2$.
Thus equality at any index forces the input to be constant, which also
suffices for equality throughout.

Now $q_i=S_i/S_{i-1}$ is positive and nonincreasing. Hence
$S_k=\prod_{i=1}^k q_i\ge q_{k+1}^k$, or
$S_k^{k+1}\ge S_{k+1}^k$. Taking positive roots gives Maclaurin's chain
with the same equality criterion. The stored gaps use the cross-powers
directly, without radicals.

[cubics.jsonl](data/cubics.jsonl) includes all 72 ordered triples from
$\{-2,-1,0,1,2\}$ with both signs. The two Newton gaps use the squared
differences of $(a,b,c)$ and $(ab,ac,bc)$ respectively, divided by 18.
For $(-1,1,2)$ the Maclaurin power gap $S_2^3-S_3^2$ is negative.
A negative **Newton** gap rules out all-real roots. For example, the
mixed-sign coefficient triple $(e_1,e_2,e_3)=(-1,1,-1)$ gives
$t^3+t^2+t+1=(t+1)(t^2+1)$ and both gaps are $-2/9$.

## Integral bases and conditioning

Write $f_\lambda=\prod_j f_{\lambda_j}$ for $f=e,h,p$.
In degree $d$ use $\lambda_1\le n$ for these products and
$\ell(\mu)\le n$ for monomial symmetric polynomials $m_\mu$ and Schur
polynomials $s_\mu$. Conjugation pairs these index sets.

* Symmetry makes monomial orbit sums a $\mathbb Z$-basis.
  In lexicographic order the leading monomial of $e_\lambda$ has exponent
  partition $\lambda'$ and coefficient one. Successive elimination gives
  an integral basis and algebraic independence of $e_1,\ldots,e_n$.
* From $D H=1$, $h_j=(-1)^{j-1}e_j$ plus an integral polynomial in lower
  generators for $j\le n$. This triangular change has an integral inverse.
* In a semistandard tableau, entries in row $i$ are at least $i$.
  At weight $\mu$, the first $j$ letters therefore occupy at most the first
  $j$ rows. This gives the dominance zeros of the Kostka matrix, and weight
  $\lambda$ in shape $\lambda$ forces row $i$ to contain only $i$.
  The resulting unitriangular matrix proves the integral Schur basis.

Newton's recurrence expresses $p_j$ as $(-1)^{j-1}j e_j$ plus lower
generators. This gives a rational basis. For column vectors of basis
elements let $P=ME$. Ordering products by length makes $M$ triangular,
since lower terms split parts. Its absolute determinant is
$$
 I_{n,d}=\prod_{\lambda\vdash d,\ \lambda_1\le n}\prod_j \lambda_j.
$$
The inverse change has absolute determinant $1/I_{n,d}$. When $1\le d\le n$,
the distinct partitions $(j,1^{d-j})$ contribute the factor $d!$ to
$I_{n,d}$. In general the index can be larger, for example $I_{4,4}=96$.

Writing $m_i$ for the multiplicity of part $i$, put
$z_\lambda=\prod_i i^{m_i}m_i!$. Exponentiating the formal series for
$\log E(t)$ gives
$$
 e_k=\sum_{\lambda\vdash k} \frac{(-1)^{k-\ell(\lambda)}}{z_\lambda}p_\lambda.
$$
For $h_k$ all signs are positive. The number of permutations of cycle type
$\lambda$ is $k!/z_\lambda$, by dividing ordered lists by cycle rotations
and permutations of equal-length cycles. Thus all denominators divide $k!$.
The coefficient of $p_1^k$ forces that full denominator for $k\le n$.
For $k>n$, $e_k=0$.

Already $e_2=(p_1^2-p_2)/2$. On binary tuples every $p_j$, $j>0$, counts
the ones. In [parity.jsonl](data/parity.jsonl) the counts 0 and 2 are
congruent modulo two, yet $e_2$ is 0 and 1. Pad with zeros for every $n\ge2$.
The counts 1 and 3 give the odd variant for $n\ge3$. Every integral
polynomial in any finite list of power sums would preserve the congruence.
The evenness of $p_1^2-p_2$ on integer inputs alone says nothing about
integrality of the polynomial's coefficients in the new generators.

[bases.jsonl](data/bases.jsonl) lists rows in `parts` order and monomial
columns in `weights` order. It includes $M$ (`p_in_e`), $M^{-1}$ (`e_in_p`)
and the product of their maximum absolute row sums. For $1\le d\le n$,
$\|M^{-1}\|_\infty=1$ by the cycle counts and the row for $e_1^d$.
Replacing $e_i$ by $(-1)^{i-1}u_i$ makes $D=1-\sum u_i t^i$.
Then $-tD'/D$ has nonnegative coefficients in the $u_i$. At $u_i=1$
its degree-$j$ coefficient is $2^j-1$ through degree $n$, by expanding
$D=(1-2t)/(1-t)$ to this order. Hence the absolute row sum for $p_\lambda$
is $\prod_j(2^{\lambda_j}-1)\le2^d-1$, attained by $(d)$.
This proves $\kappa_\infty(M)=2^d-1$ in this range.

## Schur polynomials and tableaux

[schur.py](schur.py) uses three independent polynomial representations.

1. Expand the alternating determinant $\det(x_i^{\lambda_j+n-j})$ by
   permutations. Multiply the factors of $\Delta=\prod_{i<j}(x_i-x_j)$
   separately and check the empty-shape determinant. Divide in lexicographic
   order with a monic leading term and require zero remainder. For a tall
   shape, use enough variables first and set the excess to zero after division.
   Division before specialization also handles coincident values.
2. Compute $\det(h_{\lambda_i-i+j})$ and
   $\det(e_{\lambda'_i-i+j})$ by signed updates on subsets of columns.
   Encode exponent vectors in radix greater than the total degree. Discard
   terms above the final degree before multiplication, so no carries can occur.
3. Fill a diagram in reading order with letters $1,\ldots,n$, weakly
   increasing across rows and strictly increasing down columns. Count each
   weight vector. [schur.jsonl](data/schur.jsonl) stores its multiplicity
   $K_{\lambda\mu}$ at each partition weight. The verifier checks every
   permutation of the weight and every coefficient, then checks the sum against
   the hook-content product
   $\prod_{(i,j)\in\lambda}(n+j-i)/(\lambda_i-j+\lambda'_j-i+1)$.

**Determinants.** Pad to $n$ rows for the first determinant in step 2.
For distinct indeterminates and $r\ge1-n$, partial fractions of $H(t)$
and interpolation of the lower powers give
$$
 h_r=\sum_a x_a^{r+n-1}\Big/\prod_{b\ne a}(x_a-x_b).
$$
The Jacobi–Trudi matrix factors into $(x_a^{\lambda_i+n-i})_{i,a}$
times a matrix independent of $\lambda$. The empty shape has determinant
one, so the second determinant is $1/\Delta$. This proves the ratio
identity in the fraction field, hence as polynomials.

For the dual Nägelsbach–Kostka formula let $L=\ell(\lambda)$ and
$w=\lambda_1$. The lower triangular matrix $(h_{i-j})$ on indices
$0,\ldots,L+w-1$ has determinant one and inverse $((-1)^{i-j}e_{i-j})$.
Take the minor with rows $\lambda_i+L-i$ and columns $L-j$ for
$i,j=1,\ldots,L$. Reversing both orders leaves its sign unchanged.
Its complementary inverse minor has rows $L+i-1$ and columns
$L+j-1-\lambda'_j$ for $i,j=1,\ldots,w$. The complementary-minor sign
cancels the entry signs. Transposing gives the elementary determinant.
The empty determinant is one.

**Bijection.** In [paths.py](paths.py) take unit east and north steps
from $(-j,1)$ to $(\lambda_i-i,n)$. An east step at height $a$ contributes
$x_a$. Summing weights gives $h_{\lambda_i-i+j}$. In the determinant,
intersecting families cancel by swapping tails at the first shared vertex
in a fixed topological order, using the first two starting labels there.
Prefixes and weight are unchanged and the permutation sign flips. Disjoint
paths preserve the order of endpoints, so they have the identity matching.

Read the east-step heights of path $i$ into row $i$. At level $a$, path
$i+1$ ends its horizontal run strictly left of where path $i$ begins its
run precisely when the number of letters $\le a$ below is at most the
number $<a$ above. This is exactly strictness down columns. Row counts at
each height recover the paths. [paths.jsonl](data/paths.jsonl) checks
inverse reconstruction and compares weight counts with the independent
fillings and determinant, including the 86 cases with no families.

## Cauchy coefficients

For exponent partitions $a,b$ in the two alphabets, each coefficient of
$\prod_{i,j}(1-x_i y_j)^{-1}$ counts nonnegative integer matrices with those
row and column sums. In $\prod_{i,j}(1+x_i y_j)$ the entries are binary.
The verifier enumerates a labelled first row, sorts residual column sums
and recurses. Independently it sums $K_{\lambda a}K_{\lambda b}$ for the
ordinary product and $K_{\lambda a}K_{\lambda' b}$ over
$\lambda\subseteq(m^n)$ for the dual product. These are the coefficients
of the respective Schur sums. The comparison uses tableaux through size
25 for the full dual rectangle.

In [cauchy.jsonl](data/cauchy.jsonl) the row and column labels are `x` and `y`.
Expand each partition by permutations and zero padding to recover every
monomial. `terms` counts nonzero monomials and `mass` sums their coefficients.
At bidegree $(d,d)$ the expected masses are $\binom{nm+d-1}d$ and
$\binom{nm}d$. In the dual case all other bidegrees outside the tested
range vanish by the binary entry bound.

## Discriminant and rounding

For a monic polynomial $f$ of degree $n$, the Sylvester matrix consists
of $n-1$ shifted coefficient rows of $f$ and $n$ of $f'$. Its determinant
is $\prod_i f'(x_i)$, giving
$$
 \operatorname{disc}(f)=(-1)^{n(n-1)/2}\operatorname{Res}(f,f')
 =\prod_{i<j}(x_i-x_j)^2.
$$
The determinant vanishes exactly for repeated roots. [roots.py](roots.py)
uses exact elimination and checks vanishing derivatives up to each
multiplicity in [discriminants.jsonl](data/discriminants.jsonl).

For $W(x)=\prod_{j=1}^{20}(x-j)$, [wilkinson.jsonl](data/wilkinson.jsonl)
stores unsigned elementary coefficients. The coefficient of $x^{20-k}$
is $(-1)^k e_k$. The checker expands the product, verifies all Newton
identities and checks
$$
 e_{19}=20!\sum_{j=1}^{20}1/j=8\,752\,948\,036\,761\,600\,000,\qquad
 e_{20}=20!=2\,432\,902\,008\,176\,640\,000.
$$
The binary64 spacings at these magnitudes are 1,024 and 512 respectively.
Both integers are multiples of their spacing. The first direct conversion
errors occur at $k=13,\ldots,17$ and are $16,-112,-160,-384,-512$.
For the recurrence experiment round the exact power sums to binary64,
multiply by earlier computed $e_{k-j}$, add signed terms in increasing
$j$ and divide by $k$. Convert each resulting float to its exact dyadic
rational before subtracting the integer reference.

## Which roots leave the real line?

For each $\sigma=\pm1$ solve $W(z)+\sigma 2^{-23}z^{19}=0$. The
[historical perturbation](https://www.cs.utexas.edu/`cline/CS323E/ForsythePaper.pdf#page=15)
uses $\sigma=-1$. Set $R=W/z^{19}$ and $\alpha=-\sigma 2^{-23}$.
[perturbations.jsonl](data/perturbations.jsonl) gives ten disjoint open
sign-change intervals and five disjoint disks in the upper half-plane.
The conjugate disks complete the degree count.

For a stored center $(a,b)$ write $S=10^6$, $z=(a+bi+10w)/S$ and
$B(w)=S^{20}(2^{23}W(z)+\sigma z^{19})$. The coefficients $B_j$ are
Gaussian integers. The checker verifies the affine substitution against
the factored product at 21 integers, sufficient for degree 20. With
$N(u+iv)=|u|+|v|$, each disk satisfies
$$
 \sum_{j\ne1}N(B_j)<\max(|\Re B_1|,|\Im B_1|),\qquad
 \sum_j N(B_j)<S(a-10)^{19}.
$$
The first inequality gives one root in $|w|<1$ by Rouché's theorem
applied to the linear term. The second gives
$|R(z)-\alpha|<|\alpha|$ on the closed disk and fixes the sign of $\Re R$.
The data record the positive margins of both inequalities.

To label the branches, vary the real level from zero to $\alpha$.
The monic degree-20 polynomial $F=xW'-19W$ is negative at zero and
alternates signs at $1,\ldots,20$. Thus it has one negative root and one
root in each interior gap, all simple. Since $R'=F/x^{20}$, nonreal
branches cannot collide. For $u>0$, $|R(-u)|=u\prod_j(1+j/u)\ge u+210$,
so the negative critical point is irrelevant. Each positive interior gap
of matching sign has one extremum. Increasing the level magnitude merges
the branches from its two endpoints at that extremum and sends them into
a conjugate pair if the final level exceeds its magnitude.

In the upper half-plane the continuous angle
$\theta=\arg z+\sum_{j=1}^{20}\arg(1-j/z)$ uses arguments in $(0,\pi)$.
On a nonreal branch $R(z)$ is real of fixed sign, so $\theta=m\pi$ with
constant integer $m$. At a collision in $(j,j+1)$ the limit is $(20-j)\pi$.
At a disk center the checker counts imaginary sign changes of partial
products. Each factor adds less than $\pi$, so this counts
$\lfloor\theta/\pi\rfloor$. The disk's fixed half-plane then selects the
adjacent integer with $(-1)^m=\operatorname{sign}(\alpha)$.
For $\sigma=-1$ the gaps start at $10,12,14,16,18$. In particular the
upper roots from $(14,15)$ and $(16,17)$ lie within $10^{-5}$ of
$13.992358+2.518830i$ and $16.730737+2.812625i$ respectively.

## Native arithmetic

[native.jsonl](data/native.jsonl) lists eight inputs, signed $e_0,\ldots,e_{12}$,
$h_0,\ldots,h_{12}$ and $p_1,\ldots,p_{12}$ reduced modulo $2^{32}$ for
the last two sequences, seven integer gaps and two discriminants.
Independent C data preparation uses subset masks, ascending complete
updates and direct powers. All modular reductions use unsigned arithmetic
or the low 32 bits of vector products.

With $|x_i|\le6$, $|e_k|\le\binom8k6^k\le2\,239\,488$ for $k\le8$,
$|h_k|\le\binom{19}7 6^{12}$ and $|p_k|\le8\cdot6^{12}$ through degree 12.
The reference cross-products are bounded after scaling by
$2\cdot70^2\cdot 2\,239\,488^2\cdot16<2^{63}$.
The kernel multiplies the normalized Newton gap by
$\binom8k^2 k(8-k)$. Its coefficient factors are at most 25.
Every scaled operand and every unsquared Vandermonde, bounded by $12^6$,
fits signed 32 bits. Signed widening products and differences fit in 64 bits.

For three or four roots the moment matrix with entries $\sum_j x_j^{a+b}$
for zero-based indices is $VV^\mathsf{T}$ for a Vandermonde matrix $V$.
The absolute sum in its determinant expansion is at most
$4!\cdot4^4\cdot6^{12}<2^{63}$. This supplies a reference independent of
the pairwise-difference kernels. Corruptions of $p,h,e$ have predicted
linear responses in the two convolution residuals. Repeated roots must
zero the corresponding discriminants. Both checks run on every available
kernel.
