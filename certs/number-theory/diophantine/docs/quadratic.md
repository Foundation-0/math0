# Units and approximation constants

For an irrational $\alpha$ use the normalizations

$$
K(\alpha)=\liminf_{q\to\infty}q\min_{p\in\mathbb Z}|q\alpha-p|,
\qquad L(\alpha)=1/K(\alpha).
$$

Take $L=+\infty$ when $K=0$. Integer translation preserves the
constants, so we may work with positive irrationals.
The two conventions reverse the direction of gaps. The discrete Markov
part $L<3$ corresponds to $K>1/3$. There is also an explicit gap
**below** $1/3$ in the $K$ convention. The digit argument below proves it directly.

## Legendre's criterion

For a positive reduced fraction $p/q$, let $u/v$ be its penultimate
convergent, using $1/0$ before an integer. Appending a complete quotient
$t>1$ gives $(tp+u)/(tq+v)$. The determinant has magnitude one, so the
image runs between $p/q$ and $(p+u)/(q+v)$, an interval of length
$1/[q(q+v)]$. The other finite expansion, ending in digit one, uses
$(p-u)/(q-v)$ and gives the interval on the other side. Both lengths
are at least $1/(2q^2)$. Thus every irrational within that distance
has $p/q$ as a convergent. The converse fails, for example at
$125/16$ for $\sqrt{61}$.

Python checks the two intervals by the Euclidean algorithm on $p/q$.
C expands $\alpha$ until the denominator exceeds $q$, allowing both
initial convergents to have denominator one. For $\alpha=(r+\sqrt D)/s$,
put $U=2q(sp-rq)$ and $V=2q^2$. The two reported comparisons are

$$
|U-V\sqrt D|<s,\qquad
\operatorname{sgn}\big(|U\sqrt D-VD|-s^2\big).
$$

The first tests Legendre's hypothesis. The second compares
$q^2|\alpha-p/q|$ with $s/(2\sqrt D)$, the limiting constant for
the golden and silver records. Signs are resolved before squaring.

The constant $1/2$ in Legendre's test is sharp. For $n\ge1$ take
$D=n(n+1)$. The first digit is $n$ and the next is two, since
$1/(\sqrt D-n)=1+\sqrt{1+1/n}$ lies strictly between two and three.
Only the first convergent has denominator one. Thus $(n+1)/1$ is
a nonconvergent whose error approaches $1/2$ from above,

$$
n+1-\sqrt D=\frac12+\frac{1}{4(n+1/2+\sqrt D)}.
$$

The two records with $D=992$ use $n=31$. Here $4D=3968$ lies just
below $63^2=3969$ and the tests for $31/1$ and $32/1$ give opposite
answers.

## The first units of either sign

Write $\alpha_i=(r_i+\sqrt D)/s_i$ for complete quotients, starting
at $(r_0,s_0)=(0,1)$. The updates are

$$
a_i=\left\lfloor\frac{r_i+\lfloor\sqrt D\rfloor}{s_i}\right\rfloor,\quad
r_{i+1}=a_i s_i-r_i,\quad s_{i+1}=(D-r_{i+1}^2)/s_i.
$$

The conjugates of $\alpha_i$ lie in $(-1,0)$ from $i=1$ onwards,
first by direct substitution and then by the reciprocal recurrence.
Thus $s_i=1$ forces $r_i=a_0$. This is precisely the last state
before the return to $\alpha_1$, with digit $2a_0$. Conversely any
return to $\alpha_1$ has previous quotient $a_i+\sqrt D-a_0$
and hence $s_i=1$.

For convergents $p_i/q_i$ indexed from zero, expand
$\sqrt D=(p_i\alpha_{i+1}+p_{i-1})/(q_i\alpha_{i+1}+q_{i-1})$.
Separating the rational and irrational parts gives

$$
p_i^2-Dq_i^2=s_{i+1}(p_i q_{i-1}-q_i p_{i-1})=(-1)^{i+1}s_{i+1}.
$$

Every positive solution of norm $\pm1$ has $x\ge y$ and error
$1/[y^2(x/y+\sqrt D)]<1/(2y^2)$. Legendre therefore exhausts the
possible solutions by convergents. If the first return has period $h$,
the first unit occurs at index $h-1$. Even $h$ excludes negative
norm entirely. Odd $h$ gives negative norm first, then positive norm
at $2h-1$. The verifier checks the first return, the correct indices
and each norm. C uses multiple limbs for the squared coordinates.

| $D$ | $h$ | First negative $x$ | First positive $x$ |
|---:|---:|---:|---:|
| 2 | 1 | 1 | 3 |
| 3 | 2 | none | 2 |
| 5 | 1 | 2 | 9 |
| 6 | 2 | none | 5 |
| 7 | 4 | none | 8 |
| 13 | 5 | 18 | 649 |
| 61 | 11 | 29718 | 1766319049 |
| 109 | 15 | 8890182 | 158070671986249 |
| 181 | 21 | 1111225770 | 2469645423824185801 |
| 313 | 17 | 126862368 | 32188120829134849 |
| 421 | 37 | 44042445696821418 | 3879474045914926879468217167061449 |
| 661 | 39 | 2865454435422583218 | 16421658242965910275055840472270471049 |

## Why the limiting constants are sharp

The same determinant identity for a general continued fraction gives
the reciprocal of the normalized convergent error as

$$
\lambda_i=\alpha_{i+1}+q_{i-1}/q_i
=[a_{i+1},a_{i+2},\ldots]+[0,a_i,\ldots,a_1].
$$

If digits at least three occur infinitely often then
$\limsup\lambda_i\ge3$. If the eventual digits are bounded by two
with infinitely many twos, each tail at a sufficiently late two is
at least $1/3$, giving $\limsup\lambda_i\ge 8/3$. Otherwise the digits
are eventually one and the limit is $\sqrt5$. For eventual constant
digit $k$, the backward tail iterates the decreasing map $z\mapsto1/(k+z)$.
Its rational values alternate strictly about the irrational fixed point
and converge by continued fraction convergence. Thus infinitely many
approximations beat $1/\sqrt5$ strictly even in the equality case.
Legendre bounds the reciprocal contribution from all reduced
nonconvergents by two, and taking multiples only worsens normalized
errors. Consequently $L=\limsup\lambda_i$. The periodic examples
$k=1,2$ attain $K=1/\sqrt5,1/\sqrt8$ from both sides. No uniformly
smaller constant works in Hurwitz's theorem.

The silver extremum after excluding eventual ones also follows directly.
If the eventual digits lie in $\{1,2\}$ and both recur, infinitely many
twos border a one. Two bounded digits make a tail at most $3/4$. At
these twos the reciprocal error is at least
$2+1/(1+3/4)+1/(2+3/4)=226/77>\sqrt8$. Eventual twos give equality
in the limiting bound $L\ge\sqrt8$. Digits at least three recurring
already give $L\ge3$.

For each cyclic rotation of an even period, multiply digit matrices
$\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$ in order
to obtain $M=\left(\begin{smallmatrix}A&B\\ C&E\end{smallmatrix}\right)$.
The forward quotient is the positive root of
$Cx^2+(E-A)x-B=0$. The limiting backward tail is the reciprocal of
the positive fixed point of $M^t$, hence the negative of the other
root of the first quadratic. Their sum as positive quantities is
$\sqrt{\operatorname{tr}(M)^2-4}/C$. Checking every rotation supplies
both the upper bound on all limiting phases and a phase attaining it.

For each $a^2+b^2+m^2=3abm$ with $1\le a\le b\le m\le200$, the record
supplies a periodic word of trace $3m$ and minimum $C=m$. Python exhausts
the triples by a quadratic discriminant. C exhausts the three indices.
The resulting $m$ are $1,2,5,13,29,34,89,169,194$. Each gives

$$
K=\frac{m}{\sqrt{9m^2-4}}.
$$

The classical Markov theorem supplies the global exclusion step. Every
$L<3$ of an irrational has this reciprocal form for a Markov number
$m$. Using that theorem and strict monotonicity gives eight empty
open intervals between consecutive entries. The finite computation
verifies enumeration and attainment. It does not reprove the classification.

## A gap strictly below one third

In the $L$ convention the interval $(\sqrt{12},\sqrt{13})$ is empty.
The periods $2,1$ and $3,3$ attain the respective endpoints by the
matrix test. For the exclusion, infinitely many digits at least four
force $L\ge4$. Assume therefore the eventual digits are at most three.

* If they are eventually at most two, any limiting one-sided tail has
  digits one or two. Write $z$ for the supremum of all such tails
  starting with zero. Choosing the first two digits as one and two
  gives $z\le(2+z)/(3+z)$, so $L\le2+2z\le\sqrt{12}$.
* If the digits are eventually three, $L=\sqrt{13}$.
* Otherwise infinitely many threes have a neighbour at most two. Once
  the tails have at least two bounded digits, each is at most
  $1/(1+1/4)=4/5$. Thus at each sufficiently late mixed neighbourhood
  the central sum is at least
  $3+1/(2+4/5)+1/(3+4/5)=963/266>\sqrt{13}$.

The limiting-tail argument applies on the finite backward side because
continued fractions with a common initial block of growing length
differ by a quantity tending uniformly to zero. Reciprocation gives
the empty interval $(1/\sqrt{13},1/\sqrt{12})$ for $K$.

## Record fields

Each line begins with `quadratic` followed by one of four integer layouts.
All square radicands in the first two layouts are excluded.

| Type | Fields after the type | Limits and conventions |
|---|---|---|
| 1 | $D,a_0,h$, $h$ period digits, then triples $(\text{sign},x,y)$ | $2\le D\le1000$, $1\le h\le100$, negative first if present |
| 2 | $D,r,s,p,q,i$, Legendre bit, sharpness sign | $2\le D\le1000$, $0\le r<\sqrt D$, $s>0$ divides $D-r^2$, $1\le p\le10^8$, $1\le q\le10^6$, missing index $-1$ |
| 3 | bound, count, then blocks $(m,a,b,n)$, $n$ digits, $n$ entries $C$, reduced numerator and denominator of $K^2$ | bound from 2 through 200, increasing $m$, even lengths 2 through 16, digits 1 through 3 |
| 4 | $k=2$, two digits and $L^2$ at each endpoint, tail numerator and denominator, mixed lower bound numerator and denominator | ordered by increasing $L$ |
