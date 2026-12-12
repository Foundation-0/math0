# Integral models and the thirteen rational singular moduli

For $d=163$, the record uses $y^2=x^3-8697680x+9873093538$.
The large terms in its discriminant cancel to give $-277167808$.
The ratio $c_4^3/\Delta$ is exactly $-262537412640768000$.
The equation gives a candidate value. To identify it with the
singular modulus, both readers prove an interval of width less than
one containing the analytic invariant and that integer.

## Weierstrass invariants

The `model` fields are the name, $a_1,a_2,a_3,a_4,a_6$, then
$b_2,b_4,b_6,b_8,c_4,c_6,\Delta$ and the reduced numerator and positive
denominator of $j$. With the conventional long Weierstrass equation,

$$
\begin{aligned}
 b_2&=a_1^2+4a_2,& b_4&=a_1a_3+2a_4,& b_6&=a_3^2+4a_6,\\
 4b_8&=b_2b_6-b_4^2,& c_4&=b_2^2-24b_4,&
 c_6&=-b_2^3+36b_2b_4-216b_6,\\
 \Delta&=-b_2^2b_8-8b_4^3-27b_6^2+9b_2b_4b_6,&&&
 1728\Delta&=c_4^3-c_6^2.
\end{aligned}
$$

Python expands $b_8$ and uses the polynomial in the $b_i$ for
$\Delta$. C divides the corresponding identities by 4 and 1728,
checking exact divisibility. The eight named models are verified
minimal in the [reduction certificates](reduction.md).

The `cm` records use short integral equations. They contain $-d,A,B$
for $y^2=x^3+Ax+B$, followed by the same seven integral invariants,
the integer $j$ and
signed prime power factorizations of $j$ and $j-1728$. Zero has its
own literal `0`, since it has no prime factorization. Tate's algorithm
verifies minimality of all thirteen equations at every bad prime. For example,
the last record gives

$$
\begin{aligned}
j&=-2^{18}\cdot 3^3\cdot 5^3\cdot 23^3\cdot 29^3,\\
j-1728&=-2^6\cdot 3^6\cdot 7^2\cdot 11^2\cdot 19^2\cdot 127^2\cdot 163.
\end{aligned}
$$

| Order discriminant | $j$ | Order discriminant | $j$ |
|---:|---:|---:|---:|
| $-3$ | 0 | $-19$ | −884736 |
| $-4$ | 1728 | $-27$ | −12288000 |
| $-7$ | −3375 | $-28$ | 16581375 |
| $-8$ | 8000 | $-43$ | −884736000 |
| $-11$ | −32768 | $-67$ | −147197952000 |
| $-12$ | 54000 | $-163$ | −262537412640768000 |
| $-16$ | 287496 | | |

## Why the integer is determined

For each $-d$, enumerate reduced primitive positive definite forms
$(a,b,c)$ with $b^2-4ac=-d$, $|b|\le a\le c$, and $b\ge0$ on either
boundary. This is finite because $3a^2\le d$. Exactly one form occurs,
with $a=1$. The main theorem of complex multiplication gives an
algebraic integer of degree the class number at the corresponding
quadratic argument. Thus $j$ there is an integer. Completeness of the
discriminant list uses the classical class-number-one theorem for
imaginary quadratic orders, including the nonmaximal orders of
discriminants $-12,-16,-27,-28$. The finite enumeration checks each
entry individually.

Set $q=(-1)^d\exp(-\pi\sqrt d)$ at that argument. Both readers
check $|q|<1/200$ and enclose $j(q)$ strictly between $j-1/2$ and
$j+1/2$. All endpoint operations are integer or rational.
They obtain $\pi$ from
$16\arctan(1/5)-4\arctan(1/239)$ by alternating sums. Integer
square root bounds and Taylor series enclose the exponential,
reducing the argument by 64 before repeated powering.

### Python uses two Eisenstein series

Write $\sigma_k(n)=\sum_{m\mid n}m^k$. Evaluate
$$
E_4=1+240\sum_{n\ge1}\sigma_3(n)q^n,\quad
E_6=1-504\sum_{n\ge1}\sigma_5(n)q^n,\quad
j=\frac{1728E_4^3}{E_4^3-E_6^2}.
$$
The exponential calculation rounds each term outwards in units of
$2^{-160}$. Its omitted tail is bounded by $2/51!<2^{-160}$ on
$[0,1]$. After reciprocation, the series use exact fractions through
$n=24$. Both tails have absolute value at most
$2\cdot504\cdot25^6/200^{25}$ by $\sigma_k(n)\le n^{k+1}$ and a
geometric majorant of ratio $1/2$. Squaring an interval containing
zero uses lower endpoint zero. The denominator excludes zero before
division, even at the largest discriminant.

### C uses the discriminant product

The other identity is
$$
j=q^{-1}E_4^3\left(\prod_{n\ge1}(1-q^n)\right)^{-24}.
$$
C uses closed dyadic intervals with unit $2^{-100}$. For products it
splits each endpoint into limbs at bit 50, divides the product by
$2^{100}$ with floor and obtains the ceiling by negation. With both
inputs bounded by 256 in real units, the high-limb product is at most
$2^{116}$. This leaves room for the carry in signed 128 bits.

The positive and negative exponentials are computed separately.
The positive one is normalized by $2^e$ as needed after each squaring.
This preserves accuracy for very small $q$. The two tests compare
$(j\pm1/2)2^{-e}$ times the positive product raised to power 24
against $2^{-e}q^{-1}E_4^3$, avoiding division by a tiny interval.

Each of the following remainders costs at most one unit before
subsequent interval operations.

* After 26 terms of either arctangent the next term is positive and
  at most $1/(53\cdot5^{53})$.
* After degree 36 on $[-1,1]$ the exponential tail is at most $2/37!$.
* The $E_4$ tail after 20 terms is bounded by $480\cdot21^4/200^{21}$.
* Every partial product has absolute value at most
  $\exp(\sum |q|^n)\le\exp(1/199)<2$. Telescoping from the first
  20 factors therefore costs less than $4/200^{21}$.
