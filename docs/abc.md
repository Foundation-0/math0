# Prime proofs, quality and the Frey conductor

Consider $2+3^{10}\cdot109=23^5$. Its radical is
$R=2\cdot3\cdot109\cdot23=15042$. The [certificate](../certs/abc-reyssat.cert)
includes the witness 6 at 109, with $108=2^2\cdot3^3$. For example,
$6^{54}\equiv-1\pmod{109}$. The two strict comparisons are

$$
(23^5)^{408}>15042^{665},\qquad (23^5)^{127}<15042^{207}.
$$

Thus $665/408<q<207/127$. The margin
$10000\cdot665-16299\cdot408=8$ proves $q>1.6299$.
The test suite also submits the wider interval
$(16299/10000,16300/10000)$ with an alternative witness at 109 to
exercise the full powers in both languages.

## From prime leaves to products

For a positive coprime pair $a,b$, write $c=a+b$ and $R=\operatorname{rad}(abc)$.
The constructor factors by trial division. The proof is a sorted list
of Pratt nodes, with common children stored once. For a node $p$ every
prime divisor $q$ of $p-1$ must already have a proof. The readers verify
the complete product $p-1=\prod q^{e_q}$, then require

$$
1\le g<p,\qquad g^{p-1}\equiv1\pmod p,\qquad
\gcd(g^{(p-1)/q}-1,p)=1\quad(q\mid p-1).
$$

For any prime $\ell\mid p$ the order of $g$ modulo $\ell$ divides $p-1$
but cannot divide $(p-1)/q$ for any such $q$. Thus $p-1\mid\ell-1$,
forcing $\ell=p$. The only possible leaf is $p=2$.
Python multiplies the stated factors back out. C strips each factor
from the three integers and from the radical. Each reader excludes
unused nodes. Thus every factor, including those in a proof of another
factor, has a path to one of $a,b,c$.

In a negative control for $1+(3^{16}-1)=3^{16}$ the factors 5 and 17
are replaced by 85. Both multiplicities are one. The product and radical
remain unchanged and $4^{84}\equiv1\pmod{85}$. The proposed witness
fails the order checks, even with a complete proof of $84=2^2\cdot3\cdot7$.

## The local calculation

Fix the ordered curve $y^2=x(x-a)(x+b)$. Its discriminant and fourth
invariant are $16(abc)^2$ and $16(a^2+ab+b^2)$. At an odd prime dividing
$abc$, precisely two roots coalesce and the fourth invariant is a unit.
The equation is minimal and the reduction multiplicative, giving
conductor exponent one. The remaining odd primes are good.

At 2 write the translated cubic as $x(x-L)(x+H)$ with $L$ even.
Use $(L,H)=(a,b)$ for even $a$, $(-b,-a)$ for even $b$, and $(c,-b)$
for even $c$ by translating the old $x$ to $x-b$. Set $k=v_2(L)$.
Let $v=v_2(\Delta_{\min})$, $m$ be the geometric number of components,
and $f$ the conductor exponent. The following table uses Tate's algorithm
and Ogg's conductor formula $f=v+1-m$, including the wild part.

| Condition | Type | $v$ | $m$ | $f$ |
|---|---|---:|---:|---:|
| $k=1$ | $\mathrm{III}$ | 6 | 2 | 5 |
| $k=2,\ H\equiv3\pmod4$ | $I_0^*$ | 8 | 5 | 4 |
| $k=2,\ H\equiv1\pmod4$ | $I_1^*$ | 8 | 6 | 3 |
| $k\ge3,\ H\equiv3\pmod4$ | $I_{2k-4}^*$ | $4+2k$ | $2k+1$ | 4 |
| $k=3,\ H\equiv1\pmod4$ | $\mathrm{III}^*$ | 10 | 8 | 3 |
| $k=4,\ H\equiv1\pmod4$ | good | 0 | 1 | 0 |
| $k>4,\ H\equiv1\pmod4$ | $I_{2k-8}$ | $2k-8$ | $2k-8$ | 1 |

Here are the local tests behind the table. Substitute $y+x$ for the
old $y$ to obtain $a_1=2$, $a_2=H-L-1$, $a_4=-LH$, $a_3=a_6=0$.
The tangent cone at 2 is now a double line. For $k=1$,
$v_2(b_8)=v_2(-a_4^2)=2$ gives type III. Otherwise the relevant
cubic modulo 2 is

$$
T^3+(a_2/2)T^2+(a_4/4)T.
$$

* At $k=2$ the linear coefficient is odd. An odd quadratic coefficient
  gives three distinct geometric roots. An even one gives a double
  root at 1. In that case translating $x$ by 2 makes $a_3=4$ and
  $a_6=8+4a_2+2a_4$ divisible by 16. The first quadratic in the
  double-root test has odd linear coefficient $a_3/4$, giving $I_1^*$.
* At $k\ge3$ with $H\equiv3$, the double root is zero. Odd steps of
  the $I_n^*$ test have the repeated quadratic $Y^2$. At the even
  step $n=2j$ the quadratic is $X^2+(a_4/2^{j+2})X$ modulo 2.
  The first distinct roots occur at $j=k-2$. Each earlier repeated
  root is zero, so the coefficients require no intervening translation.
* The remaining cubic has a triple zero. The next quadratic in $Y$
  has repeated root zero since $a_3=a_6=0$. For $k=3$, $a_4/8$ is
  odd, giving type III*. For $k\ge4$ substitute $(4X,8Y)$ and divide
  by 64. The resulting coefficients $1,a_2/4,0,a_4/16,0$ are integral
  and the fourth invariant is odd. This removes exactly twelve powers
  of 2 from the discriminant.

Consequently the exact global values are

$$
\Delta_{\min}=2^v(abc/2^k)^2,\qquad N=2^f R/2.
$$

Python implements the case split by $(k,H\bmod4)$. C counts components
from coefficient tests and reconstructs the discriminant by squaring
$4abc$ or $abc/16$. For $1+3=4$ and $3+1=4$ the discriminant is 2304
in both cases but the conductors are 24 and 48. Suppressing the
orientation would give an incorrect Szpiro ratio.

## Examples and power bounds

Put $q=\log c/\log R$ and $s=\log |\Delta_{\min}|/\log N$.
All intervals here are open.

| Record | $R$ | $N$ | $q$ | $s$ |
|---|---:|---:|---|---|
| [Reyssat](../certs/abc-reyssat.cert) | 15042 | 240672 | $(665/408,207/127)$ | $(1225/227,313/58)$ |
| [Nitaj](../certs/abc-nitaj.cert) | 53130 | 53130 | $(213/131,200/123)$ | $(1052/153,997/145)$ |
| [de Weger](../certs/abc-de-weger.cert) | 210 | 3360 | $(312/199,127/81)$ | $(313/70,863/193)$ |
| [Large example](../certs/abc-large.cert) | 4688222070 | 4688222070 | $(263/162,138/85)$ | $(93/13,5530/773)$ |

| Summands | $c$ | $\Delta_{\min}$ |
|---|---|---:|
| $2,3^{10}\cdot109$ | $23^5$ | 109833904946803852249841111616 |
| $11^2,3^2\cdot5^6\cdot7^3$ | $2^{21}\cdot23$ | 309570505431123492864000000000000 |
| $1,2\cdot3^7$ | $5^4\cdot7$ | 5859137025000000 |
| $19\cdot1307,7\cdot29^2\cdot31^8$ | $2^8\cdot3^{22}\cdot5^4$ | 1530977322207003781898997855827432026844342944812167499237080100000000 |

For the Masser–Oesterlé conjecture, two elementary families illustrate
why the exponent one without any allowance is too strong. Take $a=1$,
$b=c-1$. For $c=2^{2\cdot3^{n-1}}$, $v_3(b)=n$ by successive cubing
starting at 4. Thus $c/R>3^{n-1}/2$. For $c=3^{2^n}$,
$n\ge1$, successive squaring gives $v_2(b)=n+2$ and $c/R>2^{n+1}/3$.
The records cover $1\le n\le4$ and $1\le n\le5$, respectively,
including the small cases $1+3$ and $1+8$. The family argument uses
ordinary valuations. The certificates check individual instances.
No assertion about record holders or historical priority is needed.

## Encoding

After `abc` come `a b c R k f v m N`, six little-endian digits of
$\Delta_{\min}$ in base $10^{18}$, two blocks of four integers for
$q,s$ respectively, then the number of prime nodes and the nodes.
Each node is `p g t`, then $t$ pairs of smaller primes and positive
multiplicities in $p-1$, then the three exponents in $a,b,c$. Nodes
and children are each strictly increasing in prime value.

A block `a b c d` for $\log_y x$ gives lower and upper fractions
$a/b,c/d$. A nondegenerate interval must have width at most $1/1000$
and satisfy $x^b>y^a$, $x^d<y^c$. Equal endpoints require exact power
equality. The constructor follows Stern–Brocot mediants. The checkers
need only the final powers. Their bases are greater than one.

The sum is less than $2^{55}$, the radical less than $2^{120}$. There
are at most 256 nodes with at most 16 children each, and exponents at
most 54. Interval numerators are in $[1,16384]$ and denominators in
$[1,10000]$. Each exponent times the bit length of its base must
be at most 390000. The search uses denominators at most 1024.
The largest possible discriminant uses at most 334 bits. These limits
fit the C arithmetic budget. Construction can be slow on a large
prime input because trial division has no time bound independent of
the input size. A pair outside the proof format can fail construction.
