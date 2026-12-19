# What the arithmetic proves

The machine checks are finite and exact. The analytic identities below explain
why particular rational coefficients represent zeta values. The argument on
error growth extends a finite calculation to arbitrarily many corrections.

## Bernoulli conventions and congruences

Take $B_0=1$ and, for $m\ge1$, solve
$\sum_{j=0}^m\binom{m+1}{j}B_j=0$ for $B_m$. Equivalently the
[generating function](https://dlmf.nist.gov/24.2.E1) is
$h(t)=t/(e^t-1)$. Thus $B_1=-1/2$. Write $B_j^+=(-1)^jB_j$.
Only the linear term changes because $h(t)+t/2$ is even.

The [second computation](proofs/replay.py) appends $1/(m+1)$ to a triangle
row and sweeps down from $j=m$ to $1$, replacing $A_{j-1}$ with
$j(A_{j-1}-A_j)$. The leading entries are $B_m^+$. After converting conventions
the verifier compares all 61 entries, substitutes them into the recurrence,
and checks each odd zero and each sign $(-1)^{k+1}B_{2k}>0$.

For each positive even $m\le60$, let $P_m$ contain the primes with $p-1\mid m$.
They are at most $m+1$. The [von Staudt–Clausen check](https://dlmf.nist.gov/24.10.E1)
compares the reduced denominator $D$ with $\prod_{p\in P_m}p$ and verifies
$\operatorname{num}(B_m)+\sum_{p\in P_m}D/p=D L$ for the stored integer $L$.
Every factor appears once and 2 and 3 always appear.

For every odd prime $p\le61$, the `irregular` list records each even
$j=2,\ldots,p-3$ for which $p$ divides the numerator of $B_j$, together
with its signed quotient. An empty list denotes a regular prime. A
[Kummer comparison](https://dlmf.nist.gov/24.10.E3) uses positive even indices
$m<n\le60$ with $m\equiv n\not\equiv0\pmod{p-1}$. Larger primes cannot give
distinct indices in range. Each triple $[m,n,r]$ gives the common residue in
$[0,p)$. Reduce $B_j/j=u/v$ first, even if $p\mid j$. Check $p\nmid v$ and
$p\mid u-rv$ on both sides, then test the numerator of the difference.

## Power sums and polynomial remainders

The Faulhaber rows give coefficients in descending order, including the
constant zero, for

$$
F_d(x)=\frac1{d+1}\sum_{k=0}^d \binom{d+1}{k}B_k^+x^{d+1-k}.
$$

The verifier compares the coefficients of $F_d(x+1)-F_d(x)$ with those of
$(x+1)^d$. Telescoping from zero proves the formula for every non-negative
integer upper limit. Independent sample sums also check the evaluations.

For $a<j\le b$, the [Euler–Maclaurin formula](https://dlmf.nist.gov/2.10.E1)
uses the integral, $(f(b)-f(a))/2$ and corrections
$B_{2r}(f^{(2r-1)}(b)-f^{(2r-1)}(a))/(2r)!$. If $d<2m$, the derivative
of order $2m$ vanishes for a polynomial of degree $d$, so the integral
remainder vanishes. The correction of order $m$ also vanishes since
the derivative of order $2m-1$ is constant or zero.

For $f(t)=t^d$, $0\le d\le59$, the [Euler–Maclaurin rows](proofs/euler.py)
store the resulting polynomials $G_d$ on $(0,x]$ in ascending order with
$m=\lfloor d/2\rfloor+1$. The replay checks $G_d(0)=0$ and all coefficients
of $G_d(x)-G_d(x-1)=x^d$. Subtraction gives sums on arbitrary integer
intervals and linearity covers any polynomial in the stated degree range.

## Growth of the error

For $f(x)=x^{-2}$ the derivative of order $2r-1$ is $-(2r)!x^{-2r-1}$.
On $(N,2N]$ define the correction and the signed error by

$$
C_r=B_{2r}\left(N^{-2r-1}-(2N)^{-2r-1}\right),
$$

$$
R_m=\sum_{j=N+1}^{2N}j^{-2}-\frac1{2N}
    -\frac{(2N)^{-2}-N^{-2}}2-\sum_{r=1}^{m} C_r .
$$

Finite intervals keep $R_m$ rational. As an independent starting calculation,
the trapezoidal estimate on $[j,j+1]$ exceeds the integral by
$1/(2j^2(j+1)^2)$. Summing these errors yields $R_0$. Replay then checks
every sign and strict inequality between successive magnitudes.

| $N$ | Unique minimiser of $\lvert R_m\rvert$ | Strict increases through order 30 |
| ---: | ---: | ---: |
| 1 | 2 | 28 |
| 2 | 6 | 24 |
| 3 | 9 | 21 |
| 4 | 12 | 18 |
| 5 | 15 | 15 |

To continue past order 30, put $g(t)=h(t)+t/2$. Its differential equation
$tg'=g-g^2+t^2/4$ gives the alternating signs by induction. With
$a_m=\lvert B_{2m}\rvert/(2m)!$ the coefficients obey

$$
a_1=1/12,\qquad (2m+1)a_m=\sum_{j=1}^{m-1}a_j a_{m-j}\quad(m\ge2).
$$

First $a_2/a_1=1/60$. Suppose all preceding ratios are at least $1/60$.
Separate the term $a_m a_1$ in the convolution for $a_{m+1}$ and apply
the bound to the second factor in every other term. This gives
$(2m+3)a_{m+1}\ge(a_1+(2m+1)/60)a_m\ge(2m+3)a_m/60$.
Thus the factorial in the derivative forces growth even though
$a_m\sim2/(2\pi)^{2m}$. Since $1-2^{-2m-1}$ increases,

$$
\frac{\lvert C_{m+1}\rvert}{\lvert C_m\rvert}>
\frac{(2m+1)(2m+2)}{60N^2}\ge\frac{61\cdot62}{60\cdot25}>2
\qquad(m\ge30,\ 1\le N\le5).
$$

The finite check gives $R_{30}$ opposite in sign to $C_{30}$ and smaller
in magnitude. The alternating corrections and $R_{m+1}=R_m-C_{m+1}$
preserve these two properties. Hence
$\lvert R_{m+1}\rvert=\lvert C_{m+1}\rvert-\lvert R_m\rvert$
exceeds $\lvert R_m\rvert$ by a fixed factor greater than one. This proves
divergence and rules out any later minimum on each of the five intervals.

## Zeta values

For $\lvert x\rvert<\pi$, expand the denominators in the
[cotangent partial fractions](https://dlmf.nist.gov/4.22.E3) as geometric
series. With $q_k=\zeta(2k)/\pi^{2k}$ one gets
$x\cot x=1-2\sum_{k\ge1}q_k x^{2k}$. Since $x\cot x=g(2ix)$, comparison
gives the [even ratios](https://dlmf.nist.gov/25.6.E2)

$$
q_k=(-1)^{k+1}\frac{2^{2k-1}B_{2k}}{(2k)!}.
$$

Replay starts at $q_1=1/6$ and uses
$(2k+1)q_k=2\sum_{j=1}^{k-1}q_j q_{k-j}$ for $k\ge2$,
obtained by differentiating $x\cot x$. No approximation to $\pi$ enters.

For non-positive arguments the [continued values](https://dlmf.nist.gov/25.6)
are $\zeta(-n)=-B_{n+1}^+/(n+1)$ for $n\ge0$. In particular the first
four are $-1/2,-1/12,0,1/120$. An independent check uses the
[alternating zeta integral](https://dlmf.nist.gov/25.5.E3) for
$\eta(s)=(1-2^{1-s})\zeta(s)$. Its kernel is $u(t)=1/(e^t+1)$.

To continue $\Gamma(s)\eta(s)$, split the integral at 1 and subtract
the Taylor polynomial of $u$ through degree $n$ near zero. The remaining
integral is analytic for $\Re s>-n-1$. Integrating the removed terms
gives a residue $u^{(n)}(0)/n!$ at $s=-n$, possibly zero.
Since the gamma residue there is $(-1)^n/n!$, the value $\eta(-n)$
is the $n$th derivative of $u(-t)$ at zero. Expand
$u(-t)=e^t\sum_{k\ge0}(1-e^t)^k/2^{k+1}$ near zero. Only $k\le n$
contributes, giving the finite check

$$
\zeta(-n)=\frac{1}{1-2^{n+1}}
\sum_{k=0}^{n}2^{-k-1}\sum_{j=0}^{k}(-1)^j\binom{k}{j}(j+1)^n .
$$

## Rounding a direct sum

The identity $\sum_{k\ge0}(1-e^t)^k/(k+1)=h(t)$ gives

$$
B_n=\sum_{k=0}^n\sum_{j=0}^k(-1)^j\binom{k}{j}\frac{j^n}{k+1}.
$$

Both indices increase, with a fresh inner sum for each $k$. First round
the exact scaled power $j^n/(k+1)$ once. Multiply by the exactly
representable signed binomial coefficient, round the product and round
each inner and outer addition. Scaling first keeps the binary32 calculation
finite. The condition number stored here is the sum of the absolute
unrounded terms divided by $\lvert B_n\rvert$.

The [two implementations](proofs/cancellation.py) use the local binary
spacing and integer quotient with remainder respectively. Both round ties
to an even significand and check the exponent range. The relative error
is $\lvert(\widehat B_n-B_n)/B_n\rvert$. An error at least one is the
criterion for loss of all relative accuracy in this experiment.
