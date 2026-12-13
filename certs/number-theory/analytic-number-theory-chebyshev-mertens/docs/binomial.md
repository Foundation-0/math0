# Binomial coefficients and primes in a half-interval

The number of primes in $(n,2n]$ controls the size of $B_n=\binom{2n}{n}$. A lower bound on $B_n$ therefore gives information about these primes once we have bounded the contribution of the primes up to $n$. The distinction between primes and prime powers matters even at $n=2$.

## Exponents

Each multiple of $p^j$ contributes a further factor of $p$ to $n!$. Writing $n=\sum_i a_i p^i$ with $0\le a_i<p$ gives

$$
v_p(n!)=\sum_{j\ge1}\left\lfloor n/p^j\right\rfloor
=\sum_i a_i\frac{p^i-1}{p-1}
=\frac{n-s_p(n)}{p-1},
\qquad s_p(n)=\sum_i a_i.
$$

Subtracting twice this expression from the one for $(2n)!$ gives
$v_p(B_n)=(2s_p(n)-s_p(2n))/(p-1)$. Each carry when adding $n+n$ removes $p$ units in one column and adds one in the next. This reduces the digit sum by $p-1$, including when a new leading digit appears. Hence the quotient counts the carries.

In the floor sum for $v_p(B_n)$ each difference
$\lfloor 2n/p^j\rfloor-2\lfloor n/p^j\rfloor$ is zero or one. Consequently $p^{v_p(B_n)}\le 2n$ for $n\ge 1$.

* For $n<p\le 2n$, the first difference is one and $p^2>2n$. The exponent is one.
* For $2n/3<p\le n$, the first difference is zero. For $n\ge5$, $p^2>4n^2/9>2n$, and at $n=3,4$ the sole eligible prime is 3 with square greater than $2n$. At $n=1$ the interval is empty.
* At $n=p=2$ the second difference is one. Indeed $\binom42=6$ has exactly one factor of 2. This is the only exception to the zero exponent in the middle interval.

## Binomial and primorial bounds

For $n\ge1$, successive entries in row $2n$ of the binomial triangle have ratio $(2n-i)/(i+1)$ from column $i$ to $i+1$. The middle entry is largest, so comparison with the sum of the row yields

$$
4^n/(2n+1) \le B_n < 4^n.
$$

In row $2m+1$ there are two equal central entries, and for $m\ge1$ there are further positive entries. Thus $\binom{2m+1}{m}<4^m$.

Let $P(x)=\prod_{p\le x}p$. For integers $x=1,2$ we have $P(x)<4^x$, and every even $x>2$ leaves the product unchanged from $x-1$. Every prime $m+1<p\le 2m+1$ divides $\binom{2m+1}{m}$ because it appears in the numerator factorial and in neither denominator factorial. Induction gives

$$
P(2m+1)\le P(m+1)\binom{2m+1}{m}<4^{m+1}4^m=4^{2m+1}.
$$

Taking the integer part extends the bound to all real $x\ge1$.

## Chebyshev bounds

For every integer $n\ge2$ the following two integer comparisons suffice, with $T=n^{\pi(n)}$.

$$
T^4>2^n,\qquad T<2^{6n}.
$$

For the lower bound, take $m=\lfloor n/2\rfloor$. The prime power bound gives
$T\ge B_m\ge 2^{n-1}/(n+1)$. For $n\ge5$, $2^{3n-4}>(n+1)^4$ holds at 5 and persists because the left side grows by a factor of 8 and the right by at most $(7/6)^4<8$. For $n=2,3,4$ the values of $T$ are $2,9,16$.

For the upper bound put $a=\lfloor\sqrt n\rfloor$. Each prime above $a$ has $p^2>n$ and at most $a$ primes are at most $a$. Since $a+1\le2^a$ by induction,

$$
T\le n^a P(n)^2 < (a+1)^{2a}4^{2n}\le 2^{2a^2+4n}\le 2^{6n}.
$$

Taking logarithms gives $n/8<\pi(n)\ln n<6n$ since $1/2<\ln 2<1$. The latter comparison follows from $2<e<4$ by bounding $1/j!$ by $2^{1-j}$ for $j\ge2$ in the exponential series. All certificate comparisons use integer powers.

## Bertrand's postulate and Ramanujan primes

Write $D(x)=\pi(x)-\pi(x/2)$. Suppose $n\ge4096$ and $D(2n)\le31$. Split the prime factors of $B_n$ into four ranges.

| Range | Upper bound on the contribution |
| --- | --- |
| $p\le\sqrt{2n}$ | $(2n)^{\lfloor\sqrt{2n}\rfloor}$ by the prime power bound |
| $\sqrt{2n}<p\le 2n/3$ | $P(2n/3)$ since each exponent is at most one |
| $2n/3<p\le n$ | $1$ by the middle interval calculation |
| $n<p\le2n$ | $(2n)^{31}$ by hypothesis |

Combining this with the lower bound on $B_n$ and cubing to clear thirds gives

$$
2^{2n} < (2n+1)^3(2n)^{3(\lfloor\sqrt{2n}\rfloor+31)}.
$$

Take $2^j\le n<2^{j+1}$ and set $A_j=2^{\lceil(j+2)/2\rceil}$. Then $2n+1\le2^{j+2}$ and $\sqrt{2n}< A_j$. Comparing exponents of 2 would force

$$
2^{j+1}\le 2n < 3(j+2)(A_j+32).
$$

At $j=12$ this would require $8192<6720$, and at $j=13$ it would require $16384<12960$. Increasing $j$ by two multiplies the leftmost quantity by four and the rightmost by less than four, because $A_{j+2}=2A_j$ and $2(j+4)<4(j+2)$. These two contradictions cover every $j\ge12$.

It follows that $D(2n)\ge32$ for every $n\ge4096$. Also $D(2n+1)\ge D(2n)$, and $D$ is constant between consecutive integers, taking the value at the left endpoint. Thus $D(x)\ge32$ for **every real $x\ge8192$**.

For $1\le k\le32$, the Ramanujan prime $R_k$ is the least positive integer after which $D(x)\ge k$ holds everywhere, including at $R_k$ itself. We have proved that

$$
R_k=1+\max\{m\in\mathbb Z:1\le m<8192,\ D(m)<k\}.
$$

The set contains 1. Its last member has to precede a prime because $D$ can increase only at a prime. The generator uses suffix minima of the counts, while the verifier scans forwards, adding one at each prime and subtracting one at twice each prime. The results include $R_1=2$ and $R_{32}=373$. In particular, $D(2n)\ge1$ for every positive integer $n$, which gives Bertrand's postulate.

## Reading the certificate

The grid runs over $0\le n\le512$ and every prime $p\le1024$, in increasing $n$ then increasing $p$. Its digest covers one ASCII line per pair, consisting of the decimal exponents of $n!$ and $B_n$ separated by a comma and terminated by a line feed. The verifier checks the identities on all 88,236 pairs and reconstructs both integers by multiplication for every $n$.

The sample columns are $n$, $B_n$, $\binom{2n+1}{n}$, $P(n)$ and $\pi(n)$. The verifier uses the recurrence $nB_n=(4n-2)B_{n-1}$ from $B_0=1$ to check the binomial and primorial bounds up to 1,024. The two dyadic rows record $j$, $A_j$, $2^{j+1}$ and $3(j+2)(A_j+32)$.
