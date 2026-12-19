# Divisor products, reciprocal sums and prime counts

## Integer form of the von Mangoldt function

Define $L(p^a)=p$ for prime $p$ and $a\ge1$, with $L(n)=1$ elsewhere. Then $\log L(n)=\Lambda(n)$. If $p$ occurs to exponent $a$ in $n$, exactly $a$ divisors of $n$ contribute a factor of $p$, namely $p,p^2,\ldots,p^a$. Consequently

$$
\prod_{d\mid n}L(d)=n,\qquad
L(n)=\prod_{d\mid n}(n/d)^{\mu(d)}.
$$

For the second equality, expand $n/d$ using the first. The exponent with which the term $L(b)$ enters the product is $\sum_{d\mid n/b}\mu(d)$. For $b<n$ this is zero by expanding $(1-1)^r$, where $r$ counts the distinct primes in $n/b$. For $b=n$ the exponent is one. This is Möbius inversion with the logarithmic weights represented by their integer factors.

The generator marks prime powers and sends each factor to its multiples. Independently, the verifier enumerates divisor pairs, obtains $\mu(n)$ from the sum of $\mu(d)$ over proper divisors and recognises prime powers by stripping the least prime factor. Both computations check the identities at each integer from 1 to 8,192. The six columns are $n$, $\mu(n)$, $L(n)$, the divisor product, and the numerator and denominator of the inverse product before cancellation. The digest covers all rows in order, with decimal integers separated by single spaces and a line feed after each row.

## Why the reciprocal sums cannot stay bounded

For positive integers $N$ write

$$
H(N)=\sum_{m=1}^N\frac1m,\qquad
H_P(N)=\sum_{p\le N}\frac1p,\qquad
E(N)=\prod_{p\le N}\frac{p}{p-1}.
$$

At $N=1$ the empty product gives $E(1)=H(1)=1$. For $N\ge2$, replace each factor of $E(N)$ by the smaller finite geometric sum $\sum_{j=0}^{N}p^{-j}$. The expanded product contains every term of $H(N)$ by unique factorisation. Thus $E(N)>H(N)$.

Each block $2^{j-1}<m\le 2^j$ contributes at least $1/2$ to $H$, so $H(2^j)\ge1+j/2$. Given any $N$, choose $j$ with $2^j>N$ and $j>4E(N)$. Put $M=2^j$. Then $E(M)>2E(N)$, whereas multiplication of factors between zero and one gives the elementary bound

$$
1-\bigl(H_P(M)-H_P(N)\bigr)
\le \prod_{N<p\le M}(1-1/p)
=\frac{E(N)}{E(M)}<\frac12.
$$

Indeed, adjoining $1-a$ to a product $P$ reduces it by $aP\le a$. We can therefore find a finite block of reciprocal primes of sum greater than $1/2$ after **any** starting point. Iterating proves divergence.

The verifier checks $H(4096)>2E(7)$ and $H_P(4096)-H_P(7)>1/2$ as a small instance. It also compares $E(N)$ with $H(N)$ at all 4,096 arguments, keeping both sums over the common denominator $\operatorname{lcm}(1,\ldots,N)$ and cross-multiplying. The generator accumulates reduced fractions instead. The sample columns are $N$, $H_P(N)$, $H(N)$ and $E(N)$, with rational entries stored as reduced numerator and denominator pairs.

## Ties in the race modulo four

Through one million, 39,175 primes are congruent to 1 modulo 4 and 39,322 to 3. The prime 2 contributes to neither count. The first strict lead for the former occurs at 26,861 by 1,473 to 1,472. The counts are equal again at 26,863. The next strict lead for the latter occurs at 26,879.

The certificate distinguishes the 48 changes of leader from the 53 intervals on which the first count is strictly larger. A change requires opposite signs of the difference after ties are discarded. A tie ends an interval even if the previous leader then retakes the lead. Rows for changes give the prime and the two counts in residue order. Each interval includes its left endpoint and excludes its right endpoint.

The same ordered list of 78,498 primes gives 18 record gaps. A row gives consecutive primes $p,q$ and their difference $q-p$ when this exceeds every earlier difference, starting with the gap from 2 to 3. The largest is 114 from 492,113 to 492,227. The generator crosses out multiples and updates counts in one pass over the primes. The verifier constructs a least prime factor table, locates each prime in the two sorted residue lists by binary search and merges adjacent intervals of strict lead. The counts and records here concern only this finite range.
