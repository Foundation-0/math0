# An unconditional lower bound of six distinct primes

**Theorem.** Suppose distinct positive integers \(x,y\) have identical prime supports at each of the three shifts \(0,1,2\). Write \(P(n)\) for the prime divisors of \(n\). Then

\[
 |P(x(x+1)(x+2))|\ge 6,\qquad \omega(|y-x|)\ge 6.
\]

More precisely, if the starts are even, the two outer columns together must contain **at least three distinct odd primes**. This condition puts no height bound on either start.

The [earlier research log](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/erdos-woods-research.md) excludes common-base powers. Its [follow-up notes](https://github.com/1337isnot1337/solved-conjectures/blob/e5e20a37dff36cd8bd57eb29dbaa24e94d9a3bb6/research/erdos-woods/handoff-worker-27.md) reduce a five-prime difference to even starts separated by 2 modulo 4. We give the preliminary reduction for completeness and classify the remaining outer pairs. We do not claim priority over all literature.

## Two consecutive positions

We use [Zsigmondy's theorem](https://mathworld.wolfram.com/ZsigmondyTheorem.html). For \(t>1,\ j>1\), some prime dividing \(t^j-1\) has multiplicative order \(j\) for \(t\), except for \((t,j)=(2,6)\) or \(j=2\) with \(t+1\) a power of two.

Let \(m<n\) be positive integers with \(P(m)=P(n)\) and \(P(m+1)=P(n+1)\). Neither first term can be 1, since the empty support would force equality.

* If \(m=p^r,n=p^s\) for a prime \(p\) and \(1\le r<s\), a prime of order \(2s\) divides \(n+1\) and cannot divide \(m+1\). The exception \(p=2,s=3\) gives only \((2,8)\), by testing \(r=1,2\).
* If \(m+1=p^r,n+1=p^s\), an order-\(s\) prime gives the same contradiction at \(m,n\). When \(p=2,s=6\), the primes 3 and 7 in 63 force \(2\mid r\) and \(3\mid r\), impossible. Thus \(s=2,r=1\), with \(p+1\) a power of two and \(p\) odd.

In both cases \((m,n)=(t-1,t^2-1)\) for an odd prime \(t\) with \(t+1\) a power of two, including \(t=3\). No such pair extends forward since \(t^2+1>2\) has valuation one at 2 while \(t+1\) is a power of two. Nor can it extend backward, since \(\gcd(t-2,t^2-2)=1\) and \(t^2-2>1\). Thus **each of the three supports has size at least two**.

## Reduction to two odd primes in the outer columns

For odd starts the three sets are disjoint, so the required six primes follow. For even starts write the starts as \(2u,2v\). The middle column contains at least two odd primes, disjoint from the outer columns. The outer columns share 2, have disjoint odd supports, and each has at least one odd prime. Suppose each has exactly one, say \(p\) at shift zero and \(q\) at shift two.

If \(u,v\) have the same parity, dividing both outer columns by two gives a match on two consecutive positions, with the odd column a pair of powers of one prime. Up to exchange, the previous argument gives \((u,v)=(t-1,t^2-1)\). But \(2(2v+1)=(2u+1)(2u+3)-1\), so the middle terms are coprime, a contradiction.

Henceforth relabel so that \(u\) is even and \(v\) odd, irrespective of size. There are distinct odd primes \(p,q\) and positive integers \(a,b,c,d,e,f\) with

\[
 u=2^a p^b=q^f-1,\qquad v=p^c=2^d q^e-1. \tag{1}
\]

We now solve (1) without requiring a match at the middle column.

## Exponent restrictions

* For \(c>1\) there is a prime of order \(2c\) for \(p\). It must be \(q\), since it divides \(p^c+1\). Write \(c=2^s h\) with \(h\) odd. If \(s\ge 1\), the factor \(p^{2^s}+1\) of \(p^c+1\) is 2 modulo 8 and exceeds 2, so it must contain \(q\). The order forces \(h=1\), and \(d=1\). If \(c>1\) is odd, \(p+1\) has no odd prime factor by the order, and \((p^c+1)/(p+1)\) is odd. Hence \(p+1=2^d\). A proper divisor \(j>1\) of \(c\) would yield an order-\(2j\) prime dividing \(p^c+1\), impossible. Thus odd \(c>1\) is prime.
* If \(f>2\), an order-\(f\) prime for \(q\) must be \(p\). Every proper divisor \(j>2\) of \(f\) would produce a different odd prime. Consequently \(f\) is an odd prime or 4. In either case \(q-1\) is a power of two.

## Classification by \(f\)

**Case 1.** Let \(f=1\). Then \(q=1+2^a p^b>p\), so \(c>1\). If \(c\) were even, \(d=1\) would give \(1\equiv2q^e\pmod p\), contradicting \(q\equiv1\pmod p\). Thus \(c\) is an odd prime and \(p=2^d-1\). Since \(2c\mid q-1=2^ap^b\), we have \(c=p\). Now

\[
 q^e-1=\frac{p(p^{p-1}-1)}{p+1}.
\]

As \(p\equiv3\pmod 4\), the exponent \((p-1)/2\) is odd. Factoring \((p^2)^{(p-1)/2}-1\) shows that the right side has 2-adic valuation exactly one. Its \(p\)-adic valuation is also one. Since \(q-1\mid q^e-1\), we get \(a=b=1\), and \(q=2^{d+1}-1\). Primality of both \(p,q\) requires consecutive prime exponents \(d,d+1\), hence \(d=2\). This gives \((u,v)=(6,27)\).

**Case 2.** Let \(f=2\). Exactly one of \(q-1,q+1\) contains \(p\), the other being a power of two. In both cases \(q>p\) and \(c>1\).

* If \(q+1=2^k\), then \(k\ge3\) is prime and \(p^b=2^{k-1}-1\). The two coprime odd factors \(2^{(k-1)/2}\pm1\) force the smaller to be 1. Hence \(q=7,p=3\). The order of 3 modulo 7 is 6, so \(c=3\). This gives \((48,27)\).
* If \(q-1\) is a power of two, then \(q\ge5\) and \(q+1=2p^b\). Since \(2c\mid q-1\), \(c\) is even and \(d=1\). Modulo \(p^{\min(b,c)}\), the relations \(q\equiv -1\) and \(2q^e\equiv1\) imply \(2(-1)^e\equiv1\). Thus \(p=3\) and \(\min(b,c)=1\), so \(b=1\) and \(q=5\). The order of 3 modulo 5 is 4. Hence \(c=2\), yielding \((24,9)\).

**Case 3.** Let \(f=4\). Both \(q-1\) and \(q+1\) are powers of two since \(\operatorname{ord}_p(q)=4\). Thus \(q=3,p=5\). As \(2c\mid q-1\) for \(c>1\), we must have \(c=1\). This gives \((80,5)\).

**Case 4.** Let \(f\) be an odd prime. The quotient \((q^f-1)/(q-1)\) is odd, so \(q-1=2^a\) and

\[
 p^b=1+q+\cdots+q^{f-1}.
\]

We have \(p^b\equiv1\pmod q\) and \(p^c\equiv-1\pmod q\), so \(1\equiv p^{bc}\equiv(-1)^b\pmod q\). Thus \(b\) is even and the geometric sum is a square. By [Ljunggren's square theorem, as stated in Theorem 2.8](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/on-nearperfect-numbers-of-special-forms/0972225864FB4D0061B0F565BE937182), the only solutions to \((Q^n-1)/(Q-1)=Y^2\) in integers \(Q>1,n>2,Y>0\) have \((Q,n,Y)=(3,5,11)\) or \((7,4,20)\). The odd exponent forces \(q=3,f=5,p=11,b=2\). The order constraint rules out \(c>1\), giving \((242,11)\).

## Exact obstruction

Each row satisfies (1), and the middle terms have gcd 1 in every row.

| \(u\) | \(v\) | \(p\) | \(q\) | \(2u+1\) | \(2v+1\) |
|---:|---:|---:|---:|---:|---:|
| 6 | 27 | 3 | 7 | 13 | 55 |
| 48 | 27 | 3 | 7 | 97 | 55 |
| 24 | 9 | 3 | 5 | 49 | 19 |
| 80 | 5 | 5 | 3 | 161 | 11 |
| 242 | 11 | 11 | 3 | 485 | 23 |

As both middle terms exceed one, the required equality is impossible. This proves the stronger assertion about even starts. Finally every prime in any column divides the difference, giving the lower bound on \(\omega(|y-x|)\). The argument allows six or more support primes and does not settle #850.
