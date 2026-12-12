# Why the checks work

## Orders and the two $N-1$ certificates

For a Pratt node $N>2$, the children prove that the distinct $q$ in
$N-1=\prod q^{e_q}$ are prime. The verifier divides out every prime
power exactly. The only leaf is 2. Each child is smaller than its parent.

If $a^{N-1}\equiv1\pmod N$, then $a$ is a unit and its order divides
$N-1$. For each $q$, the check $a^{(N-1)/q}\not\equiv1\pmod N$ forces
the entire power $q^{e_q}$ into the order. Thus the order is $N-1$.
The group of units has at most $N-1$ elements, with equality only when
$N$ is prime. This also proves that $a$ is a primitive root.

For a Pocklington–Lehmer node, the children factor only $F$ in
$N-1=FR$. Check $F^2>N$, $\gcd(F,R)=1$ and $a^{N-1}\equiv1\pmod N$.
For every $q\mid F$ in the prime list require

$$
\gcd\bigl(a^{(N-1)/q}-1,N\bigr)=1.
$$

Take **any** prime $r\mid N$. None of the reduced powers equals 1
modulo $r$, by the gcd condition. The order of $a$ modulo $r$ contains
each full prime power of $F$ and divides $r-1$. Consequently
$r\equiv1\pmod F$ and $r>F>\sqrt N$. Every composite has a prime
divisor at most its square root, so $N$ is prime. This reasoning never
uses a prime factorization of $R$.

The smallest example has $2113-1=64\cdot33$ and witness 5.
Weakening the gcd check to a test modulo $N$ would accept false evidence.
For $561-1=80\cdot7$ and $a=5$ the two reduced powers minus one
are 66 and 255 modulo 561. Both are nonzero, but their gcds with 561
are 33 and 51.

## Pépin's test

Let $k\ge1$ and $F=2^{2^k}+1$. If $F$ is prime, then $F\equiv5\pmod{12}$,
so quadratic reciprocity gives $(3/F)=-1$. Euler's criterion gives
$3^{(F-1)/2}\equiv-1\pmod F$. Conversely, squaring this congruence gives
the Fermat equality. Since $F-1$ is a power of two, the half exponent
already excludes every proper divisor of $F-1$ as an order. The Pratt
argument applies. For $k=5$ the residue is $10324303$, and trial
division independently certifies $4294967297=641\cdot6700417$.

## Lucas–Lehmer and even perfect numbers

Let $p$ be an odd prime, $M=2^p-1$, $u=2+\sqrt3$ and $u^{-1}=2-\sqrt3$.
In the ring modulo $M$ with $(\sqrt3)^2=3$, the trace

$$
s_j=u^{2^j}+u^{-2^j}
$$

starts at 4 and satisfies $s_{j+1}=s_j^2-2$. This identity holds even for
composite $M$. The verifier squares the coordinate pair
$(x,y)\mapsto(x^2+3y^2,2xy)$ starting from $(2,1)$, compares $2x$ modulo
$M$ with every stored state and checks each scalar recurrence step.

If $M$ is prime then $M\equiv7\pmod8$ and $M\equiv7\pmod{12}$. Thus
2 is a square and 3 a nonsquare modulo $M$. In the quadratic extension,
Frobenius sends $\sqrt3$ to $-\sqrt3$. Writing $w=1+\sqrt3$ gives
$w^{M+1}=-2$ and $u=w^2/2$. Euler's criterion for 2 now gives

$$
u^{2^{p-1}}=\frac{w^{M+1}}{2^{(M+1)/2}}=-1.
$$

The element $u^{2^{p-2}}$ therefore equals the negative of its inverse
and $s_{p-2}=0$.

Conversely, suppose the last trace vanishes and take any prime $r\mid M$.
Here $r\ne2,3$. In the field of $r^2$ elements, choose a square root
of 3. The vanishing trace implies $u^{2^{p-1}}=-1$, so $u$ has exact
order $2^p$. Frobenius sends $u$ to $u$ or $u^{-1}$. Its order divides
$r-1$ or $r+1$, forcing $r\ge2^p-1=M$. Hence $M$ is prime.
See also [Conrad's proof of the Lucas–Lehmer test](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/lucas-lehmer-test.pdf).

The verified zero exponents are 3, 5, 7, 13, 17, 19, 31, 61, 89, 107 and
127. The last modulus is $170141183460469231731687303715884105727$.
For every prime $M$, multiplicativity of the divisor sum gives

$$
\sigma(2^{p-1}M)=(2^p-1)(M+1)=2(2^{p-1}M).
$$

Conversely, write any even perfect number as $2^{p-1}m$ with $m$ odd
and $p\ge2$. Perfection gives $(2^p-1)\sigma(m)=2^pm$.
Coprimality forces $m=(2^p-1)t$ and $\sigma(m)=2^pt=m+t$.
The distinct divisors $m,t$ exhaust this sum, hence $t=1$ and $m$ is
prime. The exceptional exponent 2 gives the perfect number 6 directly.

## Mersenne obstructions

For $b=ah$ with $a,h$ positive,

$$
2^b-1=(2^a-1)\sum_{j=0}^{h-1}2^{aj}.
$$

Both factors exceed 1 when $a,h>1$. The verifier checks multiplication
by the stored quotient for each composite exponent through 127.

If $p$ is an odd prime and $d$ a prime divisor of $2^p-1$, the order of
2 modulo $d$ is exactly $p$. Since $d$ is odd, $2p\mid d-1$. Now
$2^{(d-1)/2}\equiv1\pmod d$, so the supplement to quadratic reciprocity
gives $d\equiv\pm1\pmod8$. Every listed factor has a Pratt tree.
Examples include $M_{11}=23\cdot89$, $M_{23}=47\cdot178481$ and
Cole's $M_{67}=193707721\cdot761838257287$.

## Korselt's criterion and Fermat liars

Suppose $n$ is composite and every unit satisfies $a^{n-1}=1$ modulo $n$.
If $q^2\mid n$ for a prime $q$, choose a unit congruent to $1+q$
modulo $q^2$ and to 1 modulo the other prime powers by the Chinese
remainder theorem. Its $(n-1)$st power is $1+(n-1)q$ modulo $q^2$,
different from 1. Thus $n$ is squarefree.

For each $q\mid n$, lift a generator of the units modulo $q$ to a unit
modulo $n$ by the same theorem. Its order modulo $q$ is $q-1$, so
$q-1\mid n-1$. Conversely, these divisibilities and squarefreeness imply
the Fermat equality for every unit by Fermat's little theorem at each
prime and the Chinese remainder theorem.

Such a composite is odd, since an odd prime factor of an even squarefree
composite would require an even divisor of $n-1$. Two factors $q<r$
would require $r-1\mid qr-1$, hence $r-1\mid q-1$, impossible. This
proves the three-prime lower bound. The verifier sieves every composite
below 100,000 for squarefreeness and the lcm of its $q-1$ values,
requires exact agreement with the 16 records, and tests each of their
$\prod(q-1)$ units.

## Strong witnesses and exact bounds

Write $n-1=2^s d$ with $d$ odd. A strong pass requires $a^d=1$ or
$a^{2^j d}=-1$ for some $0\le j<s$ modulo $n$. In a prime field the
only square roots of 1 are $\pm1$, proving necessity for a nonzero base.
For a Carmichael number and a coprime rejecting base, the first 1 in
the chain must be preceded by a nontrivial square root $x$ of 1.
Then $\gcd(x-1,n)$ is a proper factor. The verifier checks that the
given root occurs in the stated chain, including the last squaring.

| Passing prime bases | First simultaneous strong pseudoprime | Prime factors | Rejecting base |
| --- | ---: | --- | ---: |
| 2 | 2047 | $23\cdot89$ | 3 |
| 2, 3 | 1373653 | $829\cdot1657$ | 5 |
| 2, 3, 5 | 25326001 | $2251\cdot11251$ | 7 |
| 2, 3, 5, 7 | 3215031751 | $151\cdot751\cdot28351$ | 11 |

For each proposed minimum $B$, [bounds.c](native/bounds.c) covers
all possible smaller odd composites as $n=pk$, where $p\le\sqrt B$
is the least prime divisor and $k\ge p$. A passing number is coprime
to every base, hence $p$ exceeds the last base in the prefix. Each
base's order modulo $p$ divides both $p-1$ and $pk-1$, so it divides
$k-1$. The search starts with $p-1$ and removes prime factors as long
as every base still powers to 1. Taking the lcm with 2 gives an even
stride $L$ dividing $p-1$. All eligible $k$ lie in the progression
$k=p+jL$ with $j\ge0$ and $k\le\lfloor B/p\rfloor$.
The program checks every remaining candidate, fails on any smaller
simultaneous pass and requires a pass at $B$. Products of two residues
fit in 64 bits since each bound is below $2^{32}$.

For all unsigned 64-bit inputs, [prime.c](native/prime.c) handles small
values and even numbers separately, then tests the first twelve primes
through 37. [Sorenson and Webster, Theorem 1.1](https://arxiv.org/pdf/1509.00864)
establish that the first simultaneous strong pseudoprime for those bases
is $318665857834031151167461>2^{64}-1$. The code relies on that published
minimum for the full domain. A regression case, $3825123056546413051$,
passes all eleven preceding bases and fails at 37.

## Exact machine arithmetic

For word radix $R=2^w$ with $w=32$ or $64$ and odd modulus $n<R$, let
$t=xy$ for reduced operands and $m=t n^{-1}\bmod R$. The low words of
$t$ and $mn$ coincide. Their high-word difference is $(t-mn)/R$ in
$(-n,n)$, so adding $n$ once when negative gives the Montgomery product.
No extra carry bit is lost near $2^{64}$. The independent C reference
uses ordinary remainder on small products and overflow-free modular
addition and doubling on larger ones.

The split check compares both words of $FR$ and $F^2$ and verifies
coprimality. For the Korselt kernel, $q\mid n$ and $q-1\mid n-1$ are
equivalent to $q(q-1)\mid n-q$. When $2\le q<n$ this requires
$n\ge q^2$, so eligible $q$ fit in 32 bits. Test the power of two
in the divisor separately. For the odd part $d$, compute
$k=(n-q)d^{-1}\bmod 2^{64}$. The low word of $dk$ equals $n-q$.
Its high word vanishes exactly when the division is exact.
