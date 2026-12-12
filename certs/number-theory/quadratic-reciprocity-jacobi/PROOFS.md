# Arithmetic behind the certificates

Write $L_p(a)$ for the Legendre symbol at an odd prime $p$, and $J_n(a)$ for
the Jacobi symbol at an odd positive integer $n$. The arithmetic below explains
the general results. The data files check specific instances.

## Four computations of the Legendre symbol

Let $h=(p-1)/2$ and $p\nmid a$. In the cyclic group of order $2h$, write
$a=g^t$ for a generator $g$. The squares have even $t$, and $g^h=-1$.
Thus $a^h=(-1)^t=L_p(a)$ in the field. Adding exponents proves
$L_p(ab)=L_p(a)L_p(b)$.

For $1\le k\le h$, write the positive remainder of $ka$ as $r_k$ and let
$b_k=\min(r_k,p-r_k)$. Equality of two $b_k$ would imply $k\equiv\pm l$
modulo $p$, forcing $k=l$ in this half interval. Hence the $b_k$ permute
$1,\ldots,h$. If $\mu$ remainders exceed $h$, multiplication gives
$a^h h!\equiv(-1)^\mu h!\pmod p$. Cancelling proves Gauss's lemma.

For Zolotarev's sign, organize the nonzero elements into ordered pairs
$(k,-k)$. Multiplication by $a$ permutes these blocks and reverses exactly
$\mu$ of them internally. Each block swap is two transpositions, so the sign
is $(-1)^\mu$. Independently, a cycle of length $d$ has sign $(-1)^{d-1}$.
Summing the exponents over all cycles, including the fixed zero, gives $p-c$
for $c$ cycles. The implementation counts cycles directly.

For $a=-1$ all $h$ remainders lie in the upper half. For $a=2$ there are
$h-\lfloor p/4\rfloor$ such remainders. Checking the four odd classes modulo
8 gives the supplements

$$
L_p(-1)=(-1)^h,\qquad L_p(2)=(-1)^{(p^2-1)/8}.
$$

For another odd prime $q\ne p$, put
$S(q,p)=\sum_{k=1}^{h}\lfloor kq/p\rfloor$. Summing $kq=p\lfloor kq/p\rfloor+r_k$
modulo 2 gives $\sum k\equiv S(q,p)+\sum b_k+\mu$, since replacing a lower
representative by $p-b_k$ changes parity. Hence $S(q,p)\equiv\mu\pmod2$.
Each point in the rectangle $1\le k\le h$, $1\le l\le(q-1)/2$ satisfies
exactly one of $lp<kq$ or $kq<lp$. Equality would imply $p\mid k$.
Counting first by columns and then by rows gives

$$
S(q,p)+S(p,q)=\frac{p-1}{2}\frac{q-1}{2},\qquad
L_p(q)L_q(p)=(-1)^{(p-1)(q-1)/4}.
$$

The fourth computation strips signs and powers of two, interchanges odd
arguments and reduces modulo the new denominator. Its composite intermediate
denominators are justified by the product law below.

## Constructive roots

For a square unit with $p\equiv3\pmod4$, $x=a^{(p+1)/4}$ satisfies
$x^2=a\cdot a^h=a$. Otherwise write $p-1=2^m q$ with $q$ odd. Tonelli–Shanks
starts with $x=a^{(q+1)/2}$, $t=a^q$ and $c=z^q$ for a nonsquare $z$.
Then $x^2=at$, $c$ has order $2^m$, and $t$ has order dividing $2^{m-1}$.
If $t\ne1$ has order $2^i$, set $b=c^{2^{m-i-1}}$. The update
$(x,t,c,m)\gets(xb,tb^2,b^2,i)$ preserves $x^2=at$. Both $t$ and $b^2$
raised to $2^{i-1}$ are $-1$, so the new order of $t$ divides $2^{i-1}$.
The decreasing $m$ proves termination. The certificate stores the smaller
of the two positive roots and checks its square directly.

## Jacobi products and the CRT obstruction

For $n=\prod_i p_i^{e_i}$ set $J_n(a)=\prod_i L_{p_i}(a)^{e_i}$,
including zero when a prime divides $a$. The empty product gives $J_1(a)=1$.
Numerator multiplicativity follows locally. Adding exponents gives
denominator multiplicativity even for denominators sharing primes.
For odd $u,v$, $(uv-1)/2$ is congruent to $(u-1)/2+(v-1)/2$ modulo 2.
Applying prime reciprocity to all factor pairs with multiplicity therefore gives

$$
J_n(m)J_m(n)=(-1)^{(m-1)(n-1)/4}
$$

for coprime odd positive $m,n$. The same product argument extends the
supplements, using additivity of $(u^2-1)/8$ modulo 2 under multiplication
of odd inputs. These rules justify binary descent. Each interchange reduces
the next numerator, and the terminal denominator is the gcd.

A square unit has symbol $+1$ locally at every prime. For $n=pq$ with
distinct odd primes, the Chinese remainder theorem (CRT) identifies the
roots modulo $n$ with pairs of local roots. Two local signs of $-1$ give
global symbol $+1$ and zero such pairs. The small semiprime certificates
also enumerate all $n$ possible roots directly.

## Solovay–Strassen bound for every odd composite

Let $n$ be odd and composite, $U=(\mathbb Z/n\mathbb Z)^\times$ and
$h=(n-1)/2$. The Euler–Jacobi liars are the kernel of the homomorphism
$a\mapsto a^h J_n(a)^{-1}$ on $U$. Here are explicit elements outside it.

* If $p^2\mid n$, take $a=1+n/p$. It is 1 modulo every prime factor,
  so $J_n(a)=1$. Since $n\mid(n/p)^2$, its power is $1+h(n/p)$ modulo $n$.
  This differs from 1 because $p\nmid h$.
* If $n$ is squarefree, choose a nonsquare at one prime factor and 1 at all
  the others by CRT. Its Jacobi symbol is $-1$, while its power is 1 at
  another odd prime factor.

Thus the kernel has index at least two. Its size is at most $\varphi(n)/2$,
giving error at most $1/2$ for a uniform unit and at most $2^{-k}$ for $k$
independent rounds. Rejecting nonunits also gives the single-round bound
for a uniform base in $1,\ldots,n-1$. Enumeration attains equality at
$n=1729$ and $2465$ on the unit group.

### Exact counts from cyclic prime-power groups

For each $p_i^{e_i}$ write $M_i=\varphi(p_i^{e_i})$, $D_i=\gcd(M_i,h)$,
$V_i=M_i/D_i$ and $D=\prod_i D_i$. A generator of the cyclic unit group
at an odd prime power reduces to a generator modulo its prime. Thus the
Jacobi contribution of local exponent $u_i$ is $(-1)^{e_i u_i}$.

* For $a^h=1$ the local exponents are multiples of $V_i$. There are $D$
  tuples. If any $e_i V_i$ is odd, the sign character on these tuples is
  nontrivial and exactly $D/2$ give $+1$. Otherwise all $D$ do.
* For $a^h=-1$, $hu_i\equiv M_i/2\pmod{M_i}$ is solvable precisely when
  $V_i$ is even. Dividing by $D_i$ leaves an odd invertible coefficient
  modulo $V_i$, so $u_i\equiv V_i/2\pmod{V_i}$. All $D$ tuples count
  precisely when every $V_i$ is even and $\sum_i e_i V_i/2$ is odd.
  In every other case the negative contribution is zero.

## Strong passes and factors

Write $n-1=2^s d$ with $d$ odd. Let $x_j=a^{2^j d}\bmod n$. A strong pass
requires $x_0=1$ or $x_j=-1$ for some $0\le j<s$. These classes are disjoint.
With $r$ distinct prime factors, $B=\prod_i\gcd(d,M_i)$ and
$t=\min(s,\min_i v_2(M_i))$, the count is

$$
B\left(1+\sum_{j=0}^{t-1}2^{jr}\right).
$$

Indeed $x_0=1$ contributes $B$. The negative congruence at step $j$ has
$2^j\gcd(d,M_i)$ solutions locally when $j<v_2(M_i)$, and none otherwise.

A strong pass implies an Euler–Jacobi pass. If $x_0=1$, each local order
is odd and all signs are positive. Otherwise let $k=j+1$ at the negative
step. The order modulo each prime has 2-part $2^k$, so the local Legendre
sign is negative exactly when $v_2(p_i-1)=k$. Modulo $2^{k+1}$ we have
$n\equiv1+2^k\sum_{v_2(p_i-1)=k}e_i$. That sum is odd exactly when $k=s$,
which is exactly when $x_{s-1}=-1$.

If Euler–Jacobi passes but the strong test rejects, then $x_{s-1}=1$.
Immediately before the first 1 lies a nontrivial square root $x$ of unity.
Since $n\mid(x-1)(x+1)$ and neither factor vanishes modulo $n$,
$1<\gcd(x-1,n)<n$. The witness file includes the final Fermat power
$x_s$ as well as the Euler power $x_{s-1}$.

## Packed modular arithmetic

Let $R=2^{64}$ and $v=n^{-1}\bmod R$ for odd $n$. Starting from $v=n$
is correct modulo 8. Each update $v\gets v(2-nv)$ squares the error
$1-nv$, so five iterations suffice. For $0\le x,y<n$ set $m=xyv\bmod R$.
The low words of $xy$ and $mn$ coincide. Hence $(xy-mn)/R$ is the difference
of the two high words, lies strictly between $-n$ and $n$, and is congruent
to $xyR^{-1}$ modulo $n$. Adding $n$ once if negative gives the unique
canonical result. Four 32-bit partial products supply each wide product.
The high word includes both possible carry bits from the middle limbs.
This subtraction avoids a 129-bit sum even when $n$ approaches $R$.
