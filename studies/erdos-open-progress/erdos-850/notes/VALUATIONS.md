# Height-free restrictions on the gap

Assume throughout that \(1\le x<y\) solve #850. Write \(D=y-x\), \(n_i=x+i\), \(N_i=y+i\) for \(0\le i\le 2\), and put
\[
 g_i=\gcd(n_i,N_i),\qquad A_i=N_i/g_i,\qquad B_i=n_i/g_i .
\]
The primes dividing any of \(A_i,B_i,g_i\) divide both aligned terms. Also \(\gcd(A_i,B_i)=1\). The prime factors of \(A_i\) are precisely the primes with increasing valuation. The argument uses only \(t=2,3\) of the pure-power exclusion \(N_i\ne n_i^t\) in [Chowdhury, First reductions](https://github.com/saajidchowdhury/erdos-850/blob/main/paper.tex). Here are direct checks for these exponents. We have \(x\ge2\), since a positive integer with the prime support of 1 equals 1.

* For \(n=n_i\), \(i<2\), the neighbors \(n+1,n^2+1\) have no common odd prime. Equal supports would force both to be powers of 2, with \(n\) odd and \(n^2+1\equiv2\pmod8\), impossible. For \(n=n_2\), matching \(n-1,n^2-1\) forces \(n+1\) to be a power of 2, so \(n-2>1\) is odd. Yet \(n-2,n^2-2\) have no common odd prime.
* For \(n=n_i\), \(i>0\), matching \(n-1,n^3-1\) forces every prime of \(n^2+n+1\) to divide 3. If 3 divides, \(n\equiv1\pmod3\) and \(n^2+n+1\equiv3\pmod9\), impossible since the factor exceeds 3. For \(n=n_0\), matching \(n+1,n^3+1\) similarly forces \(n^2-n+1=3\) by replacing \(n\) by \(-n\) in the congruences. Then \((x,y)=(2,8)\) fails at offset 2.

## Two positions with more than double growth, one with more than triple

**Proposition 1.** At two or more distinct offsets \(i\), there is a prime \(p\mid n_i\) satisfying \(v_p(N_i)>2v_p(n_i)\). At least one offset has a prime satisfying \(v_p(N_i)>3v_p(n_i)\). Primes exhibiting these strict inequalities at distinct offsets are distinct.

To see this, set \(h=\gcd(x,x+2)\in\{1,2\}\). The aligned terms have matching parity, so \(D\) is even and \(\gcd(g_0,g_2)=h\). Adjacent \(g_i\) are coprime. Each \(g_i\) divides \(D\), giving
\[
 g_0 g_1 g_2=h\operatorname{lcm}(g_0,g_1,g_2)\mid hD .
\]
If no prime exhibits strict growth by a factor \(t\in\{2,3\}\) at \(i\), then \(N_i\mid g_i^t\). Equality would force \(n_i=g_i\), since for every prime of \(g_i\) the minimum defining its valuation would be attained only at \(n_i\). This would give the forbidden pure power. Hence \(N_i\le g_i^t/2\).

For \(t=2\), two such failures at \(i,j\) would yield \(y^2\le (g_i g_j)^2/4\le D^2\). For \(t=3\), three failures would yield \(y^3\le (g_0g_1g_2)^3/8\le D^3\). Both contradict \(D<y\). A prime with increasing valuation at two offsets would have to be 2 at both endpoints. But one of the even upper endpoints has valuation exactly 1, precluding this. This proves the proposition.

## An integer calculation for rational ratios

The following extends the middle-coordinate valuation calculation from [Chowdhury's coordinatewise-divisible case](https://github.com/saajidchowdhury/erdos-850/blob/main/paper.tex) to arbitrary denominators. Define positive integers
\[
 M=\frac{hD}{g_0g_1g_2},\qquad d=h B_0 B_1 B_2 .
\]
For each permutation \(i,j,k\) of \(0,1,2\) one has
\[
 C_i:=\frac{d}{B_i}A_i=d+M n_j n_k .
\]
In particular \(M\ne d\), since equality would give \(N_1=n_1^3\). Reducing modulo the primes of \(A_i\) gives
\[
 \operatorname{rad}(A_1)\mid |M-d|,\qquad
 \operatorname{rad}(A_0A_2)\mid 2M+d .
\]

**Proposition 2.** The following conditions hold without any assumption that \(B_i=1\).

* At a middle prime \(p\) with \(v_p(N_1)>2a\), where \(a=v_p(n_1)>0\), one has \(v_p(M-d)\ge a+1\). If \(v_p(N_1)>3a\), then \(v_p(M-d)=2a\).
* At an endpoint prime \(p\) with \(v_p(N_i)>2a\), where \(a=v_p(n_i)>0\), one has \(v_p(2M+d)=a\) for \(p\ne 3\), and \(v_p(2M+d)\ge a+1\) for \(p=3\). Proposition 1 guarantees at least one such endpoint.
* Even without specifying a growth prime at the middle,
  \[
    \gcd(A_1,M-d)=\gcd(A_1,n_1^2).
  \]
  Consequently, if \(A_1>|M-d|\), a prime with \(v_p(N_1)>3v_p(n_1)\) must occur there.

Indeed, if \(p\mid A_i\), then \(v_p(D)=v_p(g_i)=v_p(n_i)\), so \(p\nmid M\). For odd primes this uses disjointness of the three supports away from 2. For \(p=2\) at an endpoint, the other endpoint has \(v_2(g_{2-i})=1\) because \(\gcd(g_0,g_2)=2\) and both \(g_i\) divide \(D\) with \(v_2(D)=v_2(g_i)\). This cancels the factor \(h=2\) in \(M\). At the middle, \(p\mid A_1\) also implies \(p\nmid h B_0B_2\).

Now \(C_1=d-M+M n_1^2\). Thus at the middle \(v_p(C_1)=v_p(A_1)=v_p(N_1)-a\) and \(v_p(M n_1^2)=2a\). These identities give the stated valuations and the gcd formula. If \(A_1>|M-d|\), then \(A_1\nmid M-d\), so the gcd formula gives \(A_1\nmid n_1^2\). At an endpoint use
\[
 C_0=d+2M+M n_0(n_0+3),\qquad
 C_2=d+2M+M n_2(n_2-3).
\]
Here \(v_p(C_i)\ge v_p(A_i)>a\), whereas the last summand has valuation \(a\) for \(p\ne3\) and at least \(a+1\) for \(p=3\).

## Adjacent quotients

Fix \(i\in\{0,1\}\), put \(j=i+1\), \(n=n_i\), and set
\[
 k=D/(g_i g_j),\qquad H=B_i B_j .
\]
Both are positive integers. They are coprime, since a prime of \(B_i\) or \(B_j\) has its full valuation in \(D\) absorbed by the corresponding gcd. The two adjacent identities are
\[
 B_j A_i=H+k+kn,\qquad B_i A_j=H-k+k(n+1).
\]
In particular \(H\ne k\), since equality forces \(D=n(n+1)\) and \(N_j=(n+1)^2\). A prime of \(A_i\) is coprime to \(kB_j\), and a prime of \(A_j\) is coprime to \(kB_i\). Therefore
\[
 \gcd(A_i,H+k)=\gcd(A_i,n),\qquad
 \gcd(A_j,H-k)=\gcd(A_j,n+1).
\]
For a prime exhibiting strict growth by a factor of two, the corresponding \(H+k\) or \(H-k\) has valuation exactly that of the lower term. Proposition 1 supplies at least one such prime in each adjacent pair.

**Proposition 3.** If both adjacent lower terms divide their upper partners, then
\[
 k=\frac D{n(n+1)}\ge 5,\qquad \omega(k^2-1)\ge 3,
\]
where \(\omega\) counts distinct prime divisors.

Here \(H=1\) and
\[
 c=A_i=1+k(n+1),\quad e=A_j=1+kn,\quad c-e=k,
 \qquad \operatorname{rad}(c)\mid k+1,\quad \operatorname{rad}(e)\mid k-1.
\]
We have \(c,e>1\) and \(\gcd(c,e)=1\). The case \(k=1\) was excluded above. For \(k=2\) the support condition forces \(e=1\), and for \(k=3\) both quotients would be even. For \(k=4\), \(5^u-3^v=4\) with positive exponents forces \(u\) even modulo 3, then \(3^v\equiv5\pmod8\), impossible.

Suppose first that \(k\ge5\) is even and \(\omega(k^2-1)\le2\). Coprimality gives \(k+1=p^a\), \(k-1=q^b\) for distinct odd primes. Thus \(c=p^u,e=q^v\) with \(u,v>0\), yielding three distinct solutions
\[
 p^a-1=1+q^b=p^u-q^v=k
\]
of the signed Pillai equation with nonnegative exponents. By [Scott and Styer, Theorem 3, p. 2](https://arxiv.org/pdf/1112.4548), the only possible exception for odd prime bases and constant at least 5 is \(\{p,q\}=\{3,13\}, k=10\). But \(k+1=11\) is then neither prime power required.

Now let \(k\ge5\) be odd with \(\omega(k^2-1)\le2\). The support must be \(\{2,q\}\) for an odd prime \(q\), since \(c,e\) are coprime and exceed 1. Exactly one of \(k-1,k+1\) is a pure power of 2. The other is twice a positive power of \(q\).

* If \(k-1=2^a\) with \(a\ge2\), then \(k+1=2q^b\), \(c=q^u\), \(e=2^v\). Since \(e\equiv1\pmod k\) and the order of 2 modulo \(2^a+1\) is \(2a\), the exponent \(v\) is a multiple of \(2a\). Indeed any proper divisor of \(2a\) is at most \(a\) and too small. Thus \(e\) is a square with \(\sqrt e\ge k-1\). If \(u\) were even, the difference of squares \(c-e\) would exceed \(k\). For odd \(u\), \(q^u=e+k\equiv1\pmod{2^a}\) forces \(q\equiv1\pmod{2^a}\) by factoring \(q^u-1\) and observing that the cofactor of \(q-1\) is odd. This contradicts \(1<q\le 2^{a-1}+1<2^a\).
* If \(k+1=2^a\) with \(a\ge3\), then \(k-1=2q^b\), \(c=2^u\), \(e=q^v\). The order of 2 modulo \(2^a-1\) is \(a\), so \(a\mid u\), and \(u\ge2a\) since \(c>k+1\). Also \(q^b=2^{a-1}-1\equiv3\pmod4\), whence \(q\equiv3\pmod4\). As \(e=c-k\equiv1\pmod4\), \(v\) is even. Again the difference of squares would exceed \(k\) if \(u\) were even. Thus \(u\), and hence \(a\), are odd. Factoring \(q^b=(2^{(a-1)/2}-1)(2^{(a-1)/2}+1)\) into coprime odd factors forces \(a=3\). Then \(k=7\), \(q=3\), and \(2^u-3^v=7\) modulo 3 forces \(u\) even.

These conditions leave unbounded choices of the gap and supports. Proposition 3 uses the divisibility of the two indicated terms only. Its lower bound on \(\omega\) does not apply to a general pair of rational quotients.

## A cyclotomic restriction on the middle ratio

**Proposition 4.** Suppose \(y+1=2^e(x+1)\) with \(e>0\). Then \(e\) cannot be an odd prime power. Nor can it be \(L\ell^a\) where \(P=2^L-1\) is prime, \(\ell\) is an odd prime and \(a\ge1\), except possibly \((L,\ell)=(2,3)\). Neither endpoint ratio is assumed integral.

Indeed both starts are odd. Every prime of either endpoint divides \(D=(x+1)(2^e-1)\) and is coprime to \(x+1\), so it divides \(2^e-1\). For \(e=\ell^a\), the order of 2 at each such prime is a nontrivial power of \(\ell\). Thus all these primes are 1 modulo \(\ell\), forcing \(x\equiv x+2\equiv1\pmod\ell\), impossible.

For \(e=L\ell^a\), the order divides \(L\) or is a multiple of \(\ell\). Every endpoint prime other than \(P\) is therefore 1 modulo \(\ell\). The preceding contradiction applies if \(P\) is absent. If \(P\mid x+2\), then \(x\equiv y\equiv1\pmod\ell\). Thus \(2^e\equiv1\pmod\ell\), giving \(2^L\equiv1\pmod\ell\) by Fermat's little theorem. Hence \(\ell=P\), and \(x+2\equiv3\pmod\ell\) forces \(P=3\), the stated exception. If \(P\mid x\), then \(x\equiv y\equiv-1\pmod\ell\), so \(P\ne\ell\). The geometric sum \((2^e-1)/(2^L-1)\) is \(\ell^a\pmod P\), and \(P\nmid x+1\), so \(v_P(D)=1\). At least one of \(x,y\) therefore has valuation exactly one at \(P\). Reducing that number modulo \(\ell\) gives \(P\equiv-1\pmod\ell\), contradicting \(P+1=2^L\).
