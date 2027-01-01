# Small digit sums of powers in composite bases

We study positive integers \(n\) and exponents \(k\ge2\), writing \(s_b(N)\) for the sum of the ordinary base-\(b\) digits of \(N\). The bases in the tables are \(6,10,12,15,18,20,24,30,36,48\).

**No positive integer power of exponent \(k\ge3\) has base-twelve digit sum three.** The exponent threshold is sharp since \(5^2=1+2\cdot12\). The proof combines four small-exponent tests, joint congruences for 657 primes and a logarithmic inequality.

We classify digit sum two across ten bases. In base twelve we classify squares of digit sum four when their span is at most 34,559 or the root digit sum is at most 418. For higher powers of sum four we lower the large-prime cutoff from 7369 to 4327. For exponents from 3 through 40 we exclude digit sum six. At sum five only 3, 4, 6 and 8 remain in that interval. The first three occur. The eighth-power case is open above the root bound given below. We also count representations in the first range where carrying is possible. The finite checks are executable. We make no claim of priority.

## Radix and valuation tests

Write \(N=\sum_i d_i b^i\) with \(0\le d_i<b\). Then \(N\equiv s_b(N)\pmod{b-1}\). This is the largest universal modulus for all \(N\), by taking \(N=b\). More generally, for \(m\ge1\),
\[
 N\equiv\sum_{j=0}^{m-1}D_j b^j\pmod{b^m-1},\qquad
 D_j=\sum_{i\equiv j\pmod m} d_i .
\]
For fixed \(s\), every weak composition \(\sum_j D_j=s\) is realizable by distributing the units at distinct positions in the corresponding classes. This gives exactly the residue set of integers of sum \(s\) at that modulus. Intersecting it with the \(k\)-th power residues gives a necessary test for a power. In particular the residues modulo \(b+1\) are exactly \(s-2j\) for \(0\le j\le s\), reduced modulo \(b+1\).

Let \(b=\prod_{p\mid b}p^{\alpha_p}\) and \(n^k=b^t U\), \(b\nmid U\). The local requirements are
\[
 \alpha_p t+v_p(U)\equiv0\pmod k.
\]
Elimination gives \(k\mid\alpha_r v_p(U)-\alpha_p v_r(U)\) for every pair. The following test characterizes all possible shifts at these primes. Put \(g_p=\gcd(\alpha_p,k)\) and \(m_p=k/g_p\). Require \(g_p\mid v_p(U)\). For \(m_p>1\), form
\[
 r_p=-\frac{v_p(U)}{g_p}\left(\frac{\alpha_p}{g_p}\right)^{-1}\pmod{m_p}.
\]
A modulus one imposes no condition. By the generalized Chinese remainder theorem there is a shift precisely when \(r_p\equiv r_r\pmod{\gcd(m_p,m_r)}\) for all pairs. All such shifts are one class modulo \(\operatorname{lcm}_p m_p\). At the other primes one still needs \(k\mid v_p(U)\). The pairwise elimination test alone can lose information, for instance at \(b=36,k=2,U=2\).

## Where carries enter

For a finite multiset of powers let \(c_i\) count the copies of \(b^i\), let \(r=\sum c_i\), and put \(N=\sum c_i b^i\). Start with \(h_0=0\) and take
\[
 h_{i+1}=\left\lfloor(c_i+h_i)/b\right\rfloor,\quad
 d_i=c_i+h_i-bh_{i+1}.
\]
The process terminates and summing gives \(r-s_b(N)=(b-1)\sum h_{i+1}\). Consequently the following statements are exact.

* All multisets of length \(r\) are carry-free precisely for \(r<b\). At any length, equality \(s_b(N)=r\) holds precisely when every \(c_i<b\).
* For fixed \(N\), the possible lengths are exactly \(s_b(N),s_b(N)+b-1,\ldots,N\). Starting with its digits, split any nonunit power into \(b\) copies of the previous power until only ones remain. This constructs every listed length.
* At length \(b\), a carry occurs only for \(b\) identical terms, producing a single higher power. Thus fixed-length multiset representations are still unique there. Nonuniqueness first occurs at \(b+1\), by \(b\cdot1+b^2=(b+1)b\), and persists by adding identical extra terms to both sides.

For any digit sum the canonical expansion is a sum of powers supported on the primes \(S=\{p:p\mid b\}\), hence a sum of positive \(S\)-units. Below \(b\) the raw length alone certifies canonicality. Above that threshold the same equation needs the multiplicity restrictions. The root can have prime divisors outside \(S\). The full expression is therefore not automatically a fixed-group \(S\)-unit equation in all its variables. Carries in the multiplication producing \(n^k\) can occur even when the output digit sum is small.

### Counting representations with one carry

Let \(R_b(N,r)\) count multisets of \(r\) powers with value \(N>0\). Write \(s=s_b(N)\) and \(J=\#\{i\ge1:d_i>0\}\). For every \(b\le r\le 2b-2\),
\[
 R_b(N,r)=
 \begin{cases}
 1 & s=r,\\
 J & s=r-b+1,\\
 0 & \text{otherwise}.
 \end{cases}
\]
Indeed \(r-s\le2b-3\), so the total number of carries is at most one. The only way to reverse one carry is to replace one digit unit at an occupied positive position by \(b\) units one position lower. Each such position gives a different multiset. The bound on \(r\) is optimal because \(b^2\) has a representation of length \(2b-1\) obtained by two successive splits.

More generally, the possible carry vectors for any length are exactly the finitely supported nonnegative integer sequences \(h\) with \(h_0=0\),
\[
 (b-1)\sum_{i\ge1}h_i=r-s,\qquad h_i\le d_i+b h_{i+1}\quad(i\ge0).
\]
In fact \(c_i=d_i+b h_{i+1}-h_i\) recovers the unique input for any such vector. Substitution into the recurrence recovers \(h\). Thus the digit and valuation tests can be applied after normalization at every length.

### Prime components and Witt addition

For each \(p\mid b\) the projections of the radix equation modulo \(b^j\) are equations modulo \(p^{j\alpha_p}\). Their compatible limits give the product of the rings of \(p\)-adic integers by the Chinese remainder theorem. In the \(p\)-typical Witt coordinates the first two ghost polynomials are \(x_0\) and \(x_0^p+p x_1\). Requiring additivity over the integer polynomial ring and then reducing modulo \(p\) gives the second addition coordinate
\[
 x_1+y_1+\frac{x_0^p+y_0^p-(x_0+y_0)^p}{p}.
\]
The quotient has integral coefficients by the binomial theorem. For \(r\) copies of the Witt unit, the second coordinate is \((r-r^p)/p\bmod p\). In ordinary digits the carry at \(d=r\bmod p\) is instead
\[
 \lfloor r/p\rfloor\equiv (r-r^p)/p-(d-d^p)/p\pmod p.
\]
This follows by expanding \(r=d+p\lfloor r/p\rfloor\). The correction distinguishes ordinary digits from Witt representatives. A composite radix step groups \(\alpha_p\) prime digits and includes a unit factor \(b/p^{\alpha_p}\) in each component. Thus there is no single prime Witt carry that begins exactly at \(s=b\). For example three units already carry in the 3-component of radix twelve.

A concrete obstruction on the power side follows from
\((a+pu)^k\equiv a^k+pk a^{k-1}u\pmod{p^2}\).
If \(p\mid k\), then after fixing the root modulo \(p\), its next power digit is forced regardless of the next root digit. This is the local restriction used for cubes modulo 9 below. The exact transition in the raw representation and these prime-component restrictions are complementary.

## Two units of digit sum

**Complete classification.** For the ten bases below and every integer \(k\ge2\), the positive solutions of \(s_b(n^k)=2\) are precisely \(n=n_0 b^j\), \(j\ge0\), with
\[
(b,k,n_0)\in\{(15,2,4),(15,4,2),(18,2,6),(24,2,5),(48,2,7)\}.
\]

**Proof.** Write \(n^k=b^t(1+b^u)\), \(t,u\ge0\). For \(u=0\), any odd prime \(p\mid b\) gives \(k\mid t v_p(b)\), while \(k\mid 1+t v_2(b)\). Elimination gives \(k\mid v_p(b)\). Checking \(t\bmod k\) leaves only base 18 with \(k=2\) and \(t\) odd. For \(u>0\) the two factors are coprime, so each is a \(k\)-th power. Testing \(b+1\le49\) gives the four remaining entries for \(u=1\). In each of those bases the exponents in the factorization of \(b\) have gcd one, forcing \(k\mid t\).

An elementary exclusion applies for \(u\ge2\). If an odd prime \(q\mid k\), then \(x^q=1+b^u\) for some integer \(x>1\). Every prime divisor \(p\) of \(b\) lies in \(\{2,3,5\}\), so \(\gcd(q,p-1)=1\) forces \(x\equiv1\pmod p\). Thus every prime dividing \(1+x+\cdots+x^{q-1}\) divides \(q\). In particular \(q\mid x-1\), and expansion at 1 gives valuation exactly one at \(q\) for the sum. This contradicts its size, strictly greater than \(q\).

It remains to exclude \(y^2=1+b^u\). Even \(u\) gives consecutive positive squares, so \(u\ge3\) is odd. In base 15 the coprime odd integers \(y\pm1\) split the prime powers of \(15^u\), and neither possible pair differs by two. For even \(b\), the consecutive integers \((y-1)/2,(y+1)/2\) split the prime powers of \(b^u/4\). Assign the even member to \(A^u/4\) and the odd one to \(B^u\), where \(AB=b\), \(A\) is even and \(\gcd(A,B)=1\). The required gap is \(|A^u-4B^u|=4\). Both \(A<B\) and \(B=1\) are impossible by size. For the remaining splits the smallest ratio \(A/B\) is \(6/5\), attained in base 30. Since \((6/5)^9>5\), the gap exceeds four for \(u\ge9\). Integer square roots exclude \(u=3,5,7\) in all the even bases. This proves completeness.

**Perfect powers with a misleading raw length.** At length \(b\) the powers that lose digit weight are precisely \(n^k=b^t\) with \(t\ge1\) and \(k\mid t\gcd_{p\mid b}\alpha_p\). At length \(b+1\), in the ten bases of the classification, they are precisely the five families just proved. Each has value at least \(b\), so at least one positive position can be split. The number of representations is the number of occupied positive positions, even when a digit is repeated.

## Divisibility classes for digit sums three and four

**Theorem.** Take \(k\ge2\). Each table entry gives divisors of \(k\) for which \(s_b(n^k)=s\) is impossible, subject only to the three families displayed below. A single divisor suffices. The later three-unit theorem completes the base-twelve row for all exponents at least three.

| Base | \(s=3\) | \(s=4\) |
|---:|:---|:---|
| 6 | 2, 5, 7 | 4 |
| 10 | all exponents | 3 |
| 12 | 3, 4, 5, 7 | 3, 4, 5, 7 |
| 15 | 2, 3, 5 | 3 |
| 18 | 2, 5, 7 | 5, 7 |
| 20 | 2, 3, 5, 7 | 3, 4, 5, 7 |
| 24 | 3, 4, 5, 7, 11 | 5, 7, 11 |
| 30 | 2, 3, 7 | 4, 7 |
| 36 | 2, 3, 5, 7 | 3, 4, 5, 7 |
| 48 | 2, 3, 5, 7 | 3, 5 |

All exceptions have \(s=3\). With \(j\ge0\), they are exactly
\[
(b,k,n)=(24,3,12\cdot24^j),\quad
(48,2,12\cdot48^j),\quad
(48,4,24\cdot48^j).
\]
Outside the table's exclusions, base 24 also gives the explicit ninth powers
\[
(12\cdot24^j)^9=24^{6+9j}(24+3),
\]
of digit sum four.

**Proof and finite certificate.** For each listed divisor \(q\mid k\) we may first test \(q\)-th powers modulo \(b-1\). The decimal case \(s=3\) would require \(n^k\equiv3\pmod9\), impossible since \(3\mid n\) would force \(9\mid n^k\). For all remaining tests write
\[
n^k=b^t W,\qquad W=d+\sum_{i=1}^{s-d} b^{u_i},\qquad d\ge1,\quad u_i\ge1.
\]
Here \(d\) is the first nonzero digit from the right. When \(\gcd(d,b)>1\), replace each \(u_i\) by \(\min(u_i,6)\). For every \(p\mid b\) this preserves \(W\bmod p^6\). The certificate checks \(v_p(W)<6\) in every such truncated case, so these valuations are exact for unbounded exponents. Testing \(t\bmod q\) against \(q\mid t v_p(b)+v_p(W)\) leaves just \(W=3\) for \((b,s,q)=(24,3,3),(48,3,2)\). In these cases \(b=2^a3\), and the full exponent must satisfy \(k\mid at\) and \(k\mid t+1\). Equivalently \(k\mid a\) and \(t\equiv-1\pmod k\), giving exactly the displayed exceptions.

When \(\gcd(d,b)=1\), coprimality makes \(W\) itself a \(q\)-th power. Expand \(d\) into ones and retain one as a constant. For each witness prime \(p\) and common period \(M\) with \(b^M\equiv1\pmod p\), the remaining \(s-1\) exponents can be reduced modulo \(M\) and sorted. Each tuple must give a \(q\)-th power residue, including possibly zero, simultaneously at every witness prime. For example, in base 20 the primes 29 and 71 with \(M=14\) exclude seventh powers for both sums in this coprime case. The lists `MOD` and `ROWS` in `verify_small_sums.py` specify all certificates. The program verifies primality, periods and residue sets directly and eliminates all 68,616 tuples across the coprime tests. This exhausts all digit patterns in the stated classes.

## Three units in radix twelve

**Theorem.** For all positive integers \(n\) and all \(k\ge3\), \(s_{12}(n^k)\ne3\).

If \(k\) has an odd prime divisor \(q\), test a \(q\)-th power with root \(n^{k/q}\). Otherwise \(4\mid k\) and fourth powers suffice. The table above treats \(3,4,5,7\). For \(3,4,7\) the periods are \(6,8,14\), and 3 is absent from the fifth powers modulo 11. For \(q\ge11\) remove the largest radix factor \(12^t\). A core of 3 or \(2+12^i\) with \(i>0\) has \(v_2-2v_3=-2\) or 1, impossible modulo \(q\). Thus the core is coprime to 12 and \(q\mid t\). We need only exclude
\[
 y^q=1+12^b+12^a,\qquad 1\le b\le a.
\]

**Finite range.** Each line of `three_witnesses.txt` lists \(q\) and successive primes \(p\equiv1\bmod q\). The 657 lines cover all primes \(11\le q<4949\), ending at 4943. There are 2,589 distinct witness primes, the largest 42,554,231. Start with the pair \((0,0)\) modulo \(M=1\). For each new prime compute \(m=\operatorname{ord}_p(12)\) and \(M'=\operatorname{lcm}(M,m)\). From each surviving unordered pair \((u,v)\) take all
\[
 i=u+rM,\qquad j=v+sM,\qquad 0\le r,s<M'/M.
\]
Retain the sorted pair modulo \(M'\) exactly when \(z=1+12^i+12^j\) satisfies \(z^{(p-1)/q}\bmod p\in\{0,1\}\). This is the full power test by cyclicity, including zero. Every true pair reduces to a previous pair in some order. Symmetry allows that order to be chosen before lifting, even when the residues coincide.

At the first prime, index the \(m\) distinct powers of 12. For each permissible \(z\) and each \(i\), look up \(z-1-12^i\) to find \(j\). The verifier builds the target set from powers of known \(q\)-th powers until its size including zero equals \(1+(p-1)/q\). It checks primality, coverage and every final empty set. The largest joint period is 105,898,800. The rows for \(47,353,3061\) need just one prime each, respectively \(659,4943,477517\).

**Why joint lifting matters.** For \(q=11\) the primes \(23,2377,3697\) give periods \(11,44,44\) and successive survivor counts \(6,7,0\). Projecting separately modulo 11 leaves \((1,6)\) via the lifts \((1,6),(23,28),(34,28)\) respectively. The last two choices disagree modulo 44. A common pair must pass all three tests. The order of the radix need not be divisible by \(q\), as the one-prime examples illustrate.

With these same lists, the test restricted to witnesses with \(q\mid m\), intersecting their projections modulo \(q\), closes 219 rows. Another 435 retain pairs and three have no eligible witness. These figures concern the specified lists only. They explain why the complete certificate retains the joint period.

**Unbounded range.** For prime \(q\ge4949\) the group of units modulo \(12^b\) has order \(12^b/3\). The \(q\)-th power map is bijective, so \(12^b\mid y-1\) and \(y\ge13\). With \(X=\log y,\ L=\log12,\ Y=\log13,\ D=\log4\), we have
\[
 bL<X,\qquad qX-D<aL<qX,\qquad 0<qX-aL<3\cdot12^{-(a-b)}.
\]
The last estimate uses \(\log(1+u)\le u\) and holds even at \(a=b\). The upper-gap argument below from [Laurent's Theorem 2](https://www.impan.pl/shop/en/publication/transaction/download/product/82485#page=3) gives
\[
 1=\frac{a-b}{a}+\frac{b}{a}< A(q)+\frac{Y}{qY-D}
 \le A(4949)+\frac{Y}{4949Y-D}<0.822 .
\]
The last expression lies in \([0.821141923603,0.821141923604]\). This contradiction uses only the Archimedean estimate. The proof is independent of the four-term registry.

## Duodecimal squares at arbitrary height

Write \(s(n)=s_{12}(n)\). The span of a positive integer is the difference between its highest and lowest occupied base-12 positions.

**Theorem.** Suppose \(s(n^2)=4\) for a positive integer \(n\). If the span of \(n^2\) is at most 34,559 **or** \(s(n)\le418\), then
\[
 n=12^d z,\qquad z\in\{2,42\}\cup\{12^m+1:m\ge1\},\qquad d\ge0.
\]
Every listed root has the required square digit sum. In particular, 20737 and 248833 correspond to \(m=4,5\). This leaves open only roots outside both bounds.

**Normalization.** Divide out the largest power of 12 from the root, preserving its digit sum and the square's span. Continue to denote this primitive root by \(n\). If \(12\mid n^2\), then \(n=6r\) for an odd positive \(r\). Thus \(n^2/12=3r^2\equiv3\pmod{12}\), so \(3r^2=3+12^c\) for some \(c\ge1\). Hence
\[
 ((r-1)/2)((r+1)/2)=12^{c-1}.
\]
The product cannot be 1. The two consecutive positive factors are coprime, so the prime powers \(3^{c-1},4^{c-1}\) must go to different factors. Their difference is 1 only at \(c=2\), giving \(n=42\).

Otherwise the only nonzero square residues at most 4 modulo 12 are 1 and 4. The latter gives \(n=2\). The remaining equation is
\[
 n^2=1+12^a+12^b+12^c,\qquad 1\le a\le b\le c.
\]
As a direct cross-check for short spans the certificate includes all degeneracies by testing \(12^t(1+12^a+12^b+12^c)\) for \(t=0,1\), \(0\le a\le b\le c\le121\). Of 310124 triples per shift, exact integer square roots give precisely 2, 42 and the 60 roots \(12^m+1\), \(1\le m\le60\).

**The larger span certificate.** Lift sorted triples as for the preceding pairs, using square residues including zero. Introduce each prime \(5\le p<3,000,000\) at the first listed period \(M\) with \(12^M\equiv1\bmod p\), if any. One program checks explicit lists, another generates them independently.

| Period \(M\) | 24 | 120 | 240 | 720 | 1440 | 2880 | 8640 | 17280 | 34560 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Surviving triples | 64 | 174 | 432 | 1091 | 2282 | 3975 | 11277 | 26463 | 47413 |

Below span 34,560 the last residues are actual exponents. Exactly 17,279 positive triples have the form \((m,m,2m)\). The remaining 21,181 positive triples all fail square tests at primes from 5 through 107. This last step tests actual exponents, so those primes need no order restriction.

**A gap forces large digits.** Let \(c=2h\). When \(b\le h\), comparison with \((12^h+1)^2\) forces \(a=b=h\). When \(b>h\), put
\[
 j=b-h,\quad \ell=h-j=c-b,\quad r=2j-h,\quad
 P=12^j/2,\quad n=12^h+u.
\]
We prove \(s(n)\ge 1+11(\ell-3)\). The case \(\ell=0\) is immediate, so assume \(1\le j<h\). We have \(0<u<12^h\) and
\[
 2\cdot12^h(u-P)+u^2=12^a+1.
\]
Equality \(u=P\) is impossible modulo 12. If \(u<P\), then \(0<P-u<12^r/8\), forcing \(r\ge1\). Since \(P\) is divisible by \(12^{j-1}\), the digits of \(u\) in positions \(r,\ldots,j-2\) are all 11 by borrowing. Empty intervals contribute zero. There are at least \(j-1-r=\ell-1\) such positions. This gives the stated bound.

If \(u>P\), then \(a>h\). Write \(q=a-h\le j\), \(Q=12^q/2\), and
\[
 \Delta=P+Q-u=\frac{u^2-1}{2\cdot12^h}.
\]
As \(P+1\le u<P+Q\le2P\), we obtain
\[
 12^r/8<\Delta<12^r/2,\qquad
 0< E=\Delta-12^r/8
 =\frac{(u-P)(u+P)-1}{2\cdot12^h}
 <\frac{3}{8}12^{q-\ell}.
\]
The last inequality uses \(u-P<Q\) and \(u+P<3P\). Since \(\Delta\) is a positive integer smaller than \(Q\), we have \(1\le r\le q\). Also \(E\ge1/2\) since \(12^r/8\) is half-integral or integral. Thus \(q-\ell\ge1\).

Subtracting \(\Delta\) from \(P+Q\), a multiple of \(12^{q-1}\), forces digits 11 in positions \(r,\ldots,q-2\). For a second disjoint interval, write \(u=(P+Q-12^r/8)-E\). When \(r\ge2\), the parenthesis is divisible by \(12^{r-2}\) and \(E\) is an integer below \(12^{q-\ell}\). Positions \(q-\ell,\ldots,r-3\) are therefore also 11. This second interval is empty when \(r=1\). Together there are at least
\[
 (q-r-1)+(r-2-q+\ell)=\ell-3
\]
such positions, and the leading digit of \(n\) is 1. This proves the bound. Consequently \(s(n)\le418\) implies \(c-b\le40\) in the even case outside the known family.

**An exact leading block test.** Now let \(c=2h+e\ge362\), with \(e\in\{0,1\}\). Divide the square by \(12^{2(h-180)}\) and take the floor. Its leading block is
\[
 B=12^{360+e}+w(v)+w(u'),\qquad
 w(i)=12^i\ (i\ge0),\quad w(-1)=0,
\]
where \(v,u'\) are the shifted exponents of \(b,a\), respectively, with negative values replaced by \(-1\). The three possible discarded terms sum to less than 1. Exactly
\(\lfloor\sqrt B\rfloor=\lfloor n/12^{h-180}\rfloor\), whose digit sum cannot exceed \(s(n)\).

The certificate enumerates \(-1\le u'\le v\le360+e\), imposing \(v\ge320\) when \(e=0\) by the gap bound.

| Top position | Blocks | Pairs \((v,u')\) giving square blocks | Minimum root prefix sum otherwise |
|---|---:|---|---:|
| 360 | 14022 | (360,358) | 421 |
| 361 | 66066 | (361,360), (361,361) | 810 |

Every square block retains all three positive-exponent terms. This would make \(n^2\) one more than a positive square, which is impossible. All other blocks exceed the root digit budget. Finally, \(42^2=12(3+12^2)\) and the binomial expansion verifies the infinite family. This completes the proof. The finite computations are reproduced by `verify_structure.py`.

## Five and six in radix twelve

**Theorem.** Let \(k\ge3\) and \(n\ge1\).

Put \(\mathcal P=\{5,7,11,13,17,19,23,29,31,37,43,53\}\).

* If \(k\) has a prime factor in \(\{2,3\}\cup\mathcal P\), then \(s_{12}(n^k)\ne6\).
* If \(k\) is divisible by 9, by 16 or by a member of \(\mathcal P\), then \(s_{12}(n^k)\ne5\).
* Among all \(6\mid k\), the solutions of \(s_{12}(n^k)=5\) are precisely \(k=6,\ n=6\cdot12^j\) for \(j\ge0\). This excludes all multiples of 12.
* For \(k=3,4,8\) and sum five, write \(n=12^j x\) with \(12\nmid x\). For cubes, either \(x=3\) or \(\gcd(x,12)=1\) and \(x\ge1+12^{M_3/2}/3\). For fourth powers, either \(x=2\) or \(\gcd(x,12)=1\) and \(x>12^{M_4/2}\). For eighth powers \(\gcd(x,12)=1\) and \(x>12^{M_4/2}\). Here
\[
 M_3=522882672492838007750400000,\qquad
 M_4=119217249328367065767091200000 .
\]
Both small roots occur. The large alternatives are necessary conditions only.

**Corollary.** Suppose every prime factor of \(k\ge3\) lies in \(\{2,3\}\cup\mathcal P\). This includes all \(3\le k\le40\). Sum six is impossible. Sum five requires \(k\in\{3,4,6,8\}\). For primitive part \(x\le12^{10^{26}}\) the complete list of pairs \((k,x)\) for sum five is
\[
 (3,3),\quad (4,2),\quad (6,6).
\]
Indeed after the prime exclusions, \(k=2^i3^j\) with \(i\le3,\ j\le1\). Among multiples of six only six survives. The three displayed pairs work by direct substitution. The bounds on \(M_3,M_4\) exclude all other roots within the stated height. Existence for exponent eight without the height bound remains open.

**Normalization.** Write \(n^k=12^t U\) with \(12\nmid U\), and \(d=U\bmod12\). Then \(1\le d\le s\), where \(s\) is the digit sum. The two valuations are \(2t+v_2(U)\) and \(t+v_3(U)\), each divisible by \(k\). If \(3\nmid d\) then \(k\mid t\). If \(d=6\) then \(U=6\), and the valuations differ from a ratio of two by one, excluding every \(k>1\). For \(d=3\), \(k\mid 2t\), hence \(k\mid t\) for odd \(k\).

For sum five the exceptional digits admit a full analysis. At \(d=3\) we have \(U=3+12^a+12^b\), \(a,b\ge1\). Its 3-adic valuation is one unless \(a=b=1\), when \(U=27\). Indeed, modulo 9 each exponent one contributes 3 and all larger exponents contribute zero. Thus \(k\) divides twice this valuation and the only possibilities are \(k=3,6\) with \(U=27\). They give \(t=3j\) and \(t=6j+3\), respectively. At \(d=4\) the 2-adic valuation of \(4+12^a\) is two except for \(a=1\), when it is four. As \(k\mid t\), only \(k=4,\ U=16\) is possible. The digit two gives \(v_2(U)=1\) with \(k\mid t\), and \(d=5\) gives \(U=5\) with \(k\mid t\), both impossible. The remaining digit one gives \(U=x^k\), \(n=12^{t/k}x\), \(\gcd(x,12)=1\).

**Finite covers.** Modulo 11 the digit sum equals the number. Six is a nonsquare and neither five nor six is a fifth power. For the other tests with \(k\mid t\), remove one unit from the expansion and write
\[
 U=1+\sum_{i=1}^{s-1}12^{e_i},\qquad e_i\ge0.
\]
For each prime \(p\) used at period \(M\), verify \(\operatorname{ord}_p(12)\mid M\). A multiset of residues of the \(e_i\) survives precisely when, for every prime tested so far,
\[
 U^{(p-1)/\gcd(k,p-1)}\bmod p\ \in\ \{0,1\}.
\]
This is the exact power test in a cyclic group with zero adjoined. Enumerate all multisets at the first period. At a multiple of that period lift each entry independently by adding multiples of the old period, then sort and remove duplicates. Every genuine exponent tuple is represented at every level, since its reduction can be permuted into the preceding sorted row even when entries coincide.

The table gives the number of surviving multisets at each successive period. A dash denotes a test no longer needed. The first seven rows are verified by `verify_higher_sums.py`. For the next eight, `upper_witnesses.txt` records the exponent, period and new primes at each level. These 35 levels use 112 distinct primes. One verification enumerates each power subgroup by finding an element of exact order \((p-1)/\gcd(k,p-1)\). Another uses the displayed exponent test. Both include zero.

| \(k\) | Periods | Sum five | Sum six |
|---|---|---|---|
| 3 | 6, 18, 90, 180, 540, 1080 | 9, 18, 3, 9, 6, 3 | 4, 13, 0, -, -, - |
| 4 | 16, 48, 144, 432, 2160 | 1, 1, 1, 1, 1 | - |
| 6 | 6, 18, 90, 180 | 3, 2, 1, 0 | - |
| 7 | 14, 28, 84 | 2, 1, 0 | 14, 3, 0 |
| 9 | 6, 18 | 7, 0 | - |
| 11 | 11, 33, 66, 132 | 132, 79, 0, - | 394, 465, 6, 0 |
| 13 | 26, 78, 156 | 8, 0, - | 19, 4, 0 |
| 17 | 17, 34, 102, 306, 1530 | 318, 281, 256, 3, 0 | 1157, 1673, 1667, 81, 0 |
| 19 | 38, 114, 228 | 541, 9, 0 | 2454, 10, 0 |
| 23 | 23, 46, 138, 414, 2070 | 960, 37, 108, 41, 0 | 5161, 254, 164, 60, 0 |
| 29 | 29, 87, 348, 696 | 1, 0, -, - | 15, 3, 3, 0 |
| 31 | 31, 62, 186, 372, 744 | 1549, 713, 3, 1, 0 | 11451, 10204, 88, 87, 0 |
| 37 | 37, 74, 148, 444, 1332, 6660 | 2472, 1012, 6, 6, 90, 0 | 20533, 15629, 14, 0, -, - |
| 43 | 43, 86, 258, 516 | 3923, 1401, 3, 0 | 38794, 26266, 3, 0 |
| 53 | 53, 106, 212 | 6, 0, - | 52, 1, 0 |

For sum six the small-exponent exclusions do not rely on the valuation differences for last digits three and four being nonzero modulo every exponent. Even exponents and multiples of five are already excluded modulo 11. For an odd prime divisor \(q\) in the table, digit three gives \(q\mid 2t\), hence \(q\mid t\), and digit four gives \(q\mid t\) directly. In either case \(U\) must be a \(q\)-th power. Repeated zero positions in the table include these digits. This also handles the possible valuation cancellation in the cubic case.

The sixth-power row applies only after the case \(t\equiv3\bmod6\) has been separated. Consequently the sixth-power roots are precisely \(6\cdot12^j\), since \(6^6=12^3\cdot27\). Each such root has coprime 2-adic and 3-adic valuations \(2j+1,j+1\), so none is a proper power. Every exclusion propagates to multiples of the tested exponent by \(n^k=(n^{k/h})^h\) for \(h\mid k\).

**Residual gaps.** For sum five and \(d=1\), all four exponents are positive. Write \(c=\min_i e_i\). At period 1080 the cubic survivors are exactly
\[
 (0,0,1,1),\quad (0,1,540,541),\quad (1,540,540,541).
\]
At most two entries can equal one as integers. One or two such entries give \(U\equiv4,7\pmod9\), respectively, impossible for a cube. Thus \(c\ge540\). Since \(x^3\equiv1\bmod12^c\), we have \(x\equiv1\bmod3\). The factor \(x^2+x+1\) is odd and has 3-adic valuation one by substituting \(x=1+3u\). Hence \(12^c/3\mid x-1\), proving the claimed gap since \(x>1\).

The unique quartic survivor at period 2160 is \((0,0,0,1)\). An actual exponent one would give \(U\equiv13\bmod16\), so \(c\ge2160\). This also applies to eighth powers. Put \(C_0=2160\), \(A_0=4^{C_0}/k,\ B_0=3^{C_0}\) for \(k=4,8\). From \(12^{C_0}\mid x^k-1\) we get \(x\equiv\pm1\bmod A_0\) and independently \(x\equiv\pm1\bmod B_0\). Among \(x-1,x+1\) one has 2-adic valuation one, and each further factor \(x^{2^j}+1\), \(j\ge1\), has valuation one at 2 and zero at 3. Exactly one of the first two factors contains 3.

Put \(M=A_0B_0\) and \(h=A_0(2A_0^{-1}\bmod B_0)-1\). The four residues are \(1,M-1,h,M-h\). For \(x>1\) the least possibility is \(\min(h,M-h)\). The integer parts of \(10^5\min(h,M-h)/12^{C_0}\) are 8934 and 3565 respectively, proving both bounds. Finally a sixteenth power would have \(16\mid t\) by normalization and its \(U\) would also be a fourth power. The quartic survivor forces \(U\equiv16\bmod17\) because \(12^{16}\equiv1\bmod17\). A sixteenth power modulo 17 is zero or one, a contradiction.

**Extending the residual gaps.** The same test can continue without storing a full period. From a row modulo \(m\), each entry has only \(M/m\) lifts at the next period \(M\). Compute the powers of 12 only at those lifted exponents. The 32 cubic and 35 quartic steps in `sparse_periods.txt` start from 1080 and 2160 respectively. At every new period \(M\), the surviving cubic rows are exactly
\[
 (0,0,1,1),\quad (0,1,M/2,M/2+1),\quad (1,M/2,M/2,M/2+1)
\]
and the surviving quartic row is \((0,0,0,1)\). The final periods are \(M_3,M_4\). The cubic test modulo 9 again rules out an actual position one, so \(c\ge M_3/2\) and \(12^{M_3/2}/3\mid x-1\). Likewise the quartic test modulo 16 gives \(c\ge M_4\), also for eighth powers.

For \(k=4,8\), the preceding factorization gives \(x\equiv\pm1\pmod{4^{M_4}/k}\). Thus \(x\ge4^{M_4}/k-1>12^{M_4/2}\) since \((4/3)^{10}>16\) and \(M_4/2\ge10\). This proof requires no expansion of an integer of that size. An independent verification enumerates the lifts of identical entries in increasing order with repetitions. For an entry of multiplicity \(j\) there are exactly \(\binom{M/m+j-1}{j}\) such choices. Multiplying these counts gives a separate check on the number of children of each row.

**A limitation of finite congruences.** For \(k=3,4,8\), every modulus \(m\) admits arbitrarily large distinct positive exponents for which \(1+\sum_{i=1}^4 12^{e_i}\) is a \(k\)-th power modulo \(m\) with a root coprime to 12. Write \(m=2^u3^v m'\) with \(\gcd(m',12)=1\). Take sufficiently large multiples of a period of 12 modulo \(m'\), spaced by at least two, and add offsets \((0,0,1,1)\) for cubes or \((0,0,0,1)\) otherwise. The result is 1 modulo \(2^u3^v\), and modulo \(m'\) it is 27 or 16. For \(m'=1\) any period works.

The number 16 is an eighth power modulo every odd prime power. At an odd prime at least one of \(2,-2,-1\) is a square by multiplication of quadratic characters. A square root of \(2\) or \(-2\) gives the required eighth root, and if \(i^2=-1\) then \((1+i)^8=16\). Each nonzero square root lifts since its derivative is a unit. The Chinese remainder theorem gives the desired root, choosing 1 at the base primes. Applying this to a common multiple proves that no fixed finite collection of such tests eliminates the unit branch. These are local solutions only.

## A lower analytic cutoff for four units in base twelve

**Theorem.** For every prime \(q\ge4327\), no positive \(n\) satisfies \(s_{12}(n^q)=4\). The same holds for any exponent having such a prime divisor. The numerical comparison below uses two published logarithm estimates. The finite arithmetic, including every radical and logarithm in the comparison, is certified by rational intervals.

The four-unit reduction follows Victor Logvinovich's [duodecimal digit-sum paper](https://github.com/Dr-Logvinovich/solved-number-theory-problems) (Problem 04). The improvement uses the full parameterized estimate of [Laurent, Theorem 2, pp. 327-328](https://doi.org/10.4064/aa133-4-3) and the independent case of [Bugeaud, Theorem 2, pp. 139-140](https://doi.org/10.1023/A:1015825809661). We dispose separately of the possibility of multiplicative dependence in the latter application.

Write \(n^q=12^d U\), with \(12\nmid U\). For last digits \(4,2,3\), the core \(U\) has \(v_2-2v_3\) equal respectively to \(2,1,-2\). Indeed the possibilities are \(4,2+12^i+12^j,3+12^i\) with positive indices. Thus \(q\mid d\) and the remaining case is
\[
 y^q=12^a+12^b+12^c+1,\qquad a\ge b\ge c\ge1.
\]
Here \(y\) is coprime to 12. Since the unit group modulo \(12^c\) has order divisible only by 2 and 3, raising to \(q\) is bijective there. Thus \(12^c\mid y-1\), so \(y\ge T=12^c+1\). Put
\[
 L=\log12,\quad Y=\log13,\quad D=\log4,\quad Z=\log3,\quad X=\log y.
\]
All logarithms are natural. We have \(qX-D<aL<qX\), whence \(c/a<1/(q-D/Y)\) and \(a>4326\).

### Bounding the lower gap

If \(b=c\), the bound for \(c/a\) suffices. Otherwise \(12^b\mid y^q-T\). Suppose first that \(y,T\) are multiplicatively independent. Apply Bugeaud with modulus \(12^c\), parameters \(g=1\), exponents \(q,1\), and heights \(X,\log T\) in logarithmic units. Both arguments are congruent to 1 modulo \(12^c\), including modulo 4. These facts verify the unit hypotheses, the two local hypotheses and the height minima. The second exponent is one, and the prime exponent is coprime to the modulus. Row 4 of the independent estimate gives, with \(Y_c=\log T\),
\[
 \lfloor b/c\rfloor\le
  \frac{53.6\,X Y_c}{(cL)^4}
  \max\{\log((q/Y_c+1/X)cL)+0.64,\ 4cL\}^2.
\]
Set \(M(q)=\max(4L,\log(q+1)+0.64)\). The maximum above is at most \(cM(q)\). Multiplying by \(c/a\) and using \(X/a<L/(q-D/Y_c)\) gives
\[
 \frac ba\le B(q)=\frac{53.6\,Y\,M(q)^2}{L^3(q-D/Y)}.
\]
For clarity, when \(c=1\) no floor loss occurs. For \(c\ge2\), the lost term is at most \(c/a<1/(q-D/Y)\). Since \(Y_c/c=L+\log(1+12^{-c})/c\) decreases, the saving in the main term covers this loss by
\(53.6\cdot16(Y-\tfrac12\log145)/L>1\).

If the two arguments are dependent, unique factorization gives \(y=z^v,T=z^u\) with \(z\ge2\) an integer and \(u,v\ge1\). Then \(w=vq-u>0\) and raising the congruence to \(u\) gives \(12^b\mid T^w-1\). For \(p=2,3\), the binomial lifting identity gives \(v_p(T^w-1)=v_p(12^c)+v_p(w)\). Indeed, raising a number congruent to 1 modulo \(p\) (modulo 4 at 2) to the power \(p\) adds one to that valuation, and taking a power prime to \(p\) preserves it. Hence \(12^{b-c}\mid w\), while \(w<vq\le qX/\log2<5a\). It follows that
\[
 b/a<1/(q-D/Y)+\log(5a)/(aL)<1/500.
\]
Here the second summand decreases for \(a\ge4326\) and is below \(1/1000\) there. In all cases use \(\max(B(q),1/500)\) as the lower-gap bound. This constant alternative avoids assuming that \(B(q)\) stays bounded away from zero.

### Bounding the upper gap

If \(a=b\), the preceding bound already excludes equality once it is below one. Otherwise
\[
 0<\Lambda=qX-aL<3\cdot12^{-(a-b)}.
\]
The arguments 12 and \(y\) are multiplicatively independent by coprimality. In Laurent's Theorem 2 the field degree parameter is one. Choose
\[
 \rho=5,\quad \mu=14/25,\quad \sigma=(1+2\mu-\mu^2)/2,\quad
 \lambda=\sigma\log5,\quad h=\log(2q\lambda/(6L))+1.81,\quad
 t=h+\log5,\quad H=t/\lambda .
\]
The two height parameters are \(6L,6X\), as required for positive integers. Their product exceeds \(\lambda^2\). We have \(a/(6X)+q/(6L)<2q/(6L)\), and \(h\) exceeds both \(\lambda\) and \((\log2)/2\). These check the theorem's three size conditions.

To form an upper bound, evaluate the following quantities at the smallest admissible \(X=Y\). Let
\[
 P=36LY,\qquad R=\sqrt{1+1/(4H^2)},\qquad \omega=2(1+R),\qquad \eta=R+1/(2H),
\]
\[
 C=\frac{\mu}{\lambda^3\sigma}
 \left(\frac{\omega}{6}+\frac12\sqrt{
 \frac{\omega^2}{9}
 +\frac{8\lambda\omega(\omega\eta)^{1/4}}{3\sqrt{PH}}
 +\frac{4\lambda\omega}{3H}\left(\frac1{6L}+\frac1{6Y}\right)}\right)^2,
 \qquad C'=\sqrt{\frac{C\sigma\omega\eta}{\lambda^3\mu}}.
\]
Define
\[
 E=Ct^2P+\sqrt{\omega\eta}\,t+\log(C't^2P)+Z,\qquad A(q)=E/(qY-D).
\]
For actual \(X\ge Y\), each of \(C,C'\) can only decrease when \(Y\) is replaced by \(X\). The product \(P\) increases by \(r=X/Y\). At fixed \(q\), the numerator supplied by Laurent plus \(Z\) therefore grows by at most \(r\), since \(\log(rJ)\le r\log J\) for \(J\ge e\). Here \(J=C't^2P>e\), as also follows from \(t>10,\ P>200,\ \omega>4,\ \eta>1,\ \lambda<2\) and \(C\ge\mu\omega^2/(9\lambda^3\sigma)\). Meanwhile \(qX-D\ge r(qY-D)\). Comparing the lower bound for \(\log\Lambda\) with its upper bound gives
\((a-b)/a<A(q)\).

For uniformity, as \(q\) grows, \(H\) increases and \(\omega,\eta,C,C'\) decrease. From any starting point freeze those four factors at their starting values for an upper bound. Since \(dt/dq=1/q\) and \(t>10\), the terms \(t^2,t,\log(C'Pt^2)\) divided by \(qY-D\) all decrease. For the last term use \(2/t<\log(C'Pt^2)\) with frozen \(C'\). The two branches of \(B\) decrease by the same derivative test with \(1/(q+1)\), since the logarithm on its active branch exceeds two. Thus for \(q\ge4949\) a single upper endpoint proves
\[
 1=(a-b)/a+b/a\le A(q)+\max(B(q),1/500)<1,
\]
a contradiction. The same comparison at \(a=b\) uses zero for the first gap.

### Using the two lowest positions

It remains to consider the 71 primes \(4327\le q<4949\). If \(b<144\), then \(a>q-1\), so \(A(q)+144/(q-1)\) bounds the sum of the gaps. If \(b\ge144\), we claim \(y\ge12^{128}\). This follows immediately for \(c\ge128\). Otherwise put \(m=12^{144}\), so \(\varphi(m)=m/3\). The two lowest terms give the residue
\[
 y\equiv(1+12^c)^{d_q}\pmod m,\qquad d_q q\equiv1\pmod{m/3}.
\]
For every prime in this range and every \(1\le c<128\), the least nonnegative residue is at least \(12^{128}\). The same check at 7369 gives 9,144 tests in all. Modular exponentiation and an independent lifting calculation certify these bounds.

Let \(A_*(q)\) denote the upper-gap formula with \(128L\) in place of \(Y\) throughout. The same scaling and monotonicity proof applies. Keep \(Y=\log13\) in \(B\), which also controls the height of \(1+12^c\) per unit of \(c\). At both arguments below \(B>1/500\). The first row suffices throughout the finite prime range by monotonicity of both \(A_*+\max(B,1/500)\) and the short-gap comparison.

| \(q\) | \(A(q)+144/(q-1)\) | \(A_*(q)+B(q)\) |
|---:|---:|---:|
| 4327 | [0.949141870932, 0.949141870933] | [0.998725325557, 0.998725325558] |
| 7369 | [0.612058131565, 0.612058131566] | [0.635776703003, 0.635776703004] |

Both cases contradict the gap identity. The second row is a pointwise improvement. The infinite tail uses the preceding argument from 4949, with no extrapolation of the modular root checks.

### Exact comparison and order corrections

Each interval below is rounded outwards to twelve places. The comparison at 4948 concerns the formula alone and makes no claim of an optimal cutoff over other parameter choices.

| Argument | Upper-gap expression \(A\) | Lower-gap expression \(B\) | Sum |
|---:|---:|---:|---:|
| 4948 | [0.821075181429, 0.821075181430] | [0.178925087812, 0.178925087813] | [1.000000269242, 1.000000269243] |
| 4949 | [0.820939840511, 0.820939840512] | [0.178888930077, 0.178888930078] | [0.999828770588, 0.999828770589] |
| 5000 | [0.814101917970, 0.814101917971] | [0.177064065731, 0.177064065732] | [0.991165983702, 0.991165983703] |
| 7369 | [0.592514157624, 0.592514157625] | [0.120137001075, 0.120137001076] | [0.712651158700, 0.712651158701] |

At 7369, the original sum lies in [0.999614744615, 0.999614744616]. Even minimizing over all eleven rows of Laurent's Corollary 2 leaves \(m=10\) optimal there. For \(q=50000,10^5,10^6,10^8,10^{12}\) the minimizers are respectively \(10,12,14,18,28\). The independent constant alone with row 10 gives [0.970028766738, 0.970028766739] at 7369. The full estimate raises the margin to more than 0.287348. The modular root calculation increases the margin past 0.364223 at this prime. Of the original 934 primes from 7 through 7351, the uniform estimate covers 276 and the modular root calculation covers another 71. This leaves 587 rows ending at 4297. We do not replay the original four-term registry below 4327 or use it for the new range.

For the original \(c=1\) comparison, \(\log((q+1)L/Y)+0.64\) crosses \(4L\) between 11285 and 11286. Replacing \(q+1\) by \(q\) translates the crossing by one. The plus-one version is justified by \(q/Y+1/X\le(q+1)/Y\). Dropping the one from that upper bound would require a separate argument. The original Laurent bracket crosses 10 between 18715 and 18716.

For cubes the orders of 12 at \(19,37,157,1801,80749\) are \(6,9,3,18,9\), respectively. In particular \(12^3-1=11\cdot157\) and \(12\not\equiv1\bmod157\). All five orders divide 18. For fourth powers the orders at \(5,13,29,89,233\) are \(4,2,4,8,8\). The joint tests eliminate all \(18^3+8^3=6344\) ordered triples including zero power residues. Deleting each prime in turn gives \(48,102,69,36,12\) survivors for cubes and 12 per deletion for fourth powers. These certify irredundancy within those lists.

The analytic verifier reduces a logarithm by powers of two to \(1\le x\le2\), takes \(z=(x-1)/(x+1)\), sums \(2z^j/j\) over odd \(j\le103\), and bounds the tail by \(2z^{105}/(105(1-z^2))\). It encloses radicals by integer square roots on a rational grid, rounding every operation outwards. These checks concern the arithmetic of the published inequalities. Their underlying theorems remain external mathematical inputs.

## A separation theorem for five and six units

Let \(s\in\{5,6\}\) and \(q\ge5000\) be prime. If \(s_{12}(n^q)=s\), then after removing a power of 12 from \(n\) we have
\[
 y^q=1+\sum_{i=1}^{s-1}12^{e_i},\qquad 1\le e_1\le\cdots\le e_{s-1}=a.
\]
Necessarily
\[
 e_1<a/4999,\qquad e_2<0.178a,\qquad e_{s-2}>0.185a .
\]
In particular the two indicated interior positions differ by more than \(0.007a\). This is a necessary condition at arbitrary height.

To see the normalization, use the digit analysis for sum five above. At sum six the digits two and six are again impossible. For digit three, \(U=3+\sum_{i=1}^3 12^{u_i}\) with positive exponents. Unless precisely two exponents equal one, \(v_3(U)=1\) by reduction modulo 9. Otherwise \(U=27+12^u\), \(u\ge2\), and \(v_3(U)\le3\), including \(u=3\). For digit four, \(U=4+12^u+12^v\) has \(v_2(U)\le5\). If exactly one exponent equals one, inspect \(16+12^v\) for \(v\ge2\). In the other cases the valuation is two. The differences for these digits belong respectively to \(\{-2,-4,-6\}\) and \(\{2,4,5\}\). They exclude both digits for prime \(q>6\). The small exponents above use separate tests. Digit five gives \(y^q=5+12^a\) with \(y\equiv5\pmod{12}\), since \(q\) is odd. The candidate \(y=5\) fails modulo 5, so \(y\ge17\).

In all remaining cases use \(D'=\log6,\ Z'=\log5\) in place of \(D,Z\). For digit one the lower-gap proof uses \(T=1+12^{e_1}\), \(12^{e_2}\mid y^q-T\), and \(y\ge T\). It only needs this divisibility, even with repeated exponents. The upper-gap proof uses \(b=e_{s-2}\) when \(a>b\), with remainder at most \(5\cdot12^b\). At digit five take \(b=0\) and remainder 5, so the upper-gap ratio would be one.

Rational bounds derive the rounded constants directly from the certified 5000 row. We have \(D'<2,\ Z'-Z<1,\ Y>2\), and \((qY-D)/(qY-D')<5000/4999\). The new upper-gap bound is below \(0.814102\cdot5000/4999+1/9998<0.815\), eliminating digit five. The lower-gap bound is below \(0.177065\cdot5000/4999<0.178\), with the dependent case still below \(1/500\) since \(a>4999\). Finally \(y>12^{e_1}\) gives \(e_1/a<1/(q-D'/Y)\). These inequalities prove the assertion.

**Unconditional normalization for sum six.** If a solution with \(k\ge2\) exists, all prime divisors \(q\) of \(k\) are at least 41 by the small-exponent exclusions. The preceding valuation argument leaves digits one and five. At digit five the core must be \(5+12^a\), a \(q\)-th power. For \(17\le q<4949\) the same witness lists as for sum three eliminate this possibility for all 655 primes by lifting one position and testing \(5+12^i\). For \(q\ge4949\), use the upper-gap argument with \(b=0\), \(D'=\log6,\ Z'=\log5\). The bound is at most \(0.820940\cdot4949/4948+1/9896<0.822\), whereas the ratio is one. Consequently \(k\mid t\) and the normalized core must have last digit one for every such \(k\).

### Stronger separation from the two lowest positions

For **every prime \(q\ge4327\)**, the normalized positions at either sum must satisfy
\[
 \frac{e_{s-2}-e_2}{a}>
 \begin{cases}
 0.36418 & q=7369,\\
 0.00875 & q\ge5000,\ q\ne7369,\\
 0.001 & 4327\le q<5000 .
 \end{cases}
\]
In particular the two indicated interior positions cannot coincide. At sum five they are consecutive in the sorted list. At sum six another position may lie between them.

Indeed the normalization just proved applies, and \(a>q-1\) since \(X\ge Y>\log6\) and \(Y>L\). If \(e_2<144\), use \(144/(q-1)\) for the lower gap. Otherwise the congruence modulo \(12^{144}\) depends only on \(1+12^{e_1}\). The same height tests at 4327 through 4948 and at 7369 apply without change. For the eight additional primes in \([4949,5000)\), another 1016 inversions certify \(X\ge128L\) in this case. Each is also checked by lifting one base-twelve digit at a time.

Let \(S\) be the four-term upper endpoint for the sum of the outer ratios, using the appropriate short or long case, or the uniform estimate at 5000. Changing \(D\) to \(\log6\) and \(Z\) to \(\log5\) bounds the new outer sum by
\[
 S+\frac{0.41 S+0.52}{2.5q-2}.
\]
In fact the decrease in the denominator is \(\log(3/2)<0.41\), the increase in the upper numerator is \(\log(5/3)<0.52\), and \(Y>2.5\). The independent lower estimate has the same denominator ratio after multiplication by \(Y\). The dependent estimate stays below \(1/500\) using \(a>4326\) and \(L+(\log6)/4326<5\log2\). Scaling an unchanged short-gap or dependent bound upwards is harmless. This argument also covers equal extreme exponents by using zero for a vanishing upper gap and \(e_1/a<1/(q-1)\) when \(e_1=e_2\).

| Starting argument | Four-term upper endpoint \(S\) | Certified lower bound on the interior ratio |
|---:|---:|---:|
| 4327, short | 0.949141870933 | 0.050774069322 |
| 4327, long | 0.998725325558 | 0.001188735060 |
| 5000, uniform | 0.991165983703 | 0.008759894193 |
| 7369, short | 0.612058131566 | 0.387900015941 |
| 7369, long | 0.635776703004 | 0.364180916580 |

The 7369 comparison is pointwise. Monotonicity gives the other ranges, with the finite height checks required only below 5000.

**Consequences for raw sums.** In base twelve, a length of 14 can misstate the digit sum only at true weight three. Thus no power of exponent at least three represented by 14 terms can suffer a carry in that representation. At lengths 16 and 17 the only misleading weights are five and six respectively. For \(3\le k\le40\), length 17 therefore certifies the true digit sum on powers, while at length 16 and primitive root at most \(12^{10^{26}}\) the only exceptions are the three pairs in the corollary, with arbitrary radix shifts. Each exceptional power has an occupied positive position, so each admits such a representation.

## Verification and scope

Run each of the following files with Python 3 and options `-I -B`, then `-I -O -B` and `-I -B -W error`. The two files of higher-sum tests are `upper_witnesses.txt` and `sparse_periods.txt`. Each line gives a power exponent, a new common period and the primes to introduce. The three-term witness lists are in `three_witnesses.txt`. The script `check_modes.sh` compares the outputs byte for byte and rejects nonempty standard error or bytecode caches. The certificate consists of explicit proofs together with executable finite checks. The proof arguments for unbounded ranges are mathematical deductions, without a proof-assistant formalization.

| Program | Finite evidence |
|---|---|
| verify_small_sums.py | Factor splits, power residue tests, all table rows for sums three and four |
| verify_three.py | Joint lifting for all 657 prime exponents |
| verify_sum3_independent.py | Independent order reduction, subgroup construction, joint lifts, small exponents and direct search |
| verify_projection.py | Separate projections and their loss of information |
| verify_residues_independent.py | Independent checks of the numerical witness lists for small and higher sums, plus a ten-base search |
| verify_spec_families.py | Direct family examples and modular checks |
| scan_composite_bases.py | Supplementary bounded census, including base 14 |
| verify_structure.py | Square span census, modular lifts and leading-block minima |
| verify_extensions_independent.py | Second implementation of the pair, single-position and square checks |
| verify_strong_bounds_independent.py | Leading blocks, ordered quartic lifts and simultaneous sign constraints |
| verify_gap_independent.py | Independent interval computations and modular roots |
| verify_higher_sums.py | Congruence checks, order tests and all stages of the multiset lifts |
| verify_analytic.py | Interval comparisons, parameter switches, prime counts and small covers |
| verify_composite_base_independent.py | Ten-base search through 250,000 for exponents 2 through 13, multiset censuses, small covers and independent interval checks |
| verify_frontier.py | Eight further paired covers, 67 period lifts, separation and single-carry multiplicities |
| verify_upper_independent.py | Second computation of all 35 stages for the eight paired covers |
| verify_sparse_independent.py | Ordered lifts of repeated entries and an independent count of radix representations |
| verify_separation_independent.py | Rational corrections and digitwise lifting of additional modular roots |
| verify_carries.py | Tests of the length law, shift compatibility, Witt correction and prime lifts |

The file `VERIFICATION_SHA256.txt` records the program digest, the common output digest and the filename for each completed three-mode test. The supplementary scan has its own base list. The stated theorems use the ten bases in the opening paragraph.

A separate implementation checked the small exponents and all 657 rows, including a direct test of the three single-prime covers. An independent search through \(n\le100000,\ 2\le k\le13\) found digit sum three only at \(k=2\), with primitive roots \(5,6,17\) in this range. A second search through primitive roots up to \(250000\) and exponents \(3,4,8\) for sum five found only the cube of 3 and the fourth power of 2.

The claims leave unrestricted squares of large span and root digit sum open, as well as the high coprime alternatives at sums five and six. None of the finite searches is used to infer absence beyond its explicitly proved reduction.
