# Index three on rows of the form twice a square

## Results

Write $c=n-j$. A bad pair here means $4\le j\le n/2$ and no odd prime divides both $\binom n3$ and $\binom nj$.

* If a bad pair has $n=2L^2$, then $L$ is even. Each of $L-1,L+1$ must have at least two distinct prime factors, with at least two different residues of $j$ on their full prime powers. The quantitative restriction below excludes a single residue on any sufficiently large divisor of either neighbor.
* For $n=2^{2k+1}$, a bad pair requires at least five distinct prime factors in $(n-2)/2$. Even after deleting all prime powers with base $p\le\sqrt k$ from each neighbor of $2^k$, both neighbors must still have at least two different residue labels.
* Exact finite calculation excludes every bad pair for $n=2^h$ with $3\le h\le201$, including even exponents. This calculation concerns $i=3$ only.

These results do not give an upper bound for $h$. The starting idea of grouping primes by residues is from the [Plasma residue-group note](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_residue_groups), which obtains three nonempty groups on arbitrary cubic rows. The proof below is self-contained. No priority claim is made.

## Congruences

For $p$ prime and $0\le j\le n$, counting multiples of $p^a$ in factorials gives
\[
 v_p\binom nj=\sum_{a\ge 1}{\bf 1}_{j\bmod p^a>n\bmod p^a}.
\]
Indeed, each floor difference in the factorial quotient is exactly this indicator. Suppose the pair is bad and $P=p^a$ is the full power of an odd prime in $n-r$, $r\in\{0,1,2\}$. Unless $P=3$, the prime divides $n(n-1)(n-2)/6$. Thus both $j\bmod P$ and $c\bmod P$ are at most $r$. For $r=2$ this conclusion also holds when $P=3$, simply because all residues are at most two.

For $n=2L^2$, $3\nmid n-1$. Thus for either $J=j$ or $J=c$ the quantity
\[
 K=\frac{J(n-J)}{n-1}
\]
is an integer. Every full prime power of $n-1$ divides $J$ or $n-J$. Also the odd part $u$ of $n$ is a square, so $u\mid J$ because its three-part cannot be exactly three. If $L$ is odd, then $j=L^2$ since $u=L^2$ and $j\le L^2$. But $(2L^2-1)\nmid L^4$ for $L\ge2$, a contradiction.

Henceforth take $L$ even. Let $M=L^2-1=(n-2)/2$, which is odd. On each full prime power $P$ of $M$, let $b\in\{0,1,2\}$ be the residue of $J$. Then
\[
 K\equiv b(2-b)\pmod P,\qquad
 K-1=\frac{(J-1)(n-J-1)}{n-1}.
\]
In particular, for the middle label $b=1$ one has $P^2\mid K-1$, since both numerator factors are divisible by $P$. Switching $J$ exchanges labels zero and two while fixing one.

The finite base $2\le L\le9$ is covered by [check.py](check.py), which checks all 260 admissible pairs by exact binomial gcds, Legendre's formula and digit comparison. The common odd prime sets agree and are all nonempty. See [check.txt](check.txt).

## Bounding the size of a divisor with a common residue

Suppose $L\ge10$. Choose $\epsilon=\pm1$ and put $H=L+\epsilon$, $N=L-\epsilon$. The neighbors $H,N$ are odd and coprime. Let $q>1$ be the product of any nonempty selection of full prime powers of $H$ with the same label, and put $D=H/q$. We prove
\[
 \boxed{N<171D^5,\qquad N<5D^3\text{ for the middle label}.}
\]
Since $qD=H\equiv2\epsilon\pmod N$, we have $D^2q^2\equiv4\pmod N$.

**Middle label.** Here $d=(K-1)/q^2$ is a positive integer. Using $J(n-J)\le n^2/4$ gives
\[
 d\le \frac{(n-2)^2}{4(n-1)q^2}<\frac{n}{4q^2}<D^2,
\]
where $H\ge9L/10$. Let $E,F,G$ be products of the prime powers of $N$ with labels zero, one and two, respectively. Since $qF$ has the middle label, $F^2\mid d$. We have $EG\mid K$, hence $EG\mid D^2+4d$. It follows that $N=EFG\le\sqrt d(D^2+4d)<5D^3$.

**Outer label.** Choose the orientation so that $q\mid J$ and use $E,F,G$ for the three products on $N$ in this orientation. Put
\[
 d=\frac{2J-K}{q^2}=\frac{J(n+J-2)}{q^2(n-1)}.
\]
This is a positive integer. Both $J$ and $n+J-2$ are multiples of $qE$ and $\gcd(qE,n-1)=1$, so $E^2\mid d$. As $J\le n-4$,
\[
 d<\frac{2n}{q^2}\le4(10/9)^2D^2<5D^2.
\]
On the factors of $N$ we have $q^2d=2J-K\equiv b^2\pmod P$. Multiplying by $D^2$ thus gives
\[
 F\mid D^2-4d,\qquad G\mid D^2-d.
\]
Here $D^2-4d\ne0$ by oddness. We next exclude $d=D^2$.

If $d=D^2$, then $2J-K=H^2$. As $u\mid J$ and $u\mid K$ while $\gcd(u,H)=1$, this forces $u=1$. Consequently $L$ is a power of two, $M\equiv7\pmod8$ and $8\mid n$. Also $J$ is odd, by the displayed formula for $d$, whence $K\equiv J^2\equiv1\pmod8$. Each middle prime power $P$ of $M$ satisfies $H^2\equiv1\pmod P$, so it divides $N$ and then divides $4-1=3$. Every other prime power of $M$ divides $K$. Thus $M\mid3K$. But $0<K\le n^2/(4(n-1))<2M/3$ for $n\ge200$, so $M=3K$. Their residues mod eight disagree.

We now obtain
\[
 N\le\sqrt d\,|D^2-4d|\,|D^2-d|
 <\frac94D\cdot19D^2\cdot4D^2=171D^5.
\]

For the outer case the estimate can also be sharpened to $N\sqrt{u}<171D^5$. Indeed, $u\mid2J-K$, $u$ is coprime to $qE$, and $E^2\mid d$, so $uE^2\mid d$.

**No entire neighbor can have a single label.** For $D=1$ the middle case is already impossible. For the outer case $d<5$. If $J$ is even then $8\mid J(n+J-2)$ since its two factors are even and exactly one is divisible by four. The denominator $q^2(n-1)$ is odd. If $J$ is odd then $d\equiv1-(J-1)^2\pmod8$, so $d=1$ is the only possible value below five. This is the excluded case $d=D^2$. It follows that each neighbor must have at least two labels.

## Odd powers of two

Put $L=2^k$. The finite check below excludes $1\le k\le42$. For $k\ge43$ exactly one of $H=L\pm1$ is divisible by three. Its three-part is $D=3^{1+v_3(k)}\le3k$. To see this, apply the binomial expansion to $(-2)^k-1$. Raising a number congruent to one mod three to an exponent coprime to three preserves the valuation of its difference from one, and cubing increases that valuation by one, since $a^2+a+1\equiv3\bmod9$ for $a\equiv1\bmod3$.

We have $2^k-1>171(3k)^5$ at $k=43$ by integer comparison, and the left side more than doubles per step whereas $(44/43)^5<2$. Thus $H/D>1$ and $N>171D^5$. The common-residue inequality forces $H/D$ to have at least two labels. Including three, $H$ needs at least three different prime factors. The opposite neighbor needs at least two by the preceding result. They are coprime, giving the stated bound of five.

### Two large prime factors on each side

In fact each neighbor must have two distinct prime divisors exceeding $\sqrt k$, with different labels. The calculation through $h=201$ excludes $k\le100$, so take $k\ge101$. For either choice of $H$, let $D$ be its part supported on primes $p\le\sqrt k$.

For each such $p\mid H$, let $e$ be the order of two modulo $p$. Then $e\mid2k$ and $e\mid p-1$, giving
\[
 v_p(H)=v_p(2^{2k}-1)=v_p(2^{p-1}-1)+v_p(k).
\]
For this equality, if $a\equiv1\bmod p$ then raising $a$ to a power prime to $p$ preserves $v_p(a-1)$ by the geometric sum. Raising to $p$ increases it by one since in $(1+(a-1))^p-1$ the first term has valuation $v_p(a-1)+1$ and every later term has larger valuation for odd $p$. Apply these facts to $a=2^e$ and the exponents $2k/e$ and $(p-1)/e$. Thus
\[
 D\le k\prod_{3\le p\le\sqrt k}p^{v_p(2^{p-1}-1)}
\]
with the product over odd primes. For $101\le k\le120$ this gives $D\le120\cdot105$, and for $121\le k\le255$ it gives $D\le255\cdot15015$. Indeed $2^{p-1}$ reduced mod $p^2$ for $p=3,5,7,11,13$ gives $4,16,15,56,40$, respectively. The bounds suffice since $171(120\cdot105)^5<2^{101}-1$ and $171(255\cdot15015)^5<2^{121}-1$.

For larger $k$, the prime power in each product factor divides one of $2^{(p-1)/2}\pm1$, so is bounded by $2^{(p+1)/2}$. Summing the exponents over all odd integers from three to $\sqrt k$, and writing $m=\lfloor(\sqrt k-1)/2\rfloor$, gives
\[
 \sum_{i=1}^{m}(i+1)=\frac{m(m+3)}2
 \le\frac{k+4\sqrt k-5}{8}\le\frac{5k}{32}.
\]
Now $171D^5\le171 k^5 2^{25k/32}<2^k-1$. The strict inequality holds at $k=256$ by direct comparison, and the upper bound grows per step by a factor at most $(257/256)^5 2^{25/32}<2$, while $2^k-1$ more than doubles. Consequently $H/D>1$ and $N>171D^5$ in every case. Hence $H/D$ must have at least two labels, proving the assertion.

## Finite power-of-two verification

Run from this directory.

    python3 -B check.py
    python3 -B powers.py 201

The recorded output files are [check.txt](check.txt) and [powers.txt](powers.txt). The power table columns are $h$, number of distinct prime divisors of $M$, CRT residues checked, subsets of prime powers, and quadratic candidates tested. The calculation uses two methods.

1. For $n=2^h$, $h$ odd from three through 85, [powers.py](powers.py) checks all $3^{\omega(M)}$ CRT residues for $j$ modulo $M$, $M=2^{h-1}-1$. In $4\le j\le M+1$, residues zero and one have lifts $M,M+1$ which the code checks explicitly. All others occur only at their least nonnegative representative, if admissible. Every candidate must satisfy $(n-1)\mid j(n-j)$ as $3\nmid n-1$.
2. For every $3\le h\le201$, let $\lambda=\gcd(3,n-1)$, $T=\lambda j(n-j)/(n-1)$. This is integral even if a single factor of three is inactive. For the product $B$ of middle prime powers in $M$, put $A=M/B$. The congruences at $M$ imply $A\mid T$ and $B^2\mid T-\lambda$ because $T-\lambda=\lambda(j-1)(n-j-1)/(n-1)$. The verifier enumerates every such subset and all $r=T/A$ satisfying
\[
 Ar\equiv\lambda\pmod{B^2},\qquad
 \lambda< Ar\le\frac{\lambda n^2}{4(n-1)}.
\]
   It reconstructs $j$ from $j(n-j)=Ar(n-1)/\lambda$ by an integer square test, retaining only $4\le j\le n/2$ and $M\mid j(j-1)(j-2)$. No column survives.

The factor hints in [hints.json](hints.json) are untrusted. The checker verifies all products and recursively proves primality. For each proposed prime $p>2$ and each prime factor $q$ of $p-1$, it finds an $a$ with $a^{p-1}\equiv1\bmod p$ and $\gcd(a^{(p-1)/q}-1,p)=1$. The order of $a$ modulo every prime divisor of $p$ therefore contains the full $q$-part of $p-1$. Consequently each such divisor is at least $p$, proving primality. Recursion terminates at two. The checker reconstructs $M$ by multiplying the components indexed by divisors of $h-1$ and verifies that the product of all full prime powers is exactly $M$.

To regenerate hints, the optional [generate_factors.py](generate_factors.py) uses GNU factor and four seeds for exponents 137, 149, 173 and 193 from the [PlanetMath factor table](https://planetmath.org/tableoffactorsofsmallmersennenumbers). Run it with argument 200. The finite conclusion depends only on the verified arithmetic.

For complementary estimates valid whenever four divides the row, see [bounds for residue groups](groups.md).
