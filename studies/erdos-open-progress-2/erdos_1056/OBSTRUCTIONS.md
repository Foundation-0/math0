# Obstructions for blocks of bounded length, and a density bound for $M(p)$

Notation as in [REDUCTION.md](REDUCTION.md). For a finite nonempty $S\subset\mathbb Z$ put
$$
P_S(X)=\prod_{s\in S}(X+s)-1\in\mathbb Z[X],
$$
a monic polynomial of degree $|S|$. Three equal factorials $x!\equiv(x+a)!\equiv(x+a+b)!$ with $1\le x$ and $x+a+b<p$ say exactly that $x$ is a common root modulo $p$ of $P_S$ and $P_T$ with $S=\{1,\dots,a\}$, $T=\{a+1,\dots,a+b\}$.

## 1. Three unit blocks at one complex point

**Theorem E.** Let $z\in\mathbb C$ and integers $c_0<c_1<c_2<c_3$. The three equalities
$$
\prod_{c_0<c\le c_1}(z+c)=\prod_{c_1<c\le c_2}(z+c)=\prod_{c_2<c\le c_3}(z+c)=1
$$
cannot all hold.

*Proof.* If every factor of a block had modulus greater than one, so would the product. So block $t$ contains some $d_t$ with $|z+d_t|\le1$, and $d_1<d_2<d_3$. From $|\operatorname{Re}z+d_t|\le1$ we get $d_3-d_1\le2$, hence $d_3=d_1+2$, $d_2=d_1+1$, $\operatorname{Re}z+d_1=-1$ and $\operatorname{Re}z+d_3=1$. Then $1\ge|z+d_3|^2=1+(\operatorname{Im}z)^2$ forces $\operatorname{Im}z=0$, so $z+d_2=0$ and the middle product vanishes. $\square$

This is `no_three_unit_blocks` in [lean/ThreeBlocks.lean](lean/ThreeBlocks.lean).

**Corollary F.** Fix lengths $L_1,L_2,L_3\ge1$, put $s_0=0$, $s_t=L_1+\dots+L_t$ and $Q_t=P_{\{s_{t-1}+1,\dots,s_t\}}$. There is a nonzero integer $D(L_1,L_2,L_3)$ such that a common root of $Q_1,Q_2,Q_3$ modulo $p$ forces $p\mid D$. Hence for each $L$ only finitely many primes admit three adjacent unit blocks of lengths at most $L$.

*Proof.* By Theorem E the $Q_t$ have no common complex root, so they are coprime in $\mathbb Q[X]$. Clear denominators in a Bézout identity $\sum U_tQ_t=1$ to get $\sum\tilde U_tQ_t=D\ne0$ in $\mathbb Z[X]$ and evaluate at the common root. $\square$

[checks/corollary_f.py](checks/corollary_f.py) takes $D$ to be the gcd of the three pairwise resultants and confirms, for all $27$ patterns in $\{1,2,3\}^3$ against primes below 1500 and all $125$ patterns in $\{1,\dots,5\}^3$ against primes below 700, that every prime with a common root divides $D$. Exceptional primes occur in only four of the 125 larger patterns, $23$ three times and $347$ once.

## 2. Two blocks already suffice

**Theorem 2.** Let $S\ne T$ be finite nonempty subsets of $\mathbb Z$, $a=|S|$, $b=|T|$, $D=\max(S\cup T)-\min(S\cup T)$ and $R=\operatorname{Res}(P_S,P_T)$. Then
$$
1\le|R|\le\big((D+1)^b+1\big)^a .
$$
If $P_S$ and $P_T$ have $h$ distinct common roots in $\mathbb F_p$, then $p^h\mid R$. If both products are $\equiv1\pmod{p^r}$ at one integer, then $p^r\mid R$.

*Proof.* *Irreducibility.* By Gauss's lemma a factorisation over $\mathbb Q$ may be taken monic integral. If $P_S=UV$ properly, then $U(-s)V(-s)=-1$ for each $s\in S$, so $U(-s)=-V(-s)=\pm1$ and $U+V$ vanishes at $a$ distinct points. But $\deg(U+V)<a$ and its leading coefficient is $1$ or $2$, a contradiction. The roots of $P_S+1$ determine $S$, so distinct sets give distinct monic irreducibles, which have no common complex root. Hence $R\ne0$.

*Size.* Since $P_S$ is monic with simple roots, $R=\prod_{P_S(z)=0}P_T(z)$. At each root some $|z+s|\le1$ because the product is $1$, so $|z+t|\le D+1$ for every $t\in T$ and $|P_T(z)|\le(D+1)^b+1$.

*Valuation.* Write $R$ as the determinant of $(u,v)\mapsto uP_T+vP_S$ on $\deg u<a$, $\deg v<b$, in monomial bases. Multiply the coefficient matrix on the left by the matrix whose first $h$ rows evaluate a polynomial of degree below $a+b$ at the $h$ common roots and whose remaining rows are coordinate rows chosen to make it invertible modulo $p$ (possible by Vandermonde). The first $h$ rows of the product vanish modulo $p$, so $p^h$ divides its determinant, while the multiplier's determinant is prime to $p$. One evaluation row modulo $p^r$ gives the second assertion, and simultaneous lifts at distinct residues to precisions $r_i$ give $p^{\sum r_i}\mid R$. $\square$

In Lean, [lean/Blocks.lean](lean/Blocks.lean) proves irreducibility (`Blocks.irreducible`), $R\ne0$ and $p\le|R|$ for a single common root (`Blocks.bound`); [lean/Multiplicity.lean](lean/Multiplicity.lean) proves $p^{|S'|}\mid R$ whenever $f,g$ vanish modulo $p$ on a marked subset $S'$ of a list of $a+b$ residues that are distinct modulo $p$ (`Multiplicity.valuation`). For $a+b<p$ such a list can be completed from the common roots. The size bound is a written proof.

**Consequences.** Two adjacent blocks of bounded lengths already suffice: for fixed $(a,b)$ the primes with $x!\equiv(x+a)!\equiv(x+a+b)!$ at some positive $x$ divide the nonzero resultant, so are finitely many. This strengthens Corollary F, which needed three blocks. More generally, in a window of $H$ consecutive positive indices, two different pairs of equal factorials (possibly with different residues) give two distinct offset sets with a common root at the window's start, so once $((H+1)^H+1)^H<p$ a window contains at most one unordered pair of equal factorials. Substituting the same polynomial anchor into $P_S$ and $P_T$ preserves the Bézout identity, so no polynomial parametrisation of the anchor helps, and fixed patterns cannot have simultaneous lifts to arbitrary $p$-adic precision either.

The converse of the divisibility fails. For $S=\{1,2,3\}$, $T=\{4,\dots,8\}$, both polynomials are divisible modulo 17 by $X^2+9X+4$, whose discriminant $14$ is a nonsquare modulo $17$. The remaining factor of $P_S$ is $X-3$ and $P_T(3)\equiv2$. So $17\mid R$ without a common root in $\mathbb F_{17}$. Both resultant checkers test this case.

## 3. A tail bound for $M(p)$

For an integer $H\ge2$ let $U_p(H)$ count triples $1\le x<y<z<p$ with $x!\equiv y!\equiv z!$ and $z-x\le H$. For gaps $a,b\ge1$ with $a+b\le H$, each such triple with $(y-x,z-y)=(a,b)$ gives a common root $x$ of $P_{\{1..a\}}$ and $P_{\{a+1..a+b\}}$, distinct triples giving distinct roots. By Theorem 2 the product over primes $p\ge X$ of $p$ to the number of these triples divides the resultant, whose size is at most $(H^b+1)^a$. Taking logarithms and summing over gaps,
$$
\sum_{X\le p\le2X}U_p(H)\le\frac{\sum_{a+b\le H}a\log(H^b+1)}{\log X}\ll\frac{H^4\log(2H)}{\log X}. \tag{1}
$$
Counting all common roots, rather than one per prime, avoids a loss from the degree.

**Theorem 3.** Let $M_N(p)$ be the largest number of occurrences of one factorial residue among at most $N$ consecutive positive indices below $p$. For $8\le T\le N\le2X$,
$$
\#\{X\le p\le2X:M_N(p)\ge T\}\ll\frac{N^4\log(2N/T)}{T^5\log X}. \tag{2}
$$

*Proof.* Order $t\ge T$ hits in a witnessing interval. The $t-2$ triples of consecutive hits have total span at most $2N$, so at most $T/4$ of them have span above $H=\lceil8N/T\rceil$, and at least $t-2-T/4\ge T/2$ triples have span at most $H$. So each counted prime has $U_p(H)\ge T/2$; apply (1). $\square$

With $N=2X$ this gives
$$
\#\{X\le p\le2X:M(p)\ge T\}\ll X^4/T^5\qquad(8\le T\le2X).
$$
For fixed $0<\varepsilon<1/5$ at most $O_\varepsilon(X^{1-5\varepsilon})$ primes in $[X,2X]$ have $M(p)>p^{3/5+\varepsilon}$, and summing dyadically,
$$
M(p)\le p^{3/5+\varepsilon}\quad\text{for all primes outside a set of relative density zero},
$$
for every fixed $\varepsilon>0$ (larger $\varepsilon$ by inclusion). Only the Chebyshev lower bound $\pi(x)\gg x/\log x$ is used. Similarly, (1) with $H=p^{1/4-\varepsilon}$ shows that outside a density-zero set of primes there are no three equal factorials within a span of $p^{1/4-\varepsilon}$. Both statements are uniform in the residue and in the location of the interval.

This is an upper bound that grows with $p$. It does not bound $M(p)$ uniformly, it says nothing about the exceptional primes, and an existential problem such as #1056 can be decided on an exceptional sequence.

## 4. What simultaneous splitting can force

For each fixed $L\ge2$ there are infinitely many primes at which, for every $2\le h\le L$, there are exactly $h$ values $1\le x<x+h<p$ with $x!\equiv(x+h)!$.

Let $K$ be a common splitting field of the $P_{\{1,\dots,h\}}$, $h\le L$. A primitive element can be chosen as an integer combination of the (integral) roots, avoiding finitely many hyperplanes on which two embeddings agree; its monic minimal polynomial $f$ has integer coefficients. Infinitely many primes divide nonzero values of $f$: if $Q$ were the product of all of them and $c=f(u)\ne0$, then $f(u+cQt)/c$ would be an integer $\equiv1\pmod Q$ of unbounded size. Express all roots as rational polynomials in the primitive element and reduce modulo such a prime, sending it to a root of $f\bmod p$. Excluding the finitely many primes dividing denominators, discriminants or some $h!-1$, and taking $p>L$, all $h$ roots of each $P_{\{1,\dots,h\}}$ are distinct in $\mathbb F_p$, nonzero, and $x+h<p$ because otherwise a factor would vanish.

These coincidences are isolated. Nothing here makes their residues agree, which is what combining them would need, and Theorem 2 eventually separates any two of them into different windows of fixed span.
