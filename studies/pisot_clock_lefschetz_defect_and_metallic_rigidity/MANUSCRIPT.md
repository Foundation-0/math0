# Which greedy clocks are arithmetically exact? A Lefschetz defect for Pisot bases

For the metallic units $\beta^2=m\beta+1$ the greedy clock of EIM-1 is exact: every residue class of $\mathbb Q(\beta)/\mathbb Z[\beta]$ has one purely periodic representative, and the states returning after $n$ steps are counted by the Smith factors of $M^n-I$ ([#549](https://github.com/Foundation-0/math0/pull/549), [#559](https://github.com/Foundation-0/math0/pull/559); Qu, Rao and Yang 2005). This study proves that this never happens again.

**Main result.** Among all Pisot numbers, the number of points fixed by the $n$th greedy iterate equals the residue count $|N(\beta^n-1)|$ for every $n$ exactly for the integers and the metallic units $\beta^2=m\beta+1$. For a Pisot unit of degree $d\ge3$ the difference $E_\beta(n)$ is an explicit exponential sum that grows like $\Theta^n$ with $\Theta\ge\beta^{(d-2)/(d-1)}>1$, its absolute value is a lower bound for the number of surplus periodic states, and it is the exact error of the Smith return law at every saturated modulus.

| Tag | Statement | Where |
|---|---|---|
| Established | Fixed points of the greedy map are counted by the digit series of 1 (Takahashi; Ito and Takahashi; Flatto, Lagarias and Poonen) | Theorem 1, reproved |
| Established | Norm $-1$ metallic clocks have one periodic state per class (Qu, Rao and Yang; #549, #559); norm $+1$ clocks have $q^2+1$ states (open PRs #567, #576) | used as input |
| Derived here | Closed rational form of the defect zeta function $\exp\sum E_\beta(n)z^n/n$ for every Pisot number | Theorem 2 |
| Derived here | $E_\beta\equiv0$ only for integers and norm $-1$ metallic units; $E_\beta$ bounded only for quadratic units; otherwise exact growth rate $\Theta(\beta)$ | Theorem 3 |
| Derived here | Saturated return law $F_q(n)-K(q,n)=E_\beta(n)$ and defect bound $\Delta_\beta(q)\ge\lvert E_\beta(n)\rvert$ | Theorem 4 |
| Derived here | Classification of exact clocks; $\sup_q\Delta_\beta(q)<\infty$ iff $d=2$; $\Delta_\beta(q)\ge q^{\theta-\varepsilon}$ infinitely often for $d\ge3$ | Theorem 5 |
| Refuted here | Seven natural extensions of the quadratic laws | Section 7 |
| Open | The true growth exponent of $\Delta_\beta(q)$; quasi-polynomial laws in degree $\ge3$ | Section 9 |

"Derived here" means proved in this document. No priority is claimed; Section 8 states what could and could not be checked against the literature.

## 1. Setting and statements

### 1.1 The greedy map

Let $\beta>1$ be real and $T(x)=\beta x-\lfloor\beta x\rfloor$ on $[0,1)$. The digits of $x$ are $d_j(x)=\lfloor\beta T^{j-1}x\rfloor$, so $x=\sum_{j\ge1}d_j(x)\beta^{-j}$. Put

$$
a_n=a_n(\beta)=\#\{x\in[0,1):T^nx=x\}.
$$

The *quasi-greedy expansion of 1* is the digit sequence $d^*=d^*_1d^*_2\cdots$ of the left-continuous map $T_*(x)=\beta x-\lceil\beta x\rceil+1$ on $(0,1]$, namely $d^*_j=\lceil\beta T_*^{j-1}(1)\rceil-1$. Its digit series is $B(z)=\sum_{j\ge1}d^*_jz^j$.

**Theorem 1 (digit series; Takahashi 1973, Ito and Takahashi 1974, Flatto, Lagarias and Poonen 1994).** For every real $\beta>1$, as formal power series,

$$
\sum_{n\ge1}a_nz^n=\frac{zB'(z)}{1-B(z)},\qquad\text{equivalently}\qquad
\exp\sum_{n\ge1}\frac{a_n}{n}z^n=\frac1{1-B(z)} .
$$

Section 2 gives a short proof from Parry's admissibility criterion.

### 1.2 Pisot bases

Let $\beta$ be a Pisot number of degree $d$: an algebraic integer $>1$ with minimal polynomial $f$ whose other roots $\lambda_2,\dots,\lambda_d$ satisfy $|\lambda_j|<1$. Write $\lambda_1=\beta$, $N=N(\beta)=\prod\lambda_i$, and let $M$ be the matrix of multiplication by $\beta$ on $\mathbb Z[\beta]$ in the power basis. Then $d^*$ is eventually periodic (Section 3); let $m\ge0$ and $p\ge1$ be a preperiod and a period, and define the *Parry polynomial*

$$
G(z)=(1-z^p)\Big(1-\sum_{j\le m}d^*_jz^j\Big)-z^m\sum_{j=1}^{p}d^*_{m+j}z^j\in\mathbb Z[z],
\qquad G(z)=(1-z^p)(1-B(z)).
$$

Let $f^*(z)=z^df(1/z)$ and $\Lambda_k(z)=\det(I-z\wedge^kM)$, the reversed characteristic polynomial of the $k$th exterior power; $\Lambda_0=1-z$, $\Lambda_1=f^*$, $\Lambda_d=1-Nz$.

**Definition.** The *Lefschetz defect* is $E_\beta(n)=a_n(\beta)-|N(\beta^n-1)|$, and the *defect zeta function* is $Z_\beta(z)=\exp\sum_{n\ge1}E_\beta(n)z^n/n$.

The integer $|N(\beta^n-1)|=|\det(M^n-I)|$ is the number of points of the torus $\mathbb R^d/\mathbb Z^d$ fixed by $M^n$, and the number of classes of $\mathbb Q(\beta)/\mathbb Z[\beta]$ fixed by multiplication by $\beta^n$ when $\beta$ is a unit.

**Theorem 2 (closed form).** Let $\beta$ be a Pisot number of degree $d$.

1. $f^*$ divides $G$ in $\mathbb Z[z]$. Write $G=f^*G_1$ and let $s_n(G_1)$ be the sum of the $n$th powers of the reciprocal roots of $G_1$. Then $a_n=\operatorname{Tr}(\beta^n)+s_n(G_1)-p\,[p\mid n]$.
2. $|N(\beta^n-1)|=\sum_{k=0}^d(-1)^{k+1}\operatorname{tr}\wedge^k(M^n)=\sum_{S\subseteq\{1,\dots,d\}}(-1)^{|S|+1}\lambda_S^n$, where $\lambda_S=\prod_{i\in S}\lambda_i$.
3. $$Z_\beta(z)=\frac{1+z+\cdots+z^{p-1}}{G_1(z)}\prod_{k=2}^{d}\Lambda_k(z)^{(-1)^{k+1}} .$$

**Theorem 3 (rigidity).** Let $\beta$ be a Pisot number of degree $d$.

1. $E_\beta(n)=0$ for all $n$ if and only if $\beta$ is an integer or $\beta^2=m\beta+1$ for an integer $m\ge1$.
2. $E_\beta$ is bounded if and only if $d=1$ or $\beta$ is a quadratic unit. For $\beta^2=m\beta-1$, $m\ge3$, one has $E_\beta(n)=1$ for all $n$.
3. In every other case
$$\limsup_{n\to\infty}|E_\beta(n)|^{1/n}=\Theta(\beta):=\max\Big(\beta\max_{j\ge2}|\lambda_j|,\ \rho(G_1)\Big)\ \ge\ |N|^{1/(d-1)}\beta^{(d-2)/(d-1)}>1,$$
where $\rho(G_1)$ is the largest modulus of a reciprocal root of $G_1$ (zero if $G_1=1$).

### 1.3 Clocks on the lattices $q^{-1}\mathbb Z[\beta]$

Now let $\beta$ be a Pisot *unit* of degree $d\ge2$ and $R=\mathbb Z[\beta]$. For $q\ge1$ the map $T$ preserves $q^{-1}R\cap[0,1)$. A *state* is a point of this set, its *class* is its image in $q^{-1}R/R\cong(\mathbb Z/q)^d$, and $T$ induces multiplication by $\beta$ on classes. Let

* $\mathrm{Per}_q$ be the set of purely periodic states and $P_\beta(q)=\#\mathrm{Per}_q$;
* $m_c$ be the number of purely periodic points in the class $c\in\mathbb Q(\beta)/R$;
* $\Delta_\beta(q)=P_\beta(q)-q^d$ be the *defect*;
* $F_q(n)$ be the number of states fixed by $T^n$, and $K(q,n)$ the number of classes fixed by $\beta^n$. By Smith reduction $K(q,n)=\prod_i\gcd(q,\delta_i(M^n-I))$.

**Theorem 4 (return law).** Let $\beta$ be a Pisot unit.

1. Every class contains a purely periodic point, $T$ permutes $\mathrm{Per}_q$, and $m_{\beta c}=m_c$. Hence $\Delta_\beta(q)=\sum_c(m_c-1)\ge0$, and $\Delta_\beta(q)=\sum_{q_0\mid q}\delta_\beta(q_0)$, where $\delta_\beta(q_0)\ge0$ is the sum of $m_c-1$ over the classes of exact additive order $q_0$.
2. For all $q,n$: $\ |F_q(n)-K(q,n)|\le\Delta_\beta(q)$.
3. (Saturation.) If $q\in(\beta^n-1)R$, for instance $q=|N(\beta^n-1)|$, then
$$F_q(n)=a_n(\beta),\qquad K(q,n)=|N(\beta^n-1)|,\qquad F_q(n)-K(q,n)=E_\beta(n),$$
and therefore $\Delta_\beta(q)\ge|E_\beta(n)|$.

**Theorem 5 (classification of exact clocks).** For a Pisot unit $\beta$ of degree $d$ the following are equivalent.

1. Every class of $\mathbb Q(\beta)/\mathbb Z[\beta]$ contains exactly one purely periodic point.
2. $P_\beta(q)=q^d$ for every $q\ge1$.
3. $F_q(n)=\prod_i\gcd(q,\delta_i(M^n-I))$ for all $q,n\ge1$ (the Smith return law).
4. $a_n(\beta)=|N(\beta^n-1)|$ for every $n\ge1$.
5. $d=2$ and $\beta^2=m\beta+1$.

Moreover $\sup_q\Delta_\beta(q)<\infty$ if and only if $d=2$. If $d\ge3$, then infinitely many orders $q_0$ have $\delta_\beta(q_0)>0$, and

$$
\limsup_{q\to\infty}\frac{\log\Delta_\beta(q)}{\log q}\ \ge\ \theta(\beta):=\frac{\log\Theta(\beta)}{\log\beta}\ \ge\ \frac{d-2}{d-1}.
$$

## 2. Proof of Theorem 1

Parry's criterion is used in the following form; Appendix A contains a proof. Order sequences lexicographically and let $\sigma$ be the shift.

* **(P1)** $\sigma^kd^*\le d^*$ for all $k\ge0$.
* **(P2)** A sequence $s$ of nonnegative integers is the digit sequence of some $x\in[0,1)$ if and only if $\sigma^ks<d^*$ for all $k\ge0$. Call such sequences *admissible*.

Digit sequences determine their points and $d(Tx)=\sigma d(x)$. So $a_n$ is the number of admissible $s$ with $\sigma^ns=s$.

**Blocks.** Let $\mathfrak B$ be the set of words $d^*_1\cdots d^*_{j-1}a$ with $j\ge1$ and $0\le a<d^*_j$. There are $d^*_j$ blocks of length $j$, and no block is a proper prefix of another: a block of length $j$ carries a digit below $d^*_j$ in position $j$, a longer block carries $d^*_j$ there.

**Lemma 2.1 (parsing).** Every admissible $s$ is uniquely an infinite concatenation of blocks, and every infinite concatenation of blocks is admissible.

*Proof.* If $s<d^*$, let $j$ be the first index with $s_j<d^*_j$. Then $s_1\cdots s_j\in\mathfrak B$ and $\sigma^js$ is again admissible, so the parse continues forever. It is unique by the prefix property. Conversely let $s=B_1B_2\cdots$ and $k\ge0$. The position $k$ falls in a block $B=d^*_1\cdots d^*_{j-1}a$ at an offset $0\le t<j$, so $\sigma^ks$ starts with $d^*_{t+1}\cdots d^*_{j-1}a$. By (P1) the word $d^*_{t+1}\cdots d^*_{j}$ is at most $d^*_1\cdots d^*_{j-t}$, and $a<d^*_j$. Hence the first $j-t$ digits of $\sigma^ks$ are strictly below those of $d^*$, so $\sigma^ks<d^*$. $\qquad\blacksquare$

Write $C(s)\subseteq\{0,1,2,\dots\}$ for the set of cut positions of the parse of $s$, with $0\in C(s)$.

**Lemma 2.2 (synchronisation).** Let $s$ be admissible, $k\ge0$, and let $c'$ be the least element of $C(s)$ with $c'\ge k$. Then $C(\sigma^ks)\cap[c'-k,\infty)=(C(s)-k)\cap[c'-k,\infty)$.

*Proof.* If $k\in C(s)$ this is the definition. Otherwise $k$ lies strictly inside a block ending at $c'$, and the computation in Lemma 2.1 shows that the first block of $\sigma^ks$ has length at most $c'-k$. If it is shorter, its end is again strictly inside the same block; induction on $c'-k$ shows that some cut of $\sigma^ks$ falls exactly at $c'-k$. From there on the two parses read the same sequence. $\qquad\blacksquare$

**Counting.** Let $s$ be admissible with $\sigma^ns=s$. Lemma 2.2 with $k=n$ and $C(\sigma^ns)=C(s)$ gives, for $c\ge c'-n$: $c\in C(s)$ if and only if $c+n\in C(s)$. So the cuts are eventually $n$-periodic, and they extend to a unique $n$-periodic set $\widehat C(s)\subseteq\mathbb Z$ of cuts of the two-sided periodic extension of $s$. Let $(-t,\ell-t]$ be the interval between consecutive elements of $\widehat C(s)$ that contains position $1$; thus $0\le t<\ell$. Reading one period from $-t$ gives blocks $B_1,\dots,B_r$ with $|B_1|=\ell$, $\sum|B_i|=n$, and $s=\sigma^t\big((B_1\cdots B_r)^\omega\big)$.

Conversely, for blocks $B_1,\dots,B_r$ of total length $n$ and $0\le t<|B_1|$, the sequence $\sigma^t((B_1\cdots B_r)^\omega)$ is admissible by Lemma 2.1 and $n$-periodic, and by Lemma 2.2 its periodic cut set is the shifted cut set of $(B_1\cdots B_r)^\omega$. So $(B_1,\dots,B_r;t)$ is recovered from $s$, and the correspondence is a bijection. Therefore

$$
a_n=\sum_{r\ge1}\ \sum_{\substack{B_1,\dots,B_r\in\mathfrak B\\|B_1|+\cdots+|B_r|=n}}|B_1| ,
\qquad
\sum_{n\ge1}a_nz^n=\Big(\sum_jjd^*_jz^j\Big)\sum_{r\ge1}B(z)^{r-1}=\frac{zB'(z)}{1-B(z)} .
$$

This is $z\frac{d}{dz}\big(-\log(1-B(z))\big)$, which is the second form. $\qquad\blacksquare$

The argument uses no hypothesis on $\beta$. For $\beta=2$ it gives $B=z/(1-z)$ and $a_n=2^n-1$.

## 3. Proof of Theorem 2

**Eventual periodicity (Bertrand 1977, Schmidt 1980).** For a Pisot number, $T_*^k(1)\in\mathbb Z[\beta]\cap(0,1]$ and its image under the embedding $\beta\mapsto\lambda_j$ is $\lambda_j^k-\sum_{i\le k}d^*_i\lambda_j^{k-i}$, bounded by $1+\lceil\beta\rceil/(1-|\lambda_j|)$. A bounded region contains finitely many points of the lattice $\mathbb Z[\beta]$ in its Minkowski embedding, so the orbit of 1 under $T_*$ is eventually periodic, and so is $d^*$.

**Part 1.** With preperiod $m$ and period $p$, $B(z)=\sum_{j\le m}d^*_jz^j+z^m\sum_{j=1}^pd^*_{m+j}z^j/(1-z^p)$, which gives $G=(1-z^p)(1-B)$. The series $B$ converges at $z=1/\beta$ to $\sum d^*_j\beta^{-j}=1$, so $G(1/\beta)=0$. The polynomial $f^*$ is irreducible, has constant term 1 and vanishes at $1/\beta$; by Gauss's lemma $G=f^*G_1$ with $G_1\in\mathbb Z[z]$ and $G_1(0)=1$. Theorem 1 gives

$$
\exp\sum_n\frac{a_n}nz^n=\frac{1-z^p}{f^*(z)G_1(z)} .
$$

Taking logarithmic derivatives, $1/f^*$ contributes $\sum_i\lambda_i^n=\operatorname{Tr}(\beta^n)$, $1/G_1$ contributes $s_n(G_1)$, and $1-z^p$ contributes $-p[p\mid n]$.

**Part 2.** For any square matrix $X$, $\det(I-X)=\sum_k(-1)^k\operatorname{tr}\wedge^kX$, and the eigenvalues of $\wedge^k(M^n)$ are the $\lambda_S^n$ with $|S|=k$. The sign of $\det(I-M^n)=\prod_i(1-\lambda_i^n)$ is negative: the factor $1-\beta^n$ is negative, a real conjugate gives a positive factor, and a complex pair gives $|1-\lambda^n|^2>0$. Hence $|N(\beta^n-1)|=-\det(I-M^n)$, which is the stated sum.

**Part 3.** Subtracting, $E_\beta(n)=1-p[p\mid n]+s_n(G_1)-\sum_{k=2}^d(-1)^{k+1}\operatorname{tr}\wedge^k(M^n)$, since the terms $k=0$ and $k=1$ of Part 2 are $-1$ and $\operatorname{Tr}(\beta^n)$. Now use $\exp\sum_n\operatorname{tr}(X^n)z^n/n=1/\det(I-zX)$ and $\exp\sum_n(1-p[p\mid n])z^n/n=(1-z^p)/(1-z)$. $\qquad\blacksquare$

## 4. Proof of Theorem 3

By Theorem 2 there are finitely many distinct nonzero complex numbers $\mu$ and integers $c_\mu$ with $E_\beta(n)=\sum_\mu c_\mu\mu^n$ for all $n\ge1$:

* $\mu=1$ contributes $+1$ and each $p$th root of unity contributes $-1$;
* each reciprocal root of $G_1$ contributes $+1$, with multiplicity;
* each $\lambda_S$ with $|S|\ge2$ contributes $(-1)^{|S|}$.

**Lemma 4.1.** If $c_\mu\ne0$ for some $|\mu|>1$ then $E_\beta$ is unbounded, and $\limsup|E_\beta(n)|^{1/n}=\max\{|\mu|:c_\mu\ne0\}$.

*Proof.* $\sum_{n\ge1}E_\beta(n)z^n=\sum_\mu c_\mu\mu z/(1-\mu z)$ is a rational function with a simple pole at each $1/\mu$ with $c_\mu\ne0$; poles at distinct points do not cancel. Its radius of convergence is the least modulus of a pole, and Cauchy–Hadamard gives the limsup. $\qquad\blacksquare$

**The key term.** Let $d\ge2$, let $r_2=\max_{j\ge2}|\lambda_j|$ and fix $j$ with $|\lambda_j|=r_2$. Put $\mu_0=\beta\lambda_j$. Since $\prod_{i\ge2}|\lambda_i|=|N|/\beta$ and each of the $d-1$ factors is at most $r_2$,

$$
|\mu_0|=\beta r_2\ \ge\ \beta\,(|N|/\beta)^{1/(d-1)}=|N|^{1/(d-1)}\beta^{(d-2)/(d-1)} .
$$

This exceeds 1 if $d\ge3$, and also if $d=2$ and $|N|\ge2$.

Assume $|\mu_0|>1$. Which sets $S$ have $\lambda_S=\mu_0$? A set without $\beta$ has $|\lambda_S|\le1$, so $\beta\in S$, and $S'=S\setminus\{\beta\}$ has $\lambda_{S'}=\lambda_j$. A set $S'$ of two or more small conjugates has modulus below $r_2$. So $S=\{\beta,\lambda_j\}$ is the only one, and it contributes $(-1)^2=+1$. The reciprocal roots of $G_1$ contribute nonnegative amounts, and the roots of unity contribute nothing at a point off the unit circle. Hence $c_{\mu_0}\ge1$.

The same reasoning applies at every $\mu$ with $|\mu|=\Theta(\beta)$: sets $S\ni\beta$ with $|S|\ge3$ have modulus at most $\beta r_2^2<\beta r_2$, so only two-element sets and reciprocal roots of $G_1$ reach the top modulus, all with nonnegative coefficients, at least one positive. Lemma 4.1 proves Part 3 and the "only if" halves of Parts 1 and 2 whenever $d\ge3$ or $|N|\ge2$.

**Degree 1.** Here $\beta=b\ge2$ is an integer, $d^*=(b-1)^\omega$, $B=(b-1)z/(1-z)$ and $a_n=b^n-1=|N(\beta^n-1)|$.

**Quadratic units.** The minimal polynomial is $X^2-tX+N$ with $N=\pm1$. For $N=-1$ the larger root exceeds 1 exactly when $t=m\ge1$. For $N=1$ the roots are real and irrational exactly when $|t|\ge3$, and positive when $t=m\ge3$. These are all quadratic Pisot units.

*Norm $-1$, $\beta^2=m\beta+1$.* $\beta=m+1/\beta$, so $T_*(1)=1/\beta$ with digit $m$, and $\beta\cdot(1/\beta)=1$ gives digit $0$ and $T_*^2(1)=1$. Thus $d^*=(m\,0)^\omega$, $1-B=(1-mz-z^2)/(1-z^2)$ and $a_n=\operatorname{Tr}(\beta^n)-1-(-1)^n$. Theorem 2 gives $|N(\beta^n-1)|=-1+\operatorname{Tr}(\beta^n)-(-1)^n$. So $E_\beta\equiv0$.

*Norm $+1$, $\beta^2=m\beta-1$.* $\beta=(m-1)+t$ with $t=1-1/\beta$, and $\beta t=\beta-1=(m-2)+t$. Thus $d^*=(m-1)(m-2)^\omega$, $1-B=(1-mz+z^2)/(1-z)$ and $a_n=\operatorname{Tr}(\beta^n)-1$, while $|N(\beta^n-1)|=\operatorname{Tr}(\beta^n)-2$. So $E_\beta\equiv1$. $\qquad\blacksquare$

## 5. Proofs of Theorems 4 and 5

**Theorem 4, Part 1.** Let $x\in q^{-1}R\cap[0,1)$. The real coordinate of $T^kx$ stays in $[0,1)$ and its $j$th conjugate is bounded by $|x^{(j)}|+\lfloor\beta\rfloor/(1-|\lambda_j|)$. So the orbit is finite and $T^kx$ is purely periodic for $k\ge k_0$. Multiplication by the unit $\beta$ permutes the finite group $q^{-1}R/R$; choose $k\ge k_0$ with $\beta^kc=c$ for the class $c$ of $x$. Then $T^kx$ is a purely periodic point of $c$. The same bound without the first term shows that $\mathrm{Per}_q$ is finite. A purely periodic point has exactly one purely periodic preimage, so $T$ permutes $\mathrm{Per}_q$; it maps the periodic points of $c$ injectively into those of $\beta c$, and following the class around its cycle gives $m_c\le m_{\beta c}\le\cdots\le m_c$. The number $m_c$ depends on $c$ only, and the classes of $q^{-1}R/R$ are the $c$ with $qc=0$; sorting them by exact additive order gives the divisor sum.

**Part 2.** Let $\mathcal K$ be the set of classes of $q^{-1}R/R$ fixed by $\beta^n$, so $|\mathcal K|=K(q,n)$. A state fixed by $T^n$ is purely periodic and its class lies in $\mathcal K$. For $c\in\mathcal K$ the map $T^n$ permutes the $m_c$ periodic points of $c$; let $f_c$ be its number of fixed points. Then

$$
F_q(n)-K(q,n)=\sum_{c\in\mathcal K}(f_c-1).
$$

If $f_c\ge1$ then $0\le f_c-1\le m_c-1$. If $f_c=0$ then a permutation of a nonempty set has no fixed point, so $m_c\ge2$ and $|f_c-1|=1\le m_c-1$. Summing gives $|F_q(n)-K(q,n)|\le\Delta_\beta(q)$.

**Part 3.** If $T^nx=x$ then $(\beta^n-1)x=\sum_{i=1}^nd_i(x)\beta^{n-i}\in R$. If $q\in(\beta^n-1)R$, then $qx\in R$: every fixed point of $T^n$ is a state, and $F_q(n)=a_n$. A class $y+R$ is fixed by $\beta^n$ when $(\beta^n-1)y\in R$, and all such $y$ lie in $q^{-1}R$. So $\mathcal K=(\beta^n-1)^{-1}R/R\cong R/(\beta^n-1)R$ has $|N(\beta^n-1)|$ elements. The integer $|N(\beta^n-1)|$ lies in $(\beta^n-1)R$ because $N(\gamma)/\gamma\in R$ for $\gamma\in R$. Part 2 gives the bound. $\qquad\blacksquare$

**Theorem 5.** (1) and (2) are equivalent because $m_c\ge1$. (2) implies (3) by Theorem 4.2 with $\Delta_\beta=0$. (3) implies (4) by Theorem 4.3 with $q=|N(\beta^n-1)|$. (4) implies (5) by Theorem 3.1, since a unit is not an integer $\ge2$. (5) implies (1) is Theorem 2 of #549 (Qu, Rao and Yang, Theorem B and Lemmas 2.2–2.3).

For $d=2$ the defect is $0$ (norm $-1$) or $1$ (norm $+1$; §2 of #567 and §5 of #576, rechecked by the census in Section 10). Let $d\ge3$. By Theorem 3.3 there are infinitely many $n$ with $|E_\beta(n)|\ge(\Theta-\varepsilon)^n$. Put $q_n=|N(\beta^n-1)|=(\beta^n-1)\prod_{j\ge2}|1-\lambda_j^n|\le2^{d-1}\beta^n$; it tends to infinity. Theorem 4.3 gives

$$
\Delta_\beta(q_n)\ \ge\ (\Theta-\varepsilon)^n\ \ge\ \big(q_n/2^{d-1}\big)^{\log(\Theta-\varepsilon)/\log\beta},
$$

which proves the limsup bound, and $\theta(\beta)\ge(d-2)/(d-1)$ by Theorem 3.3. In particular $\Delta_\beta$ is unbounded. Since $\Delta_\beta(q)\le\sum_{q_0}\delta_\beta(q_0)$ over all orders with positive primitive defect, there are infinitely many such orders. $\qquad\blacksquare$

**What the signs mean.** If $E_\beta(n)<0$, some class fixed by $\beta^n$ has no representative fixed by $T^n$: the period of the states above it is a proper multiple of the period of the class. If $E_\beta(n)>0$, some class has two representatives fixed by $T^n$. In both cases the set of returning states is not in bijection with the return lattice $\ker(M^n-I\bmod q)$ of #549.

## 6. Closed forms

The first column uses the notation $x^d=\cdots$ for the minimal polynomial. $\Theta$ and $\theta$ are decimal approximations for orientation only; everything else is exact and is recomputed by the verifier.

| Base | $d^*$ | $G_1$ | $E_\beta(1),\dots,E_\beta(12)$ | $\Theta$ | $\theta$ |
|---|---|---|---|---:|---:|
| integer $b$ | $(b-1)^\omega$ | 1 | all 0 | | |
| $x^2=mx+1$ | $(m\,0)^\omega$ | 1 | all 0 | | |
| $x^2=mx-1$ | $(m-1)(m-2)^\omega$ | 1 | all 1 | | |
| $x^2=2x+2$ (non-unit) | $(21)^\omega$ | 1 | $-1,3,-7,15,-31,63,-127,255,-511,1023,-2047,4095$ | 2.000 | 0.690 |
| Tribonacci | $(110)^\omega$ | 1 | $-1,-1,2,-5,-1,8,-15,3,20,-41,21,40$ | 1.356 | 0.500 |
| plastic $x^3=x+1$ | $(10000)^\omega$ | $1-z+z^2$ | $0,0,0,-4,0,0,0,4,-9,0,0,-4$ | 1.151 | 0.500 |
| $x^3=x^2+1$ | $(100)^\omega$ | 1 | $0,-2,0,2,-5,-2,7,-6,-9,13,0,-22$ | 1.211 | 0.500 |
| $x^3=3x^2-1$ (norm $-1$) | $22(1)^\omega$ | 1 | $1,5,4,17,16,56,64,185,247,620,925,2108$ | 1.879 | 0.597 |
| $x^3=2x^2+x-1$ (norm $-1$) | $2(01)^\omega$ | 1 | $1,3,-2,11,-14,36,-55,115,-191,368,-637,1184$ | 1.802 | 0.727 |
| $x^3=2x^2+1$ | $(200)^\omega$ | 1 | $0,-4,0,8,-10,-16,28,16,-72,-4,154,-64$ | 1.485 | 0.500 |
| $x^3=x^2+2x+1$ | $(20010)^\omega$ | $1-z+z^2$ | $-1,1,-1,-7,9,-17,20,-7,-28,71,-133,167$ | 1.466 | 0.500 |
| $x^3=2x^2+x+1$ | $(210)^\omega$ | 1 | $-1,-3,5,-3,-16,27,-1,-75,104,42,-331,351$ | 1.596 | 0.500 |
| Tetranacci | $(1110)^\omega$ | 1 | $-2,0,-2,8,-22,-12,12,64,-146,-60,174,296$ | 1.577 | 0.694 |
| $x^4=x^3+1$ | $(1000)^\omega$ | 1 | $0,0,-6,0,5,0,-21,-8,12,15,-33,-48$ | 1.298 | 0.809 |
| Pentanacci | $(11110)^\omega$ | 1 | $-3,-5,-9,-1,22,-71,-59,-65,135,370,-1037,-763$ | 1.712 | 0.796 |
| Hexanacci | $(111110)^\omega$ | 1 | $-4,-2,2,-10,6,52,-200,-186,-160,-82,876,1880$ | 1.798 | 0.856 |

**Multinacci.** For $\beta^d=\beta^{d-1}+\cdots+1$, $d^*=(1^{d-1}0)^\omega$, $G=f^*$ and $a_n=\operatorname{Tr}(\beta^n)-d\,[d\mid n]$.

**Cubic units.** Here $\wedge^2M$ is conjugate to $NM^{-1}$ and $\wedge^3M=N$, so

$$
E_\beta(n)=N^n\operatorname{Tr}(\beta^{-n})+1-N^n+s_n(G_1)-p\,[p\mid n].
$$

For the Tribonacci number, $E(n)=\operatorname{Tr}(\beta^{-n})-3[3\mid n]$ and $Z(z)=(1-z^3)/(1+z+z^2-z^3)$. For the plastic number, $E(n)=\operatorname{Tr}(\beta^{-n})+2\cos(\pi n/3)-5[5\mid n]$ and $Z(z)=(1-z^5)/\big((1+z-z^3)(1-z+z^2)\big)$.

**Saturated return law for Tribonacci.** For every $n$ and every $q\in(\beta^n-1)R$,

$$
F_q(n)=K(q,n)+\operatorname{Tr}(\beta^{-n})-3\,[3\mid n].
$$

Compared with the algorithmic formula of #567 §3.4, this gives a closed form at saturation for the signed pair-cycle sum there: it equals $\operatorname{Tr}(\beta^{-n})+1-6[3\mid n]$. Saturated moduli are even for this clock because $|N(\beta-1)|=2$.

Exact defects from the census of Section 10, with the ages that explain them through Theorem 4.3:

| Base | $n$ | $\lvert N(\beta^n-1)\rvert$ | saturated $q$ | $E_\beta(n)$ | $\Delta_\beta(q)$ |
|---|---:|---:|---:|---:|---:|
| Tribonacci | 3 | 2 | 2 | 2 | 2 |
| Tribonacci | 4 | 16 | 4 | $-5$ | 6 |
| Tribonacci | 6 | 28 | 14 | 8 | 8 |
| Tribonacci | 10 | 484 | 22 | $-41$ | 42 |
| plastic | 4 | 5 | 5 | $-4$ | 4 |
| plastic | 9 | 19 | 19 | $-9$ | 9 |
| plastic | 13 | 27 | 3 | 13 | 13 |
| plastic | 14 | 64 | 4 | $-14$ | 14 |
| $x^3=x^2+1$ | 5 | 11 | 11 | $-5$ | 5 |
| $x^3=x^2+1$ | 7 | 8 | 2 | 7 | 7 |
| $x^3=3x^2-1$ | 2 | 3 | 3 | 5 | 5 |
| Tetranacci | 4 | 3 | 3 | 8 | 8 |
| $x^4=x^3+1$ | 5 | 1 | 1 | 5 | 5 |

The bound of Theorem 4.3 is attained in eleven of these thirteen rows. Let $e_n$ be the least saturated modulus, the exponent of the group $R/(\beta^n-1)R$. For the plastic clock $\Delta_\beta(e_n)=|E_\beta(n)|$ at all twelve ages with $e_n$ in the census ($n\le10$, $n=13$, $n=14$). Equality cannot hold at every saturated modulus: $n=1$ is saturated by every $q$ and $E(1)=0$.

## 7. Seven refuted extensions

Each guess is suggested by the quadratic results. Each witness is recomputed by the verifier.

1. **"Norm $-1$ is what makes a clock exact."** False in degree 3. For $\beta^3=3\beta^2-1$ (norm $-1$) the element $\beta-1$ is a unit and $x=(\beta-1)^{-1}=\beta^2-2\beta-2\approx0.532$ satisfies $\beta x=x+1$. So $0$ and $x$ are two fixed states in $\mathbb Z[\beta]$ and $\Delta_\beta(1)=1$.
2. **"A bounded correction repairs the Smith law", as $F_q(n)=K(q,n)+1$ does for norm $+1$.** False for every unit of degree $\ge3$: at saturation the correction is $E_\beta(n)$, which is unbounded.
3. **"The period of a state is the period of its class."** False. For the plastic number and $q=5$, the states $(1-\beta+2\beta^2)/5$ and $(1+4\beta-3\beta^2)/5$ differ by $\beta^2-\beta\in R$. Their class has period 4, and $T^4$ exchanges them; each has period 8. All four nonzero classes of $R/(\beta^4-1)R\cong\mathbb Z/5$ behave this way, which is $E(4)=-4$ and $E(8)=4$. For Tribonacci the class of $(\beta^2-1)/2$ is fixed by $\beta$ and carries the 3-cycle of #567.
4. **"The returning classes form a lattice."** False. For Tribonacci, $n=4$, $q=4$: the kernel of $M^4-I$ has 16 classes, 11 carry one returning state and 5 carry none. Eleven does not divide sixteen.
5. **"Defects occur only at primes dividing the discriminant or $N(\beta-1)$."** False. For the plastic number ($\operatorname{disc}=-23$, $|N(\beta-1)|=1$), $\delta(3)=13$, $\delta(4)=14$, $\delta(5)=4$, $\delta(19)=9$. For Tribonacci ($\operatorname{disc}=-44$), $\delta(14)=6$ although $\delta(7)=0$.
6. **"Prime moduli have no defect."** False: plastic $q=3,5,19$; Tribonacci $q=11$ (already in #576).
7. **"$\Delta_\beta(q)\le q$."** False: $\Delta(13)=170$ for $x^3=2x^2+x-1$, $\Delta(9)=58$ for $x^3=x^2+1$, $\Delta(4)=155$ for $x^4=x^3+1$.

## 8. Relation to earlier work

**Literature.** Rényi (1957) and Parry (1960) founded greedy expansions; (P1) and (P2) are Parry's. Theorem 1 is the zeta function of the $\beta$-transformation: Takahashi (1973), Ito and Takahashi (1974), and Flatto, Lagarias and Poonen (1994), who write it through the expansion of 1. Eventual periodicity for Pisot bases is due to Bertrand (1977) and Schmidt (1980). Part 2 of Theorem 2 is the Lefschetz fixed-point count for a hyperbolic toral automorphism. That a Markov coding of a hyperbolic system miscounts periodic points on partition boundaries, and that the zeta function is recovered by signed corrections, goes back to Bowen and to Manning (1971); $Z_\beta$ is that correction for the greedy coding.

Pure periodicity for Pisot units is characterised by the natural extension domain (Ito and Rao 2005; Kalle and Steiner 2012 for general transformations and multiple tilings). In that picture $m_c$ is the number of lattice translates of the domain containing the embedded point. Akiyama, Barat, Berthé and Siegel (2008) and Adamczewski, Frougny, Siegel and Steiner (2010) study which small rationals are purely periodic through the tile boundary. Qu, Rao and Yang (2005) treat periods of quadratic Pisot units through the recurrence modulo the denominator; Masáková and Pelantová (2024) treat alternate bases.

**What was checked.** In this session arxiv.org and eudml.org were unreachable; the statements above rest on abstracts, on search summaries and on the source checks recorded in #549 and #559. We did not find Theorems 3, 4 or 5 in what could be consulted. They are elementary consequences of two classical formulas, and an earlier appearance is possible. No priority is claimed.

**This repository.** #549 and #559 prove the exact norm $-1$ quadratic clock. The open #567 proves $q^2+1$ for norm $+1$, the Tribonacci four-gap graph, and the inequality $P(k-1)>(k-1)^k$ for the $k$-bonacci clock by comparing fixed residues with fixed points at age 1; Theorem 4.3 is that comparison at every age and for every Pisot unit. The open #576 proves, for the Multinacci clocks of degrees 3, 4 and 5, that the zero set of the defect is not eventually periodic. The present study does not reprove those results. It adds the classification of exact clocks over all Pisot units, the closed form of the return-law error, and the power lower bound. Its census reproduces the defects of #567 and #576 for Tribonacci ($q\le16$) and Tetranacci ($q\le5$) with independent code.

## 9. What remains open

Let $\omega(\beta)=\limsup_q\log\Delta_\beta(q)/\log q$ for a Pisot unit of degree $d\ge3$. Theorem 5 gives $\omega(\beta)\ge\theta(\beta)$. Also $\omega(\beta)\le d$: two periodic points of one class differ by an element of $R$ that is bounded in every embedding, there are finitely many such elements, and so $m_c$ is bounded.

**Question 1.** Determine $\omega(\beta)$. Is $\omega(\beta)\le d-1$? We do not know this even for the Tribonacci number. In the natural-extension picture $m_c$ is a covering multiplicity, which suggests that $\Delta_\beta(q)/q^d$ tends to the covering degree minus one; that statement is not proved or used here.

**Question 2.** Is $P_\beta(q)$ ever an eventual quasi-polynomial when $d\ge3$? Theorem 5 leaves one way only: $\Delta_\beta$ is unbounded, so some component polynomial is nonconstant and $\Delta_\beta(q)\ge cq$ along a whole residue class. #576 excludes this for three clocks by producing infinitely many zeros. A bound $\Delta_\beta(q)=o(q)$ along one sequence meeting every residue class modulo every $L$ would exclude it for all.

**Question 3.** For the plastic clock, is $\Delta_\beta(e_n)=|E_\beta(n)|$ for every $n$, with $e_n$ the exponent of $R/(\beta^n-1)R$? It holds at the twelve ages checked.

The unsigned count $\sum_{c}(m_c-1)$ over $R/(\beta^n-1)R$ is the quantity behind all three questions; $|E_\beta(n)|$ is its signed shadow.

## 10. Exact checks

Two programs in integer arithmetic, Python standard library only. They share no code.

**Primary engine** (`verify_lefschetz_defect.py`): 29 bases of degree 1 to 6, ages $1\le n\le24$. For each base it

* isolates $\beta$ to 512 bits and certifies the Pisot property by an outward-rounded bound $\|A^K\|_\infty<1/4$ for the action $A$ on nonconstant coefficients;
* computes $d^*$ with its preperiod and period in exact $\mathbb Z[\beta]$ arithmetic;
* computes $a_n$ from the digit series, from the power sums of $G$, and, while $(\lfloor\beta\rfloor+1)^n\le70000$, by trying every digit word of length $n$, solving $(\beta^n-1)x=\sum w_i\beta^{n-i}$ with the adjugate and replaying the greedy map;
* computes $|N(\beta^n-1)|$ by Bareiss elimination and by the alternating traces of $\Lambda_k$ obtained from explicit compound matrices;
* checks the closed form of Theorem 2.3 coefficient by coefficient;
* sorts the fixed points of $T^n$ into classes of $R/(\beta^n-1)R$ and checks $\sum_c(f_c-1)=E_\beta(n)$.

**Independent oracle** (`independent_oracle.py`): 17 units of degree 2 to 4 and 167 pairs of a unit and a modulus. It uses no digit words, no series and no determinants. It bounds the coefficients of periodic states and of their differences by interval arithmetic, lists the finite set of persistent gaps, finds one periodic state above a class, adds every gap, and iterates the return map until the set is stable. This lists $\mathrm{Per}_q$ completely. From the list it reads $P_\beta(q)$, all $m_c$, all cycle lengths, $F_q(n)$ and $K(q,n)$. It then checks

* $|F_q(n)-K(q,n)|\le\Delta_\beta(q)$ for every $q$ and $n\le24$;
* at each of the 327 saturated pairs, detected by $K(q,n)=|N(\beta^n-1)|$: $F_q(n)=a_n$ and $\Delta_\beta(q)\ge|E_\beta(n)|$, with $a_n$ and the norm taken from the primary engine's section of the certificate;
* $\Delta_\beta\equiv0$ and $F=K$ for the metallic units, $\Delta_\beta\equiv1$ and $F=K+1$ for norm $+1$;
* that primitive defects do not depend on $q$ and sum over divisors to $\Delta_\beta(q)$.

The finite checks certify the tables and the witnesses of Section 7. The theorems rest on the proofs.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 -I -B verify_lefschetz_defect.py
python3 -I -B independent_oracle.py
~~~

## Appendix A. Parry's criterion

Let $D=\lceil\beta\rceil-1$ and $v(t)=\sum_jt_j\beta^{-j}$. By definition $T_*$ maps $(0,1]$ into itself, and for every $J\ge0$

$$
1=\sum_{j\le J}d^*_j\beta^{-j}+\beta^{-J}T_*^J(1).\tag{$\star$}
$$

In particular $v(d^*)=1$. The same identity holds for the $T_*$-expansion of any $y\in(0,1]$, and for the greedy expansion of $y\in[0,1)$ with $T$ in place of $T_*$.

**(P1).** Let $u=\sigma^kd^*$, the $T_*$-expansion of $y=T_*^k(1)\le1$. If $u>d^*$, let $J$ be the first index where they differ. Then $u_J\ge d^*_J+1$ and, since $T_*^J(y)>0$,
$$y>\sum_{j<J}d^*_j\beta^{-j}+(d^*_J+1)\beta^{-J}=1+\beta^{-J}\big(1-T_*^J(1)\big)\ge1 ,$$
a contradiction.

**(P2), necessity.** Since $\sigma^kd(x)=d(T^kx)$ it suffices to show $d(y)<d^*$ for $y\in[0,1)$. The sequences differ because $v(d(y))=y<1=v(d^*)$. If $d_J(y)>d^*_J$ at the first difference, the same display with $\ge$ gives $y\ge1$.

**(P2), sufficiency.** Let $\mathcal A$ be the set of sequences $t$ with $\sigma^kt<d^*$ for all $k$; their digits are at most $d^*_1=D$, so $X=\sup_{\mathcal A}v\le D/(\beta-1)$. For $t\in\mathcal A$ let $J$ be the first index with $t_J<d^*_J$. Then $\sigma^Jt\in\mathcal A$ and, by $(\star)$,
$$v(t)\le\sum_{j<J}d^*_j\beta^{-j}+(d^*_J-1)\beta^{-J}+\beta^{-J}X=1+\beta^{-J}\big(X-1-T_*^J(1)\big).$$
If $X>1$, taking the supremum over $t$ gives $X-1\le\beta^{-1}(X-1)$, which is impossible. So $X\le1$, and the display gives $v(t)\le1-\beta^{-J}T_*^J(1)<1$. Thus $v(\sigma^kt)\in[0,1)$ for all $k$. Since $\beta v(\sigma^kt)=t_{k+1}+v(\sigma^{k+1}t)$, the digit $t_{k+1}$ is the integer part of $\beta v(\sigma^kt)$, and $t$ is the greedy expansion of $v(t)$. $\qquad\blacksquare$

## References

- A. Rényi (1957). [Representations for real numbers and their ergodic properties](https://doi.org/10.1007/BF02020331). Acta Math. Acad. Sci. Hungar. 8, 477–493.
- W. Parry (1960). [On the $\beta$-expansions of real numbers](https://doi.org/10.1007/BF02020954). Acta Math. Acad. Sci. Hungar. 11, 401–416.
- Y. Takahashi (1973). $\beta$-transformations and symbolic dynamics. Lecture Notes in Math. 330, 454–464.
- S. Ito and Y. Takahashi (1974). [Markov subshifts and realization of $\beta$-expansions](https://doi.org/10.2969/jmsj/02610033). J. Math. Soc. Japan 26, 33–55.
- L. Flatto, J. C. Lagarias and B. Poonen (1994). The zeta function of the beta transformation. Ergodic Theory Dynam. Systems 14, 237–266.
- A. Bertrand (1977). Développements en base de Pisot et répartition modulo 1. C. R. Acad. Sci. Paris 285, 419–421.
- K. Schmidt (1980). [On periodic expansions of Pisot numbers and Salem numbers](https://doi.org/10.1112/blms/12.4.269). Bull. London Math. Soc. 12, 269–278.
- A. Manning (1971). Axiom A diffeomorphisms have rational zeta functions. Bull. London Math. Soc. 3, 215–220.
- S. Ito and H. Rao (2005). [Purely periodic $\beta$-expansions with Pisot unit base](https://doi.org/10.1090/S0002-9939-04-07794-9). Proc. Amer. Math. Soc. 133, 953–964.
- Y.-H. Qu, H. Rao and Y.-M. Yang (2005). [Periods of $\beta$-expansions and linear recurrent sequences](https://doi.org/10.4064/aa120-1-2). Acta Arith. 120, 27–37.
- S. Akiyama, G. Barat, V. Berthé and A. Siegel (2008). [Boundary of central tiles associated with Pisot beta-numeration and purely periodic expansions](https://doi.org/10.1007/s00605-008-0009-7). Monatsh. Math. 155, 377–419.
- B. Adamczewski, Ch. Frougny, A. Siegel and W. Steiner (2010). Rational numbers with purely periodic $\beta$-expansion. Bull. London Math. Soc. 42, 538–552. arXiv:0907.0206.
- C. Kalle and W. Steiner (2012). Beta-expansions, natural extensions and multiple tilings associated with Pisot units. Trans. Amer. Math. Soc. 364, 2281–2318. arXiv:0907.2676.
- Z. Masáková and E. Pelantová (2024). [Periodicity and pure periodicity in alternate base systems](https://doi.org/10.1007/s40993-024-00542-5). Res. Number Theory 10, article 55.
