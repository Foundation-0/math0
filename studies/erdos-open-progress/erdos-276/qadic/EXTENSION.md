# Index bounds and a sufficient condition for full avoidance

This supplement uses the same fixed seed and the elementary sieve estimate from the [main report](../PROOFS.md). The random exponents in the proof adapt Section 6 of [Nistal's varying-seed preprint](https://aixiv.online/pdf/2612.06067). All choices here are finite. The quantitative proposition is unconditional. The last section isolates an additional estimate that would settle the original question.

## Notation and statement

Use $q$ from the [certificate](../verify/certificate.json), so $2^{900}<q<2^{930}$, and let $T=2q+1$. Both $q$ and $T$ are prime and the Fibonacci rank of $T$ is $2q$. Write
$$
 \phi=(1+\sqrt5)/2,\qquad C=q+\phi,\qquad
 F(A)=(A-\bar A)/\sqrt5,\qquad x_n=F(C^2\phi^n).
$$
Thus $x_0=T$ and the all-composite sequence starts at $x_1$. Put $H=q^2$ and $B=q\lfloor q/300\rfloor$.

**Proposition.** There are at least $B$ pairwise coprime terms $x_n$, all with least prime factor greater than $q^3$, using only indices
$$
 1\le n<2^{65540 q^3}.
$$
This supplies an index bound in exchange for a smaller prime cutoff than the separate roughness result of the main report.

For $p>5$ that can divide some term, $C$ is invertible modulo $p$. Indeed $C=q+\phi$ is never zero in the whole quadratic algebra, and if just one component vanishes in a split reduction then $C^2\phi^n$ cannot be scalar. In the unit group modulo scalar units write $u=[C^2]$, $v=[\phi]$, $e=\operatorname{ord}(u)$ and $d=\operatorname{ord}(v)$. This group has order $p-(5/p)$ by the split and inert alternatives. We have
$$
 p\mid x_n\iff uv^n=1, \qquad p\mid N_e,\qquad N_e=F(C^{2e}).
$$
The second fact follows from the definition of $e$, independently of the hit. The only hitting prime with $e=1$ is $T$. The small primes $2,3,5$ have Fibonacci ranks $3,4,5$ and are excluded by taking the index divisible by $60$.

## Slight slack at the first order

Let $A$ be the number of primes $p>5$ with $C$ invertible and $e=q$. All divide $N_q$, and satisfy $p=2qi\pm1$ for $i\ge1$ with $(5/p)$ equal to the indicated sign. For clarity, the factor 2 follows from oddness of $p$ and $q$. The sieve estimate in the main report bounds the number of such candidates with $i\le I$ by
$$
  I/125 + E,\qquad E=4\cdot 2^{820}.
$$
We need the modest sharpening
$$
 q-1-A>\lfloor q/295\rfloor.
$$

Suppose otherwise and take the first $q-1-\lfloor q/295\rfloor$ primes of this type in increasing order of $i$, breaking ties arbitrarily. Discard the first $E$ of these and let $m$ be the number left. Since $1+E<q/(294\cdot295)$ we have $m\ge293q/294$. The $k$th remaining prime has $i\ge125k$ by the sieve bound and hence is at least $(2q-1)125k$. Consequently
$$
 N_q\ge ((2q-1)125)^m m!
    > \left((2q-1)125m\frac4{11}\right)^m
    > (88q^2)^m.
$$
Here $m!\ge(m/\exp(1))^m$ follows by integrating $\log t$, $\exp(1)<11/4$ follows from the exponential series, and $(199/100)(293/294)(500/11)>88$. Since $(11/8)^7>8$, we have $88^{293}>2^{1861}$ by writing $88=64(11/8)$. Hence
$$
 88^m>2^{1861q/294}>2^6 q^{2(q-m)}.
$$
The last inequality uses $q<2^{930}$ and $q/294>6$. This contradicts $N_q<C^{2q}<(q+2)^{2q}<2^6 q^{2q}$, the last step following from $(1+2/q)^{2q}<\exp(4)<64$.

## A finite random choice of stride

Take $U=2^{14}q$. Independently for each prime $r\le H$, $r\ne q$, choose $m_r$ uniformly in the $U$ integers from $U$ to $2U-1$. Put
$$
 Q=\prod_{r\le H,\ r\ne q}r^{m_r}
    \prod_{H<r\le q^3}r
$$
with prime indices throughout. Study $x_{Qi}$ for $1\le i\le H$. First remove multiples of $q$ from the index set for $i$. This excludes $T$, since $q\nmid Q$ and $T$ has rank $2q$. For each prime with $e=q$, if any solution to $u(v^Q)^i=1$ exists, all solutions form a single class modulo $\operatorname{ord}(v^Q)$, which is a multiple of $q$. Erase the corresponding class modulo $q$. For every choice of $Q$ this leaves at least
$$
 q(q-1-A)> q\lfloor q/295\rfloor
$$
indices.

If $5<p\le q^3$ hits any remaining term, the part of $d$ coprime to $q$ divides $Q$. Indeed $d\le q^3+1$, every prime factor is at most $q^3$ since $q^3+1$ is even, and the factors exceeding $H$ have exponent one. All exponents are below $U$. Thus $\operatorname{ord}(v^Q)$ is a power of $q$, and so is $e$. Because $q\nmid i$ these two orders are equal. The only remaining possibility is $e=q^2$ since $2q^3>q^3+1$. Each such prime removes at most one index. There are at most $q$ such primes by $p=2q^2j\pm1$, $1\le j\le(q-1)/2$. Erase all these hits as well.

## Controlling common factors

For any prime $p$ hitting two surviving terms at distinct $i,i'$, put $f=\operatorname{ord}(v^Q)$. Then
$$
 e\mid f\mid |i-i'|<H.
$$
As $1,q$ were handled, $e$ has some prime divisor $r\ne q$. Fix one such $r$ as a function of $e$. For each index $i$ hit by this prime put $a=\nu_r(i)$. From $\operatorname{ord}((v^Q)^i)=e$ and $r\mid e$ we obtain
$$
 \nu_r(d)=m_r+a+\nu_r(e),\qquad er^a\mid f.
$$
In particular $p+1\ge d\ge2^U$. For each $e$ all candidate primes are among the divisors of the **fixed** integer $N_e$ that exceed or equal $2^U-1$. Since $N_e<(q+2)^{2e}<2^{1862e}$, there are at most $1862e/(U-1)$ of them. This candidate set does not depend on the random exponents.

Condition on all the exponents other than $m_r$ and fix a candidate $p$. For each possible $a$, at most one of the $U$ choices for $m_r$ can work. For that choice the number of indices hit is at most $H/(er^a)+1$ since the hit lies in one class modulo $f$. Only $a$ with $r^a\le H/e$ are possible in a collision. Summing over them bounds the conditional expected number of indices involved in a collision at $p$ by
$$
 \frac1U\sum_{r^a\le H/e}\left(\frac H{er^a}+1\right)\le \frac{3H}{Ue}.
$$
Indeed the geometric sum costs at most $2H/e$ and the number of exponents at most $H/e$ by $a+1\le2^a$. This also bounds the expectation without conditioning.

Delete all indices involved in any remaining collision. Summing over $e<H$ and all candidates, the expected number deleted is at most
$$
 \frac{3\cdot1862 H^2}{U(U-1)} < \frac H{40000}.
$$
The strict inequality follows already from $3\cdot1862\cdot40000<2^{14}(2^{14}-1)$. Some choice of $Q$ therefore retains more than
$$
 q\lfloor q/295\rfloor-q-H/40000
 \ \ge\ q\lfloor q/300\rfloor.
$$
For the last inequality use $1/295-1/300=1/17700$ and $H(1/17700-1/40000)>2q$. The retained terms are pairwise coprime and have the asserted roughness.

Finally the product of primes up to any integer $t$ is at most $4^t$. This follows by induction since the primes in $(\lceil t/2\rceil,t]$ divide $\binom{t}{\lfloor t/2\rfloor}$, bounded by $2^t$ for even $t$ and by $2^{t-1}$ for odd $t$ by symmetry. Thus $\log_2 Q\le4UH+2q^3$, and $\log_2 H<2q^3$. This proves the proposition.

## A conditional route to full closure

Let $A_j$ count the primes $p>5$ with $C$ invertible, $e=q^j$, and $\nu_q(d)=j$. Suppose for every $j\ge2$ that
$$
  A_j \le \frac{\log N_{q^j}}{(\log\log N_{q^j})^2}. \tag{*}
$$
Here logarithms are natural. A stronger sufficient estimate would put the number of all distinct prime factors of $N_{q^j}$ on the left. Neither estimate is proved here.

To see sufficiency, for an arbitrary finite prime set choose $Q_0$ divisible by 60 and by the prime-to-$q$ parts of all relevant $d$, but coprime to $q$. Among indices $n=Q_0 i$ with $q\nmid i$, every hit by a prime in the set requires $e=\operatorname{ord}(v^{Q_0})=q^j$, $j\ge1$, and deletes just one class of $i$ modulo $q^j$. The first level leaves a fraction at least $(q-1-A)/q>1/295$ among **all** integers $i$ after deleting also $q\mid i$.

For $h=q^j$, the geometric-sum identity gives $C^{2h-1}\le N_h<C^{2h}$ since $C-\bar C=\sqrt5$ and $\bar C>0$. Thus $\log\log N_h>j\log q$ and $\log N_h< (201/100)h\log q$. Under (*) the total additional fraction removed is at most
$$
 \sum_{j\ge2}A_j q^{-j}
 < \frac{201}{100\log q}\sum_{j\ge2}\frac1{j^2}
 < \frac{201}{60000}\cdot\frac34 < \frac1{295}.
$$
Here $\log q>600$ and the series after $j=2$ is bounded by the integral from 2 to infinity. Taking a common period for the finite set gives an index avoiding all its primes. This would answer Erdős #276 affirmatively.

The elementary bound from $p\ge2q^j-1$ and the size of $N_{q^j}$ alone is only $A_j q^{-j}=O(1/j)$. A harmonic upper bound gives no finite total loss. It also does not prove that the classes cover. The passage from the unconditional proposition to arbitrary finite sets remains open.
