# Uniform bounds for prime powers sharing a residue at index three

Let $(n,3,j)$ be a bad triple, $4\mid n$, $u$ the odd part of $n$, $c=n-j$, $M=(n-2)/2$. These bounds use no row-size cutoff and concern **products** of full prime powers. For related size estimates see the [cubic follow-up](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_followup) and [residue-group analysis](https://erdosproblems.ai/wiki/research/erdos_699/remaining/details/cubic_residue_groups). They do not bound $n$ uniformly.

For $J=j$ or $J=c$, the [factorial-valuation argument](README.md#congruences) gives $J\bmod p^a\le r$ on every odd full prime power $p^a\Vert n-r$, $r=0,1,2$, except possibly the single power $3$ for $r=0,1$. Define $v=u/3$ if $3\Vert u$ and $v=u$ otherwise. Thus $v\mid J$, and the reduced denominator $\lambda$ of $J(n-J)/(n-1)$ is one or three.

## Factors of the first neighbor

Take any $P\mid n-1$ for which $P\mid J$ in some orientation. In particular this covers any product of active components sharing one label on $n-1$, since switching orientation takes label one to label zero. Then
\[
 \boxed{27u^2 P^6<4n^4.}
\]
If $j$ is even the right side may be divided by sixteen.

To prove this, write $T=(n-1)/P$, $x=J/P$ so $0<x<T$. Define
\[
 F=x(T-x)(2T-x).
\]
Multiplication by $P^3$ gives $J(n-1-J)(2n-2-J)$, congruent to $J(J-1)(J-2)$ modulo $M$. The residue condition at each prime power of $M$ thus gives $M\mid F$, since $\gcd(P,M)=1$. Also $v\mid x$. When $3\Vert u$ the number $T$ is prime to three, so one of $x,T-x,2T-x$ is divisible by three. This gives $u\mid F$ even in that case. Finally $F$ is even because $T$ is odd. If $j$ is even then $x$ is even, and the even numbers $x,2T-x$ have sum two modulo four, so $8\mid F$. As $M$ and $u$ are odd and coprime,
\[
 u(n-2)\mid F,\qquad 4u(n-2)\mid F\quad (2\mid j).
\]
For $z=(T-x)/T$ the ratio $F/T^3=z(1-z^2)$ is less than $2/(3\sqrt3)$, by maximization on $(0,1)$ with the unique maximizer irrational. The bound follows from $(n-1)^3<n^2(n-2)$ for $n\ge8$.

## Factors of the second neighbor

Let $Q$ be a product of full components of $M$ with a common label on $j$. Then
\[
 \boxed{Q^2<2n,\quad Q^2<n\text{ unless } u\in\{1,3\}.}
\]
In fact $Q^2\ge n$ would force label two on $j$, $\lambda=1$, odd $j$ and $Q^2=c(n+c-2)/(n-1)$.

Write $\kappa=\lambda J(n-J)/(n-1)$, which is independent of orientation. At the middle label $Q^2\mid\kappa-\lambda$ follows from $Q\mid J-1,n-J-1$ and $\gcd(Q,n-1)=1$. Thus
\[
 Q^2\le\kappa-\lambda\le\frac{\lambda(n-2)^2}{4(n-1)}<\frac{3n}{4}.
\]
For either outer label choose $J$ divisible by $Q$. We have the positive integer
\[
 d=\frac{2\lambda J-\kappa}{Q^2}
  =\frac{\lambda J(n+J-2)}{Q^2(n-1)},\qquad
 v\mid d,\qquad dQ^2<2\lambda n.
\]
Indeed $Q\mid J,n+J-2$ and $\gcd(Q,n-1)=1$. Also $v\mid J$ and $\gcd(v,Q(n-1))=1$. For even $J$, exactly one of the even numerator factors $J,n+J-2$ is a multiple of four, so $8\mid d$ and $Q^2<3n/4$. For odd $J$ we have $d\equiv\lambda\bmod4$. If $\lambda=3$, then $3\nmid\kappa$ by reduction, and $3\nmid d$ follows from $dQ^2=6J-\kappa$. Thus $d\ge7$ and $Q^2<6n/7$. For $\lambda=1$ the only case left with $Q^2\ge n$ is $d=1$, forcing $v=1$. The choice $J=j\le n/2$ would give $Q^2\le(n/2)(3n/2-2)/(n-1)<n$, so $J=c$ as claimed.
