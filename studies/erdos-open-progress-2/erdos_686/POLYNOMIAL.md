# Polynomial obstructions for the square case

Let $F_k(z)=\prod_{j=1}^k(z+j)$. The following concern exact identities over
$\mathbb C[t]$. They impose no upper bound on individual integer solutions.

**Theorem.** Suppose $M,L,B\in\mathbb C[t]$, $B$ nonconstant, and
$$
F_k(M)=B F_k(L)\ne 0.
$$
Then the following restrictions hold.

1. For $k\ge 3$, the multiplier $B$ cannot be a polynomial $k$-th power. In particular it cannot be a monomial $ct^b$ with $b>0$.
2. For even $k\ge4$, the multiplier $B$ cannot be any polynomial square.

**Common setup.** Write $X=M+(k+1)/2$, $Y=L+(k+1)/2$, and
$$
f(z)=F_k(z-(k+1)/2)=z^k+c_2z^{k-2}+\cdots,\qquad c_2=-k(k^2-1)/24.
$$
The coefficient follows by pairing the opposite centered roots, or by taking minus half their sum of squares. Write $r=\deg X$, $s=\deg Y$, taking $s=0$ for constant $Y$, including zero. Then
$\deg B=k(r-s)=kd$ with $d>0$. A root of $B$ of multiplicity $u$ forces $X'$ to vanish there to order at least $u-1$. In fact $f(X)$ must vanish to order at least $u$, and the roots of $f$ are simple.

**Part 1.** If $B=A^k$, then $\deg A=d$. The preceding multiplicity estimate gives
$$
r-1\ge (k-1)d,\qquad s\ge(k-2)d+1>d.
$$
Here a root of $A$ of multiplicity $v\ge1$ accounts for at least $kv-1\ge(k-1)v$ zeros of $X'$ with multiplicity.
The degree of $X^k-(AY)^k$ is at most $kr-2s$, by the equation and the vanishing coefficient of $z^{k-1}$ in $f$.
The leading coefficients of $X$ and $AY$ have ratio $\zeta$ with $\zeta^k=1$.
In the factorization into the $k$ factors $X-\xi AY$ for $\xi^k=1$,
the $k-1$ factors with $\xi\ne\zeta$ each have degree $r$.
Thus $X-\zeta AY$ would have degree at most $r-2s=d-s<0$ unless it vanished identically.
But substituting $X=\zeta AY$ leaves $-c_2 A^k Y^{k-2}$ as the unique highest-degree term in
$f(X)-A^k f(Y)$ after cancellation of the leading powers, since $s>0$ and $r>s$. This is impossible.
A monomial $ct^b$ would have $b=kd$, so it is a $k$-th power over $\mathbb C$.

**Part 2.** Write $k=2h$, $h\ge2$, and $B=T^2$. Then $\deg T=hd$.
The same multiplicity estimate gives $T\mid X'$, so
$$
s\ge (h-1)d+1.
$$
Let $S(z)$ be the formal Laurent expansion of $\sqrt{f(z)}$ at infinity with leading term $z^h$.
It is obtained by the binomial expansion of $z^h(1+(f(z)/z^{2h}-1))^{1/2}$.
Since $f$ is even, all exponents in $S$ are congruent to $h$ modulo 2.
Let $G$ be its polynomial part. The negative-power tail is nonzero, since $f$ has simple roots.
Thus
$$
G(z)-S(z)=a z^{-j}+O(z^{-j-2}),\qquad a\ne0,\quad j\ge1,
$$
where $j\equiv h\pmod 2$. Here $O(t^v)$ denotes terms of degree at most $v$ in the formal Laurent series.
We may compose with $X,Y$ since they have positive degree. The equality of squares gives
$S(X)=T S(Y)$ after possibly changing the sign of $T$.
Consequently the polynomial $D=G(X)-T G(Y)$ satisfies
$$
D=aX^{-j}-a T Y^{-j}+O(t^{-(j+2)r})+O(t^{hd-(j+2)s}).
$$
If $j\ge 2$, the unique leading term on the right is $-aT Y^{-j}$, of degree
$hd-js\le hd-2s\le (2-h)d-2<0$. This contradicts polynomiality.

If $j=1$, parity gives odd $h\ge3$. Multiply by $Y$ and cancel the second term to obtain
$$
Y D+aT=aY/X+O(t^{s-3r})+O(t^{hd-2s}).
$$
The first term has degree $-d$. The two error bounds have strictly smaller degree, since
$s-3r<-d$ and $hd-2s\le(2-h)d-2<-d$.
Again a polynomial has a nonzero leading term of negative degree, a contradiction. This completes the proof.

**Implications.** The conclusions also preclude fixed-length formulas using rational functions over $\mathbb Q$ for the starts and the indicated multiplier or its root, if these expressions must take integer values and satisfy the equation for infinitely many integer inputs with nonzero products. Indeed, division writes any such rational function as a rational polynomial plus a proper fraction tending to zero as the input grows in absolute value. The polynomial values at integers have a fixed common denominator, so the proper fraction must vanish on all sufficiently large inputs in that infinite set. It therefore vanishes identically. Likewise an identity holding on infinitely many inputs holds as a polynomial identity.

For odd $k\ge3$, a general square multiplier $T^2$ only forces $d$ even by degrees and $s\ge(k/2-1)d+1$ by $T\mid X'$. The argument above does not eliminate all such squares. Neither part excludes isolated representations, variable lengths, or constructions outside these polynomial hypotheses.
