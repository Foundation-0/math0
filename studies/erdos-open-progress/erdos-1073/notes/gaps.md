# Integer bound for a fixed pair of gaps

In [Gaps.lean](../lean/Gaps.lean), `Gaps.sum_centers` applies for integers $2\le a,b\le H$, any finite set $T$ of primes $p\ge H$, and any sets $S_p$ of distinct integers $n\ge a$ with
$$
p\mid(n-a)!+1,\qquad p\mid n!+1,\qquad p\mid(n+b)!+1.
$$
It gives $\sum_{p\in T}|S_p|\le 10H^2$. The proof uses an explicit bound with no logarithms.

Write $F=\prod_{i=0}^{a-1}(X-i)-1$ and $G=\prod_{i=0}^{b-1}(X+i+1)-1$. At a common complex root $z$, either polynomial can be excluded on a suitable half-plane. When $a\ge3$, $\Re z\le-3/8$ makes the first three factors of the first product have combined modulus at least $(3/8)(11/8)(19/8)>1$. All further factors have modulus greater than one. On the opposite half-plane the first two factors of the second product have combined modulus at least $(5/8)(13/8)>1$ and all further factors have modulus greater than one. If $a=2$ and $b\ge3$, use $-5/8$ as the dividing line and interchange the lengths two and three. When $a=b=2$, subtraction forces $z=-1/2$, which fails. Therefore the integer resultant $D$ is nonzero.

For each $p$ with $S_p$ nonempty, $a+b\le n+b<p$ and the centers represent distinct roots modulo $p$ of both polynomials. The number of centers is at most $a$ since $F$ stays monic of degree $a$. Extend the centers to $a+b$ distinct residues and lift to integers. The Vandermonde matrix on these lifts has determinant prime to $p$. Left multiplication of the Sylvester matrix (shifted polynomials in columns) by this Vandermonde matrix evaluates each shifted polynomial, so every entry of each center row is divisible by $p$. Consequently $p^{|S_p|}\mid D$.

Multiplication by $X-c_i$ increases a bound on absolute coefficients by at most a factor $1+|c_i|\le i+2$. Thus all entries have modulus at most $(H+1)!+1$. Expanding the determinant and using $2H\le H^2$ gives
$$
 H^{\sum_p |S_p|}\le\prod_p p^{|S_p|}\le |D|
 \le(a+b)!\,((H+1)!+1)^{a+b}\le H^{10H^2}.
$$
This proves the bound.
