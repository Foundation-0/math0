# Gaussian integers, Hurwitz quaternions and sums of squares

There are 192 ways of writing 28 as a sum of four squares if we count signs and order. One is $5^2+1^2+1^2+1^2$. Why can’t three squares suffice?

If three squares add up to 28, all three bases must be even. Dividing through by four would give three squares adding up to 7, and the only square residues modulo eight are 0, 1 and 4. No three of them add up to 7 modulo eight.

The [row for 28](certificates/squares.txt#L29) records the obstruction to three squares, the prime 7 that rules out two squares, the four coordinates and the count. The same table covers every integer from 0 to 4,096.

| Squares | Integers represented | Integers excluded | Evidence for each exclusion |
| --- | ---: | ---: | --- |
| Two | 1,198 | 2,899 | An inert prime and its odd exponent |
| Three | 3,415 | 682 | The pair $a,b$ in $4^a(8b+7)$ |
| Four | 4,097 | 0 | Every row has a witness |

## Where the obstructions come from

For a prime $p\equiv3\pmod4$, a square root $t$ of $-1$ would give
$t^{p-1}=(-1)^{(p-1)/2}=-1$ modulo $p$, contradicting Fermat’s little theorem.
So if $p$ divides $x^2+y^2$ and $y$ is invertible modulo $p$, then $x/y$ would give precisely that impossible root. Hence $p$ divides $y$ and therefore $x$. Removing $p$ from both coordinates removes $p^2$ from the norm. Repeating this proves that every such prime occurs to an even power in a positive sum of two squares.

Fermat’s two-square theorem supplies the other half of the argument. For each of the [147 primes](certificates/primes.txt) congruent to 1 modulo 4 up to 2,000, the certificate gives a root of $-1$ and the two squares obtained by Cornacchia’s algorithm. Since $2=1^2+1^2$ and even powers are squares, the remaining step is to multiply representations. For the Gaussian norm $N(a+bi)=a^2+b^2$, this is the Brahmagupta–Fibonacci identity

$$
(ac-bd)^2+(ad+bc)^2=(a^2+b^2)(c^2+d^2).
$$

The obstruction in Legendre’s three-square theorem comes from repeating the descent at 28. Modulo four, each odd base contributes one and each even base contributes zero. A sum divisible by four can therefore have no odd base among the three. After $a$ divisions by four, any proposed representation of $4^a(8b+7)$ contradicts the residue calculation modulo eight.

Both obstructions hold without a size limit. The table gives a witness for every admissible integer in the stated interval, including a representation by four squares for every row as guaranteed by Lagrange’s theorem. For each positive $n$ in the table, the signed, ordered count agrees with Jacobi’s formula

$$
r_4(n)=8\sum_{\substack{d\mid n\\4\nmid d}}d.
$$

At zero the sole ordered tuple is $(0,0,0,0)$.

## Why the extra half-integers matter

Write $a=qb+r$ with $b\ne0$. In the Gaussian plane, rounding the two coordinates of $a/b$ gives a squared distance of at most $2(1/2)^2=1/2$. Multiplication by $b$ scales that distance by $N(b)$, so $2N(r)\le N(b)$.

Four coordinates change the argument. At $(1+i+j+k)/2$ every nearest integer quaternion is a corner of the unit cube, at squared distance one. With divisor 1 this gives $N(r)=N(b)=1$. The same obstruction arises **with both operands integral** when dividing $1+i+j+k$ by 2. Every nearest Lipschitz quotient gives $N(r)=N(b)=4$.

The Hurwitz lattice consists of the integer quaternions and their translate by that centre. More generally, let $t_i$ be the distance from each coordinate of $a\bar b/N(b)$ to its nearest integer. Its distance to the nearest half-integer is $1/2-t_i$. Since $0\le t_i\le1/2$,

$$
\sum_{i=1}^4 \bigl(t_i^2+(1/2-t_i)^2\bigr)\le 1.
$$

One of the two cosets therefore gives squared distance at most $1/2$. Euler’s identity $N(qb)=N(q)N(b)$ gives the same strict descent as in the Gaussian plane. The order of multiplication still matters. The [first quaternion record](certificates/hurwitz.txt#L1) has $ij=k$ and $ji=-k$, both of norm one.

## Where rounding loses a square

Take $x=94\,906\,266$. The norms of $x$ and $x+i$ are **9,007,199,326,062,756** and **9,007,199,326,062,757**. Between $2^{53}$ and $2^{54}$ the spacing is two. Rounding the second norm to nearest with ties to even gives the first. Both have [binary64 encoding](certificates/collision.txt) `0x4340000002202452`. The verifier keeps the two integer norms distinct before making this conversion.

## Reproducing the checks

The `check` target in the [Makefile](Makefile) regenerates the certificates, verifies the arithmetic independently in C11, runs the sanitised and mutation tests and measures the batch kernels. It needs Python 3, a C11 compiler with sanitiser support and an x86-64 processor with AVX2 and AVX-512F for the full run. The [integer oracle](oracle.py) runs on its own without either instruction set.

The [verification notes](VERIFICATION.md) give the file formats, methods, individual timings and limits of the checks.

[Apache-2.0](LICENSE) · `WEIGHTS=0`
