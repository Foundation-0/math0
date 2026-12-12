# Two summatory functions

For a positive integer $n$, write $\Omega(n)$ for the number of prime factors counted with multiplicity. Then $\lambda(n)=(-1)^{\Omega(n)}$, and $\mu(n)$ equals $\lambda(n)$ on squarefree integers and zero elsewhere. Both functions take the value one at $n=1$. Write

$$
M(x)=\sum_{n\le x}\mu(n),\qquad
L(x)=\sum_{n\le x}\lambda(n).
$$

Here $L$ denotes the Liouville sum. The prime-power factor used for Mangoldt inversion has a separate role.

## Where the inequalities fail

Pólya proposed $L(n)\le0$ for every integer $n\ge2$. The exhaustive scan reproduces [Tanaka's first counterexample](https://doi.org/10.3836/tjm/1270216093). The ten zeros up to that point are
$2,4,6,10,16,26,40,96,586,906150256$.

| $n$ | $M(n)$ | $L(n)$ |
| ---: | ---: | ---: |
| 906,150,256 | 9,151 | 0 |
| 906,150,257 | 9,152 | 1 |

The same scan tests $M(n)^2<n$ at all 906,150,256 integers from 2 to 906,150,257 inclusive. The inequality holds throughout this interval.

The stronger bound proposed by von Sterneck, $4M(n)^2<n$ for $n>200$, admits a concrete counterexample. The two calculations below give

$$
M(7725038629)=43947,\qquad
4\cdot43947^2-7725038629=316607.
$$

At that point $M(n)^2=1931338809<n$. The classical Mertens conjecture concerns $M(n)^2<n$ for all $n>1$. [Odlyzko and te Riele, p. 139](https://ir.cwi.nl/pub/1823/1823D.pdf#page=2) distinguish the two bounds and give an indirect disproof of the classical conjecture. The [smoothed sum](ingham.md) gives a separate indirect witness for the classical bound.

## Exhaustive scan

For every prime $p\le30102=\lfloor\sqrt{906150257}\rfloor$, the segmented sieve in [summatory.c](../summatory.c) multiplies the entry at $n$ by $-p$ once for each $p^a\mid n$, $a\ge1$. The absolute product divides $n$ at every step, so a signed 32-bit word suffices. If the final absolute product falls short of $n$, one larger prime remains. There cannot be two, even with multiplicity, since their product would exceed the search limit. Flipping the sign in that case gives $\lambda(n)$. A mark on every multiple of $p^2$ suffices to recover $\mu(n)$.

The scan checks the inequalities at each integer, squaring in 64 bits. It records the two sums at powers of ten, all zeros of $L$, and the first positive value after one. This exhaustive step establishes minimality. The independent calculation below verifies the 19 recorded triples and the extra Mertens value.

## Independent evaluation

The divisor sum $\sum_{d\mid m}\mu(d)$ is one at $m=1$ and zero otherwise, by expanding a product of $1-1$ over distinct primes. Hence

$$
1=\sum_{ij\le x}\mu(j)=\sum_{i\le x} M(\lfloor x/i\rfloor).
$$

The scan stores the first million Mertens values. For the larger argument $N=7725038629$ it uses this identity to solve for the term $i=1$, grouping equal quotients $q=\lfloor x/i\rfloor$ through $i=\lfloor x/q\rfloor$. At $x=\lfloor N/k\rfloor$, each required value with $i\ge2$ is at $\lfloor N/(ki)\rfloor$. Decreasing $k$ therefore puts every dependency before its use. Each group contributes at most the sum of its quotients in absolute value. Their total is bounded by $33N$ by grouping $i$ into intervals $[2^j,2^{j+1})$, safely within signed 64-bit arithmetic.

The [independent verifier](../summatory.py) sieves $\mu$ directly up to two million, reversing signs at multiples of a prime and setting multiples of its square to zero. It splits the pairs $ij\le x$ into the strips $i\le r$ and $j\le r$ for $r=\lfloor\sqrt{x}\rfloor$. Their overlap contributes $rM(r)$. Rearranging gives

$$
M(x)=1+rM(r)-x-
\sum_{i=2}^r\left(M(\lfloor x/i\rfloor)+\mu(i)\lfloor x/i\rfloor\right).
$$

Finally $\lambda(n)=\sum_{d^2\mid n}\mu(n/d^2)$. Only the unique squarefree remainder contributes, and removing a square preserves the parity of $\Omega(n)$. Thus the verifier obtains the second column of sums from

$$
L(x)=\sum_{d\le\sqrt{x}}M(\lfloor x/d^2\rfloor).
$$
