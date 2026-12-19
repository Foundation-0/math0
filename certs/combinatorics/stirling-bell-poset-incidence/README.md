# Stirling inversion, Bell congruences and partition lattices

The $(20,1)$ entry of the product of the two Stirling matrices is exactly
zero. Summing the products in binary64 from left to right gives **−16**.
At $(20,3)$ the result is **2,732**, again for an exact zero.

Each calculation can be reproduced from the [integer tables](data/stirling.json),
[incidence matrices](data/lattices.json) and [rounding traces](data/cancellation.json).
All proof checks use integers. A separate experiment replays
the rounding traces in binary64. The [reproduction guide](TESTING.md)
covers the offline checks and the scalar, AVX2 and AVX-512F benchmarks.

## What is certified

| Calculation | Range | Checks |
|---|---|---:|
| Both triangular inverse products | $0\le k\le n\le25$ | 702 entries |
| Three changes of polynomial basis | $0\le n\le25$, 26 integer arguments | 2,028 evaluations |
| Strict log-concavity of both positive supports | $1\le k<n\le25$ | 600 inequalities |
| Strict binomially normalised inequalities | Same positions | 600 inequalities |
| Bell numbers from two counting arguments | $0\le n\le25$ | 26 values |
| Touchard congruences | Six primes, $0\le n\le12$ | 78 residues |
| Partition and Boolean lattices | $1\le n\le6$, both orders of multiplication | 99,256 entries in 24 products |

### From permutations to partitions

Write $s(n,k)$ for the signed Stirling numbers of the first kind,
$c(n,k)=|s(n,k)|$ for cycle counts and $S(n,k)$ for set partition counts.
All three triangles start at one. Inserting the last point into an
existing cycle gives $n-1$ choices. Inserting it into one of $k$ blocks
gives $k$ choices. Allowing a new singleton gives the recurrences

$$
s(n,k)=s(n-1,k-1)-(n-1)s(n-1,k),\qquad
S(n,k)=S(n-1,k-1)+kS(n-1,k).
$$

The verifier evaluates the following identities at every integer from
$-12$ to $13$. A polynomial of degree at most 25 with 26 distinct roots
vanishes identically. The empty product is one.

$$
x^n=\sum_{k=0}^n S(n,k)x^{\underline{k}},\qquad
x^{\underline n}=\sum_{k=0}^n s(n,k)x^k,\qquad
x^{\overline n}=\sum_{k=0}^n c(n,k)x^k.
$$

It also multiplies both triangles directly, checking each entry over
the integers.

$$
\sum_{j=k}^n s(n,j)S(j,k)=\sum_{j=k}^n S(n,j)s(j,k)=\delta_{nk}.
$$

Summing the cycle counts gives $n!$. Summing the partition
counts gives the Bell number $B_n$. Choosing the points outside the block
of a distinguished point independently gives
$B_{n+1}=\sum_{j=0}^n\binom{n}{j}B_j$.

### Strict log-concavity and Newton's inequalities

For either row $a_k=S(n,k)$ or $a_k=c(n,k)$, each stored margin
$a_k^2-a_{k-1}a_{k+1}$ is positive. The stronger Newton inequality,
with the binomial denominators cleared, is

$$
k(n-k)a_k^2>(k+1)(n-k+1)a_{k-1}a_{k+1}.
$$

The roots explain the strictness in the Harper and Lieb results.
The cycle polynomial is a rising factorial. The partition polynomials
$T_n(x)=\sum_k S(n,k)x^k$ satisfy $T_1=x$ and $T_{n+1}=x(T_n+T_n')$. If $T_n$ has simple roots
$r_1<\cdots<r_n=0$, the signs of $T_n+T_n'$ alternate at those roots.
Its sign far to the left is opposite to its sign at $r_1$. This accounts
for all $n$ roots, each negative and simple. Multiplication by $x$ adds
a simple root at zero.

For either polynomial take its $(k-1)$st derivative $Q$, of degree
$d=n-k+1$. Rolle's theorem gives $d$ distinct real roots. When $Q(0)$
is non-zero, strict Cauchy–Schwarz applied to their reciprocals gives
$(d-1)Q'(0)^2>dQ(0)Q''(0)$. Substitution gives the displayed inequality.
When $Q(0)=0$, simplicity gives $Q'(0)\ne0$ directly.

Row sums alone cannot force this behaviour. The row $(0,1,7,6,1)$ and
the positive sequence $(2,1,10,1,1)$ both sum to 15. The latter drops
then rises, and $1^2<2\cdot10$. The tables give **44** such sequences,
one for each family and degree from 4 to 25, with the same length and
sum as the original row. Every example fails unimodality, log-concavity
and the normalised inequality.

### Why primality matters

Rotate the $p$ new points in a partition of $n+p$ points. For prime $p$
each orbit has size one or $p$. In a fixed partition the new points
either form separate singletons or all lie in one block. Removing the
singletons gives $B_n$ possibilities. Contracting the common group to
one point gives $B_{n+1}$. Thus $B_{n+p}\equiv B_n+B_{n+1}\pmod p$.
The six primes tested are $2,3,5,7,11,13$.

At $n=1$ each of the following composite moduli fails.

| $m$ | $B_{1+m}$ | Left residue | $(B_1+B_2)\bmod m$ |
|---:|---:|---:|---:|
| 4 | 52 | 0 | 3 |
| 6 | 877 | 1 | 3 |
| 9 | 115,975 | 1 | 3 |

### Möbius inversion in the incidence algebra

Order partitions by refinement and put $\zeta(x,y)=1$ when $x\le y$,
zero otherwise. Back substitution gives the integer matrix $\mu$.
The verifier multiplies it on both sides by $\zeta$ and checks each
comparable pair independently. If $r_C$ counts the blocks of $x$
inside a block $C$ of $y$, the Schützenberger–Rota formula is

$$
\mu(x,y)=\prod_{C\in y}(-1)^{r_C-1}(r_C-1)! .
$$

Each factor counts cycles with sign. Summing over intermediate partitions
amounts to summing the signs of all permutations within each group of
blocks. A transposition pairs opposite signs whenever a group has size
at least two. Only the diagonal survives.

There are 2,905 partition intervals and 1,092 subset intervals, including
singletons. The bottom-to-top values are $(-1)^{n-1}(n-1)!$ for $\Pi_n$
and $(-1)^n$ for the Boolean lattice. For six points these are $-120$
and $1$. The verifier also groups the partitions by block count to recover
each Stirling row through degree six.

### Where binary64 loses the zero

For each $j=k,\ldots,n$, round both factors to nearest with ties to even,
round their product, then round the addition to the running sum.
The table gives the largest magnitude **before** rounding.

| $(n,k)$ | Largest $\lvert s(n,j)S(j,k)\rvert$ | Exact sum | Binary64 |
|---|---:|---:|---:|
| $(20,1)$ | 668,609,730,341,153,280 | 0 | −16 |
| $(20,3)$ | 15,730,531,912,116,328,720 | 0 | 2,732 |
| $(22,1)$ | 298,631,902,863,216,384,000 | 0 | −14,337 |

Since $S(j,1)=1$ for $j\ge1$, the first case has no term above $10^{19}$.
It already exceeds the consecutive integer range of binary64. The other
two cases exceed both $10^{19}$ in term magnitude and $10^3$ in absolute
error. The order of operations matters even within one term. Rounding the
exact integer products first gives 684 in the middle case.

## Native verification

The C11 kernels use 64-bit lanes for modular matrix products and Bell
residues. Strict log-concavity is checked on the full integers using
three 30-bit limbs per coefficient. A complete run compares 497,104
output words per path with the oracle, including padding and negative
test cases. The [testing notes](TESTING.md) explain the arithmetic
bounds, mutation counts and seven-trial CPU timings.

[Apache-2.0 licence](LICENSE) · `WEIGHTS=0`
