# Additional families with full factorial moduli

Write $W(x)$ for the number of primes $p\ge5$ with $(p-1)!+1<x$. These Wilson examples have even indices $p-1$. The following additions use [the formalized reflection identity](../lean/Erdos1073Partial.lean) and are proved in [OddFamily.lean](../lean/OddFamily.lean). See [the main README](../README.md) for the earlier parity observation of Erdős and Stewart.

## A finite additive bound

For odd $j\ge5$ choose $m(j)=j$ if $j!+1$ is composite. Otherwise put $p=j!+1$ and $m(j)=p-1-j$. In the second case $j!\equiv-1=(-1)^j\pmod p$, so reflection gives $p\mid m(j)!+1$. Since $m(j)>j$, the latter is composite. Both choices give odd indices with $j\le m(j)\le j!$. This proves unboundedness with odd indices.

For any finite set $I$ of these inputs satisfying $j\le J<j!-j$ for all $j\in I$, the two choices have disjoint ranges, and $j!-j$ is strictly increasing here. The outputs $m(j)!+1$ are distinct and disjoint from the Wilson examples. Thus whenever $(J!)!+1<x$,
$$
A(x)\ge W(x)+|I|.
$$
In particular take $I=\{2t+1,2t+3,\ldots,2u-1\}$ and $J=2u-1$. If $2\le t<u$ and $(2t+1)!-(2t+1)>J$, the gain equals $u-t$. The Lean names are `odd_infinite`, `combined_lower` and `interval_lower`.

## Even indices outside the Wilson construction

For any natural $B$, take $j=6((B+3)!+1)+2$. The number $j!-1$ is $2\bmod3$ and has a prime divisor $p\equiv2\pmod3$ by multiplicativity. Necessarily $p>j$. Set $n=p-1-j$. Now $j$ is even and $j!\equiv1\pmod p$, so $p\mid n!+1$ by reflection. Since $p>j>(B+3)!+1$, we have $n>B+3$. Furthermore $n\equiv2\pmod6$, so $n+1$ is composite. As $n!+1\equiv1\pmod3$, its prime divisor $p$ is proper. This produces unboundedly many composite factorial values with even indices distinct from all the Wilson indices. See `even_nonwilson` in Lean.

These families use large full factorial values. The argument does not place two prime factors within a polynomial bound in the index.

There is also a **semiprime** conclusion, formalized as `even_pair`. Since $k=(n!+1)/p$ is $2\bmod3$, it has a prime factor $q\equiv2\pmod3$. Consequently $pq\mid n!+1$, with both $p,q>n>B$. The primes may coincide. This yields unbounded semiprimes witnessed at indices $n\equiv2\pmod6$ for which $n+1$ is composite.
