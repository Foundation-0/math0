# Two excluded windows of length $10^{15}$

Two independent exact-integer oracles exclude every integer in

| Interval | Multiples of 360360 | After prime strikes through 503 | Unresolved |
| --- | ---: | ---: | ---: |
| $(10^{22},\,10^{22}+10^{15}]$ | 2,775,002,775 | 34,648 | 0 |
| $(10^{30},\,10^{30}+10^{15}]$ | 2,775,002,775 | 34,220 | 0 |

Only the first window adjoins the reported GPU exclusion to $10^{22}$; taking that computation as reported, any barrier exceeds $10^{22}+10^{15}$. The window at $10^{30}$ says nothing about the first barrier. Neither window has been checked by a proof kernel.

## Why the strikes are exhaustive

If $d\mid m$ and $m>d^2$, each divisor $e$ of $d$ pairs with $m/e>d$, so $\tau(m)\ge2\tau(d)$; strictness matters at a square. Both oracles rederive the 360360 wheel on their own interval rather than assume it. [oracle_stride.py](oracle_stride.py) lifts $M$ through $2,2,3,2,3,5,7,11,13$, killing each nonzero class $n/M\equiv r\bmod p$ with an explicit shift $k\le24$ and divisor $d=\gcd(Mr-k,Mp)$ satisfying $2\tau(d)>k+2$ and $n-k>d^2$. [oracle_packed.py](oracle_packed.py) crosses out the whole residue table modulo 360360 and checks that only zero remains.

For $k\mid360360$, $k\le24$, with $4\tau(k)>k+2$ (that is $k\in\{1,2,3,4,5,6,8,9,10,12,18,20,24\}$) and every prime $17\le p\le503$, the class $n\equiv k\bmod p$ is impossible: $kp\mid n-k$, $p\nmid k$ and $n-k>(kp)^2$, so $\tau(n-k)\ge4\tau(k)$. No coprimality of $k$ and $(n-k)/k$ and no valuation-one condition is used.

The stride oracle walks CRT lanes modulo $360360\cdot17\cdot19\cdot23$ in byte arrays and certifies composite cofactors by base-2 Fermat failures only where the divisor budget justifies it, falling back to explicit small-divisor counting to depth 512. The packed oracle walks lanes modulo $360360\cdot17\cdot19$ with 65,536-bit periodic masks, strips prime powers across a window of shifts and uses base-3 Fermat failures (four divisors if nonsquare, three if square). Neither treats a Fermat pass as primality; an unrefuted integer is printed and the program exits nonzero. Each log row gives the endpoints, grid count, post-strike count, the SHA-256 of the sorted post-strike integers (decimal, LF-terminated) and the unresolved list. The fingerprints agree across the two implementations: `9bfe9bf5…3c61136` at $10^{22}$ and `e9cba275…a570c083` at $10^{30}$.

## A family that defeats every fixed paired-divisor cutoff

Write $s(j)$ for the part of $j$ supported on primes $\le13$ and $r(j)=j/s(j)$. For every $k\ge1$, $D(k)=s(k)\,r(k+2)$ satisfies $2\tau(D(k))\le k+2$ (for $x=k+2\ge256$ from $\tau(r(x))\le x^{1/4}$ and $\tau(k)\le2\sqrt k$; below that by direct counting, the exceptions to $4\tau(k)\le k+2$ for $k<62$ being exactly $1,2,3,4,5,6,8,9,10,12,16,18,20,24$, each with $k+2$ 13-smooth). Fix $B\ge4$, $L=\operatorname{lcm}(1,\dots,B)$, and take $n\equiv0\bmod s(L)$, $n\equiv-2\bmod r(L)$. Every $d\le B$ dividing $n-k$ then divides $D(k)$, so even the pooled test with all small divisors and their complements passes at every shift. Adding $n\equiv1\bmod q$ for a prime $q>B$ makes $n-1$ a composite nonsquare, so the first true inequality fails. This limits one specified sieve, not every congruence argument.

Under Dickson's prime-tuples conjecture, for every fixed depth $K$ and every $H$ with all prime factors $\ge17$ there are infinitely many $n\equiv-2\bmod H$ satisfying all true inequalities through $k=K$: the forms $(a+Ct-k)/D(k)$ form an admissible tuple, and making them prime gives $\tau(n-k)=2\tau(D(k))\le k+2$. Neither $K$ nor $n$ is uniform in the other, so this does not reach $K=n-1$.

## Reproduction

```sh
for mode in '-I -B' '-I -O -B' '-I -B -W error'; do
    timeout -k 5 180 python3 $mode oracle_stride.py || exit 1
    timeout -k 5 200 python3 $mode oracle_packed.py || exit 1
done
```

Each full run recomputes both windows and was bounded by a 180 s or 200 s timeout; the six saved logs (`stride.*.log`, `packed.*.log`) are byte-identical within each implementation and agree on the result rows across implementations. The stride oracle rejects 38 invalid local objections and the packed oracle 26 false barrier claims. Both use only the standard library and share no code. These searches were not rerun for packaging.
