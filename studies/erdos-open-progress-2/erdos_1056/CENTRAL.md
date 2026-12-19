# Central blocks of prescribed equal length

Notation as in [REDUCTION.md](REDUCTION.md): $M(p)$ counts positive indices, $B_d=(2d-1)!!$, and for a prime $p$ we write $m=(p-1)/2$.

## The sequence $A_d$

For even $d\ge4$ put
$$
A_d=B_d-2^d=\prod_{i=1}^d(2i-1)-2^d .
$$
$A_d$ is a positive odd integer ($B_3=15>8$ and the ratio $B_{d+1}/B_d=2d+1$ exceeds $2$), and it has no prime divisor at most $2d$, since every odd prime that small divides $B_d$. Let $p\mid A_d$. Since $2j\equiv-(2(m-j)+1)$ and $2m\equiv-1$,
$$
\prod_{j=m-d+1}^{m}j\equiv(-1)^d2^{-d}B_d\equiv1,\qquad
\prod_{j=m+1}^{m+d}j\equiv2^{-d}B_d\equiv1 ,
$$
for even $d$, provided $m\ge d$. That holds because $p>2d$. Equality $m=d$ is impossible: the left product would give $m!\equiv1$, whereas Lemma 2 gives $(m!)^2\equiv(-1)^{m+1}=-1$ for even $m$. Hence $p\ge2d+3$.

**Theorem 1.** Let $E$ be a finite nonempty set of even $d\ge4$ with $\gcd_{d\in E}A_d>1$. Every prime divisor $p$ of the gcd has $M(p)\ge2|E|+1$, with hits at $m$ and every $m\pm d$, $d\in E$, all in $[1,p-1]$. Conversely, hits at $m$ and $m\pm d$ for an even $d$ force $p\mid A_d$, so the criterion is exact for this centred pattern.

## Every $d\equiv6\pmod{12}$ occurs

**Theorem 2.** For every $d\equiv6\pmod{12}$ there is a prime $p\equiv3\pmod4$ with $p\ge2d+7$ such that
$$
1<m-d<m<m+d<p-2<p-1<p,\qquad (m-d)!\equiv m!\equiv(m+d)!\equiv\pm1 ,
$$
and either $m!\equiv1\equiv1!\equiv(p-2)!$ (five hits) or $m!\equiv-1\equiv(p-1)!$ (four hits). In particular two adjacent unit blocks $(m-d,m]$ and $(m,m+d]$ of the same prescribed length $d$ occur, extending to at least three adjacent unit blocks, and $d$, $p$ can both be taken arbitrarily large.

*Proof.* Among the $d$ odd factors of $B_d$ exactly $d/2$ are $\equiv3\pmod4$, an odd number, so $B_d\equiv3$ and $A_d\equiv3\pmod4$ because $4\mid2^d$. Some prime divisor $p$ of $A_d$ is therefore $\equiv3\pmod4$. From the previous section $p\ge2d+3$, and $p\ne2d+3$ because $3\mid2d+3>3$. So $p\ge2d+7$ and the chain of inequalities holds. The central identities are those above. Since $m$ is odd, Lemma 2 gives $(m!)^2\equiv1$, so $m!\equiv\pm1$. If $m!\equiv1$ add the free hits $1$ and $p-2$; if $m!\equiv-1$ add $p-1$, as $(p-1)!\equiv-1$. $\square$

The whole statement, including the existence of the prime and both sign cases, is kernel-checked in [lean/Center.lean](lean/Center.lean) (`Center.central`, `Center.unbounded`). Both signs occur: $(d,p)=(6,10331)$ has $m!\equiv1$ (here $A_6=10331$ is prime) and $(54,1867)$ has $m!\equiv-1$. No infinitude of either sign separately is claimed.

The distances are prescribed in advance, whereas in the tetrad family of [REDUCTION.md](REDUCTION.md) the block lengths are tied to the prime. Unlike blocks of fixed length (see [OBSTRUCTIONS.md](OBSTRUCTIONS.md)), the central blocks grow with $d$ and their offsets move with $p$, which is how the construction evades the resultant obstruction.

## Nine hits modulo 5171

Exact integer arithmetic gives
$$
\gcd(A_{1014},A_{1718},A_{2564},A_{2584})=5171 ,
$$
a prime with $m=2585$. Theorem 1 gives the nine indices
$$
1,\ 21,\ 867,\ 1571,\ 2585,\ 3599,\ 4303,\ 5149,\ 5169,
$$
all with factorial $\equiv1\pmod{5171}$, that is eight adjacent unit blocks. A direct scan of $n!\bmod5171$ shows that this is the largest positive-index fibre at this prime, so $M(5171)=9$. It is a structured example, not a record: already $M_0(3011)=11$, and the record primes are listed in OEIS A060427. The cut $21$ also comes from the tetrad family, as $5171\mid21!-1$.

## How often can one prime serve many distances?

Let $\mathcal D_N=\{d\in[N/2,N]:d\equiv6\pmod{12}\}$, let $P_N$ be the set of primes $p\equiv3\pmod4$ dividing some $A_d$, $d\in\mathcal D_N$, and let $t_p$ be the number of such $d$ for $p$. Theorem 2 gives
$$
\sum_{p\in P_N}t_p\ge|\mathcal D_N|=N/24+O(1),\qquad M(p)\ge2t_p+2 ,
$$
since all the central pairs at one prime coexist and at least one end hit is available. So if these distances could be covered by $o(N)$ primes along some sequence of $N$, the answer would be yes. Conversely, under a hypothetical uniform bound $M(p)\le B$, at most $(B-2)/2$ distances share a prime, so at most $(B-2)\pi(Y)/2$ distances have an eligible divisor at most $Y$; with $Y=o(N\log N)$ almost every distance in the progression would then have all its eligible prime divisors above $Y$. Only the Chebyshev bound $\pi(Y)=O(Y/\log Y)$ is needed.

Unconditionally $|P_N|\gg N^{1/3}$. Order the distances belonging to one prime. At most $N/L$ consecutive gaps exceed $L$. A gap $h\le L$ following $d$ means $\prod_{i=1}^h(2d+2i-1)\equiv2^h$, a nonzero polynomial congruence of degree $h$ in $d$, and all eligible $d$ are distinct modulo $p>N$. So $t_p\le1+N/L+L(L+1)/2$, and $L=\lceil N^{1/3}\rceil$ gives the bound after summing. This is the same elementary gap count as [Garaev, Luca and Shparlinski, Theorem 12](https://citeseerx.ist.psu.edu/document?doi=6185a4e93de195aebbcbc34fea96fb1886871652&repid=rep1&type=pdf#page=16). Neither estimate gives a sublinear cover, and failure of this centred strategy would not disprove #1056, since a positive answer need not use the centre.
