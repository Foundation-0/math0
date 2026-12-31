# When does the least binomial gcd attain the Erdős–Szekeres bound?

The prime triples $41,43,47$ and $101,103,107$ have the same two gaps, $2$ and $4$. In one case the minimum is the middle prime. In the other it is the product of the two smaller primes.

$$
f(41\cdot43\cdot47)=43,\qquad f(101\cdot103\cdot107)=101\cdot103,
\qquad
f(n)=\min_{1<k\le n/2}\gcd\left(n,\binom nk\right).
$$

[Erdős 700(a)](https://www.erdosproblems.com/700) asks when $f(n)=n/P(n)$, where $P(n)$ is the largest prime factor of $n$. [Erdős and Szekeres, pp. 98–99](https://users.renyi.hu/~p_erdos/1978-46.pdf) use the largest prime power $Q(n)$ dividing $n$. The two readings agree for squarefree integers, including all the triples and five-prime products below.

## Three close primes

Let $p<q<r$ be primes. Write $d=q-p$, $h=r-q$ and $e=r-p$. Whenever $e^2<p$, [Triples.lean](Triples.lean) gives the exact minimum.

$$
f(pqr)=
\begin{cases}
p & \text{if }h\le d\ \text{or }r\le h(2h-1),\\
q & \text{otherwise, if }p\le e(e+d-1),\\
pq & \text{otherwise.}
\end{cases}
$$

Thus equality holds precisely when **all three** inequalities $d<h$, $h(2h-1)<r$ and $e(e+d-1)<p$ hold. The test uses only the gaps and the two outer primes.

The [earlier two-value formula](https://www.erdosproblemaday.com/day/700-gcd-binomial) assumes $10e^2<p$. [Adam Tresmontant](https://www.erdosproblemaday.com/submission/yzwb6a) proved the increasing-gap case under $2e^2<p$. In the wider range, increasing gaps alone allow all three values. The first example above gives $q$, the second gives $pq$, and $197,199,211$ give $p$. The size assumption matters. At $101,103,113$ the displayed rule would predict $101$, whereas the minimum is $103$.

### Where the cutoffs come from

The index $r$ gives $pq$. Indeed, $r$ is absent from the binomial coefficient by Lucas’s theorem, and $pq$ divides it because $n$ divides $r\binom nr$. To get a smaller gcd, two of the three primes must be absent from the binomial coefficient. If these are $a,b$, then $ab\mid k$ because $n\mid k\binom nk$. Write $k=abt$ and let $c$ be the remaining prime. By symmetry we can take $2t\le c$ when ruling out a pair. To exhibit one it suffices to have $0<t<c$.

In base $a$, compare $bt$ with $bc$ after removing the final zero. Kummer's carry criterion requires

$$
bt\bmod a\le bc\bmod a,\qquad
bt\bmod a^2\le bc\bmod a^2.
$$

These suffice because $bc<a^3$. The same two tests apply with $a,b$ interchanged. A third absent prime would force $n$ to divide the interior index $k$. The residues of $qr,pr,pq$ modulo $p,q,r$ respectively are $de,q-dh,eh$.

If $h\le d$, take $t=\lfloor q/h\rfloor+1$ for the pair $q,r$. Then $q<ht<r$, and the two tests hold in both bases. This leaves the smallest possible gcd, $p$.

Suppose now that $d<h$.

* For $p,q$, the test modulo $q^2$ gives $pt\le pr-q^2$, so $t<h$. But then $pt\bmod q=q-dt>q-dh$.
* For $q,r$, the test modulo $q^2$ gives $rt\le pr-q^2$, hence $t\le h-d-1$. In base $r$ we need $r\le ht+eh$. These conditions force $r\le h(2h-1)$, and then $t=h-d-1$ works.
* For $p,r$, the test modulo $p^2$ gives $rt\le qr-p^2$, hence $t\le e+d-1$. If $et<p$, the test modulo $p$ forces $t\le d$, while the test modulo $r$ forces $r\le et+eh\le e^2$. Thus $p\le e(e+d-1)$ is necessary. When it holds, $t=\lfloor p/e\rfloor+1$ works.

## Five distinct primes

What is the smallest possible largest prime factor of a product attaining equality? And what is the smallest such product? They come from different factorisations.

| Quantity minimised | Minimum | Factorisation | $f(n)$ |
|---|---:|---|---:|
| $P(n)$ | 37 | $48174=2\cdot3\cdot7\cdot31\cdot37$ | 1302 |
| $n$ | 21630 | $21630=2\cdot3\cdot5\cdot7\cdot103$ | 210 |

[Five.lean](Five.lean) proves both minima over **all** products of five distinct primes. In the union of the ranges $P(n)\le37$ and $n\le21630$ these are the only two equality cases. In particular none of the 252 products formed from the primes up to 29 works.

There are 792 products in the first range and 90 in the second, with 62 in common. The second range needs no prime above 103 because the four smaller primes multiply to at least 210. For each of the 818 exclusions, a triple $(k,a,b)$ records an admissible index and two prime factors absent from the binomial coefficient, with $ab>P(n)$. The kernel checks each witness and the coverage of the lists. For the two equalities it checks all 34,900 admissible indices and proves attainment at the largest prime.

## Nine proposed examples

[Examples700.lean](Examples700.lean) proves $f(n)\le g<n/P(n)$ for all nine integers listed in [forum post 58](https://www.erdosproblems.com/forum/thread/700#post-58). At index $k$ two primes dividing $n$ have no carries and their product exceeds $P(n)$. The independent check evaluates the indicated gcd directly. Each $g$ is an upper bound on the minimum.

| $n$ | $k$ | $g$ | $n/P(n)$ |
|---:|---:|---:|---:|
| 2310 | 30 | 154 | 210 |
| 4830 | 598 | 105 | 210 |
| 21318 | 68 | 627 | 1122 |
| 34510 | 68 | 1015 | 1190 |
| 73370 | 115 | 638 | 2530 |
| 86710 | 460 | 754 | 2990 |
| 206074 | 114 | 5423 | 7106 |
| 71677177 | 305509 | 84227 | 1937221 |
| 34207446 | 86 | 397761 | 727818 |

## Scope and prior work

These are two refinements of part (a). The triple formula extends the known gap range. The five-prime thresholds address the numerical question in the forum. Neither refinement is a separate numbered conjecture. Part (b) has earlier proofs. The uniform logarithmic estimate in part (c) remains open.

[Yoshiharu Onishi's preprint and Lean proofs](https://github.com/yoshiyoyoyo44/erdos700/tree/675bb7a082106356cf01c1623672a3cec49d19ca) already give general criteria for both equality classes and relative density one among primes for each fixed cofactor. [Erdos700.lean](Erdos700.lean) gives independent proofs. Its definitions `f`, `P`, `Q` and `fSet` and the two set equality statements follow `FormalConjectures/ErdosProblems/700.lean` verbatim at `c72eec9517cac26bdc0d4b90dbf0f00e66e9c852`. The answer sets are defined here.

## A criterion for every composite integer

Take $B=P(n)$ or $Q(n)$. Keep only the proper divisors $d>B$ of $n$ whose own proper divisors are all at most $B$. Every such $d$ is at most $B P(n)$.

For each retained $d$, make one row for each prime $p\mid d$. Write $s_p$ for digit sum in base $p$. The row must sum to $n$ using at most

$$
s_p(n)+(p-1)v_p(n/d)
$$

powers of $p$, with repetition and with $1$ allowed. Colour the terms red and blue, using both colours in every row. Can the red totals all agree?

**The equality $f(n)=n/B$ holds exactly when $B<n$ and the answer is no for every retained divisor.**

This is a finite integer feasibility test. For each power $p^j\le n$ there are two nonnegative multiplicities, one of each colour. The constraints are linear. Equivalently, divide each row’s allowance between the two colours. For each colour, intersect the sets of positive sums attainable in the different rows. The obstruction occurs if the sum of the two sets contains $n$ for some allocation. This is how `sparse` and `obstruction` express the test in [Erdos700.lean](Erdos700.lean).

As in Onishi’s example, take $n=45$. The choice $B=9$ leaves just $d=15$. The ternary row may use five terms. Colour $9+3+3$ red and $27+3$ blue. In the other row colour $5+5+5$ red and $25+5$ blue. The common red total is $15$, ruling out equality. Restricting both rows to their ordinary digit expansions would miss this example.

### Why the criterion works

The minimum number of powers of $p$ summing to $x$ is $s_p(x)$. If the red total is $x$, the excess number of terms required by the split is

$$
s_p(x)+s_p(n-x)-s_p(n)=(p-1)v_p\binom nx.
$$

Consequently a colouring exists precisely when, for some $0<x<n$, the gcd $g=\gcd(n,\binom nx)$ divides $n/d$. Then $d\mid x$ and $d\mid n-x$ by $x\binom nx=n\binom{n-1}{x-1}$ and symmetry, so the smaller total is an admissible index.

For a proper prime power $B\mid n$, write $B=p^i$. Splitting off $B$ from $n=Bw$ uses $1+s_p(w-1)=s_p(w)+(p-1)v_p(w)$ terms, exactly the allowance. Thus $f(n)\le n/B$. If the inequality is strict, descend from $n/f(n)$ to a minimal divisor above $B$. The same split witnessing the minimum works there. Conversely any colouring at a retained divisor gives $f(n)\le n/d<n/B$. The case $B=n$ would force an interior index divisible by $n$.

### Why a single prime works for many cofactors

For every fixed $m>1$, almost every prime $r$ gives $f(mr)=m$. An arbitrarily large prime can work simultaneously for any finite set of cofactors. For instance, $r=23$ works for every $2\le m\le12$.

For $r>m$ prime, the only indices that could give a gcd smaller than $m$ are multiples $tr$ of $r$. Fix $p\mid m$ and choose $b$ to be the first power of $p$ greater than $2m^2$. Put $c=\lfloor b/m\rfloor+1$. The digit interval $[c/b,(c+1)/b)$ lies in $[1/m,1/(m-1))$. If $c$ occurs at position $j$ starting at zero, then $u=(r\bmod b^{j+1})/b^{j+1}$ lies in that interval. Both $tu$ and $(m-t)u$ are below one and their sum is at least one. This forces a carry in base $p$ when adding $tr$ and $(m-t)r$, simultaneously for **all** $0<t<m$.

It suffices to see this digit $a=v_p(m)$ times. Among length-$L$ strings, those with fewer occurrences number at most

$$
2^{a-1}(2b-1)^L/2^L.
$$

Give the selected digit weight one and every other digit weight two. The total weight is $(2b-1)^L$. This bound saves a power over $b^L$, enough to compare with an elementary lower bound for the prime count from the central binomial coefficient. A finite union over primes and cofactors still has relative density zero.

## Verification

| Theorem in `Erdos700` | Statement |
|---|---|
| `Triples.exact_value` and `Triples.equality_iff` | Exact minimum and equality test when $(r-p)^2<p$ |
| `Five.classification` | Both equality cases in the union of the two ranges |
| `Five.least_product` and `Five.least_cap` | Global minima and uniqueness at the least prime bound |
| `erdos_700.parts.i` and `erdos_700.variants.prime_power_divisor` | The two general equality classes |
| `density_one` and `prime_dilates` | Prime extensions of fixed cofactors |

Use Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From a checkout of that revision set `study` to the full path of this directory and run

```sh
lake exe cache get
lake env bash "$study/verify.sh"
```

[verify.sh](verify.sh) compiles four modules with warnings as errors, checks the axiom reports of all 36 public theorems and replays every module with imports and from an empty environment. The replays include 113 private lemmas. The script expects `leanchecker` in `$HOME/.local/bin`.

[verify.py](verify.py) checks all 496 qualifying triples with $r\le1000$ by factorial valuations. It independently recovers the two five-prime minima from intersections of coefficient supports modulo each prime, checks the full Pascal rows at both minima, then reads the 818 numerical witnesses and audits them by factorial valuations. It also checks the nine binomial gcds directly, 4,060 divisor tests, 1,977 prime power thresholds, 520 prime extensions and 3,500 counting bounds. All three runs must produce identical bytes.
