# Erdős #686

Open · 18 December 2026

No proof or counterexample was obtained. The question reduces to squares, and the smallest square with no known representation is 4. For $N=4$ the notes below exclude every gap $m-n$ that is a prime power, at every length, and exclude every even length $k\le200$ at every height. Odd lengths up to 200 are excluded only below height $2^{1024}$. The arguments combine written proofs with exact computations. Only the centered inequalities are formalized in Lean, and nothing here has been externally refereed.

## Exact question

The statement on [erdosproblems.com/686](https://www.erdosproblems.com/686):

> Can every integer $N\geq 2$ be written as
> $$N=\frac{\prod_{1\leq i\leq k}(m+i)}{\prod_{1\leq i\leq k}(n+i)}$$
> for some $k\geq 2$ and $m\geq n+k$?
>
> If $n$ and $k$ are fixed then can one say anything about the set of integers so represented?

A [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/686.lean) is in formal-conjectures. Throughout, $F_k(t)=(t+1)\cdots(t+k)$, the equation is $F_k(m)=N\,F_k(n)$ with $n\ge0$, $k\ge2$, $m\ge n+k$, and $X=2m+k+1$, $Y=2n+k+1$, $D=m-n$.

## Main results

| Scope | Result | Proof |
|---|---|---|
| $N=4$, every $k\ge2$ | $D$ has at least two distinct prime divisors. There is no bound on $m,n,k$. | [GAP.md](GAP.md), using [PRIME_POWERS.md](PRIME_POWERS.md) and [SHARPER.md](SHARPER.md) |
| $N=4$, even $k$, $2\le k\le200$ | No representation at any height. | [HEIGHT.md §2](HEIGHT.md#2-even-lengths-above-height-21024) and [§3](HEIGHT.md#3-exact-enumeration-below-height-21024) |
| $N=4$, every $k$, $2\le k\le200$ | Any representation has $Y=2n+k+1>2^{1024}$. For odd $k$ in this range, no factor of either block is a prime power. | [HEIGHT.md §3–4](HEIGHT.md#4-consequences), [PRIME_POWERS.md](PRIME_POWERS.md#prime-powers-in-both-blocks) |
| $N=4$, $k\ge3$ | Every exact prime power $P\parallel D$ satisfies $P^2<9k(k-1)D$, and a prime-power factor in either block forces $n+k<50(k-1)^2\,32^{k-1}$. | [PRIME_POWERS.md](PRIME_POWERS.md) |
| $N=4$, $k\ge10^9$ | $D>\tfrac{23}{200}k^2$. | [SHARPER.md](SHARPER.md) |
| Polynomial families, fixed $k$ | $F_k(M)=B\,F_k(L)\ne0$ over $\mathbb C[t]$ has no nonconstant $B$ that is a $k$-th power ($k\ge3$), in particular no nonconstant monomial, and for even $k\ge4$ no nonconstant square $B$. | [POLYNOMIAL.md](POLYNOMIAL.md) |
| $2\le N\le10^4$ | Explicit representations for all 9,900 non-squares ($k=2$, Pell) and for 28 squares (26 at $k=2$, and $9,16$ at $k=3$). The $k=2$ case is decided for all 99 squares. | [witnesses/](witnesses/README.md) |

The non-square and $k=2$ rows reproduce known results (see below) as checked data. They are included because they leave the squares, and 4 first among them, as the whole difficulty.

### How the arguments work

* **Prime-power gaps.** If $D=p^r$ is large, exactly one factor $z$ of the lower block absorbs almost all of $p^r$. Writing $z=uD$, the equation forces $3u-1=awQ$ for a bounded positive integer $a$, with $Q=D/p^{\ell}$ and $p^\ell<k\le p^{\ell+1}$. The size of $u$ pins $k/p^\ell$ to an interval of width $O(p^{-76})$ around $\log 4\cdot awg/3$, where $g=D/p^{2\ell}$. The equation modulo powers of $p$ becomes a congruence for a difference of harmonic numbers $H_{k-i}-H_{i-1}$, which constrains the base-$p$ digits of the two distances from $z$ to the ends of the block. A lower bound $D>k^2/16$ from a divisibility argument leaves finitely many triples $(p,j,a)$ with $p\le79$. For each, the tree of admissible digit prefixes dies by level 53, and small exponents are settled by exact search. Lengths $3\le k\le200$ reduce to the height search through $D<9k(k-1)$.
* **Centered estimate.** Pairing opposite factors gives $16=\prod_i (X^2-u_i)/(Y^2-u_i)$ with $u_i=(2i-k-1)^2$. Logarithmic comparison traps $E=Y(4^{1/k}Y-X)$ in an interval of length less than $2k^3/Y^2$ above $C=\tfrac{k^2-1}{6}(4^{1/k}-4^{-1/k})$. This turns the search below $2^{1024}$ into a thin lattice strip, enumerated by two independent methods (lattice reduction in dyadic ranges, and continued-fraction cells with a modular sieve).
* **Even lengths at large height.** For $k=2h$ the truncated square root $P$ of $\prod_{j\text{ odd}<k}(Z^2-j^2)$, scaled by $2^h$, has integer coefficients. Above $2^{1024}$ the equation forces $P(X)=2P(Y)$, so the nonzero remainder $R=P^2-4^hH$ of degree at most $h-1$ satisfies $R(X)=4R(Y)$, which its growth forbids because $(X/Y)^{h-1}<2$.
* **Polynomial families.** Multiplicities of the roots of $B$ force $X'$ to vanish to high order, which bounds the degrees. Then a factorization of $X^k-(AY)^k$, or an expansion of $\sqrt{f}$ at infinity, produces a polynomial with a nonzero term of negative degree.

### What remains

The prime-power argument uses that one prime accounts for all of $D$, which bounds $a$. For $D=p^rv$ with $p\nmid v$ the distinguished factor need not be divisible by $v$, so $u$ acquires other denominators and the finite enumeration no longer applies. The square-root expansion has half-integral exponents for odd $k$ and a cutoff depending on $k$. So the notes leave open, for example, $k=5$ with $Y>2^{1024}$, every odd $k\le200$ above that height with gaps having two or more prime divisors, and all $k>200$ with such gaps. The polynomial results exclude only fixed-length identities, not isolated solutions or variable lengths. Nothing here constructs representations for all squares or rules out 4.

## Verification

Run from this directory with Python 3 and, optionally, Lean 4.36.0:

~~~sh
./replay.sh
./replay.sh --lean
~~~

The script runs each check under `python3 -I -B`, `-I -O -B` and `-I -B -W error`, compares the outputs byte for byte, fails if any bytecode cache appears, and audits every Python source for bare assertions, inexact literals and conversions, and true division. True division is allowed only in `gap_a.py`, `gap_b.py` and `evenk_check.py`, where every operand is a `Fraction`. The literal `3.0` is allowed only as a negative control in the two witness checkers, which must reject it. A full run takes about three minutes. Logs: [base](logs/base.txt), [optimized](logs/optimized.txt), [warnings as errors](logs/warnings.txt), [combined](logs/replay.txt).

| Check | Scope | Negative controls |
|---|---|---|
| [height_a.py](height_a.py), [height_b.py](height_b.py) | Independent enumerations of $2\le k\le200$, $k^2<Y\le2^{1024}$ for $N=4$. A meets 2,344,788 strip points, B 3,355,253 sieve candidates. Both find no solution. | 42 and 57 |
| [gap_a.py](gap_a.py), [gap_b.py](gap_b.py) | Independent prime-power gap exclusions for $k\ge201$. A has 171 triples and B 258 before their different filters. Both leave 162 digit trees, all extinct by level 53, and settle 13 and 79 small-exponent cases. | 145 and 44 harmonic-sum mutations |
| [evenk_check.py](evenk_check.py) | The polynomial facts of the even-length argument for each even $k\le200$. | 100 |
| [witnesses/check_a.py](witnesses/check_a.py), [witnesses/check_b.py](witnesses/check_b.py) | All 9,928 witnesses for $N\le10^4$ and the $k=2$ decision for the 99 squares. Matching digests. | 27 and 27 |
| [Lean](lean/README.md) | $X^k<NY^k$ and $N^2(Y^2-(k-1)^2)^k\le(X^2-(k-1)^2)^k$ for every $N$, $k\ge2$, and $Y>k^2$ for $N=4$. Build and fresh `leanchecker` replay: [Lean section of logs/replay.txt](logs/replay.txt), standard axioms only, no proof holes. | |

The four $N=4$ programs reject 288 controls per mode. Controls test the implementations. Completeness of each search rests on the written reductions, which take the analytic inequalities as hypotheses; in particular the logarithm enclosures, the harmonic congruences and the size estimates in [GAP.md](GAP.md) are proved on paper, not in Lean.

## Problem record and prior work

The problem is from [Er79d]. The [forum thread](https://www.erdosproblems.com/forum/thread/686) had 37 comments and no proof claims on 18 December 2026, and the [teorth/erdosproblems](https://github.com/teorth/erdosproblems) database lists it as open.

* Vjeko Kovač and Stijn Cambie represented every $N\le100$ except $4,25,49,64,81$ and noted that non-squares are representable at $k=2$ via Pell equations. vilc gave an explicit construction from a solution of $z^2-Nw^2=1$, and the non-square case was [formalized in formal-conjectures](https://github.com/google-deepmind/formal-conjectures/pull/2398). The witness file uses this construction.
* Nat Sothanaphan classified the $k=2$ case, noted that $k=4$ reduces to $k=2$, and recorded that $4,25,49,64,81$ have no representation with $k\le4$. vilc excluded $N=4,49,64$ at $k=3$ by adapting Chan's method with Bennett's explicit approximation bounds, following Terence Tao's outline. Tao also sketched finiteness for fixed $N$ and $k=3$, and vilc pointed to Rakaczki's Theorem B, which gives finiteness for each fixed $N$ and $k>2$. vilc also bounded prime-power multipliers $a^k$ at length $k$.
* Vjeko Kovač excluded $N=64$ at $k=6$ and sketched $N=4$ at $k=6$ by expanding the square root at infinity. A later comment by IRAMBONA carried this out for $N=4,25$ at $k=8,12$. [HEIGHT.md §2](HEIGHT.md#2-even-lengths-above-height-21024) makes the same idea uniform over even $k\le200$ with explicit constants. Searches by vilc and MalekZ found the representations $F_3(25)=9F_3(11)$ and $F_3(13)=16F_3(4)$, and none for $4$ in their ranges.
* Yi Yu's [preprint](https://aixiv.online/abs/2612.01971) reports a superpolynomial lower bound on gaps that would exclude polynomially bounded gaps at sufficiently large lengths for each fixed ratio, and a [separate study](https://isitsolved.com/journal/2611.00572/three-term-products-in-erdos-686-realize-only-two-square) treats three-term products. Neither is used as a premise here.

The prime-power gap theorem, the uniform even-length argument, the search to height $2^{1024}$ and the polynomial obstructions were not found in the thread or in the repositories checked on 18 December 2026. This is a dated search, not a survey of the literature. No claim of priority is made.
