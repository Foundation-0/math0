# Savings in the least binomial gcd (Erdős 700)

For composite $n$ let

$$
f(n)=\min_{1<k\le n/2}\gcd\left(n,\binom nk\right).
$$

Call $n/\gcd(n,\binom nk)$ the *saving* at $k$, so $n/f(n)$ is the largest saving. [Erdős 700(c)](https://www.erdosproblems.com/700) asks whether $f(n)\ll_A n/(\log n)^A$ for every $A>0$. In other words, does the largest saving always exceed every fixed power of $\log n$? The question remains **open**. This study proves the structural facts that any attack has to use and records a sharp new data point.

## What is proved

[BinomialGcd.lean](BinomialGcd.lean) uses Lean 4.36.0 with narrow Mathlib imports (Lucas's theorem, `Nat` gcd/prime basics, and the `norm_num`/`ring` tactics), so that `leanchecker --fresh` replays a small closure rather than the whole library. It contains no `sorry` and no `native_decide`, and every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

| Theorem | Statement |
|---|---|
| `div_gcd_dvd_choose` | $\dfrac{n}{\gcd(n,k)}\ \Big|\ \binom nk$ for $k>0$ |
| `saving_dvd_gcd` | the saving at $k$ divides $\gcd(n,k)$ |
| `pow_dvd_of_not_dvd_choose` | if $p^a\mid n$ and $p\nmid\binom nk$ then $p^a\mid k$ |
| `choose_pow_mul_modEq` | $\binom{p^a m}{p^a}\equiv m\pmod p$ |
| `gcd_choose_unitary` | if $p\nmid m$ then $\gcd\left(p^a m,\binom{p^a m}{p^a}\right)=m$ |
| `exists_index_unitary` | hence $f(n)\le n/q$ for every unitary prime power $q\ne n$ dividing $n$ |
| `saving_of_absent_pair` | two distinct primes of $n$ absent from $\binom nk$ give a saving divisible by their product |

### Consequences

* **The Erdős–Szekeres bound needs a caveat.** `exists_index_unitary` gives $f(n)\le n/Q(n)$, where $Q(n)$ is the largest prime power exactly dividing $n$. This holds precisely when $n$ is not a prime power. For $n=p^a$ the index $Q(n)=n$ lies outside the range $1<k\le n/2$, and $f(p^a)=p$. Prime powers are harmless for 700(c), because there $n/f(n)=p^{a-1}\ge\sqrt n$.
* **The saving at $k$ is limited by $\gcd(n,k)$.** By `saving_dvd_gcd`, any $k$ that saves at least $(\log n)^A$ has $\gcd(n,k)\ge(\log n)^A$.
* **Absent primes force divisibility.** By `pow_dvd_of_not_dvd_choose`, each prime power $p^a\parallel n$ that the saving at $k$ retains must divide $k$. For squarefree $n$, write $S$ for the set of primes absent from $\binom nk$. Then $k=t\prod_{p\in S}p$. The condition on $t$ is that, for each $p\in S$, the base-$p$ digits of $t\prod_{q\in S\setminus\{p\}}q$ are bounded by those of $n/p$. This is Lucas's theorem after removing the common final zero.

Together these give an exact reformulation in the critical range. Suppose $Q(n)<(\log n)^A$. Part (c) at exponent $A$ is then equivalent to finding about $2A$ primes of $n$ that are simultaneously absent from one binomial coefficient. Every other case follows from `exists_index_unitary`. Producing such a simultaneous absence unconditionally is the remaining obstacle, and it is not solved here.

## Exact data

[verify_binomial_gcd.py](verify_binomial_gcd.py) uses integer arithmetic only, with valuations by Legendre's digit-sum formula. Its output is [expected_output.txt](expected_output.txt). It checks:

* the unitary identity for every unitary prime power of every non-prime-power $n\le1500$, which is 3013 cases;
* a negative control: indices with two prime factors break the identity, the first case being $(n,q)=(30,6)$;
* `saving_dvd_gcd` and `pow_dvd_of_not_dvd_choose` on all 80199 pairs with $n\le400$;
* the Legendre valuation against exact binomials;
* $f(4r)=4$ for the 76 primes $5\le r<400$;
* $f(p^a)=p$ for the 28 prime powers $p^a\le1500$ with $a\ge2$, so $n/f(n)=p^{a-1}\ge\sqrt n$ there.

It also checks the following new data point.

> **The least product of six distinct primes with $f(n)=n/P(n)$ is $275730=2\cdot3\cdot5\cdot7\cdot13\cdot101$, with $f(275730)=2730$.**

The script tests all 147 products of six distinct primes up to $275730$. Only $275730$ attains the bound. As a control, the least such product, $30030$, saves $14>13$ at $k=14$. For five primes the corresponding minimum is $21630$, as found in the earlier wave of this project. An exhaustive search over six-prime products with $P(n)\le137$, not certified here, also found no hit with $P(n)\le97$. The least largest prime factor among the hits found is $101$, and the next hit is $10227282=2\cdot3\cdot13\cdot19\cdot67\cdot103$. As the number of primes grows, hits become sparser.

## Reproducing

```sh
LEAN_PATH=<Mathlib build paths> sh verify.sh
```

The script compiles with warnings as errors in a temporary directory outside the repository, replays the module with `leanchecker -v` and `leanchecker --fresh`, and runs the Python checks under `-I -B`, `-I -O -B` and `-I -B -W error`. It compares each run byte for byte with `expected_output.txt`.

## Prior work

* $f(n)\le n/P(n)$ and the $Q(n)$ form: Erdős and Szekeres (1978), pp. 98–99.
* $n/\gcd(n,k)\mid\binom nk$: classical.
* Lucas's and Kummer's theorems: classical.
* Characterisation of equality in 700(a), the $8p$ family and density results: Onishi.
* Five-prime minima and the close-triple formula: the earlier wave of this project.

As far as we know, the following are new:
* the six-prime minimum;
* the formal proofs;
* the divisibility form of the saving bound.

No progress on the exponent in 700(c) is claimed.
