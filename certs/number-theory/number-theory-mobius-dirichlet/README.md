# Dirichlet convolution and cyclotomic certificates

The first cyclotomic polynomial with a coefficient of magnitude greater than one is $\Phi_{105}$. Its coefficients at degrees 7 and 41 are both $-2$. The same Möbius function that recovers $\Phi_n$ from the factors of $x^n-1$ inverts divisor sums. This repository checks both constructions with integers and reduced fractions.

```sh
make check
```

Use Linux, Python 3.10 or later with the standard library, `make`, `sha256sum`, `cmp` and a C11 compiler with overflow builtins, address and undefined-behaviour sanitizers, and per-function target attributes on x86. The check runs single-threaded with `OMP_NUM_THREADS=1`. It verifies `SHA256SUMS`, regenerates the data in memory, runs the Python checks in all three modes below, benchmarks the available native kernels and repeats native verification under ASan and UBSan.

```text
python3 -I -B
python3 -I -O -B
python3 -I -B -W error
```

`make bench` repeats the native measurements. `make generate` rewrites the four tables. `make hashes` updates the manifest after an intentional change. `make clean` removes both executables.

## Independent constructions

[generate.py](generate.py) and [verify.py](verify.py) share no implementation code. Each line in [data](data/) is one canonical JSON object. The verifier reconstructs every integer, checks the row order and exact types, then flips the low bit of each of the 25,690 integers in turn and requires rejection independently of the hashes.

| Table | Rows | Construction | Independent check |
| --- | ---: | --- | --- |
| [Arithmetic](data/arithmetic.jsonl) | 1,024 | Trial factorisation, prime-power formulae and floor sums | Divisor sieve, coprime counts and reversed summation |
| [Inverses](data/inverses.jsonl) | 128 | Divisor recurrence, reduced numerator and denominator pairs | Finite geometric series and two-sided products |
| [Cyclotomic](data/cyclotomic.jsonl) | 120 | Möbius product with exact monic division | Recover coefficients from the constant term up and multiply all factors |
| [Ramanujan](data/ramanujan.jsonl) | 48 | Divisor sum for one period per modulus | Newton sums of the cyclotomic roots and all 2,304 ordered inner products |

## Ring and units

For $1\le n\le N$, take pointwise addition and $(f*g)(n)=\sum_{ab=n}f(a)g(b)$. Every factor of $n$ lies in the same interval. Swapping $a,b$ gives commutativity, and either bracketing of three factors sums over the same triples $abc=n$. Distributivity follows termwise. The unit $\varepsilon$ is supported at 1 with value 1.

The checks cover all 144 ordered pairs and 1,728 ordered triples through $N=1024$. The ten multiplicative inputs are $\varepsilon,\mathbf1,\mu,\mathrm{id},\mathrm{id}_2,\varphi,\tau,\sigma_1,\sigma_2,\lambda$, where $\mathrm{id}_k(n)=n^k$ and $\lambda(n)=(-1)^{\Omega(n)}$. The other two inputs are $\omega$ and the integer encoding $L(n)=\exp(\Lambda(n))$. It equals $p$ at $p^k$ for $k\ge1$ and 1 elsewhere, so $\prod_{d\mid n}L(d)=n$. This encoding needs no logarithms.

For coprime $a,b$, every divisor of $ab$ splits uniquely into divisors of $a$ and $b$. Hence convolution preserves multiplicativity. Inverting the prime-power sequences separately and extending by multiplicativity gives a convolution inverse by the same splitting argument. The verifier checks each input, each inverse and all 100 products of the ten inputs on all 5,125 ordered coprime pairs with $ab\le1024$.

The equation at 1 forces $g(1)=1/f(1)$. For $n>1$ it forces

$$
g(n)=-\frac{1}{f(1)}\sum_{\substack{d\mid n\\d>1}} f(d)g(n/d).
$$

This gives existence and uniqueness exactly when $f(1)=\pm1$ over the integers or $f(1)\ne0$ over the rationals. Independently, put $h=\varepsilon-f/f(1)$. Since $h(1)=0$, its $j$th convolution power vanishes below $2^j$, giving

$$
f^{-1}=\frac{1}{f(1)}\sum_{j=0}^{\lfloor\log_2 N\rfloor}h^{*j}.
$$

The five inverse columns correspond to $n,n-2,n+1,n-4,n/2$, respectively named `unit`, `negative`, `double`, `minus_three` and `rational`. For integral inputs with $f(1)\ne0$, the reduced denominator at $n$ divides $|f(1)|^{1+\lfloor\log_2 n\rfloor}$. At 128 the columns for $n+1$ and $n-4$ attain 256 and 6,561. Already at 1 neither inverse is integral.

The verifier also exhausts all functions of lengths 1 through 5 with values in $\{-2,-1,0,1,2\}$ over both rings. Of 7,810 cases, 4,686 admit inverses. Adding 1 to the final inverse coefficient must change only the final product coefficient, by exactly $f(1)$.

## Divisor sums and obstructions

For every input the verifier recovers $f$ from $(f*\mathbf1)*\mu$. It checks the following identities at every index.

$$
\begin{aligned}
\mu*\mathbf1&=\varepsilon & \mu*\mathrm{id}&=\varphi & \varphi*\mathbf1&=\mathrm{id}\\
\mathrm{id}_k*\mathbf1&=\sigma_k\ (k=1,2) & \mathbf1*\mathbf1&=\tau & \lambda*\mathbf1&=\mathbf1_{\mathrm{squares}}.
\end{aligned}
$$

Summing over $kj\le N$ in either order gives the first two equalities below. Counting both sides of the hyperbola and subtracting their common square gives the third. All three residuals vanish for every $1\le N\le1024$, with $s=\lfloor\sqrt N\rfloor$.

$$
\sum_{k\le N}\mu(k)\lfloor N/k\rfloor=1,\quad
\sum_{k\le N}\varphi(k)\lfloor N/k\rfloor=\frac{N(N+1)}2,\quad
\sum_{k\le N}\tau(k)=2\sum_{k\le s}\lfloor N/k\rfloor-s^2.
$$

* **Nonunits and zero divisors.** For $\omega,\Omega$ and $n-1$, every product has value 0 at 1. In the truncated ring, convolution with the point mass at $N$ annihilates each function. On all positive integers, two nonzero functions with least support indices $a,b$ have nonzero product at $ab$, since only the pair $(a,b)$ contributes.
* **Complete multiplicativity.** The constant one function is completely multiplicative. Its convolution square satisfies $\tau(p^2)=3$ while $\tau(p)^2=4$ for every tested prime square.
* **Additive inputs.** For $u=\omega$ or $\Omega$, $(u*\mathbf1)(6)=4$ while $(u*\mathbf1)(2)(u*\mathbf1)(3)=1$.
* **Mertens signs.** For $M(N)=\sum_{k\le N}\mu(k)$, $M(3)=-1$, $M(94)=1$ and $M(1024)=-4$. The first positive value after 1 occurs at 94. The separate inequality $M(N)^2<N$ holds over $2\le N\le1024$. These sign changes give no counterexample to that bound.

## Cyclotomic factors and Ramanujan sums

Coefficients are stored constant first. For each $1\le n\le120$ the checks multiply out both identities in $\mathbb Z[x]$, clearing the negative exponents in the second.

$$
x^n-1=\prod_{d\mid n}\Phi_d(x),\qquad
\Phi_n(x)=\prod_{d\mid n}(x^d-1)^{\mu(n/d)}.
$$

Each polynomial is monic of degree $\varphi(n)$ and reciprocal for $n\ge2$. At 1 the value is 0 for $n=1$, $p$ for a prime power $p^k$, and 1 for every other index. Checking all coefficients gives height 1 for every $n<105$ and height 2 at $105=3\cdot5\cdot7$.

Newton sums give the sums of the $n$th powers of the primitive $q$th roots directly from $\Phi_q$. For $1\le q,r\le48$ the verifier checks

$$
c_q(n)=\sum_{d\mid\gcd(q,n)}d\mu(q/d),\qquad
\sum_{n=1}^{\mathrm{lcm}(q,r)} c_q(n)c_r(n)
=\begin{cases}q\varphi(q)&q=r,\\0&q\ne r.\end{cases}
$$

The common period matters. For $q=3,r=4$ the first three products sum to 2 and the first twelve sum to 0.

## Binary64 drift

[drift.py](drift.py) fixes the order of operations and checks round-to-nearest binary64 against exact arithmetic. It also corrupts the input of each witness and requires rejection.

| Computation | Exact residual | Binary64 residual |
| --- | ---: | ---: |
| Product of Horner evaluations over increasing divisors of 105 minus Horner evaluation of $x^{105}-1$ at $x=1+2^{-32}$ | 0 | $5460/2^{64}$ |
| $\sum_{dk\le96}\mu(d)/(dk)^s-1$ in increasing $(d,k)$ order, $s=2$ | 0 | $-2^{-53}$ |
| Same finite sum, $s=-8$ | 0 | $20$ |

For $s=-8$ every individual integer term fits in 53 bits. Partial sums lose precision. Both tests are finite sums over a hyperbola, independent of convergence of an infinite series.

## Native verification

The [C11 engine](native/) builds its inputs independently of the JSON files. Runtime CPU checks select every supported implementation, always including scalar. AVX2 processes four signed 64-bit lanes and AVX-512F processes eight. Three widening 32-bit products recover the low 64 bits of each product without AVX-512DQ. Checked scalar arithmetic bounds every dot product and factor product before the kernels run.

| Work per implementation | Range | Count |
| --- | --- | ---: |
| Packed convolution of $\mu,\varphi$ with $\mathbf1$ and a signed pair exercising high bits | $1\le n\le4096$ | 12,288 |
| Horner evaluations of the divisor product | $1\le n\le120$, integer $-128\le x\le128$, $x^n$ of magnitude at most $2^{60}$ | 3,218 |
| Ramanujan inner products | $1\le q,r\le32$ over full common periods | 1,024 |

The native reference divides by earlier monic factors and reconstructs every coefficient product. Direct powers check each Horner factor, including factors hidden by a zero in the product. Coefficient magnitudes at most 2 and the point bound keep Horner intermediates below $2^{62}$ in magnitude. Each implementation compares 29,752 output words including padding with both the reference and the scalar output. Each must detect 42 faults across all lanes and both exceptional coefficients of $\Phi_{105}$.

The benchmark excludes construction and verification. It calibrates each kernel to at least 12 ms of process time per sample, rotates implementation order, and reports the median of seven samples per table. Speedup is the scalar median divided by the selected median. A ratio below one indicates a slowdown.

Licensed under [Apache-2.0](LICENSE).
