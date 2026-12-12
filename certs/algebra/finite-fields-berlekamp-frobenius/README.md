# Finite fields, Frobenius orbits and Berlekamp factorisation

The 4,317 monic polynomials in this grid contain 767 irreducibles. Each occurs once as the minimal polynomial of a full Frobenius orbit, and 365 have a root of order $p^n-1$. The checks compare the actual polynomials, their coefficients and their factorisations.

| $p$ | Degrees $n$ | Monics | Irreducibles | Primitive | Ordered field pairs |
|---:|:---|---:|---:|---:|---:|
| 2 | 1–10 | 2,046 | 226 | 160 | 1,398,100 |
| 3 | 1–6 | 1,092 | 196 | 85 | 597,870 |
| 5 | 1–4 | 780 | 205 | 74 | 406,900 |
| 7 | 1–3 | 399 | 140 | 46 | 120,099 |
| **Total** | **23 fields** | **4,317** | **767** | **365** | **2,522,969** |

## Reproduce

~~~sh
make check
~~~

Use Linux, Python 3.10 or later with its standard library, GNU Make, a C11 compiler with `vector_size` and `target` attributes and `-fno-tree-vectorize` support, ASan, UBSan, `sha256sum`, `cmp` and `diff`. The build runs offline with `OMP_NUM_THREADS=1`. Runtime CPU detection selects the widest supported implementation and tests every available fallback, including scalar. The dispatch line identifies which paths ran.

`make check` verifies both SHA-256 manifests and regenerates the JSONL files in `.build/` for a byte comparison. It runs `verify.py` under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`, then builds and runs the sanitised and optimised C programs. Run `make bench` for just the optimised native checks and timings. `make clean` removes build products. For intentional changes, `make regenerate` rewrites the data and `make seal` updates the repository manifest.

## Enumeration and field arithmetic

Let $q=p^n$. The generator divides every monic by the previously found irreducibles of degree at most $n/2$. The independent verifier uses $x^q=x\bmod f$ and the coprimality of $f$ with $x^{p^{n/\ell}}-x$ for each prime $\ell\mid n$. An irreducible of degree $d$ divides $x^q-x$ exactly when its Frobenius orbit length $d$ divides $n$. The derivative is $-1$, so each factor occurs once. Taking degrees and applying Möbius inversion gives the count.

$$
x^q-x=\prod_{d\mid n}\prod_{f\in\mathcal I_p(d)}f(x)
\qquad
n I_p(n)=\sum_{d\mid n}\mu(n/d)p^d .
$$

The verifier compares all 4,340 coefficients across the 23 products. It multiplies polynomials by packing coefficients into integers with slots wider than the largest possible convolution coefficient. A product of lengths $u,v$ needs a radix greater than $\min(u,v)(p-1)^2$ to prevent carries. It checks primitive order by excluding every exponent $(q-1)/\ell$ for prime $\ell\mid(q-1)$ and excluding zero. The generator multiplies by $x$ until the first return to one. Each primitive orbit contributes $n$ distinct generators, giving $\varphi(q-1)/n$ primitive polynomials.

For each field, take the first primitive polynomial in increasing coefficient code and let $g$ be the residue of $x$. The verifier constructs addition and multiplication tables in the polynomial basis independently of the log table. The powers of $g$ cover every nonzero element exactly once. Each of the 4,294 nonzero elements satisfies $a^{q-2}a=1$. All conjugate sums and products land in the constant subfield.

$$
T(a)=\sum_{k=0}^{n-1}a^{p^k}
\qquad
N(a)=\prod_{k=0}^{n-1}a^{p^k}.
$$

For every ordered pair, $F(a)=a^p$ preserves addition and multiplication. It permutes the field, fixes precisely its $p$ constants and satisfies $F^n=1$. An automorphism fixing the constants is determined by its value at $g$. Exhaustive evaluation gives exactly $g,F(g),\ldots,F^{n-1}(g)$ as roots of its defining polynomial. These are distinct, and the verifier checks $F^iF^j=F^{(i+j)\bmod n}$ on every element. Thus the Galois group is cyclic of order $n$.

**Necklaces.** Map the zero word to zero and each other base-$p$ word of length $n$, with integer value $w$, to $g^w$. The all-$(p-1)$ word maps to one. Cyclic rotation multiplies the exponent by $p$ modulo $q-1$. For every orbit of length $n$ the verifier multiplies the linear factors of its conjugates in the extension, checks that the coefficients are constant and recovers the irreducible catalogue.

## Berlekamp matrices

For monic $f$ of degree $d$, row $i$ of $Q$ contains the coefficients of $x^{ip}\bmod f$, starting at $i=0$. A coefficient row $h$ represents a fixed polynomial when $h(Q-I)=0$. The generator row-reduces $(Q-I)^{\mathsf{T}}$. The Python verifier tracks dependencies among the rows of $Q-I$ independently. The C verifier tests the transposed system and computes a separate right basis for $(Q-I)v=0$.

Write $f=\prod_{j=1}^r g_j^{e_j}$ with distinct irreducibles. The Chinese remainder theorem splits the quotient into the $r$ primary quotients. In each, a fixed element reduces modulo $g_j$ to a constant $c$. The difference from $c$ is nilpotent and fixed by every iterate of Frobenius, hence zero. Consequently the fixed algebra is $\mathbb F_p^r$ and the nullity is $r$ even with multiplicities. A basis separates the components, since otherwise all linear combinations would agree on two of them.

For each basis polynomial $h$, the gcds with $h-c$ for $c\in\mathbb F_p$ refine the current blocks. Every split is checked by division and multiplication. For example, over $\mathbb F_2$, $\Phi_7$ has fixed basis $1,x+x^2+x^4$. The second polynomial and its translate by one give the factors $x^3+x+1$ and $x^3+x^2+1$. The verifier checks each recovered factor for irreducibility.

| Stored family | Cases | Construction |
|---|---:|---|
| Products | 20 | One through five distinct irreducibles for every $p$ |
| Cyclotomics | 58 | $\Phi_m$ for $1\le m\le20$, $p\nmid m$, with exact root order $m$ and splitting degree $\operatorname{ord}_m(p)$ (degree one for $m=1$) |
| Repeated | 12 | $g^2h$ with $\deg g=1,2,3$ and a distinct linear $h$ |
| Inseparable | 17 | All $x^p-a$ for nonzero $a\in\mathbb F_p$, plus $(xg)^p$ for a quadratic irreducible $g$ |

The 107 records have total nullity 197 and 292 factors with multiplicity. A separate Berlekamp pass over all 4,317 monics finds 2,721 squarefree polynomials, total nullity 9,328 and 12,465 factors with multiplicity. It checks these sums by counting the multiples of each irreducible and each of its powers.

Over $\mathbb F_p$, $f$ is squarefree exactly when $\gcd(f,f')=1$. If $f'=0$, the gcd is all of $f$. In this case $f=\sum_i a_{ip}x^{ip}=(\sum_i a_{ip}x^i)^p$. Extracting the root and restoring the multiplicity recovers the missing information. In particular $x^p-a=(x-a)^p$ has nullity one.

## Obstructions

If distinct primes $r,s$ divide the order of a finite ring, Cauchy's theorem applied to its additive group gives nonzero $a,b$ of orders $r,s$. Both $r$ and $s$ annihilate $ab$. A Bézout identity $ur+vs=1$ gives $ab=0$ in **any** such ring. The records for orders 6, 10, 12, 14 and 15 also give explicit divisors in the residue rings, including $2\cdot3=0\bmod6$ and $2\cdot5=0\bmod10$.

In a finite field the additive order of one is prime, since any proper factorisation would produce nonzero zero divisors. For each prime $r$ dividing the field order, an element of additive order $r$ is invertible, so $r\cdot1=0$. Thus only the characteristic $p$ divides the order, and the field is a finite-dimensional vector space over $\mathbb F_p$ of size $p^n$.

For prime $p$, the interior binomial coefficients vanish modulo $p$ because their numerators contain $p$ and their factorial denominators do not. Over characteristic zero their sum $2^p-2$ is nonzero. For $m=4,6,8,9,10,15$ the residues of $2^m$ are respectively $0,4,0,8,4,8$, each different from $1^m+1^m=2$ modulo $m$.

## Data and verification boundaries

- [fields.jsonl](data/fields.jsonl) encodes $\sum c_ix^i$ as $\sum c_ip^i$, including the leading coefficient. Each `elements` entry at code $a$ stores log, inverse, Frobenius image, trace and norm. Zero uses log $-1$ and inverse sentinel $0$. Necklace entries are the least rotations of full-period words.
- [factors.jsonl](data/factors.jsonl) stores coefficients in ascending degree, the dense row matrix, the left basis, the factor multiset, derivative, monic gcd and extracted root. An empty root means the derivative is nonzero.
- [obstructions.jsonl](data/obstructions.jsonl) stores additive orders, Bézout coefficients, residue witnesses and binomial rows.

The generator and verifiers share no algebra routines. Python uses integers throughout. It changes every scalar witness separately and checks rejection without relying on hashes. Together with malformed encodings and missing or duplicate records this gives 34,988 negative tests.

`export.py` only projects data into unsigned words. The C reference uses radix-$p$ Horner arithmetic and full binary carryless products followed by long division. The batched kernels reduce binary products after each shift in both 32- and 64-bit lanes. They test every binary pair, squares and inverse products. The 32-bit kernels compute conjugate sums and products in all 23 fields and test both matrix orientations with basis, coordinate and dense vectors. The native suite injects algebra and output faults and checks malformed streams under the sanitizers.

Only timing uses floating point. Each benchmark reports the median of seven batches after warm-up, rotating implementation order. Speedup divides the scalar median by the corresponding SIMD median. The workloads use binary products in $\mathbb F_{2^{10}}$, joint trace and norm in $\mathbb F_{3^6}$ and degree-21 matrix products over $\mathbb F_7$. These are local kernel timings. Automatic vectorisation is disabled for the scalar baseline.

[Apache License 2.0](LICENSE)
