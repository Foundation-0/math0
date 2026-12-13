# Verification details

## What a record establishes

[The parser](../src/corpus.py) accepts one ASCII JSON object per line, with sorted keys, compact separators and a final LF. It limits each line to 65,536 bytes and each integer token to 40 characters. It rejects floating-point tokens and requires exact agreement with a canonical re-encoding. This also rejects duplicate keys, alternate spellings and extra whitespace. The type checks distinguish booleans from integers.

`corpus.parse(line)` validates a single claim. `corpus.check(stream, corpus.records())` additionally requires the complete deterministic sequence. For example, 2 and 3 both generate the units modulo 5. Either can appear in a valid Pratt certificate, but exchanging them changes a specified corpus.

| Kind | Rows | Evidence |
|---|---:|---|
| `dirichlet` | 10,000 | μ, φ, divisor count, divisor sum, prime-power base, reduced φ/n |
| `cyclotomic` | 105 | Coefficients in increasing degree |
| `cyclotomic_block` | 99 | Inclusive range, maximum height and digest |
| `pratt` | 2 | Generator and full recursive factorization |
| `pocklington` | 2 | F, R, prime powers in F and a base per prime |
| `insufficient` | 1 | Passing order checks and a proper divisor |
| `carmichael` | 7 | Square-free factors, unit count and strong witness |
| `pseudoprime` | 4 | Factors, accepted prime bases and first rejection |
| `binary64` | 1 | Pratt proof, operands, exact and rounded residues, Fermat result |
| `sieve` | 12 | Prime count, Mertens function and totient sum |
| `miller_rabin` | 39 | Unsigned 64-bit challenge and primality bit |

## Cyclotomic identities

For $n>1$, Möbius inversion gives

$$
\Phi_n(x)=\prod_{d\mid n}(1-x^d)^{\mu(n/d)}.
$$

The sign disappears because the exponents sum to zero. For $n=1$ the verifier starts with $x-1$. It truncates the product to degree $\varphi(n)$, expanding each inverse factor by the identity $(1-z)^{-1}=\prod_{j\ge0}(1+z^{2^j})$. Only finitely many factors contribute. The generator packs the calculation into shifts at $x=256$ and decodes tentative signed digits. A carry error here would invalidate the candidate.

To check a candidate $C_n$, let $p$ be the largest prime divisor of $n$ and $m=n/p$. The verifier checks

$$
C_m(x^p)=
\begin{cases}
C_m(x)C_n(x) & p\nmid m,\\
C_n(x) & p\mid m.
\end{cases}
$$

Write $n=p^a u$ with $p\nmid u$. For each $e\mid u$, the checked equations telescope to $\prod_{j=0}^a C_{ep^j}(x)=C_e(x^{p^a})$. Multiplying over $e\mid u$ and applying the identity already proved for $u$ gives $x^n-1$. This argument uses the largest prime consistently across all the grouped divisors.

Substitution in the second case is a coefficient comparison. For the first case let $H$ denote maximum absolute coefficient. Every coefficient of the difference $C_m C_n-C_m(x^p)$ has magnitude at most

$$
B=H(C_m)\big((1+\deg C_m)H(C_n)+1\big).
$$

The checker evaluates both sides at an integer power of 256 strictly larger than $B$. If the difference evaluates to zero, the constant coefficient is divisible by this base and has smaller magnitude, so it vanishes. Divide by the base and repeat. This makes the comparison exact. A unit test includes a pair of unequal polynomials whose evaluations collide at 256.

## Order certificates

[The proof checker](../src/proofs.py) bounds positive proof inputs to 128 bits. Each child is smaller than its parent. The checker divides the required factorization by the supplied prime powers in strictly increasing prime order and requires final quotient one. It recursively proves every child, with the sole leaf at 2. The generator searches small bases and handles the supplied smooth factorizations plus a known 64-bit factor. Its search can fail for other primes.

For Pratt, $g^{n-1}=1\pmod n$ makes $g$ a unit. The tests $g^{(n-1)/q}\ne1\pmod n$ for each distinct prime $q\mid n-1$ force its order to equal $n-1$. A composite has fewer than $n-1$ units.

For Pocklington–Lehmer the checker uses $n-1=FR$ with $R\ge2$. For each prime $q\mid F$ it checks both $a^{n-1}=1\pmod n$ and $\gcd(a^{(n-1)/q}-1,n)=1$. Modulo every prime factor $r$ of $n$, the order of that base therefore includes the full $q$-power in $n-1$. Thus $F\mid r-1$. If $F^2>n$, even the smallest possible prime factor exceeds $\sqrt n$, excluding a composite.

For $n=247$, $a=69$ gives residues 1, 246 and 178 at exponents 246, 123 and 82. Both required gcds equal 1, yet $6^2\le247$. A second forgery uses $a=27$ at $q=2$. Its residue 170 differs from one, but $\gcd(169,247)=13$. This shows why checking inequality alone is inadequate in the partial proof.

For the obstruction records the verifier trial-divides each claimed prime factor up to its integer square root, requires distinct factors and multiplies them back. It limits these factors to 65,537 and Carmichael inputs to 10,000. Korselt's condition $(q-1)\mid(n-1)$ for every prime factor $q$ implies the Fermat congruence for every unit by reduction modulo the distinct primes.

## Independent kernels

Python's Euler sieve visits each composite once via its least prime factor. [The C implementation](../csrc/kernels.c) crosses multiples in 32,768-entry segments starting at each prime square. It tracks the residual, Möbius sign and partial totient. Dividing by an odd prime uses its inverse modulo $2^{32}$ only when the division is exact and the quotient fits. A final residual above one contributes one prime. An unchanged residual at an index above one marks a prime. Working storage for sieving is bounded, while the caller supplies full output tables of size proportional to the limit.

The scalar Miller–Rabin path uses 128-bit products and integer remainders. After trial division by the first twelve primes and a scalar test at 2, [the vector paths](../csrc/vector.inc) test multiple bases of one candidate in parallel. For odd modulus $n$, take $R=2^{32}$ or $2^{64}$ with $R>n$. Montgomery multiplication computes $q=xy\,n^{-1}\bmod R$. The low words of $xy$ and $qn$ agree. The quotient $(xy-qn)/R$ lies strictly between $-n$ and $n$, so adding $n$ to a negative result gives the canonical residue. The wide path constructs the high and low halves from four 32-bit products.

The seven bases are 2, 325, 9375, 28178, 450775, 9780504 and 1795265022. The twelve bases are the primes through 37. A fixed base congruent to zero is skipped so that a prime dividing the base is handled correctly. The standalone strong test requires a unit. Neither fixed set is used to certify a 128-bit input. These routines have data-dependent branches and are intended for public integers.
