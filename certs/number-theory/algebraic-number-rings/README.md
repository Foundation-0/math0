# Algebraic number ring certificates

This repository verifies 178 finite arithmetic claims. Each class-group product
comes with changes of basis. Each Pell unit comes with its full continued
fraction and the convergents needed to prove minimality. The remaining
records certify a failure of unique factorization, cyclotomic irreducibility,
Bernoulli numbers and the first irregular prime.

## Run the checks

The Python verifier uses the standard library, including `int`, `Fraction` and
`isqrt`. For the native suite use a 64-bit Linux system with Python 3.10 or
later, Make, `sha256sum` and a C11 compiler supporting signed `__int128`.
The x86 build uses target attributes and vector intrinsics. The binaries
choose available instruction sets at run time. No downloads are needed.

```sh
python3 -I -B certificates.py verify
make check
make sanitize
make bench
```

- `verify` reads [the JSON Lines bundle](data/certificates.jsonl). Use
  `--file PATH` to check another bundle. `replay` also compares every byte
  with a fresh deterministic generation.
- `make check` verifies `SHA256SUMS`, runs all Python files under `-I -B`,
  `-I -O -B` and `-I -B -W error`, then repeats the sweep with SIMD compiled out.
  `make test` runs the verification and native tests once.
- `make sanitize` runs the native tests with undefined-behavior instrumentation.
  `make bench` reports peak resident memory and median class-count timings.
  Make sets `OMP_NUM_THREADS=1` and `WEIGHTS=0`.
- `make regenerate` replaces the data after verification. After staging changes,
  `make manifest` hashes every tracked file except `SHA256SUMS` itself.
  `make clean` removes local build products.

The reader requires every index exactly once in the prescribed order.
It rejects duplicate keys, extra fields, booleans, floating-point numbers,
lines over 64 KiB and integers longer than 256 bits. The 178 records comprise
17 class groups, one factorization, eight Pell equations, 105 polynomials,
31 Bernoulli numbers and 16 prime classifications.

## Reduced forms and ideal classes

For $[a,b,c]=ax^2+bxy+cy^2$, the discriminant is $\Delta=b^2-4ac<0$.
We require $\gcd(a,b,c)=1$, $|b|\le a\le c$, $a>0$, and $b\ge0$ when
$|b|=a$ or $a=c$. Since $|\Delta|=4ac-b^2\ge3a^2$, enumerating
$a\le\lfloor\sqrt{|\Delta|/3}\rfloor$ is exhaustive. The generator scans by
$a$ and parity. The verifier scans by signed $b$ and checks exact equality.

| Discriminants | Class number | Group |
|---|---:|---|
| −3, −4, −7, −8, −11, −19, −43, −67, −163 | 1 each | trivial |
| −20 | 2 | C₂ |
| −23 | 3 | C₃ |
| −39 | 4 | C₄ |
| −47 | 5 | C₅ |
| −71 | 7 | C₇ |
| −84, −120 | 4 each | C₂ × C₂ |
| −420 | 8 | C₂ × C₂ × C₂ |

The bundle contains 46 representatives and 208 ordered products. The group
interpretation uses the classical correspondence between proper form classes
and invertible ideal classes in the order of discriminant $\Delta$. The nine
class-number-one computations establish uniqueness at those discriminants.
The global classification of imaginary quadratic fields is outside this check.

Each entry of `table` indexes `forms` from zero. In `witnesses` a matrix
`[p,q,r,s]` acts by $(x,y)\mapsto(px+qy,rx+sy)$. The verifier checks
$ps-qr=1$ for both operand matrices and the reduction matrix. The transformed
operands have coprime leading coefficients $A,C$ and common middle
coefficient $B$. Their [Dirichlet product](https://www.math.uni-hamburg.de/personen/charlton/teaching/primes_17/primes.pdf#page=57)
is $[AC,B,(B^2-\Delta)/(4AC)]$. The final matrix must carry it to the indicated
representative. The verifier checks identity, inverses, commutativity,
associativity and element orders.

For example, at $\Delta=-23$ the square of $[2,-1,3]$ gives the intermediate
form $[6,-5,2]$. Substitution of $(-y,x-y)$ gives $[2,1,3]$.

In $\mathbb Z[\sqrt{-5}]$ the two products
$6=2\cdot3=(1+\sqrt{-5})(1-\sqrt{-5})$ have factor norms $(4,9)$ and $(6,6)$.
A proper splitting of any factor would require a norm of 2 or 3. In
$x^2+5y^2$ either target forces $y=0$, leaving a nonsquare. All four
factors are irreducible and the disjoint norm sets exclude associates
between the two products.

## Fundamental Pell solutions

We seek the least positive $x,y$ for each sign of $x^2-Dy^2=\pm1$ in
$\mathbb Z[\sqrt D]$. When the maximal order is larger, its fundamental unit
may have half-integral coordinates.

| D | Period | $(x,y)$ for +1 | $(x,y)$ for −1 |
|---:|---:|---|---|
| 2 | 1 | (3, 2) | (1, 1) |
| 3 | 2 | (2, 1) | impossible mod 3 |
| 7 | 4 | (8, 3) | impossible mod 4 |
| 13 | 5 | (649, 180) | (18, 5) |
| 61 | 11 | (1766319049, 226153980) | (29718, 3805) |
| 109 | 15 | (158070671986249, 15140424455100) | (8890182, 851525) |
| 157 | 17 | (46698728731849, 3726964292220) | (4832118, 385645) |
| 313 | 17 | (32188120829134849, 1819380158564160) | (126862368, 7170685) |

The verifier checks the floor of every complete quotient by integer
inequalities and requires the first return to the starting state. For all
138 convergents it checks the recurrence and
$p_kq_{k-1}-p_{k-1}q_k=(-1)^{k-1}$, starting at $k=0$. Every positive solution
obeys $|\sqrt D-x/y|=1/(y^2(\sqrt D+x/y))<1/(2y^2)$, so it occurs among
the [continued-fraction convergents](https://www.mathe2.uni-bayreuth.de/stoll/lecture-notes/IntroductoryNumberTheory.pdf#page=49).
The first +1 occurs at index $L-1$ for even period $L$ or $2L-1$ for odd $L$.
An odd period gives −1 at $L-1$. The two even cases also carry explicit
residue obstructions.

### How rounding loses the unit

With binary64 inputs let `left = x*x` and `right = D*(y*y)`, rounding after
each operation. The first numeric column shows `left - right` for the true
+1 solution. Every pair in the next column passes `left == right + 1.0`
despite its exact norm.

| D | Rounded residual | False positive $(x,y)$ | Exact norm |
|---:|---:|---|---:|
| 61 | 0 | (335159612, 42912791) | 3 |
| 109 | 0 | (227670217729659, 21806851890349) | −28 |
| 157 | 0 | (21950079635497, 1751807067011) | 12 |
| 313 | −144115188075855872 | (9920185293845202, 560722025020031) | 11 |

The products exceed the 53-bit significand. The diagnostic checks the
machine operations against integer rounding to nearest with ties to even.
All unit decisions use exact arithmetic.

## Cyclotomic polynomials and irregular primes

For $1\le n\le105$ the generator divides $x^n-1$ by the proper divisor
factors. The verifier reconstructs those factors from primitive-root power
sums via Newton identities, then checks $\prod_{d\mid n}\Phi_d=x^n-1$.
Coefficients are stored in ascending degree. The first coefficients outside
$\{-1,0,1\}$ are **−2 at degrees 7 and 41 of $\Phi_{105}$**.

For each prime $p<n$ with $p\nmid n$ the record supplies $t=n^{-1}\bmod p$.
For $F=x^n-1$, $txF'-F=1\bmod p$ proves squarefreeness. If a primitive root
$\zeta$ and $\zeta^p$ belonged to different monic irreducible factors $f,g$,
then $f$ would divide $g(x^p)$ by minimality and Gauss's lemma. Modulo $p$,
$g(x^p)=g(x)^p$, forcing a common factor of the reductions of $f,g$.
This contradicts squarefreeness. The verifier checks that multiplication by
these primes reaches every unit residue modulo $n$, proving irreducibility
over $\mathbb Q$.

Akiyama–Tanigawa generates $B_0,B_2,\ldots,B_{60}$ as reduced fractions.
An independent binomial recurrence checks them with $B_1=-1/2$. For every
odd prime through 59 the verifier tests all even indices $2\le k\le p-3$,
195 residues in total. The [Kummer criterion](https://people.brandeis.edu/~cwe/pdfs/cyclotomic_fields_part_iii.pdf#page=7)
identifies irregularity with divisibility of a numerator in this range.

| Prime | Index | Numerator | Denominator | Exact numerator / prime |
|---:|---:|---:|---:|---:|
| 37 | 32 | −7709321041217 | 510 | −208360028141 |
| 59 | 44 | −27833269579301024235023 | 690 | −471750331852559732797 |

Every odd prime from 3 through 31 is regular. The table lists all irregular
pairs through 59, so **37 is the smallest irregular prime**. This applies
the criterion without computing the full cyclotomic class groups.

## Native verification and measurements

Python validates the record format and mathematical claims. Independent C
code rechecks arithmetic through typed arrays. [The kernel](csrc/rings.h)
uses signed 64-bit coefficients and 128-bit intermediates. Batch reduction
takes signed 32-bit triples and produces 64-bit coefficients and matrices.
SIMD performs discriminants and the first shear in parallel, then each lane
finishes its own reduction. Class counts and $x^2+5y^2$ screening also use
vector operations. Out-of-range inputs return errors.

[Composition and Pell checks](csrc/witness.h) bound form and matrix entries
by $10^6$ in absolute value and convergent coordinates by $10^{17}$.
[The polynomial checker](csrc/exact.c) uses Möbius inversion. Its Bernoulli
checker reduces the recurrence modulo 40 distinct verified primes above
$10^9$. With at most 44 numerator digits and denominators below $10^9$, each
cleared residual has magnitude below $10^{334}$. The prime product exceeds
$10^{360}$, so simultaneous zero residues prove exact equality.

The sweep covers all 5,000 negative discriminants congruent to 0 or 1
modulo 4 down to −10,000. It compares 143,715 primitive representatives,
their transformed reductions and matrices, all class counts and 10,001
norm targets from 0 through 10,000. Scalar, AVX2 and AVX-512F agreed with
the Python oracle on every output bit. Unsupported vector paths are skipped.

`make bench` times one batch of the 3,043 fundamental discriminants in
increasing absolute value, totaling 93,501 classes. Each timing is the median
of 11 runs following one warm-up. Python counts directly. The native timings
include the call on preallocated arrays. Input preparation and output checks
are outside the timer. These are single-thread measurements from one x86-64
Linux run with Python 3.14 and `-O3 -std=c11 -Wall -Wextra -Werror`.
Timings depend on the machine and input order.

| Path | Median ms | Speedup over Python | Speedup over scalar C |
|---|---:|---:|---:|
| Python | 103.231 | 1× | 0.02× |
| Scalar C | 2.397 | 43.06× | 1× |
| AVX2 | 0.673 | 153.49× | 3.56× |
| AVX-512F | 0.311 | 331.65× | 7.70× |

Peak RSS was 21,488 KiB for the sweep and 18,884 KiB for the benchmark.
The test suite also runs 26 regression tests, kills 108 single-site source
mutants and rejects 5,121 distinct corrupt records. These include changes of
basis with determinant −1 or 2, unreduced representatives, a squared unit
claimed as minimal and a false regularity claim for 37.

[MIT license](LICENSE)
