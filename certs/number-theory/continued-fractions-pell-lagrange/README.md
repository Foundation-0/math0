# Continued fractions, best approximations and Pell equations

The continued fraction of $\sqrt{34}$ has period four. That short calculation
rules out **every** integer solution of $x^2-34y^2=-1$, even though the only
odd prime factor of 34 is 17, which is one modulo four.

The same test works for every non-square integer $D$ from 2 to 120. The
[proofs](PROOFS.md) explain why the period decides solvability, how to read
off the least solution and how Lagrange’s best-approximation law follows
from the determinant.
The [verifier](verify.py) uses integers and exact fractions throughout.

## Reading the certificates

| Evidence | What the verifier checks |
| --- | --- |
| [110 periods](data/periods.json) | Each complete quotient, the first return to the initial tail, and the palindrome preceding the final digit $2a_0$ |
| [5,280 convergents](data/convergents.tsv) | 48 steps per radicand, with determinant $\pm1$, coprimality, alternating bounds and $(p^2-Dq^2)^2<4D$ |
| [110 Pell records](data/pell.json) | Prime factors, both signs of the equation, the first solution for each attainable sign and eight successive powers of the least unit greater than one |
| [128 Fibonacci pairs](data/golden.tsv) | Cassini’s identity and rational bounds on the scaled error $q^2\lvert p/q-\varphi\rvert$ |

For $0<q<q_{k+1}$ the convergent $(p_k,q_k)$ minimises
$\lvert q\sqrt D-p\rvert$ uniquely whenever the range is non-empty.
The determinant makes adjacent columns a basis of the integer lattice.
Their errors have opposite signs, which proves the result for the whole
range. As a separate check, the verifier compares the two integers on
either side of $q\sqrt D$ with the relevant convergent for every $q$ up
to 256. Excluding the convergent itself leaves 55,738 comparisons.

Each of the 5,060 consecutive triples contains a convergent satisfying
Hurwitz’s bound. For the golden ratio the last three columns of the
Fibonacci table give a common numerator and two denominators for the
lower and upper bounds. Both bounds lie within $1/q^2$ of $1/\sqrt5$.
The [sharpness argument](PROOFS.md#hurwitzs-bound-and-its-sharp-constant)
also covers rational approximations outside the table.

## Two signs of the Pell equation

| $D$ | Period | Least positive pair of norm $-1$ | Least positive pair of norm $+1$ |
| ---: | ---: | ---: | ---: |
| 34 | 4 | None | (35, 6) |
| 61 | 11 | (29718, 3805) | (1766319049, 226153980) |
| 109 | 15 | (8890182, 851525) | (158070671986249, 15140424455100) |

An odd period gives a negative solution in 24 cases. An even period
excludes one in the other 86. Of these, 76 have a prime divisor congruent
to three modulo four. The ten exceptions to the converse are **8, 20, 32,
34, 40, 52, 68, 80, 104 and 116**. All except 34 are divisible by four,
so a second, elementary test excludes those nine.

Brahmagupta–Bhāskara composition multiplies the numbers $x+y\sqrt D$.
The verifier checks 5,170 products of adjacent convergents and reconstructs
880 unit powers independently by the binomial theorem. For $D=61$,
squaring the least unit of norm $-1$ gives the positive solution above.

## Where binary64 loses a unit

At that positive solution the two products are 3,119,882,982,860,264,401
and 3,119,882,982,860,264,400. Both round to 3,119,882,982,860,264,448.
The computed norm is zero.

| Numerator | Exact norm | Binary64 result |
| --- | ---: | ---: |
| $x-1$ | −3,532,638,096 | −3,532,638,208 |
| $x$ | 1 | 0 |
| $x+1$ | 3,532,638,100 | 3,532,638,208 |

The three residuals remain distinct, although testing for equality to one
rejects all three. Squaring the positive unit gives
$X=6239765965720528801$ and $Y=798920165762330040$. Now $X-1$, $X$
and $X+1$ have the same binary64 representation. The separate
[rounding experiment](cancellation.py) checks both evaluation orders.
Rounding the exact products gives zero for all three differences.
Converting the inputs first and evaluating $X\cdot X-(61\cdot Y)\cdot Y$
gives $2^{72}$ for all three.

## Reproducing the checks

Run the default **`check`** target in the [Makefile](Makefile) from a clean
checkout. The full run needs Python 3.10 or later with its standard
library, an x86-64 processor with AVX2 and AVX-512F enabled, and a C11
compiler with x86 intrinsics, a 128-bit integer extension and address and
undefined behaviour sanitisers. It runs offline on one thread.

The **`certificates`** target works without the native build. It regenerates
all four files and their [checksum manifest](SHA256SUMS) in memory and
compares the bytes in three isolated interpreter modes. Each mode runs the
independent verifier and the rounding experiment. The **`regenerate`** target
rewrites the files after a deliberate change. **`clean`** removes build products.

The [native kernels](native/kernels.h) take unsigned 64-bit inputs. The new
numerator, denominator and $Dq$ must fit in one word. The determinant and
norm each occupy two words. The vector paths multiply 32-bit limbs, carry
the middle terms and propagate the borrow on subtraction. The scalar path
uses unsigned 128-bit arithmetic with automatic vectorisation disabled.

The [test corpus](native/vectors.py) contains 3,749 square-root convergents,
92 Fibonacci steps, 1,111 unit compositions, 220 forged neighbours and 50
arithmetic boundary cases. Both optimised and sanitised builds compare all
384 output bits on each of the 5,222 rows against the integer oracle.
The [mutation tests](mutations.py) require a specific rejection for each
of 12 changes to the certificate generator and 14 to the native arithmetic.
Each native change is tested in both builds.

The [benchmark](native/check.c) rotates the running order, times 2,000
passes over the same corpus per trial and reports the median process CPU
time across seven trials. Ratios are relative to the scalar median on the
machine running the checks.

[Apache-2.0 licence](LICENSE) · `WEIGHTS=0`
