# Exact Bernoulli and Euler–Maclaurin certificates

How far should one take an Euler–Maclaurin expansion? For the sum of
reciprocal squares from 6 to 10, the fifteenth Bernoulli correction gives
the smallest absolute error. Every later correction makes the estimate
worse. The [signed remainders](certificates/euler.json) give the first
31 errors as fractions. A [short induction](MATHEMATICS.md#growth-of-the-error)
covers all higher orders.

The same 61 Bernoulli numbers determine power sums, congruences and
rational zeta values. All proof calculations use integers and reduced
fractions, including the simulation of binary rounding.

## Reproducing the checks

Run the default `check` target in the [Makefile](Makefile) from the repository
root. It runs offline with `OMP_NUM_THREADS=1`. The exact checks need Python
3.10 or later, its standard library and a SHA-256 checksum utility. The full
build also needs x86-64 Linux with AVX2 and AVX-512F, a C11 compiler with the
corresponding intrinsics and CPU feature detection, and the address and
undefined behaviour sanitisers. Missing vector support stops the native check.

| Target | Work performed |
| --- | --- |
| `exact` | Regenerate all seven files and [SHA256SUMS](SHA256SUMS) in memory, compare every byte, verify the stored evidence and test 50 mutations |
| `native-check` | Build sanitised and optimised kernels, check every residue, inject 18 arithmetic faults in each build and time the optimised kernels |
| `benchmark` | Check and time the optimised kernels alone |
| `generate` | Replace the stored certificates and their digest list |
| `clean` | Remove local build products |

The [generator](generate.py), [verifier](verify.py) and [mutation tests](mutate.py)
run in isolation with bytecode disabled, first normally, then with
optimisation, then with warnings treated as errors. The mutation tests
change calculations and parsed evidence after the digest check. They also
exercise the decoder.

## What the certificates establish

| Evidence | Independent checks |
| --- | --- |
| [Bernoulli numbers](certificates/bernoulli.json) | The binomial recurrence and the Akiyama–Tanigawa triangle agree from $B_0$ to $B_{60}$. All 29 higher odd entries vanish and the 30 even entries from index two alternate in sign. |
| [von Staudt–Clausen](certificates/clausen.json) | All 30 sums with reciprocal primes are integral. Each reduced denominator equals the prescribed squarefree product and is divisible by six. |
| [Faulhaber sums](certificates/faulhaber.json) | Forward differences prove all 21 polynomials for powers 0 to 20. Direct addition checks 2,163 sums at upper limits 0 to 100, 257 and 1,024. |
| [Kummer congruences](certificates/kummer.json) | All admissible pairs of distinct positive even indices through 60 give 464 comparisons for regular primes and 13 for irregular primes. |
| [Zeta values](certificates/zeta.json) | A convolution checks the 30 ratios $\zeta(2k)/\pi^{2k}$. Finite differences check $\zeta(0)$ through $\zeta(-59)$, including 29 trivial zeros. |
| [Euler–Maclaurin sums](certificates/euler.json) | Backward differences prove 60 polynomial identities. Five reciprocal-square sums give 155 remainders and 106 strict increases in absolute error after the minima. |
| [Cancellation](certificates/cancellation.json) | Two rounding algorithms agree on 31 evaluations. Relative error reaches or exceeds one in 21 cases, including 11 reversals of sign. |

For the odd primes through 61 the irregular indices are $(37,32)$ and
$(59,44)$. In particular $B_{32}=-7709321041217/510$ and
$-7709321041217=-37\times208360028141$. The [mathematical notes](MATHEMATICS.md)
give the index restrictions, conventions and derivations.

## Cancellation in a direct binomial sum

The [rounding experiment](proofs/cancellation.py) sums in increasing index
order, rounding scaled powers, products and additions to nearest with ties to
even. Every non-zero rounded intermediate lies in the normal range. The first
failures depend on the order of evaluation.

| Format | First relative error of at least one | First sign reversal | Last index tested | Last result in hexadecimal |
| --- | ---: | ---: | ---: | --- |
| binary32 | 8 | 8 | 26 | `0xf081b3c0` |
| binary64 | 16 | 18 | 36 | `0x48b24d33c17aa600` |

Both last results have the wrong sign. Each row records the exact value,
rounded value, bit pattern, relative error and condition number.

## Native verification

Each [kernel](native/kernel.c) works in 128 prime fields from 67 to 839.
A pass produces 7,808 Bernoulli residues, 3,840 integral shifts, 3,840
denominator products and 43,008 polynomial evaluations. The [reference](native/reference.py)
reduces exact fractions, factors the observed denominators and adds powers
directly. The [driver](native/check.c) requires zero differing bits across
all 58,496 words per path.

Automatic vectorisation is disabled. Explicit AVX2 and AVX-512F operations
handle eight and sixteen independent primes at a time. The benchmark rotates
the order of the three implementations and reports the median CPU time per
pass over seven trials of 32 passes each. Each timed batch is checked outside
the timing interval. Speed increases are relative to the scalar median and
depend on the host.

[Apache-2.0 licence](LICENSE) · `WEIGHTS=0`
