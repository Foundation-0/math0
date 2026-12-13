# Exact arithmetic in the native kernels

A sweep covers every integer from 1 to 65,536. Each row contains 24 little-endian 32-bit words. For each of the primes $2,3,5,7,11,13,17,31,97,257$ in that order, the first word of a pair records $v_p(n!)$ and the second counts the carries in $n+n$. The last four words give the Mangoldt factor, its product over divisors, and the cumulative counts of primes congruent to 1 and 3 modulo 4.

The [independent calculation](../vectors.py) factors each successive integer to obtain the factorial valuations and subtracts twice the valuation at $n$ from that at $2n$ to count carries. It finds the factor at $n$ by dividing $n$ by the product already contributed by proper divisors. For $n>1$, the resulting factor equals $n$ precisely when $n$ is prime. This also supplies the two prime counts.

## Division and carries

The [scalar loop](../native/scalar.c) repeatedly divides by $p$. The [vector loop](../native/simd.c) processes eight or sixteen consecutive integers together. For $0\le x\le65536$ set $m=\lceil 2^{32}/p\rceil$. Then

$$
0\le xm/2^{32}-x/p < 1/p
$$

because the excess is at most $x/2^{32}$ and $xp<2^{32}$. The distance from $x/p$ to the next strictly larger integer is at least $1/p$. Taking the upper word of the unsigned product $xm$ therefore gives precisely $q=\lfloor x/p\rfloor$. Two widening multiplications handle the even and odd lanes separately.

The quotient contributes to Legendre's sum, while the digit $x-qp$ determines the next carry after doubling and adding the incoming carry. A lane that reaches zero early can contribute no further quotient or carry, since the incoming carry is at most one.

## Divisors and prime counts

A sieve records the least and greatest prime factor of each $n>1$ and lists every prime power dividing it. These extremes agree exactly when $n$ is a prime power, in which case their common value is the Mangoldt factor. All other factors equal one, including the factor at 1. Consequently the product only needs entries for prime powers. The vectors gather these factors and multiply them lane by lane. The list has length $\Omega(n)\le16$ and each partial product divides $n$. Zero padding indexes a separate unit entry.

A prime satisfies $n>1$ and has least prime factor $n$. For each such $n$, the vector loop places a one in the lower half of a word if $n\equiv1\pmod4$, or the upper half if $n\equiv3\pmod4$. Each half counts at most 16,384 integers. Parallel prefix sums can therefore add packed words without a carry between counts. The loop adds the previous vector's final totals to every lane and writes both counts at every integer.

## Verification and measurement

Each implementation must agree with the independent calculation on all 1,572,864 words. The two vector results must also agree with the scalar result. Eight shorter sweeps ending at 1, 7, 8, 9, 15, 16, 17 and 65,531 test boundary cases. The input tables always span the full domain, so the final vector load fits. Masked stores must leave the unused part of every output column intact.

The suite injects each of the following changes separately in all three implementations. A test passes only if exactly the predicted columns differ from the independent calculation. Both the optimised and the address and undefined behaviour sanitised builds repeat these 18 tests.

| Change | Affected columns |
| --- | --- |
| Include the zeroth power in Legendre's sum | All factorial valuations |
| Discard the incoming carry | All odd bases, since a binary carry depends only on the digit being doubled |
| Give composite prime powers unit weight | Mangoldt factor and product |
| Omit the first prime power divisor | Product |
| Count 1 as prime | Class 1 |
| Exchange the residue classes | Both prime counts |

The benchmark warms all three implementations, rotates their order between trials and takes the median of seven process CPU times. A trial times three sweeps for the joint valuation and carry loop, eight for the divisor calculation, 32 for the prime counts or three for the full calculation. Each reported time is per sweep. The combined time measures all three loops together. Sieve construction, reading the independent values and checking the output after each trial fall outside the timed interval. Ratios divide the scalar median by the corresponding vector median on the same machine.
