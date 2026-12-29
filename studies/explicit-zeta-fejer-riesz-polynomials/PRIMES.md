# Finite prime and Möbius certificates

Consider integers \(1\le x\le 10^8\), with full weight at jumps. Write
\[
\theta(x)=\sum_{p\le x}\log p,\qquad
\psi(x)=\sum_{p^k\le x,\ k\ge1}\log p,\qquad
M(x)=\sum_{n\le x}\mu(n).
\]
Put \(E_f(x)=(f(x)-x)/\sqrt{x}\). Each location in the first table specifies an exact value, for example \(\psi(x)=\log\operatorname{lcm}(1,\ldots,x)\). The two numbers in brackets are outward rational bounds. Ties for the Möbius statistic are resolved by the first occurrence.

| Statistic | Minimum location | Minimum | Maximum location | Maximum |
|---|---:|---:|---:|---:|
| \(E_\psi\) | 1 | −1 | 30,909,673 | [0.715727461, 0.715727462] |
| \(E_\theta\) | 1,422 | [−2.027020906, −2.027020905] | 30,909,673 | [−0.344533434, −0.344533433] |
| \(\lvert M\rvert/\sqrt{x}\) | 2 | 0 | 1 | 1 |

Thus \(\theta(x)<x\) throughout. Every interval \((x,x+220]\) in the stated range of starting points contains a prime. The sieve includes the first prime above the limit, 100,000,007. **N0.** The first gap of size 220 is from 47,326,693 to 47,326,913, reproducing [L. J. Lander and T. R. Parkin (1967), Table I, p. 487, row 220*](https://electronicsandbooks.com/edt/manual/Magazine/M/Mathematics%20of%20Computation/1960-2002/pdf/1967_v021_n099/2003253.pdf#page=5). Their next record, 222, begins above the audited range.

## Uniform bounds by decade

The row ending at \(b\) covers \(b/10<x\le b\), including \(x=1\) in the first row. The gap is the largest difference between consecutive primes whose **lower** member is in the row. The two intervals enclose the signed errors over every integer in the row. The coefficient \(C\) is defined below.

| \(b\) | \(\pi(b)\) | \(M(b)\) | Gap | \(E_\theta\) | \(E_\psi\) | \(C\) |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 4 | −1 | 4 | [−1.471373792, −0.624734631] | [−1, −0.362749622] | 1.094120 |
| 100 | 25 | 1 | 8 | [−1.719370395, −0.668149354] | [−0.666404072, 0.245208593] | 0.401101 |
| 1,000 | 168 | 2 | 20 | [−1.884917324, −0.557865871] | [−0.704867220, 0.506556360] | 0.175147 |
| 10,000 | 1,229 | −23 | 36 | [−2.027020906, −0.618816581] | [−0.776998672, 0.549804616] | 0.074913 |
| 100,000 | 9,592 | −48 | 72 | [−1.930085774, −0.456298849] | [−0.707939060, 0.710161472] | 0.025727 |
| 1,000,000 | 78,498 | 212 | 114 | [−1.830825812, −0.429805771] | [−0.709292351, 0.680500871] | 0.009459 |
| 10,000,000 | 664,579 | 1,037 | 154 | [−1.744819275, −0.407864247] | [−0.637688191, 0.675483352] | 0.003269 |
| 100,000,000 | 5,761,455 | 1,928 | 220 | [−1.807081005, −0.344533433] | [−0.750737871, 0.715727462] | 0.001304 |

For example, the precisely weighted prime-power sum \(\psi(10^8)-\psi(9\cdot10^7)\) lies in \([10002382.519708,10002382.519709]\). For an arbitrary interval with both endpoints in the audited range, the table gives
\[
 h+L_{x+h}\sqrt{x+h}-U_x\sqrt{x}
 \le\psi(x+h)-\psi(x)
 \le h+U_{x+h}\sqrt{x+h}-L_x\sqrt{x},
\]
where \(L_y,U_y\) are the lower and upper \(E_\psi\) bounds for the row of \(y\).

## Dependence on a zero-free constant

Take \(R=5558691/10^6\) from [Mossinghoff, Trudgian and Yang, Theorem 1.3, (1.7)](https://arxiv.org/pdf/2212.06867#page=3). For a zero \(\rho=\beta+i\gamma\) with \(2\le|\gamma|\le\exp(\sqrt{\log x/R})\), the theorem implies \(|x^\rho|\le x\exp(-\sqrt{\log x/R})\). A bound for the complete zero sum would require control of the heights, the weights and truncation.

The sieve proves directly, for each row,
\[
 |\psi(x)-x|\le C x\exp(-\sqrt{\log x/R}).
\]
This is a finite re-expression of the measurements at the indicated scale. It yields no all-height zero estimate or improved analytic prime number theorem. To see the dependence, multiply the larger absolute \(E_\psi\) endpoint by an upper bound for \(\exp(\sqrt{t/R}-t/2)\), \(t=\log x\). The exponent has maximum \(1/(2R)\) and decreases for \(t\ge1/R\). For \(b=10^{j+1},j\ge1\), use \(t=j\log 10\) and \(\log 10<2302586/10^6\). Round the argument of \(\exp\) upwards to millionths before dividing its value by \(\sqrt{10^j}\). The first row uses the global maximum. To check the exponential at argument \(z<2\), the verifier sums the Taylor series through degree 20 and bounds the rest by \((z^{21}/21!)/(1-z/22)\). Integer squaring checks the last division and upward rounding.

## Receipt and proof of coverage

[The receipt](results/primes.json) has eight rows. A Chebyshev extremum is encoded as \([x,l,h]\) in billionths for the value, a Möbius extremum as \([x,M(x)]\). The endpoint sums and the trailing-window difference \(\psi(b)-\psi(9b/10)\) are pairs in millionths. The exponential and \(C\) upper bounds are also in millionths.

* [The generator](prime_sieve.cpp) is C++17 with 128-bit integer support and a 32-bit unsigned word. Its standard output is the receipt. Blocks of 65,536 retain the product of distinct sieving primes dividing each composite, the parity of their count and square divisibility. At most one prime factor can exceed the square root of the block endpoint. For a squarefree number a product smaller than the number therefore toggles parity once. Primes themselves are skipped in marking and acquire sign −1. The program separately enumerates proper prime powers.
* [The independent verifier](verify_primes.py) sieves odd primes and visits every jump in the two sums. On a plateau with value \(s\ge0\), \(s/\sqrt{x}-\sqrt{x}\) decreases strictly. Testing both ends suffices. The verifier checks each winner lies in its bracket and every competing endpoint lies strictly beyond that bracket on the appropriate side. Signed squares preserve order and avoid radicals.
* For odd squarefree \(n\), the verifier accumulates \(\sum_{p\mid n,\ p\le10000}\lfloor\log_2 p\rfloor\) by bit length, with a separate parity bit. At most eight distinct primes divide \(n\), since the first nine have product 223,092,870. The deficit from \(\lfloor\log_2 n\rfloor\) is at most seven with no missing factor and at least thirteen with a factor above 10,000. Square multiples vanish. The rule for \(2n\) with odd \(n\) negates the sign and multiples of four vanish. A block with starting sum \(m\), \(u\) positive and \(v\) negative increments stays in \([m-v,m+u]\). Once the first zero has been seen, this interval can certify strict nonattainment of the maximum throughout a block. All other blocks are checked point by point.

### Rigorous logarithms

For the generator use \(H=2^{62}\), \(p=2^k r\) with \(1\le r<2\). Evaluate both \(\log 2\) and \(\log r\) by
\[
 \log r=2\sum_{j\ge0}\frac{y^{2j+1}}{2j+1},\qquad y=\frac{r-1}{r+1}\le1/3.
\]
All operations round down on the \(1/H\) grid. The error in \(y^2\) is less than two units. If an odd power has error below two units, multiplication by the rounded square incurs less than \(2/9+2/3+1<2\) units in total. Each term before doubling loses under three units. After 22 terms the omitted tail is less than one unit by the geometric bound. The combined logarithm loses less than \(27(2\cdot22\cdot3+1)<4096\) units. At this range the scaled sums have magnitude below \(2^{94}\), including subtraction of \(Hx\). The normalized comparison after multiplication by \(10^9\) fits 124 bits before squaring. Four 64-bit words suffice for the squared cross products. The integer envelope search checks at most \( (3\cdot10^6)^2 10^{18}10^7 < 2^{127}\).

The verifier instead builds a table through 32,767 by telescoping \(\log(m/(m-1))=2\operatorname{atanh}(1/(2m-1))\) on the grid \(1/10^{27}\). It floors exact rational terms until the first zero, with remaining tail below \(9/8\) units. A zero occurs within 33 terms, even at \(m=2\). For larger primes choose \(s\) so \(m=\lfloor p/2^s\rfloor\) has 15 bits. Add \(s\log 2\) and use the first three terms of \(2\operatorname{atanh}((p-2^sm)/(p+2^sm))\) for the residual. The argument is below \(1/32768\), giving a tail below one unit. Including every table and final rounding error, the verifier charges two million units per logarithm. Both calculations therefore use finite integer inequalities throughout.
