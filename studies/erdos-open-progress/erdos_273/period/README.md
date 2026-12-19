# Every admissible cover has LCM greater than 100,000,000,000,000

Two programs exhaustively bound the losses for every possible period up
through \(10^{14}\), inclusive. No assumptions about preferred residues or
the set of prime factors are made. The proof uses the positive-part
rearrangement in [the distortion notes](../distortion/README.md).
The two implementations use the same mathematical lemma, different
divisor arrays, separate code, different prime filters, and different
bounds for pruning.

## Prefix inequality

A candidate period is a product of prime powers in increasing prime
order. Since every modulus is even, start with \(2^a,\ a\ge1\).
Every eligible modulus divides the period and occurs at most once.
For each prime \(p\) of the period set \(t_p=0\) at 2 and 3, and
\(t_p=(p-1)/2\) elsewhere. Use one block for all digits of each \(p\),
with \(\delta_p=t_p/p\). For the independent tests introduced by
rearrangement use \(Z=\prod p^{V_p}\) on the prefix of primes
already processed. If \(p^a\) is the chosen power, use
\[
 \Pr(V_p\ge i)=\frac1{(p-t_p)p^{i-1}}\quad(1\le i\le a),
 \qquad 0\le V_p\le a .
\]
Consequently the denominator of the probability distribution divides
\(D=\prod_{p^a}(p-t_p)p^{a-1}\).

Append \(r=q^b\), with \(q\) larger than the preceding primes. Let
\(A(m)\) be 1 if the program allows the modulus and 0 otherwise. Both
filters include every eligible modulus, and some large composites may
also be included as successors. Write
\[
 C(Z)=\sum_{d\mid Z}\sum_{j=1}^b A(dq^j)\,q^{b-j}.
\]
In the distortion inequality the fraction tested at this block is
bounded using \(C(Z)/r\). Thus add to the cumulative upper bound
\[
 \frac{\mathbb E[(C(Z)-t_q q^{b-1})_+]}{(q-t_q)q^{b-1}}.
\]
Before the first block \(Z=1\). The updated denominator is
\(D(q-t_q)q^{b-1}\). Every completed period with cumulative bound
strictly below 1 is impossible. This applies also to a period terminating
at any visited prefix. Adding tests can only increase this bound.

Both implementations first form the inner sums and then take prefix
sums on each prime-exponent axis to sum over divisors. In bound.cpp,
the inner sum for exponent \(b\) is \(q\) times that for \(b-1\) plus
the new indicator. After the first step it omits all odd divisors
because \(q\) is then odd and the tests require even moduli. In
cross.cpp, sums are formed from the largest power down, and the array
stores all divisors with the most recently added axis varying fastest.

## Ruling out every larger continuation at once

Let \(T\) be the number of even divisors of \(Z\), namely
\(V_2\prod_{p>2}(V_p+1)\). The prefix statistic used in both searches
is the integer \(D\mathbb E[T^2]\), computed by independence.
For any future prime \(q\ge5\), irrespective of the power chosen,
\(C(Z)/r\le T/(q-1)\). Since \((x-\delta)_+\le x^2/(4\delta)\),
the loss at this step is at most
\[
 \frac{\mathbb E[T^2]}{(q-1)^2}\frac{q^2}{q^2-1}.
\]
To update the second moment in this relaxation, multiply by at most
\[
 1+\sum_{i\ge1}\frac{2i+1}{(q-t_q)q^{i-1}}
 =1+\frac{q(6q-2)}{(q+1)(q-1)^2}.
\]
The sum follows by telescoping \((V_q+1)^2\). Both bounds decrease as
\(q\) increases. The first implementation substitutes \(25/24\) for
\(q^2/(q^2-1)\), and 1 for \(q/(q+1)\) in the multiplier.

At a node having product \(L_0\), try each legal next prime and each
positive exponent within the bound. Just before trying a prime \(q\ge5\),
consider the longest list of consecutive primes starting at \(q\)
whose product is at most \(\lfloor 10^{14}/L_0\rfloor\).
Every remaining continuation has at most this length and each of its
prime factors is at least the corresponding listed prime. The displayed
bounds therefore give a single upper bound for all those continuations.
If this plus the current loss is strictly less than one, return.
Otherwise recurse. The root needs only the prime 2. Running out of the
prime table, reaching its explicit safety cutoff without pruning, or
finding an inconclusive prefix would cause failure. No such event occurred.

## Reproduction

Run in this directory with GNU C++ and signed overflow checks enabled.

~~~sh
set -e
flags="-O3 -std=c++20 -fsanitize=signed-integer-overflow -fno-sanitize-recover=all"
g++ $flags bound.cpp -o bound
g++ $flags cross.cpp -o cross
./bound 100000000000000 > bound.repeat
./cross > cross.repeat
cmp bound.log bound.repeat
cmp cross.log cross.repeat
~~~

* bound.cpp sieves to \(10^8\), then allows any successor with no
  prime factor through 500. It visits 714,526 nodes counting the root,
  with 872,055,140 divisor entries examined. It rounds the moment up to
  units of \(10^{-6}\) and the losses up to units of \(10^{-13}\) only
  when pruning.
* cross.cpp sieves to 16,000,000, then allows any successor with no
  prime factor below 160. It visits 672,626 nonroot prefixes. It rounds
  up moments and costs to units of \(10^{-9}\), rounding the remaining
  budget down after reserving a strict inequality.
* Each log's peak is for explicitly visited prefixes and is displayed
  rounded down. The proof checks strict inequalities on the original
  integers, including the upper bounds on unexplored continuations.
  The peaks need not agree and do not estimate uniform uncovered density.

The calculations use signed 64-bit values with wider intermediates for
scaled products. The two programs were run with signed-overflow trapping.
For conversions from signed 128-bit intermediates, \(D\le L_0\).
The product of the first 13 primes exceeds \(10^{14}\). For the
second moment the factor at 2 is at most 3, and the factor at 3 is
also at most 3 since \(t_3=0\). Even with the relaxed update, the
factors at 5 and 7 are at most 3, and each factor from 11 onward is
less than 2. Taking the initial 12 primes maximizes the bound by
position, hence \(3^4 2^8=20736\) suffices for all exact moments.
Upward rounding adds less than 1 in unscaled units even after
propagation (at most 12 errors of size \(10^{-6}\) each amplified
by at most 20736). Thus \(D\mathbb E[T^2]\), the scaled moments and
the single scaled cost increments all fit in signed 64 bits.
Intermediate multiplications by scale factors use 128 bits.
