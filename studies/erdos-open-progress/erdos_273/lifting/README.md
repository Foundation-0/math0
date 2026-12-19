# At least eight distinct prime divisors of the LCM are necessary

Let \(L\) be the LCM of the moduli in any hypothetical finite distinct
cover of the required type. Then \(\omega(L)\ge8\), with unrestricted
prime sizes and exponents.

Here is the reduction to the separate 17-smooth calculation in
[the distortion notes](../distortion/README.md). Suppose \(\omega(L)\le7\).
Write its prime divisors in increasing order. The first must be 2.
If the seventh prime is 17, the entire LCM is 17-smooth and the
calculation in [smooth.py](../distortion/smooth.py) excludes it.
The argument below handles all other cases.

## Upper bounds for a given prime and rank

Apply the mass-removal inequality in the distortion notes with each
prime's digits in one block, primes increasing. Use
\(t_p=0\) for 2 and 3, \(t_p=\lfloor p/2\rfloor\) otherwise,
and \(\delta_p=t_p/p\). These parameters satisfy the prefix probability
condition \(p-t_p\ge1\).

At 2 bound the loss by the sum of the reciprocals of all allowable powers
of 2. Starting with 1, subtract the reciprocals of 2 and all
powers \(r\le300000000\) with \(r+1\) composite, rounding each subtraction
downward in magnitude.

For a later prime \(q\), let \(P\) be the set of preceding primes.
Use independent integer random variables \(V_p\) with
\[
 \Pr(V_p\ge k)=\frac{1}{(p-t_p)p^{k-1}}\qquad(k\ge1),\qquad
 Z=\prod_{p\in P}p^{V_p}.
\]
These give exactly the nested prefix tests of the distortion inequality.
An earlier-coordinate test for \(m q^j\), with \(m\) supported on \(P\),
passes when \(m\mid Z\). Extend all exponents to infinity for an upper bound.
Since each modulus occurs at most once and is even, the loss is at most
\[
 \frac{1}{q-t_q}\mathbb E\left[
 \left(\sum_{m\mid Z,\ 2\mid m}\ \sum_{j\ge1,\ mq^j+1\ {\rm prime}}
                 q^{1-j}-t_q\right)_+\right].
\]
Every term is nonnegative before subtracting the threshold. The following
finite first moment justifies the infinite extension.

Let \(d(n)\) count the even divisors of \(n\), and set
\(B(n)=q\,d(n)/(q-1)\). Let \(R(n)\) sum \(q^{1-j}\) over composite
\(m q^j+1\) in the corresponding unrestricted double sum. The positive part
equals \(B(n)-\min(B(n),R(n)+t_q)\).
Independence and the tail probabilities give
\[
 \mathbb E[B(Z)]=\frac q{q-1}
   \prod_{p\in P,\ p>2}\left(1+\frac p{(p-1)(p-t_p)}\right)
\]
because the factor for 2 is \(\mathbb E[V_2]=1\).

## Finite verification

The file **support.cpp** computes an upper bound in units of \(1/C\) with
\(C=10^{12}\). Run the following commands in this directory.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra support.cpp -o support
./support > rerun.log && diff -u support.log rerun.log
~~~

* Round the first moment up. Subtract a lower bound on the expected
  minimum. Include only even \(n\le15000000\) in this subtraction, rounding
  their probabilities downward at each multiplication. The product recursion
  uses the mass \((p-1)/((p-t_p)p^k)\) for \(k\ge1\) and
  \(1-1/(p-t_p)\) for \(k=0\). Odd \(n\) give zero.
* Sieve composites through 300000001. Count only the terms
  \(mq^j\le300000000\) of \(R(n)\), each rounded down. To sum over
  divisors start with the contributions at \(m\), then for each
  prime \(p<q\) add the entry at \(n/p\) to that at \(n\) for increasing
  multiples of \(2p\). This incorporates every allowed exponent of \(p\)
  once, retaining only even divisors. Both truncations discard only
  nonnegative corrections. The last division by \(q-t_q\) rounds up.
* For \(q<59\) enumerate all subsets \(P\) of primes below \(q\) containing
  2 with size at most 6. Skip the seventh-prime case \(q=17\) as above.
  For \(q\ge59\) discard all primality restrictions by taking \(R=0\).
  For fixed \(d\), \((qd/(q-1)-t_q)_+/(q-t_q)\) decreases weakly
  with \(q\) here. In each rank, replace \(q\) by 59 and the earlier
  primes by the initial primes of that rank. This increases the even-divisor
  count under a common-uniform coupling, since \((p-t_p)p^{k-1}\)
  increases weakly with \(p\) at each \(k\ge1\) and the factor 2 stays fixed.
  This explains the last row, valid even for arbitrarily large primes.
* All products use integer arithmetic. For the finite correction loop,
  \(d(n)\le2\sqrt{n/2}<5500\). Hence \(Cqd(n)\) fits in signed
  64 bits, as does the divisor transform whose entries are bounded by
  \(3Cd(n)/2\). The discount accumulator uses signed 128 bits. Even its
  crude bound \(15000000 C^2(8250+29)\) fits.

The successive column maxima, with the first rank prepended, are
\[
(316421512520,\ 389659080620,\ 117714869696,\ 84004961019,\
37336824822,\ 36424228679,\ 15249899590).
\]
Their sum is \(996811376946<C\), so positive mass survives. Fewer than
seven factors only omit nonnegative terms. This proves the reduction.

## Exploratory construction for one parity

The directory **parity_search** records a distinct search for a cover by
\(q\ge3\) with \(2q+1\) prime. Such a cover is necessary on the parity
which does not get modulus 4. The pairs in the text files are \(q,a\),
so the lifted classes on parity \(b\) have moduli \(2q\) and residues
\(2a+b\). They cover no points on the other parity. None covers even
the targeted parity completely.

For periods 2520, 7560, 15120, 30240, 83160, 166320, 332640, respectively,
the exact remaining counts are 96, 148, 219, 324, 766, 916, 1071.
The search used every qualifying divisor, greedy initial placement,
and random perturbations with coordinatewise improvement. Compile
**local.cpp** with g++ -std=c++17 -O3 and pass the period, the integer
quotient of 40000000 by the period, and seed 77. This search has no role in
the proof above and gives no optimum guarantee.

Run **parity_search/verify.py** using python3 -I -B to reproduce the
period, number of moduli, remaining count and first missed residue of
each saved placement. The logs also agree with the optimized and
warnings-as-errors interpreter modes.
