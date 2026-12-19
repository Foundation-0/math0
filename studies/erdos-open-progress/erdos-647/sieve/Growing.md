# False positives with a growing prime cutoff and a true tail

For real \(z\ge 2\), let \(m_{\le z}\) denote the largest divisor of
\(m\) supported on primes at most \(z\), with **all** multiplicities.
Write \(m_{(u,v]}\) for the analogous part on primes in \((u,v]\).
All logarithms are natural.

**Theorem.** Fix \(0<b<1/2\) and
\[
 A>\inf_{s>1}\frac{2^s-1}{s-1}.
\]
In particular \(A=3\) is admissible, since the quotient equals 3 at
\(s=2\) and has derivative \(4\log 2-3<0\) there. Put \(L=\log X\),
\(B=\exp(L^b)\), and \(K=\lceil L^A\rceil\). For all sufficiently large
\(X\), at least \(X^{1-o(1)}\) integers \(n\in [X,2X]\) satisfy all three properties

1. \(2\tau((n-k)_{\le B})\le k+2\) for every \(1\le k<n\).
2. \(\tau(n-k)\le k+2\) for every \(K<k<n\).
3. \(\tau(n-1)\ge4\).

Thus the first two tests together can admit many spurious candidates. Property 1 also bounds twice the count of all divisors up to \(B\), since each divides the smooth part. This result makes no claim about how many integers pass the true test for the missing shifts. The constructed examples explicitly fail that test.

## Parameters and progression

Choose \(s>1\) with \(A(s-1)>2^s-1\), and choose fixed exponents
\[
 b<t<r<u<1-b,\qquad 0<\eta<1,\qquad b+A\eta<t .
\]
Let \(T=\lceil L^t\rceil,\ H=2T,\ R=\lceil L^r\rceil,\ D=\lceil L^u\rceil\).
For each prime \(p\le H\), take its least power strictly greater than \(H\).
Let \(M\) be the product of these powers. By Bertrand's postulate there is
a prime \(B<q\le 2\lceil B\rceil\). Work in the progression
\[
 n\equiv 0\pmod M,\qquad n\equiv 1\pmod q .
\]
The modulus \(Mq\) is \(X^{o(1)}\), since each power in \(M\) is at most
\(H^2\). Here \(4\mid n\), and \(n-1\) is composite and congruent to
\(3\bmod 4\), proving property 3. The progression has \(X^{1-o(1)}\)
members in our interval.

We use the elementary upper bound \(\sum_{p\le z}1/p\le\log\log z+O(1)\).
Indeed, counting prime factors of \(\lfloor z\rfloor!\) gives
\(\sum_{p\le z}(\log p)/p\le2\log z\), since
\(\lfloor z/p\rfloor\ge z/(2p)\).
Replacing \(1/p\) by \(p^{-1-1/\log z}\) thus costs \(O(1)\).
The new sum is at most \(\log\zeta(1+1/\log z)\le\log(1+\log z)\)
by the Euler product and the integral test.

## The restrictions at \(k\le K\)

Define \(E\) by requiring the following conditions simultaneously.
* For \(1\le i\le T\), no prime \(H<p\le B\) divides \(n-i\).
* For \(T<i\le K\), \(\tau((n-i)_{(2K,B]})\le i^{1-\eta}\).

For \(i\le T\) the congruence modulo \(M\) fixes the entire small part
through \(H\) to be exactly \(i\). On \(E\) we have
\(2\tau((n-i)_{\le B})=2\tau(i)\le i+2\), since proper divisors are
at most \(i/2\). Later we bound the contribution of the omitted primes
for \(T<i\le K\).

Consider the ideal probability space in which \(n\) has independent
uniform residues at each prime \(H<p\le B\), with successive digits
also uniform and independent. At \(p\) we inspect only the shifts
\(1,\ldots,h(p)\), where \(h(p)=T\) for \(p\le 2K\) and \(h(p)=K\)
otherwise. Thus \(h(p)\le p/2\), so at most one inspected shift can
be divisible by \(p\). We call that a hit. For any subset of the primes
deleted, write \(E'\) for the restrictions on the remaining primes.
In particular deleting no primes gives \(E\).

Expose the full valuations shift by shift. Conditional on any history,
the remaining prime coordinates are independent because that history
specifies separate restrictions on each coordinate. At a new inspected
shift the probability of valuation at least \(a\ge1\) is bounded by
\[
 p^{-a}/(1-h(p)/p).
\]
It is zero if an earlier inspected shift already used that prime.
For \(i>T\) the conditional mean divisor count on the remaining primes
above \(2K\) is consequently at most
\[
 \prod_{2K<p\le B}
 \left(1+\frac1{(p-1)(1-K/p)}\right)\ll\log B .
\]
In the logarithm, the error beyond \(\sum_{2K<p\le B}1/p\) is
\(O(\sum_{p>2K}K/p^2)=O(1)\). Hence conditional failure probabilities
are at most
\[
 w_i=1\quad (i\le T),\qquad
 w_i=C L^b i^{-1+\eta}\quad(T<i\le K).
\]
The latter are \(o(1)\) uniformly by the choice of \(\eta\), and
\(\sum_{i\le K} w_i=O(T+L^b K^\eta)=O(T)\).
For any specified set of shifts the joint probability of their failures
is at most the product of their \(w_i\), by exposure in sequence.

Write \(P\) for the ideal probability of \(E\). The first \(T\)
restrictions cost exactly \(\prod_{H<p\le B}(1-T/p)\) in probability.
The rest cost at least \(\prod_{i>T}^{K}(1-w_i)\) conditionally. Using
\(\log(1-x)\ge-2x\) on \([0,1/2]\) gives
\[
 P\ge \exp(-O(T\log L)).
\]
Deleting primes dividing an integer \(d\) gives ideal probability
at most \(P W(d)\), where
\[
 W(d)=\prod_{\substack{H<p\le B\\p\mid d}}(1-h(p)/p)^{-1}.
\]
Indeed \(E'\), together with no hits at the deleted primes, implies
\(E\). The latter extra condition is independent of \(E'\) in this model.

## Transfer to genuine integers

Let \(Y\ge X^\delta\) consecutive members of any progression with
step coprime to all remaining primes be sampled uniformly, where
\(\delta>0\) is fixed. We apply this only when all \(n>K\). We prove
uniformly that the sampled probability of \(E'\) differs from the
ideal probability by \(O(\exp(-cR))=o(P)\) for some fixed \(c>0\).

First fix \(j\le R\) shifts. The case \(j=0\) is trivial. Record just
the hits at those shifts that are inspected at each remaining prime.
Encode the record by a product \(f\) of the prime powers hit, each
tagged with its shift. If \(\Omega(f)\), the total exponent, is at least
\(D\), then some tagged product with exactly \(D\) factors, counted
with multiplicity, has the indicated divisibilities. Each such tagged
product \(a\) has probability \(1/a\) in the ideal space and
\(1/a+O(1/Y)\) in the progression by CRT. The sum of the \(1/a\)
terms is at most
\[
 2^{-D}\prod_{H<p\le B}
 \left(1+j\sum_{\nu\ge1}(2/p)^\nu\right)
 \le 2^{-D}\exp(O(R\log L)).
\]
The number of such products is at most \((jB)^D\), by ordering the
tagged factors. Since \(R\log L=o(D)\) and \(D\log(RB)=o(L)\),
both spaces assign probability \(O(\exp(-c_1D))\) to this tail.

For each tagged \(f\) with \(\Omega(f)<D\), impose its divisibilities
and use inclusion-exclusion over primes for the extra hits to be
prevented. At \(p\mid f\) the extra event is one higher valuation
at its tagged shift. At \(p\nmid f\) it is any hit at the selected
inspected shifts. Conditional on the imposed divisibilities in the ideal
space, these events are independent with probabilities at most \(j/p\).
The Bonferroni bounds of orders \(D-1,D\) thus differ there by at most
\[
 \frac1f\,\frac{(j\sum_{H<p\le B}1/p)^D}{D!}.
\]
Summing over records costs at most \(\exp(O(R\log L))\) for the sum of
\(1/f\), by the same product argument. This gives total error
\(O(\exp(-c_2D))\) by \(D!\ge (D/e)^D\).
Each term of either Bonferroni bound, after specifying the additional
tags, is a single congruence, so its probability in the progression
differs from its ideal probability by at most \(1/Y\). There are at most
\((D+1)^2(jB)^{2D}=X^{o(1)}\) terms including all tags and all records.
Consequently the probabilities of **any** event on this set of \(j\)
shifts, including their simultaneous failures, agree to
\(O(\exp(-c_3D))\).

Now apply the two Bonferroni bounds of orders \(R-1,R\) over failures
of the \(K\) shifts. The ideal gap is at most
\((\sum_i w_i)^R/R!\ll \exp(-c_4R)\). The transfer error is
\(O((K+1)^R\exp(-c_3D))=O(\exp(-c_5D))\). This proves the uniform
statement, using \(T\log L=o(R)\) for its size relative to \(P\).

Take probabilities below in the original progression modulo \(Mq\).
In particular \(\Pr(E)=(1+o(1))P\). Fix any constant \(\theta<1\).
For \(d\le(2X)^\theta\) with \(q\nmid d\), put \(g=(d,M)\). For any
integer shift \(k\), CRT and the transfer give
\[
 \Pr(E,\ d\mid n-k)
 \ \ll\ P\,{\bf1}_{g\mid k}\,\frac{g}{d}W(d).                 \tag{1}
\]
In fact the extra congruence requires \(g\mid k\), and then costs
\(O(g/d)\) in probability. The resulting progression has at least
\(X^{(1-\theta)/2}\) members for large \(X\). Delete the primes dividing
\(d\) from \(E\), which only relaxes the restrictions. Its step is now
coprime to the inspected primes, so the uniform transfer applies and
gives the claimed bound.

## Averaged divisor bounds

For each fixed \(v>1\), let \(a_v\) be multiplicative with
\(a_v(1)=1\) and \(a_v(p^e)=(e+1)^v-e^v\) for \(e\ge1\).
Then \(\sum_{d\mid m} a_v(d)=\tau(m)^v\). Furthermore, with
\(\theta_v=1-2^{-v-1}\),
\[
 \tau(m)^v\ll_v\sum_{\substack{d\mid m\\d\le m^{\theta_v}}} a_v(d).
                                                               \tag{2}
\]
To see this for \(m>1\), sample \(d\mid m\) proportionally to \(a_v(d)\).
For a prime of exponent \(e\) in \(m\), the mean exponent **lost**
in \(d\) is
\(\sum_{h=1}^{e}(h/(e+1))^v\ge e\,2^{-v}\) by convexity. Thus the mean
of \(\log d\) is at most \((1-2^{-v})\log m\), and Markov's inequality
gives a positive fraction of weight below the indicated cutoff.
For \(m=1\) the inequality is immediate.

For every \(Z\ge2\),
\[
 \sum_{d:\ p\mid d\Rightarrow p\le Z}\frac{a_v(d)W(d)}{d}
 \ll_v (\log Z)^{2^v-1}.                                      \tag{3}
\]
Indeed \(W(p)\le2\), and on the inspected primes
\(W(p)-1\le 2h(p)/p\). The logarithm of the Euler product is bounded
above by \((2^v-1)\sum_{p\le Z}1/p+O_v(1)\), using
\(\sum_{H<p\le B} h(p)/p^2=O(1)\) and the convergent bound for
terms of degree at least two.

For \(\lambda>1\) and \(J\ge1\), we have uniformly in \(g\ge1\)
\[
 g\sum_{k>J,\ g\mid k} k^{-\lambda}\ll_\lambda J^{1-\lambda}.
\]
This follows by summing over \(k=gj\), separately for \(g\le J\) and
\(g>J\). Let \(m_k\) be the part of \(n-k\) on primes at most \(Z\)
other than \(q\). Combining (1), (2) and (3), with \(\theta=\theta_v\),
gives
\[
 \mathbb E\left[{\bf1}_E
 \sum_{J<k<n}\frac{\tau(m_k)^v}{k^\lambda}\right]
 \ll_{v,\lambda} P\,J^{1-\lambda}(\log Z)^{2^v-1}.               \tag{4}
\]
In this summation enlarge the divisor cutoff to \((2X)^{\theta_v}\)
and drop \(k<n\) after inserting \(d\mid n-k\), using nonnegativity.
The displayed sum over multiples of \(g\) cancels the \(g\) in (1).

For \(T<k\le K\), use (4) with \(J=T,\ Z=2K\) and \(\lambda=\eta v>1\)
by choosing \(v\) sufficiently large. The right side is \(o(P)\),
since \(T\) is a positive power of \(L\) and \(\log(2K)=O(\log L)\).
Thus except on a set of probability \(o(P)\) within \(E\) in the original
progression, all these shifts have \(\tau((n-k)_{\le2K})\le k^\eta/2\).
Multiplying by the bound in \(E\) proves property 1 there.

For \(k>K\), take \(J=K,\ Z=2X,\ v=\lambda=s\). The right side is
\(O(PK^{1-s} L^{2^s-1})=o(P)\). Here \(q\mid n-k\) can occur only
for \(k\equiv1\bmod q\), so in this range only for \(k>q\).
Restoring that prime increases \(\tau(m_k)^s\) by at most \(O_s(L^s)\).
By another use of (4) with \(J=q\), the extra contribution is
\(O_s(P L^{s+2^s-1}q^{1-s})=o(P)\). Hence on \(E\), outside a further
exception of probability \(o(P)\) in the progression, every \(k>K\)
with \(k<n\) has \(2\tau(n-k)\le k\). This gives both properties 1
and 2 in the remaining range.

The surviving proportion of the progression is at least
\((1-o(1))P=X^{-o(1)}\). This proves the theorem. \(\square\)

