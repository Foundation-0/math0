# A uniform upper bound for decreasing divisibility conditions

This estimate applies to a common CRT phase, including the induced quotient of a coherent sieve. The implicit constant is absolute. The argument below includes the needed upper sieve.

## Statement

Let \(T\ge 2\) be real, let \(I\) be any interval of length \(T\), and fix a residue system \(b\) compatible at every prime power. An ordinary integer or a profinite integer suffices. Write \(v_p(t-b)\) for the greatest matching depth, possibly infinity. Let \(E\) be any coordinatewise decreasing set of valuation vectors on the primes \(p\le T\). Let \(V_p\) be independent geometric variables with \(\Pr(V_p\ge a)=p^{-a}\) for integers \(a\ge 0\). Then
\[
 \#\{t\in I\cap\mathbb Z:(v_p(t-b))_{p\le T}\in E\}
 \ll T\Pr((V_p)_{p\le T}\in E).
 \tag{1}
\]
The claim remains true for every interval of length at most \(T\), by enlargement. It does not require the modulus of a forbidden divisibility test to be at most \(T\), only its prime factors.

In particular choose increasing moduli \(q\) with one coherent phase \(A\), and representatives \(0\le a_q<q\). On \(m=a_q+qt\), \(t\ge1\), the earlier congruences are all active. Put
\[
 v_{q'}=q'/\gcd(q,q'),\qquad b=(A-a_q)/q.
\]
Here the division is coordinatewise in the profinite integers and is possible since \(A\equiv a_q\pmod q\). An earlier modulus \(q'<q\) hits exactly when \(t\equiv b\pmod{v_{q'}}\). For \(T\ge 2\), let \(d_q(T)\) be the periodic density of the complement of the union of those quotient congruences with all prime factors of \(v_{q'}\) at most \(T\), including \(v_{q'}=1\) if present. Their avoidance is a decreasing condition, with Haar probability \(d_q(T)\) by CRT. Thus the number of first hits in any quotient interval of length at most \(T\) is \(\ll T d_q(T)\). In particular the contribution to the harmonic sum for \(T<t\le 2T\) is \(\ll d_q(T)/q\). Dropping quotient tests containing a prime above \(T\) is essential to this argument. No summability across quotient scales is asserted.

## Elementary estimates

For \(z\ge2\), the factorization of \(\lfloor z\rfloor!\) and \(\lfloor z/p\rfloor\ge z/(2p)\) for \(p\le z\) give
\[
 \sum_{p\le z}\frac{\log p}{p}\le 2\log z.
\]
Consequently
\[
 \log z\le Z(z):=\prod_{p\le z}(1-1/p)^{-1}\ll\log z .
 \tag{2}
\]
Indeed the lower bound follows by retaining the positive integers up to \(z\) in the expanded product. For the upper bound compare to the product at \(s=1+1/\log z\), at most \(\sum n^{-s}\le1+\log z\). The log ratio is bounded by \(2\sum_{p\le z}(p^{-1}-p^{-s})\le4\). A related estimate for \(D_z=\prod_{p\le z}p^{V_p}\) is
\[
 \Pr(D_z\ge T^{1/4})\ll \exp(-\log T/(8\log z)).
 \tag{3}
\]
In fact, for \(u=1/(2\log z)\),
\[
 \log\mathbb E D_z^u
 =\sum_{p\le z}\log\frac{1-p^{-1}}{1-p^{u-1}}
 \le \frac{e^{1/2}u}{1-e^{1/2}/2}\sum_{p\le z}\frac{\log p}{p}\ll1,
\]
and Markov's inequality suffices.

An interval of length \(N\ge z^5\) has \(\ll N/\log z\) integers avoiding one arbitrary prescribed residue modulo each prime \(p<z\). To see this, put \(R=z/2\) and let \(\mathcal D\) be the squarefree integers at most \(R\). Let \(\mu\) denote the Möbius function and \(\varphi\) Euler's totient. Define
\[
 G=\sum_{r\in\mathcal D}1/\varphi(r),\quad
 y_r=\mu(r)/(G\varphi(r)),\quad
 \lambda_d=d\sum_{r\in\mathcal D,\ d\mid r}\mu(r/d)y_r.
\]
Then \(\lambda_1=1\), \(|\lambda_d|\le d\), and Möbius inversion gives \(\sum_{d\in\mathcal D,\ r\mid d}\lambda_d/d=y_r\). Also \(G\gg\log z\). Indeed grouping \(\sum_{n\le R}1/n\) by the product \(r\) of the distinct prime divisors of \(n\) gives at most \(G\) on allowing every exponent \(\ge1\) at each such prime, and \(G\ge1\) covers small \(z\).

Let \(B_d(k)\) indicate that \(k\) satisfies the prescribed residue at every prime dividing \(d\). The square of \(\sum_{d\in\mathcal D}\lambda_d B_d(k)\) majorizes the desired avoidance indicator. Its sum over the interval is
\[
 N\sum_{d,e\in\mathcal D}\frac{\lambda_d\lambda_e}{\operatorname{lcm}(d,e)}
 + O(z^4)
 =N\sum_{r\in\mathcal D}\varphi(r)y_r^2+O(z^4)
 =N/G+O(z^4).
\]
This uses CRT with interval error at most two per pair, then \(\gcd(d,e)=\sum_{r\mid d,\ r\mid e}\varphi(r)\). The claimed sieve bound follows.

## Proof of (1)

We can assume \(T\ge 2^{16}\), since a nonempty decreasing set contains the zero vector and hence has probability at least \(1/Z(T)\). Put \(y=T^{1/16}\). Scan the primes \(p\le y\) in increasing order, keeping the running product of prime powers. As soon as it reaches \(T^{1/4}\), stop, recording on that last prime only the smallest exponent needed to reach the threshold. On earlier primes keep the exact exponents. If there is no crossing, record all the exponents through \(y\). These rules partition integer observations and geometric samples by the same finite family of records. A record gives a product \(d\le T^{5/16}\).

For a crossing at \(p\), an integer producing that record lies in a specified residue modulo \(d\). Upon writing it as \(r+dk\), the exact valuation conditions at each smaller prime \(\ell<p\) exclude one residue modulo \(\ell\) for \(k\). This follows by dividing the matching congruence by \(\ell^{v_\ell(d)}\), leaving an invertible coefficient modulo \(\ell\). For no crossing, the same holds at all primes through \(y\). The sieve above applies with \(z=p\) or \(z=y\) since \(T/d\ge T^{11/16}\ge y^5\). Therefore the number of integer observations per record is \(\ll T/(d\log z)\). This is \(\ll T\) times the geometric probability of that record, which is
\[
 \frac{1}{d}\prod_{\ell<p}(1-1/\ell)
 \quad\text{or}\quad
 \frac{1}{d}\prod_{\ell\le y}(1-1/\ell),
\]
respectively, by (2).

Replace each record by the full vector of exponents of \(d\) on primes through \(T\), setting all unrecorded coordinates to zero and keeping the final exponent at the recorded minimum in the crossing case. These vectors are distinct, because running the scan on each vector recovers its record. Whenever an accepted observation has this record, the resulting vector lies in \(E\) by downward closure. Its geometric probability is \(1/(dZ(T))\). For no crossing, the record probability is at most a constant times this probability by (2) and \(\log T/\log y=16\). Such observations consequently contribute \(\ll T\Pr(E)\).

For crossings, group the records by \(j\ge4\) with
\[
  2^{-j-1}\log T<\log p\le 2^{-j}\log T.
\]
The record probability is at most a constant times \(2^j\) times the probability of its full vector. Each such vector satisfies the increasing condition \(D_{T^{2^{-j}}}\ge T^{1/4}\). Increasing and decreasing events in a product law have intersection probability at most the product of their probabilities. For one coordinate this follows by taking an independent copy and multiplying the two oppositely signed differences of the indicator functions. Induct by conditioning on one coordinate, applying the remaining-coordinate inequality, and then using the one-coordinate inequality for the two monotone conditional expectations. Thus by (3) the contribution of group \(j\), if nonempty, is
\[
 \ll T\, 2^j\Pr(E)\exp(-2^j/8).
\]
Summing proves (1).
