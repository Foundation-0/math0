# The fixed-cofactor reciprocal series

For every fixed positive even integer \(A\),
\[
 \sum_{\substack{r\ {\rm prime}\\Ar+1\ {\rm prime}}}\frac1r<\infty.
\]
For odd \(A\) there is at most the exceptional \(r=2\). This addresses both the original-modulus convention \(A=d\) and the half-modulus convention \(A=2d\). Here is a proof including the sieve estimate. Its implicit constants are not used as numerical inputs to bound.py.

For \(X\) large take \(z=X^{1/10}\). Let \(\mathcal D\) consist of squarefree integers \(d\le z\) coprime to \(2A\). For \(f(n)=n(An+1)\) each prime outside \(2A\) has two distinct roots. Hence for squarefree \(u\) coprime to \(2A\), the count of \(n\le X\) with \(u\mid f(n)\) is \(Xg(u)+O(2^{\omega(u)})\), where \(g(u)=2^{\omega(u)}/u\).

If both primes exceed \(z\), then \((\sum_{d\in\mathcal D,\,d\mid f(n)}\lambda_d)^2=1\) whenever \(\lambda_1=1\). Sum the square over all \(n\). Its main term divided by \(X\) is
\[
 \sum_{d,e}\lambda_d\lambda_e g([d,e])=
 \sum_{k\in\mathcal D}\frac1{h(k)}
 \left(\sum_{k\mid d}\lambda_dg(d)\right)^2,
 \qquad h(k)=\prod_{p\mid k}\frac{2}{p-2}.
\]
Indeed \(\sum_{k\mid(d,e)}1/h(k)=1/g((d,e))\). Choose the inner sums equal to \(\mu(k)h(k)/G\), \(G=\sum_{k\in\mathcal D}h(k)\). Divisor inversion on this divisor-closed set gives \(\lambda_1=1\), \(|\lambda_d|\le1/g(d)\le z\), and the main term becomes \(X/G\). The absolute error is \(O(z^6)\) since \([d,e]\le z^2\), with at most \(z^2\) pairs.

For completeness \(G\gg_A(\log z)^2\). Since \(h(k)\ge2^{\omega(k)}/k\), count ordered pairs \(u,v\le\sqrt z\) with \(uv\) squarefree and coprime to \(2A\), weighted by \(1/(uv)\). First restrict both integers to be coprime to \(M=2A\prod_{p\le10}p\). Their individual harmonic sum \(H\gg_A\log z\) already follows by taking the class 1 modulo \(M\). Under independent weights \(1/(Hu)\), the probability of divisibility by \(p^j\) outside \(M\) is at most \(p^{-j}\), by rescaling. The probability of a square in \(uv\) is at most \(3\sum_{n>10}n^{-2}\le3/10\). The remaining pairs contribute at least \(7H^2/10\) and each \(k\) has at most \(2^{\omega(k)}\) such representations.

Including the at most \(z\) exceptional small inputs now gives \(O_A(X/(\log X)^2)\) prime pairs. Summing over dyadic blocks bounds the reciprocal series by a constant times \(\sum_{j\ge1}j^{-2}\), apart from a finite initial segment.

In contrast, the unrestricted sum over admissible half-moduli diverges since it is \(\sum_{p\ge5}2/(p-1)\) over primes. The fixed-\(A\) calculation gives no small total when the available cofactors grow with \(r\). The numerical proof uses exact successor sieving, a small-prime residue filter and the moment bound in [the calculation](README.md).

