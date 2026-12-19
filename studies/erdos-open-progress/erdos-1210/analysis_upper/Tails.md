# A concentration bound for the extremum in Erdős #1210

This is an unconditional paper argument. It leaves the pointwise question open. It uses Eric Li's self-rough lower bound and relaxed upper threshold, and gives the full dyadic variance estimate proposed in [Li, arXiv:2606.17955v2, (4.3)](https://arxiv.org/pdf/2606.17955v2#page=10). The key for variance is to estimate the second moment on **individual intervals of the form \(T<\log d\le 2T\)** before summing norms. A further argument using higher moments gives a stronger exceptional-set bound.

Let \(N\ge 3\) be integral, \(H=\log N,\ b=e^{-\gamma}\), and let \(\mathbb P\) be uniform on integers \(N<n\le 2N\). Let \(L(n)\) denote the sum of \(1/d\) for \(1\le d<n\) with \(P^-(n-d)>d\), using \(P^-(1)=\infty\). Define \(M(n)\) as the maximum over pairwise-coprime subsets in the question. In the fractional relaxation \(F(n)\), maximize \(\sum_{1\le a<n}x_a/(n-a)\) over \(x_a\in[0,1]\) with \(\sum_{1\le a<n,\ p\mid a} x_a\le 1\) for each prime \(p\). Finally \(U(n)\) is the sum of \(1/(n-1)\) and, for each prime \(p<n\), the largest weight \(1/(n-a)\) among \(a\) of least prime factor \(p\).

**Theorem.** For any \(W\) between \(L\) and \(U\), including \(M\) and \(F\), absolute constants \(C,c>0\) give
\[
 \mathbb P\left(\big|W(n)-b\log H\big|>(2-b)\log u+C\right)
 \ll \exp(-cu),\qquad 2\le u\le H^{2/5}.                     \tag{1}
\]
In particular, for each fixed \(r>0\),
\[
 \sum_{N<n\le 2N}|W(n)-b\log\log N|^r\ll_r N.              \tag{2}
\]
For \(\delta=(1-b)/(2-b)\) one has
\[
 \#\left\{N<n\le 2N: U(n)>\sum_{p<n}\frac1p\right\}
 \ll N\exp(-c'(\log N)^\delta).                              \tag{3}
\]
The uniform estimate obtained here is \(U(n)\le 2\log\log n+O(1)\) for \(n\ge3\), which sharpens the \(2+\varepsilon\) version in [Li, Proposition 5.1](https://arxiv.org/pdf/2606.17955v2#page=24) at the endpoint.

## 1. Deterministic estimates

Use the two nondecreasing thresholds \(z(d)=d\) and \(z(d)=d/(2\log d)\) for integers \(d\ge16\), and set
\[
 I_d=1_{\{n\not\equiv d\bmod p\ \text{for all primes }p\le z(d)\}},
 \qquad V(t)=\prod_{p\le t}(1-1/p),\qquad v_d=V(z(d)).
\]
Write \(B_z(J)=\sum_{d\in J,\ 16\le d<n} I_d/d\). The baseline sandwich is
\[
 B_d([16,n))\le L(n)\le M(n)\le F(n)\le U(n)
 \le B_{d/(2\log d)}([16,n))+O(1).                           \tag{4}
\]
For the lower bound, a common prime divisor of two selected numbers would divide the difference of their distances, which is smaller than the larger distance. Grouping by least prime factor gives \(F\le U\). In \(U\), the terms with \(p\le d/(2\log d)\) contribute at most \(\sum_p1/(p\log p)<\infty\) since each \(p\) occurs once. The omitted initial distances cost \(O(1)\). This uses [Li, (1.5)–(1.7), Lemma 3.3 and Proposition 7.1](https://arxiv.org/pdf/2606.17955v2#page=2).

By [Mertens' theorems, Vaughan, Theorems 19–20](https://personal.science.psu.edu/rcv4/571s25/Class571-01.pdf#page=108), \(V(t)=b/\log t+O(1/\log^2 t)\), and \(\sum_{p\le t}1/p=\log\log t+O(1)\). Thus for \(16\le X<Y\),
\[
 \sum_{X<d\le Y}\frac{v_d}{d}
 = b\log\frac{\log Y}{\log X}+O(1),                         \tag{5}
\]
as the pointwise error is \(O(\log\log d/(d\log^2d))\).

For both thresholds, uniformly in \(n\),
\[
 B_z((X,Y])\le 2\log\frac{\log Y}{\log X}+O(1).             \tag{6}
\]
Here are details to retain the exact coefficient. In counting admissible \(d\le x\) ignore the first \(x^{2/3}\) distances. For large \(x\) the remaining ones avoid the class \(n\bmod p\) for all primes up to \(Q=\lfloor\sqrt{x}/(\log x)^3\rfloor\). Put
\[
 J=\sum_{k\le Q}\frac{\mu(k)^2}{\varphi(k)},\quad
 y_k=\frac{\mu(k)}{J\varphi(k)},\quad
 \lambda_r=r\sum_{k\le Q,\ r\mid k}\mu(k/r)y_k .
\]
Then \(\lambda_1=1\), \(\sum_{r\le Q,\ k\mid r}\lambda_r/r=y_k\) by inversion, and \(|\lambda_r|\le r/\varphi(r)\le\tau(r)\) on squarefree \(r\), vanishing otherwise. Indeed one bounds the remaining sum over \(k/r\) by \(J\). Also \(J\ge\sum_{m\le Q}1/m\ge\log(Q+1)\) by grouping integers by radical, since all integers of a fixed squarefree radical \(k\) have reciprocal sum \(1/\varphi(k)\). Majorize the survivors by the Selberg square \((\sum_{r\le Q,\ r\mid n-d}\lambda_r)^2\), summed over all \(1\le d\le x\), including any \(d\ge n\) harmlessly. Its main term is
\[
 x\sum_{r,s\le Q}\frac{\lambda_r\lambda_s}{[r,s]}
 =x\sum_{k\le Q}\varphi(k)y_k^2=x/J
\]
because \((r,s)=\sum_{k\mid r,\ k\mid s}\varphi(k)\). The counting error is at most \((\sum_{r\le Q}\tau(r))^2\ll Q^2\log^2(2Q)\). This gives \(2x/\log x+O(x\log\log x/\log^2 x)\) as an upper bound, proving (6) by partial summation. In particular (4) gives the asserted uniform coefficient \(2\).

## 2. Sieve input with explicit decay

Let an interval of \(X\) consecutive integers be sifted by at most two classes per prime up to \(Z\), and let \(g_p=\nu_p/p\), where \(\nu_p\) counts those classes. Write \(s=\log X/\log Z\). For \(Z\ge2,\ s\ge s_0\) with \(s_0\) an absolute constant, the proportion surviving is
\[
 \prod_{p\le Z}(1-g_p)\left(1+O(e^{-c s\log s})\right)+O(X^{-1/3}). \tag{7}
\]
This is the classical Brun fundamental lemma, in the form needed here. Compare [Ford, §3.2, Theorem 3.6](https://ford126.web.illinois.edu/sieve2023.pdf#page=38) and [Li, Lemmas 4.3–4.5, (4.13)–(4.22)](https://arxiv.org/pdf/2606.17955v2#page=13). We give the proof to specify the extra \(\log s\) in the exponential.

If a prime has all classes forbidden the statement is immediate. Otherwise partition the primes into groups \(Z^{2^{-j-1}}<p\le Z^{2^{-j}}\) for \(j\ge0\), ignoring empty groups. Each group has \(\sum g_p=O(1)\) and \(\prod (1-g_p)\gg1\), by Mertens and \(g_p\le2/3\). Use the even Bonferroni polynomial \(A_j\) in the hit indicators, through order \(k_j=2\lfloor s/16\rfloor+2j\), and let \(D_j\) be the unsigned elementary symmetric polynomial of degree \(k_j+1\). For the group survival indicator \(S_j\), \(0\le S_j\le A_j\) and \(0\le A_j-S_j\le D_j\). Therefore
\[
 \prod_j A_j-\sum_j D_j\prod_{i\ne j}A_i
 \le\prod_j S_j\le\prod_j A_j.
\]
Under independent uniform residues at each prime, \(\mathbb E D_j\le C_0^{k_j+1}/(k_j+1)!\). The sum of these bounds is \(O(e^{-c s\log s})\). By independence between groups and the lower bound for each group survival probability, the two expectations thus differ from the product density by relative \(O(e^{-c s\log s})\).

Each monomial in either polynomial corresponds to one squarefree modulus \(q\) with
\[
 \log q/\log Z\le1+\sum_{j\ge0} k_j2^{-j}\le5+s/4\le s/2 .
\]
Its coefficient has absolute value at most one, since the correction terms have exactly one group beyond the truncation. By the Chinese remainder theorem the error in replacing its independent probability by the true interval frequency is at most \(2^{\omega(q)}/X\). Summing over \(q\le\sqrt X\) costs \(O(X^{-1/2}\log(2X))\) by the divisor bound on average. This proves (7).

## 3. Variance by blocks

Suppose \(T\) is sufficiently large, \(T<R\le2T\), \(2T\le H/s_0\), and \(J=(e^T,e^R]\). Write \(m=\sum_{d\in J}v_d/d=O(1)\). For \(d<f\) in \(J\), the independent product density for \(I_d I_f\) is \(v_dv_f C_{z(d)}(f-d)\), where
\[
 C_y(h)=\prod_{p\le y}
 \left(1-\frac1{(p-1)^2}+\frac{p}{(p-1)^2}1_{p\mid h}\right).
\]
Indeed one excludes one or two classes according to whether the prime divides \(f-d\), and only one above \(z(d)\). The factor at \(2\) handles the incompatible case. In the divisor expansion \(C_y(h)=\sum_q a_q1_{q\mid h}\) all \(a_q\ge0\) and \(\sum a_q/q=1\), by the local factors. Consequently
\[
 \sum_{h=1}^K C_y(h)=\sum_q a_q\lfloor K/q\rfloor\le K.
\]
This keeps the sign in [Li, Lemma 4.6, (4.23)–(4.25)](https://arxiv.org/pdf/2606.17955v2#page=16). Since \(v_f/f\) is nonincreasing, partial summation for each fixed \(d\) shows that the off-diagonal main term in \(\mathbb E B_z(J)^2\) is at most \(m^2\).

Apply (7) to each pair and each singleton with \(X=N,\ Z=e^{2T}\). Write \(\eta=\exp(-c(H/T)\log(H/T))\) with \(c>0\) decreased as needed. All product densities are nonnegative. Thus
\[
 |\mathbb E B_z(J)-m|\ll \eta m+TN^{-1/3},\quad
 \mathbb E B_z(J)^2\le m^2+O(\eta m^2+T^2N^{-1/3}+e^{-T}),
\]
using \(\sum_{d>e^T}1/d^2\ll e^{-T}\) on the diagonal. On centering and taking square roots we obtain
\[
 \|B_z(J)-m\|_2\ll e^{-cT}+\exp(-c(H/T)\log(H/T)).         \tag{8}
\]
The polynomial remainder is absorbed by the first term.

**Short proof of full variance.** Sum (8) by the triangle inequality for successive \(T=T_0,2T_0,4T_0,\ldots\) up to \(H/(2s_0)\). Both bounds are summable with an absolute total, the second in reverse order. The omitted initial distances and the tail past \(N^{1/(2s_0)}\) cost \(O(1)\) by (6). Equations (4) and (5) prove (2) for \(r=2\), including Li's (4.3). In particular no pair asymptotic at a fixed positive power of \(N\) is needed. This argument ends here if only variance is desired.

## 4. High moments for smaller distances

For (1) assume \(u\) exceeds a sufficiently large absolute constant and \(u\le H^{2/5}\). Put \(y=u^8,\ A=K\log u\) for a large absolute constant \(K\), and let \(J_1=(e^A,e^u]\). Choose \(K\) so \(A/\log y\ge 2s_0\) and \(z(d)\ge y\) on this interval. Set \(m_1=\sum_{d\in J_1}v_d/d\). We prove
\[
 \mathbb P\big(|B_z(J_1)-m_1|>C_1\big)\ll e^{-cu}.          \tag{9}
\]

First replace \(n\bmod p\) for \(p\le e^u\) by independent uniform classes, and denote the resulting sum by \(B^*\). Condition on all classes for primes \(p\le y\). If \(S_d\) indicates survival at these small primes, the conditional mean is
\(\sum_{d\in J_1}S_d v_d/(dV(y))\). This differs from \(m_1\) by \(O(1)\) uniformly in the conditioning. Indeed, for \(T\ge A\) and \(e^T\le x\le e^{2T}\), (7) applied to integers \(d\le x\) gives
\[
 \left|\sum_{d\le x}(S_d-V(y))\right|
 \ll x V(y)e^{-cT/\log y}+x^{2/3}.
\]
By partial summation against the decreasing weights \(v_d/(dV(y))\ll \log y/(Td)\) on \(T<\log d\le 2T\), this contributes \(O(e^{-cT/\log y}+e^{-c'T})\) per block. For the second term one may use \(x^{2/3}\le xe^{-T/3}\) and absorb \(\log y\) by decreasing \(c'\). Summing over doubling \(T\) starting at \(A\), shortening the final block if needed, proves the assertion.

Changing the class for a single \(p>y\) affects at most two progressions with \(p\le z(d)\le d\). The change in \(B^*\) is therefore \(O((1+u)/p)\) by the harmonic sum along each progression starting at \(d\ge p\). The sum of squared changes is \(O(u^2/y)\). [McDiarmid's bounded differences inequality](https://arxiv.org/abs/1212.5796) gives a conditional tail \(2\exp(-c t^2 y/u^2)\) at distance \(t\) from the conditional mean. Integrating \(k t^{k-1}\) times this bound for \(k=2\lceil u\rceil\) gives a conditional \(L^k\) norm about that mean of \(O(u\sqrt{k/y})\), using \((k/2)!\le(k/2)^{k/2}\). Hence \(\|B^*-m_1\|_k=O(1)\).

We now transfer this even moment to actual integers \(n\). A joint event on at most \(k\) distances forbids \(\nu_p\le k\) classes for each prime \(p\le e^u\). The events may involve repeated distances. In independent residues the sum of hit probabilities is
\(\lambda=\sum_p\nu_p/p\ll k\log u\).
Sandwich the no-hit event by consecutive odd and even Bonferroni truncations ending at an even order \(R_0\) just above \(C_2 u\log u\). Their probability gap in the independent model is at most
\[
 \lambda^{R_0}/R_0!\le (e\lambda/R_0)^{R_0}\le e^{-30u\log u}
\]
for \(C_2\) large enough. Each monomial has interval frequency error at most \(k^{R_0}/N\) by the Chinese remainder theorem, and there are at most \((R_0+1)e^{uR_0}\) monomials. This total error is at most \(N^{-1/2}\) for large \(N\), since \(u^2\log u=o(H)\) uniformly in our range. Thus each joint moment differs by at most \(e^{-30u\log u}+O(N^{-1/2})\). Expanding the centered \(k\)-th moment costs an absolute coefficient sum at most \((m_1+\sum_{d\in J_1}1/d)^k\le(3u)^k\), so the two centered moments differ by \(O(1)\). Markov's inequality at twice an absolute bound for \(\|B_z(J_1)-m_1\|_k\) proves (9).

## 5. Assembly

Set \(B=H\log u/u\) and \(J_2=(e^u,e^B]\). This interval is nonempty, and \(2B\le H/s_0\) for \(u\) sufficiently large. Sum (8) over doubling \(T\) from \(u\) until \(B\). The total \(L^2\) norm of the centered sum is \(O(e^{-cu})\), since at the upper end \((H/B)\log(H/B)\gg u\) and the arguments grow at least geometrically going backwards. By Chebyshev, (9) and (5), except with probability \(O(e^{-cu})\) we have simultaneously for both thresholds
\[
 B_z(J_1\cup J_2)=b\log(B/A)+O(1)
 =b\log H-b\log u+O(1).
\]
The remaining distances on the upper side of (4) have weight at most
\[
 2\log A+2\log\frac{\log(2N)}B+O(1)=2\log u+O(1)
\]
by (6). On the lower side they are nonnegative. This proves (1) since \(b<2-b\), increasing constants for bounded \(u\).

Integrating the tail in (1) gives (2), since beyond the stated range the uniform bound in §1 limits deviations to \(O(\log H)\) and the probability there is \(O(\exp(-c H^{2/5}))\). To get (3) take \(u=c_0 H^\delta\) with \(c_0>0\) sufficiently small to absorb the constant in (1) and the Mertens error. Here \(\delta<2/5\) since \(b>1/3\). This exceptional-set estimate permits infinitely many exceptions.

## Scope of the literature check

Searches on 2026-12-18 for the paper title, problem number, variance and exceptional sets found [Li's paper](https://arxiv.org/abs/2606.17955), its [Lean package](https://github.com/ericlisg/erdos1210partial-lean), the [working report](https://www.erdosproblemaday.com/report/1210), and further [finite computations through 1794](https://github.com/arhancanli/quantavane-erdos-results). I found no later proof of (4.3) or (1) in those searches. This is a limited search result and makes no priority claim. The proof above is independent of trusting another Lean development. The companion modules [Factors.lean](../lean/Factors.lean) and [Covariance.lean](../lean/Covariance.lean) formalize the finite product expansion, signed off-diagonal inequality and centered second-moment implication with explicit discrepancy inputs. The asymptotic estimates and probabilistic argument remain paper proofs.
