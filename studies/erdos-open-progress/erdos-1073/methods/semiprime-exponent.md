# Exact transfer of the critical exponent to semiprimes

Let \(U\) be the counted set. Let \(B\) be its members with \(\Omega=2\), including squares, and write \(B(x)=\#(B\cap[1,x))\). For **every** \(\sigma>0\) we have

\[
 \sum_{u\in U}u^{-\sigma}<\infty
 \quad\Longleftrightarrow\quad
 M=\sum_{b\in B} b^{-\sigma}<\infty.
\]

The reverse implication in this display needs proof. Every composite divisor of an element of \(U\) belongs to \(U\), since the same factorial works. For primes \(p,q\) define a symmetric array \(a_{pq}=\mathbf1_{pq\in B}(pq)^{-\sigma/2}\). Then \(\sum_{p,q}a_{pq}^2\le 2M\). For \(pqr\in U\), each of its three pairs belongs to \(B\), including any repeated pair. Thus

\[
 \sum_{\substack{u\in U\\\Omega(u)=3}}u^{-\sigma}
 \le\sum_{p,q,r}a_{pq}a_{qr}a_{rp}
 \le (2M)^{3/2}.
\]

For the last inequality truncate to finite prime sets. Cauchy–Schwarz in \(r\) bounds \(\sum_r a_{qr}a_{rp}\) by \(d_qd_p\), with \(d_p^2=\sum_r a_{pr}^2\). Cauchy–Schwarz in \((p,q)\) then gives the claimed estimate. Pass to the limit by nonnegativity.

Group the prime factors of each \(u\) into pairs, saving a single triple if the length is odd. Each pair lies in \(B\), and any saved triple belongs to \(U\). Summing over multisets of pairs, which can only overcount, yields

\[
 \sum_{u\in U}u^{-\sigma}
 \le \bigl(1+(2M)^{3/2}\bigr)
      \prod_{b\in B}(1-b^{-\sigma})^{-1}
 \le \bigl(1+(2M)^{3/2}\bigr)
      \exp\left(\frac{M}{1-4^{-\sigma}}\right).
\]

Inclusion \(B\subseteq U\) gives the other implication. In particular

\[
 \limsup_{x\to\infty}\frac{\log A(x)}{\log x}
 =
 \limsup_{x\to\infty}\frac{\log B(x)}{\log x}.
\]

For either counting function the limsup is the infimum of positive \(\sigma\) giving convergence. A finite mass bounds the count by a constant times \(x^\sigma\), and a strictly larger exponent than the limsup gives convergence by summing over dyadic blocks. This reduces any proposed exponent strictly below one to the exact same task on semiprimes, allowing an arbitrarily small loss in upper estimates. It neither bounds \(B(x)\) nor eliminates the square-lift condition.
