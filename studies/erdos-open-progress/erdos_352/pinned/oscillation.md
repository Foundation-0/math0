# Oscillation in the shear projection estimate

This is a standalone estimate for the shifted term in the method of HumanFIA's [Lean development](https://github.com/humanfia/math/tree/c037b16badc8e16c837b85910d387ff23b7449fc/erdos/erdos_352-lean4.35.0-rc3), especially [HorizontalOscillation.lean](https://github.com/humanfia/math/blob/c037b16badc8e16c837b85910d387ff23b7449fc/erdos/erdos_352-lean4.35.0-rc3/Erdos352/Analysis/Fourier/HorizontalOscillation.lean). The proof below uses one-dimensional convolution for the squared norm and tracks an explicit constant.

Use Lebesgue measure throughout, \(e(s)=\exp(2\pi i s)\), and Fourier transforms with the negative sign. Take \(0<M\le N\). Suppose \(F,G\in L^2(\mathbb R^2)\) have Fourier supports satisfying

\[
\begin{aligned}
 (a,\xi)\in\operatorname{supp}\widehat F
 &\implies N/4\le|\xi|\le4N,\quad u=a/\xi\in[-1/4,5/4],\\
 (b,\eta)\in\operatorname{supp}\widehat G
 &\implies M/4\le|\eta|\le4M,\quad v=b/\eta\in[j-1/4,j+5/4],\quad j\in\{2,3\}.
\end{aligned}
\]

The bounds also apply to the union of these right windows. Put \(d=v-u\in[1/2,5]\). For \(-8\le p\le1\), define
\[
 T_p(F,G)(z)=\int \widehat F(a,\xi)\widehat G(b,\eta)
 d^p e\left(z\cdot(a+b,\xi+\eta)-(\xi+\eta)/d\right)
 \,da\,d\xi\,db\,d\eta .
\]
The integral converges absolutely since the spectra have finite measure support and \(d^p\le 2^8\). Multipliers are set to zero off the stated windows. Then
\[
 \boxed{\|T_p(F,G)\|_2\le 2^{19} M^{5/6}\|F\|_2\|G\|_2.}
\]

## Horizontal oscillation

Let \(r\ne0\), \(\lambda\in\mathbb R\), \(D=|\lambda(1+r)r|>0\) and \(A(d)=d^p\mathbf1_{[1/2,5]}(d)\), extended by zero. For \(f,g\in L^2(\mathbb R)\) supported in the respective slope windows, consider
\[
 H(x)=\int f(x-rv)g(v)A((1+r)v-x)
 e\left(-\frac{\lambda}{(1+r)v-x}\right)\,dv.
\]
The integrand vanishes off the support of \(A\). By Cauchy–Schwarz this is bounded for fixed \(r\), with compact support in \(x\). Square its norm and use variables \(h=v'-v\), \(u=x-rv\). The Jacobian has modulus one. We obtain
\[
 \|H\|_2^2=\int dh\iint f(u)\overline{f(u-rh)}g(v)\overline{g(v+h)} k_h(v-u)\,du\,dv,
\]
where, with \(c=(1+r)h\),
\[
 k_h(d)=A(d)A(d+c)e\left(\lambda\big[(d+c)^{-1}-d^{-1}\big]\right).
\]
Fubini applies since \(h\) stays in a bounded interval and for each \(h\) the absolute double integral is at most \(2^{16}\|f\|_2^2\|g\|_2^2\) by Cauchy–Schwarz. For \(\rho=D^{-1/3}\), the range \(|h|\le\rho\) contributes at most \(2^{17}\rho\|f\|_2^2\|g\|_2^2\).

For \(|h|>\rho\), the Fourier phase of \(k_h\) at any frequency has second derivative of constant sign and modulus
\[
 2|\lambda|\big|(d+c)^{-3}-d^{-3}\big|
 \ge 6|\lambda c|/5^4\ge 2^{-8}|\lambda c|
\]
on the intersection of the two support intervals, by the mean value theorem. If a real phase \(P\) has second derivative of constant sign with \(|P''|\ge L>0\), then on each subinterval
\(\big|\int e(P)\big|\le4 L^{-1/2}\).
Indeed \(|P'|\le\sqrt L\) takes length at most \(2/\sqrt L\), and integration by parts on each of the two remaining intervals costs at most \(1/(\pi\sqrt L)\) since \(1/P'\) is monotone of fixed sign. The nonnegative amplitude \(d^p(d+c)^p\) is monotone on the common support and bounded by \(2^{16}\). Integrating its superlevel intervals yields
\[
 \|\widehat k_h\|_\infty\le 2^{22}|\lambda(1+r)h|^{-1/2}.
\]
Plancherel on the convolution in \(v-u\), then Cauchy–Schwarz in \(h\), bounds the large-\(h\) part by
\[
 2^{22}|\lambda(1+r)\rho|^{-1/2}
 \left(\int\|f(\cdot)\overline{f(\cdot-rh)}\|_2^2\,dh\right)^{1/2}
 \left(\int\|g(\cdot)\overline{g(\cdot+h)}\|_2^2\,dh\right)^{1/2}
 =2^{22}\rho\|f\|_2^2\|g\|_2^2.
\]
The two squared integrals are \(|r|^{-1}\|f\|_2^4\) and \(\|g\|_2^4\) by Tonelli, so their integrands are finite almost everywhere. This proves
\[
 \|H\|_2\le 2^{12}D^{-1/6}\|f\|_2\|g\|_2.
\]

## Vertical summation

Change variables to output frequencies \((q,\lambda)=(a+b,\xi+\eta)\) and \((b,\eta)\) with absolute Jacobian one. For almost every pair of vertical frequencies \(\xi,\eta\) on their supports set
\[
 r=\eta/\xi,\quad f(u)=\widehat F(\xi u,\xi),\quad g(v)=\widehat G(\eta v,\eta).
\]
The inner integral in \(b\) equals \(|\eta|H(q/\xi)\) by substitution. Its \(L^2(dq)\) norm for \(\lambda\ne0\) is at most
\[
 2^{12}|\eta|^{1/2}D^{-1/6}U(\xi)V(\eta)
 \le 2^{14}M^{1/3}|\lambda/N|^{-1/3}U(\xi)V(\eta),
\]
where \(U(\xi)=\|\widehat F(\cdot,\xi)\|_2\), \(V(\eta)=\|\widehat G(\cdot,\eta)\|_2\) and
\(D=|\lambda|^2|\eta|/|\xi|^2\ge 2^{-6}M|\lambda/N|^2\).
By Minkowski the output spectrum has \(L^2(dq)\) norm bounded for almost every \(\lambda\) by \(2^{14}M^{1/3}|\lambda/N|^{-1/3}(U*V)(\lambda)\). It is an \(L^1\) spectrum by the initial absolute convergence.

If \(N\ge32M\), then on its support \(|\lambda|\ge N/8\), so the weight is at most two. Young's inequality gives \(\|U*V\|_2\le (8M)^{1/2}\|U\|_2\|V\|_2\). Otherwise use \(\|U*V\|_\infty\le\|U\|_2\|V\|_2\) and
\[
 \int_{-8N}^{8N}|\lambda/N|^{-2/3}\,d\lambda=12N<384M.
\]
In both cases the weighted convolution has \(L^2\) norm at most \(2^5M^{1/2}\|U\|_2\|V\|_2\). The omitted line \(\lambda=0\) has two-dimensional measure zero. Plancherel now gives the boxed inequality.
