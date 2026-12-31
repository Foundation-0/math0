# From the certificates to zero-free inequalities

All logarithms are natural. Write \(a=a_0\), \(b=a_1\), \(S=\sum_{k=1}^d a_k\), \(A=a+S\), \(D=(\sqrt b-\sqrt a)^2\) and \(J=a+\sum_{k=1}^d k a_k\). Each row in [the comparison file](results/comparisons.json) is tied to a polynomial in [the directional search](results/directions.json) or [the Landau search](results/landau.json). The analytic arguments below use published explicit formulae. The machine checks cover their stated algebraic and numerical inputs.

## Pole subtraction

At \(s_k=1+\delta+ikt\), write \(F_k\) for the real part of a negative logarithmic derivative or a Stechkin difference. If \(\rho=\beta+it\) is a zero, set \(\eta=1-\beta\). Isolating one zero at \(k=1\) and the unshifted simple pole leads to
\[
 0\le\sum a_kF_k\le \frac a\delta-\frac b{\delta+\eta}+E .
\]
The first inequality follows from the nonnegative polynomial on the prime powers in each application. The exact algebra is
\[
 \frac D\lambda-\left(\frac b{\delta+\lambda}-\frac a\delta\right)
 =\frac{((\sqrt b-\sqrt a)\delta-\sqrt a\,\lambda)^2}
 {\lambda\delta(\delta+\lambda)} .
\]
Given \(H>E/D\), take \(\lambda=1/H,\ \delta=\lambda\sqrt a/(\sqrt b-\sqrt a)\). A zero with \(\eta\le\lambda\) is impossible. This choice avoids division by \(\eta\) even at a putative zero on the line. The rows below satisfy \(16b>25a\) and \(H\ge100\), so \(0<\delta<0.04\).

For the gamma estimates let \(\Psi=\Gamma'/\Gamma\). In the right half-plane
\[
 |\Psi(z)-\log z|\le1/\Re z.
\]
Indeed, in Euler's limit \(\log M-\sum_{j=0}^{M-1}(z+j)^{-1}\) replace the sum by the integral on \([0,M]\). The error is bounded by the integral of \(|z+u|^{-2}\), at most \(1/\Re z\). In particular \(\Re\Psi(z)=\Re\Psi(z+1)-\Re(1/z)\le\log|z+1|+1\).

## Riemann zeta function

Use [Mossinghoff, Trudgian and Yang, Sections 7 and 8](https://arxiv.org/pdf/2212.06867#page=19), with \(B=89/20,\ r=b/a,\ s=S/a\). Their (8.1) has the unique root \(\theta\in(0,\pi/2)\) of
\[
 \sin^3\theta-r(\sin\theta-\theta\cos\theta)=0.
\]
The derivative is \(\sin x(3\sin x\cos x-rx)\). Since \(\sin(2x)/(2x)\) decreases from 1 to 0, the function first increases then decreases and ends at \(1-r<0\). The verifier brackets the root by consecutive multiples of \(10^{-15}\), using the alternating sine and cosine sums through indices 17 and 18, starting at index zero. The terms in the tails decrease on this interval. Equation (8.2) gives
\[
 R_2^3=(3B/4)^2s^2(1+s)/\cos^6\theta .
\]
The two comparisons after cubing are strict. For the degree 60 row named “kv” they give \(48.158307610<R_2<48.158307611\).

The asymptotic implication uses the strict margin in (7.1). In their notation the limiting denominator is \((s+1)/(3E)+s\sqrt E/2\), minimized by \(E=(4(1+1/s)/3)^{2/3}\). The corresponding threshold for \(M_1\) is \(B^{2/3}/R_2\). Choose \(M_1=B^{2/3}/48.158308\), strictly smaller. The vanishing error terms in Section 7 for a fixed admissible polynomial are absorbed for sufficiently large starting height. Thus, applying the published asymptotic method, there are no zeros with
\[
 \sigma\ge 1-\frac1{48.158308\,(\log |t|)^{2/3}(\log\log |t|)^{1/3}}
\]
for sufficiently large \(|t|\). No starting height is evaluated here. This comparison leaves the full-height problem and the classical \(1/\log |t|\) calculation separate.

## Dedekind zeta functions

Let \(n=[K:\mathbb Q]\ge2\), \(\Delta=|\operatorname{disc} K|\), \(T=|t|>1\), \(\xi=1/\sqrt5\), and \(\kappa=(1-\xi)/2\). Use the difference at \(\sigma=1+\delta\) and \(\sigma_1=(1+\sqrt{1+4\sigma^2})/2\) with multiplier \(\xi\). Positivity holds because \(y^{-\sigma}-\xi y^{-\sigma_1}>0\) for \(y>1\). The explicit formula and Stechkin zero-pair bound are [Das, Gaba, Lee, Savalia and Wong, (2.2) and (3.1)](https://arxiv.org/pdf/2506.19319#page=5). The latter applies here with \(\varepsilon=0.15\) and \(\beta>0.85\). After retaining \( -b/(\sigma-\beta)\), all other zero contributions can be dropped. These ingredients use no minimal discriminant table.

For \(k=0\) the two positive pole terms are bounded by \(1/\delta+1\), and for \(k\ge1\) by 2. Subtracted pole terms have favorable sign. For each of the \(n\) real gamma factors in (2.1) put \(z=(s_k+j)/2,\ j=0,1\) and let \(z'\) replace \(\sigma\) by \(\sigma_1\). As \(|z'|\ge|z|\), the gamma contribution per factor is at most
\[
 \tfrac12\Re(\Psi(z)-\xi\Psi(z'))-\kappa\log\pi
 \le 1+\xi+\kappa\log(|z|/\pi)
 \le \kappa\,{\bf1}_{k>0}\log T+(40+k)/18 .
\]
The last step uses \(|z|\le(k+3)T^{{\bf1}_{k>0}}/2,\ \log u\le u,\ \pi>3,\ \kappa<1/3\). Consequently
\[
 E\le\kappa A\log\Delta+\kappa S n\log T+
 \frac n{18}\sum_{k=0}^d(40+k)a_k+2A.
\]
For each row below \(\zeta_K\) is zero-free at \(\sigma\ge1-1/H\) where \(H=C_1\log\Delta+C_2 n\log T+102n+89\). The four coefficients round strictly upwards after division by \(D\).

| Objective | Degree | \(C_1\) | \(C_2\) |
|---|---:|---:|---:|
| Discriminant | 60 | 12.205876377 | 9.579842475 |
| Joint comparison | 60 | 12.211082857 | 9.541694995 |
| Height | 156 | 12.262763139 | 9.532289106 |

The joint row has both leading coefficients smaller than the degree 46 row in Theorem 1.1 of the cited paper. The additive terms here are larger. For instance, to dominate their \(n\ge3\) denominator it suffices that
\[
 0.000157143\log\Delta+0.000075005\,n\log T
 >113.59548 n+84.42197.
\]
This comparison is a statement about the denominators as printed. The proof above supplies its own bounds for the lower order terms.

## Primitive Dirichlet characters

Let \(\chi\) be primitive nonprincipal of order \(h\), conductor \(q\), and \(T=|t|\ge1\). Take \(\zeta\) at \(k=0\) and \(L(s_k,\chi^k)\) for \(k\ge1\). Off \(q\) the prime-power contribution uses \(P(\arg\chi(m)-t\log m)\), and on \(q\) only \(a\) remains. Replace powers by their primitive inducing characters for the explicit formula. Each \(k\ge2\) costs at most \(B(q)=\sum_{p\mid q}\log p/(p-1)\) by summing the missing Euler factors absolutely. There is no such cost for \(k=1\). See [Khale, Section 2.1](https://arxiv.org/pdf/2210.06457#page=2) for the completed functions and induction formula.

For clarity, the primitive explicit formula takes the real part of the conductor term \(\frac12\log q_k\), the gamma term \((\Psi((s_k+j)/2)-\log\pi)/2\), the two pole terms for a principal character and \(-\sum_\rho 1/(s_k-\rho)\). The real constant in the Hadamard expansion cancels by symmetry about the critical line. This also follows by evaluating the completed logarithmic derivative on the line at a nonzero regular point and pairing \(\rho\) with \(1-\bar\rho\). The zero terms have nonpositive real part for \(\sigma>1\). Use \(q_k=1\) for \(h\mid k\) and \(q_k\le q\) otherwise. The shifted digamma bound above gives a gamma upper bound \(({\bf1}_{k>0}\log T+\max(1,k))/2\), since \(|s_k+j+2|\le 5+kT\), \(2\pi>6\) and \(\log k\le k-1\). Pole estimates are as in the previous section, with no differencing. Thus
\[
 E\le\tfrac12(S-S_h)\log q+\tfrac12 S\log T+(S-b)B(q)+2A+J/2,\qquad
 S_h=\sum_{1\le k\le d,\ h\mid k}a_k.
\]
For \(H=c_q\log q+c_t\log T+c_e B(q)+c_0\) the following rows exclude zeros with \(\beta\ge1-1/H\).

| \(h\) | \(c_q\) | \(c_t\) | \(c_e\) | \(c_0\) |
|---:|---:|---:|---:|---:|
| 2 | 11.047265102 | 17.258742827 | 18 | 125 |
| 3 | 14.726749100 | 17.261178109 | 18 | 125 |
| 4 | 16.567731349 | 17.259907351 | 18 | 125 |
| 6 | 17.242565503 | 17.244243464 | 18 | 124 |

These are conservative explicit estimates. The degree 40 search minimized the sum of the first two coefficients before rounding, keeping the two remaining terms separate. For other orders the displayed general formula still applies to any certified input with a suitable shift. No improvement of the published uniform Dirichlet regions follows.

### Two real zeros of the same real character

At \(t=0\) the even and odd masses \(e,o\) satisfy \(e-o=P(\pi)\ge0\). Thus \(o/e\le1\) is a sharp **OBSTRUCTION** to improving the pole balance. The degree two certificate \(|1+2z+z^2|^2\) attains equality. On primes dividing \(q\), replace all even powers by \(\zeta\), adding nonnegative terms at this real argument. The sum now equals \(e(-\zeta'/\zeta-L'/L)(1+\delta)\). For \(0<\delta<1\) the gamma terms are negative, using monotonicity of \(\Psi\) on positive reals and \(\Psi(2)=1-\gamma<\log\pi\). For two real zeros counted with multiplicity put \(M=1+\frac12\log q,\ u=M\delta,\ \lambda_i=M(1-\beta_i)\). Then
\[
 \frac1{u+\lambda_1}+\frac1{u+\lambda_2}\le \frac1u+1 .
\]
At \(u=1/4\), \(\lambda_1\le1/100\) forces \(\lambda_2\ge37/60\). At \(u=\sqrt2-1\) both cannot be smaller than \(3-2\sqrt2\). This elementary inequality does not exclude the first exceptional zero or treat zeros of other characters.

## Rankin–Selberg self-products over the rationals

Let \(\pi\) be unitary cuspidal on \({\rm GL}_n(\mathbb A_\mathbb Q)\) in the central-character normalization of [Humphries and Thorner, (3.7) to (3.9)](https://arxiv.org/pdf/2103.05634#page=8). Put \(L=L(s,\pi\times\tilde\pi)\), with arithmetic conductor \(Q\) and \(n^2\) real gamma factors with shifts \(\mu_j\) of real part greater than \(-1\). Let
\[
 C=Q\prod_{j=1}^{n^2}(3+|\mu_j|),\qquad T=|t|\ge1 .
\]
The completed function after removal of the simple poles has order one. Its logarithmic derivative has the same conductor, gamma, pole and zero decomposition as above, using the real-part cancellation in the proof of Lemma 3.2 of the cited paper. The logarithmic coefficients are nonnegative even at ramified primes by [Thorner and Zhao, Lemma 2.2](https://arxiv.org/pdf/2601.04189#page=6). Thus one can weight the samples of this single \(L\) by any admissible cosine polynomial. The series converges for \(\sigma>1\), also by the nonnegative-coefficient theorem of Landau applied to the logarithm in its initial domain of convergence and regularity along the real ray.

For \(z=(s_k+\mu_j)/2\), the shifted digamma inequality yields
\[
 \tfrac12(\Re\Psi(z)-\log\pi)\le
 \tfrac12\big(\log(3+|\mu_j|)+{\bf1}_{k>0}\log T+\max(1,k)\big).
\]
Indeed \(|s_k+\mu_j+2|\le 4+|\mu_j|+kT\) and we divide by \(2\pi\) and use \(\log k\le k-1\) for \(k\ge1\). Dropping every zero term except the target gives
\[
 E\le\tfrac12 A\log C+\tfrac12 n^2 S\log T+2A+n^2 J/2.
\]
Consequently the degree 156 square sum excludes zeros at \(\sigma\ge1-1/H\) with
\(H=22.183546917\log C+c_t\log T+c_0\). The first two numerical columns below bound the height coefficient \(n^2S/(2D)\) in this calculation, in opposite directions.

| \(n\) | Degree 156 upper \(c_t\) | Three-shift lower | \(c_0\) |
|---:|---:|---:|---:|
| 2 | 68.976291954 | 167.138438762 | 230 |
| 3 | 155.196656897 | 376.061487214 | 405 |
| 4 | 275.905167816 | 668.553755048 | 651 |
| 5 | 431.101824713 | 1044.615242262 | 967 |
| 6 | 620.786627586 | 1504.245948858 | 1353 |
| 8 | 1103.620671264 | 2674.215020192 | 2336 |

**Which polynomial is being compared?** The auxiliary product in [Humphries and Thorner, (8.10) through (8.13)](https://arxiv.org/pdf/2103.05634#page=26) concerns twists. The unshifted pole has multiplicity three and the target has multiplicity at least four. Specializing the arrangement of shifts to a single self-product gives \(3+4\cos x+2\cos 2x=|1+z+z^2|^2\), with another pair of shifted poles to retain in the error estimate. The table evaluates these weights in the present explicit calculation. Their \(c_{18}(n)\) in (8.13) is unspecified. Their (1.1) concerns a different conductor normalization and includes small heights. No numerical improvement of their theorem is claimed. [Brumley's Appendix, (A.5) to (A.7)](https://arxiv.org/pdf/1703.05450#page=12) uses a zero-counting argument with integer multiplicities and an unspecified absolute constant.

**OBSTRUCTION in the integer shift construction.** For copies at distinct integer shifts of \(t\) with multiplicities \(v_i\ge0\), put \(m=\sum v_i^2,\ b=2\sum v_iv_{i+1},\ S=(\sum v_i)^2-m\). The condition \(b>m\) cannot hold for \(m\le2\). At \(m=3\) it forces three consecutive unit copies, giving \(S=6\). For \(m\ge4\), \(S\ge b>m\) and \(b\) is even, so \(S\ge6\). Hence \((m+1)S\ge24\) sharply for this discrete cost, which accounts for the factor \(m+1\) in (A.5) and the height exponent of the product conductor. The continuous weighted logarithmic derivative proof has no such integer restriction. The only pole of the single self-product at \(1\) is simple for all the ranks in the table.
