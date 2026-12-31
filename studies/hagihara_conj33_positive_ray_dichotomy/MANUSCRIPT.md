# Exact positive-ray dichotomy for Hagihara's recurrence

When the threshold in Hagihara's Conjecture 3.3 fails strictly, the eventual sign of the last recurrence coefficient decides whether a positive tail exists. We prove that the positive tails, when they exist, come from a single open ray. The proof identifies the line by excluding a rotating pair and then recovers its sign from the determinant of the recurrence.

## 1. Hypotheses and statement

Let \(P,Q\in\mathbb R(x)\) have no poles at nonnegative integers, with \(Q(n)\ne0\) there. Consider real solutions of

$$
f_{n+3}=f_{n+2}+P(n)f_{n+1}+Q(n)f_n,\qquad n\ge0.
$$

Ultimate positivity means \(f_n>0\) for all sufficiently large \(n\). Eventual weak sign means either \(f_n\ge0\) eventually or \(f_n\le0\) eventually. A robustly ultimately positive solution has a neighbourhood of initial data consisting of ultimately positive solutions.

For functions of a real variable, \(U\succeq_d V\) means \(U>V-Mx^{-d}\) eventually for some \(M>0\). The relation \(U\prec_d V\) means \(U<V+Mx^{-d}\) eventually for each real \(M\). For a rational difference with leading term \(cx^e\), failure of \(U\succeq_d V\) is equivalent to \(c<0\) and \(e>-d\). This follows by dividing the comparison by \(x^{-d}\).

Assume

$$
-\tfrac13-\tfrac1{9x^2}\preceq_3 P(x)\prec_2 1-\tfrac2x,
\qquad
P=p_0+p_1x^{-1}+p_2x^{-2}+p_3x^{-3}+O(x^{-4}).
$$

The upper comparison uses the first disagreement at order \(0\) or \(-1\). It gives \(p_0<1\), or \(p_0=1\) and \(p_1<-2\). The lower comparison allows \(p_0>-1/3\), or \(p_0=-1/3\) with \(p_1>0\), or \(p_0=-1/3,\ p_1=0,\ p_2\ge-1/9\). In particular \(P(n)\le1\) eventually.

Hagihara's condition (II) also requires \(Q\succeq_d R_P\). Within the range of \(P\) above, its three cases are as follows.

- If \(p_0>-1/3\), set \(s=\sqrt{1+3p_0}\), \(a=(1+s)/3\), \(r_0=a^3-a^2-p_0a\) and \(b=p_2a+(a+p_0+p_1)^2/(4s)\). Then \(R_P=r_0-p_1a/x-b/x^2\), with \(d=3\).
- If \(p_0=-1/3\) and \(p_1>0\), use \(R_P=1/27-p_1/(3x)\), with \(d=2\).
- If \(p_0=-1/3\) and \(p_1=0\), set \(\sigma=1+9p_2=3t^2\) with \(t\ge0\). Use \(R_P=1/27-p_2/(3x^2)-c/x^3\), where \(c=(p_2+p_3)/3+2t^3/27\) and \(d=4\).

The hypothesis of strict failure is that \(Q-R_P\) has a leading term \(c_Dx^e\) with \(c_D<0\) and \(e>-d\). The integer \(e\) is well defined since the difference is rational. If \(e\ge1\), then \(Q\to-\infty\). Otherwise \(Q\) is bounded and has a convergent Taylor expansion in \(1/x\) near zero. We write \(q_j\) for its coefficient of \(x^{-j}\).

**Theorem.** Under these assumptions, an ultimately positive solution exists if and only if \(Q\) is eventually positive. In that case there is a nonzero vector \(\mathbf v\) such that the set of ultimately positive initial data is \(\{\omega\mathbf v\mid\omega>0\}\).

Every nonzero solution off the line \(\mathbb R\mathbf v\) takes both strict signs infinitely often. If \(Q\) is eventually negative, every nonzero solution takes both strict signs infinitely often.

A nonzero rational function has eventual strict sign. The terms of a solution correspond bijectively to its initial data because the recurrence determines each next term. The transition on consecutive triples has determinant \(Q(n)\), so every late state also determines the initial data.

Hagihara's Conjecture 3.3 asks whether, under its stated range of \(P\) and \(0\notin Q(\mathbb N)\), the recurrence “admits a robustly ultimately positive solution if and only if condition (II) of Theorem 3.1 holds.”

Condition (II) is the conjunction
\(-\frac13-\frac1{9x^2}\preceq_3 P(x)\prec_2 1-\frac2x\) and \(Q(x)\succeq_d R_P(x)\).
The cases above transcribe its \(R_P\) and \(d\), using \(2t^3/27=2(1+9p_2)^{3/2}/(81\sqrt3)\) in the last case. Theorem 3.1 proves sufficiency. The HTML rendering labels these Conjecture 7 and Theorem 5. [Hagihara, arXiv:2611.10920v2](https://arxiv.org/pdf/2611.10920v2#page=6)

The earlier case study treats necessity for \(p_0=-1/3,\ p_1>0\). [Case study](https://github.com/Foundation-0/math0/tree/e5aa115811e09d27d8585e586d18ea8a10f5d8b7/studies/hagihara-conjecture-3-3-case-ii2)

The complete necessity study develops the reduction to a dominant conjugate pair. The proof here counts the positive rays and determines their orientation using the determinant of the recurrence. [Complete necessity study](https://github.com/Foundation-0/math0/tree/709e2d541ed5607249ca1f0fb585a1067e695e09/studies/hagihara-conjecture-3-3-complete)

## 2. Unbounded negative \(Q\)

Fix \(L_0>3\). On a sufficiently late tail \(P\le1,\ Q\le-L_0\). Suppose a nonzero solution is weakly nonnegative there and reindex six consecutive terms as \(f_0,\ldots,f_5\). For \(j=0,1,2\) we have \(f_{j+3}\le f_{j+2}+f_{j+1}-L_0 f_j\). The coefficients of the terms to be substituted are \(+1\).

The first two upper bounds are \(F_3=f_2+f_1-L_0 f_0\) and \(F_4=F_3+f_2-L_0 f_1\). The third gives

$$
f_5\le F_4+F_3-L_0 f_2=-(L_0-3)f_2-(L_0-2)f_1-2L_0 f_0<0.
$$

The strict inequality uses invertibility, which ensures the initial triple of the block is nonzero. Applying the same comparison to \(-f\) excludes weakly nonpositive tails. With indexing from zero, \(f_5\) is the sixth term. For example, at \(P=1,\ Q=-4\) and initial data \((10,0,0)\), direct substitution gives \(f_6=40\).

## 3. The separating line for a dominant pair

Suppose a real invertible three-dimensional recurrence has coordinates \((r,w)\in\mathbb R\times\mathbb C\). Write its update as

$$
r'=\rho r+E_r,\qquad w'=\lambda w+E_w,\qquad
|E_r|,|E_w|\le\epsilon(|r|+|w|),
$$

where a prime denotes the next index and \(\rho\) is real. Put \(L=|\lambda|\), \(\delta=L-|\rho|\) and \(\psi=\arg\lambda\). Assume that eventually \(\delta,\psi>0\), with \(\limsup\psi<\pi/2\), and that

$$
\sum_n\delta/L=\sum_n\psi=\infty,\qquad
\epsilon=o(\delta),\qquad \epsilon=o(L\psi).
$$

The scalar observation is assumed to have the form \(g=2\operatorname{Re}w+o(1)|w|+O(1)|r|\), with bounds uniform over states. Here \(g\) is the original term multiplied by a positive factor.

**Entry and rotation.** Take the start so late that \(\epsilon\le\delta/8\). In the cone \(|w|\ge|r|\), one has \(|w'|\ge(L-\delta/4)|w|\) and \(|r'|\le(L-3\delta/4)|w|\). The cone maps strictly into itself away from zero. With \(D_n=|r|/|w|\), the sharper numerator bound \((L-\delta+\epsilon)|r|+\epsilon|w|\) gives

$$
D_{n+1}\le (1-\delta/(2L))D_n+\epsilon/(L-\delta/4).
$$

The product of the contraction factors tends to zero by \(1-y\le e^{-y}\). For each fixed \(\theta>0\), the additive term is eventually at most \(\theta\delta/(2L)\). Iteration bounds the positive part of \(D_n-\theta\) by that product times its initial value. Letting \(\theta\downarrow0\) proves \(D_n\to0\).

The perturbation relative to \(\lambda w\) has modulus at most \(2\epsilon/L=o(\psi)\). The argument of \(1+\zeta\) is \(O(|\zeta|)\) for \(|\zeta|\le1/2\), by the bounds on its real and imaginary parts. The lifted angle of \(w\) has increments \(\psi+o(\psi)\), which are eventually positive and bounded strictly below \(2\pi/3\).

Its lift is unbounded since \(\sum\psi=\infty\). It must visit every sufficiently late interval of width \(2\pi/3\) centred at an even or odd multiple of \(\pi\). On those intervals the cosine is at least \(1/2\) or at most \(-1/2\), respectively. The remainder in \(g\) is \(o(|w|)\) in the cone. Both signs therefore recur strictly.

**Existence.** At a terminal index choose the state \((1,0)\), pull it back to a fixed late start and normalise the pulled-back vector to Euclidean norm one. At every index before the terminal time its orbit has \(|w|<|r|\), since cone entry would persist to the terminal time.

Take a convergent subsequence of the normalised initial vectors, with terminal indices tending to infinity. At each fixed time the limit state has \(|w|\le|r|\) by continuity of the finite linear map. The limit orbit is nonzero by invertibility. Equality would force the next state strictly into the cone, so the limit avoids the cone at all late times.

**Uniqueness.** Outside the cone, \(|r'|\le(L-3\delta/4)|r|\). If two independent orbits avoid entry, a nonzero linear combination has \(r=0\) at the starting time. In the cone its \(|w|\) grows by at least the product of \(L-\delta/4\). Each of the two avoiding orbits bounds its contribution to \(|w|\) by a constant times the product of \(L-3\delta/4\).

The quotient of these latter factors by the former factors is at most \(1-\delta/(2L)\). The ratio of products tends to zero, contradicting the strictly positive starting \(|w|\) of the combination. Hence all avoiding orbits lie on the line through the limiting state, and each nonzero scalar multiple of that state avoids entry.

**Approach to the real coordinate.** On the avoiding line, let \(H_n=|w|/|r|<1\). If \(H_n\ge\theta\) for a fixed \(0<\theta<1\), then

$$
H_{n+1}\ge H_n\,\frac{L-2\epsilon/\theta}{L-\delta+2\epsilon}
          \ge H_n(1+\delta/(2L))
$$

eventually. The last inequality follows once \(2\epsilon/\theta+2\epsilon\le\delta/2\), since the denominator is positive and at most \(L\). Above the threshold the inequality persists and the product diverges by \(\log(1+y)\ge y/2\) for \(0\le y\le1\). This contradicts \(H_n<1\), so \(H_n\to0\).

**Orientation.** Write the real update matrix as \(T=(T_{ij})_{0\le i,j\le2}\). Use the basis with first vector \((1,\xi_1,\xi_2)\) on the avoiding line and the two coordinate vectors of the plane. Set \((\ell,\ell_1,\ell_2)=T(1,\xi_1,\xi_2)\). Here \(\ell\ne0\) since the next state also avoids the cone.

The next-index basis uses \((1,\ell_1/\ell,\ell_2/\ell)\). In these two bases the matrix is block upper triangular. The cleared plane block is

$$
\begin{pmatrix}
\ell T_{11}-\ell_1 T_{01}&\ell T_{12}-\ell_1 T_{02}\\
\ell T_{21}-\ell_2 T_{01}&\ell T_{22}-\ell_2 T_{02}
\end{pmatrix}.
$$

Its determinant is \(\ell\det T\), by subtracting \(\ell_1/\ell\) and \(\ell_2/\ell\) times the first row after the initial change of basis. The plane block differs from multiplication by \(\lambda\) by \(O(\epsilon)\), since \(|\ell_1/\ell|,|\ell_2/\ell|\le1\). After division by \(L\) it is a rotation plus \(o(1)\), since \(\epsilon=o(\delta)\) and \(\delta\le L\). Its determinant is positive eventually.

The basis changes below have constant orientation on a sufficiently late tail. Each is a product of fixed real isomorphisms, positive rescalings and maps tending to the identity. Thus \(\det T\) has the sign of \(Q(n)\). The scalar multiplier \(\ell=r'/r\) has that same sign, even when the limiting real multiplier vanishes.

## 4. Bounded failure with \(e=0\)

The limiting characteristic polynomial is \(\chi(Z)=Z^3-Z^2-p_0Z-q_0\), with \(q_0<r_0\). Here \(r_0=a^3-a^2-p_0a\) also applies to \(p_0=-1/3\), where \(s=0,\ a=1/3\). The critical points are \((1\pm s)/3\), with the larger one giving the local minimum when \(s>0\).

For \(s>0\), the minimum of \(\chi\) on the ray from the smaller critical point is positive. On the left of that point \(\chi\) increases from negative infinity to a positive value. When \(s=0\), the polynomial is a translated cube and the real root is strictly to the left of \(1/3\). In both instances the real root \(z\) is simple and the remaining roots \(u\pm iv\), with \(v>0\), are nonreal.

The identity

$$
27(r_0+p_0^3)=(1+s)^2s^3(s-2)
$$

follows on substituting \(p_0=3a^2-2a\) and \(a=(1+s)/3\). As \(0\le s\le2\), \(\chi(-p_0)=-p_0^3-q_0>0\), so \(z<-p_0\). Vieta's formulas give \(z+2u=1\) and \(u^2+v^2+2zu=-p_0\). Thus \(u>0\) and \(|u+iv|^2-z^2=-p_0-z>0\).

The eigenvector of the limiting companion matrix for a root \(\xi\) is \((1,\xi,\xi^2)\). The three vectors are independent by the Vandermonde determinant. Using their real and imaginary parts as a real coordinate change gives the update of Section 3 with constant \(\rho=z,\lambda=u+iv\) and error \(o(1)\). The gap and angle are positive constants, with \(\psi<\pi/2\).

The observation is \(f_n=r+2\operatorname{Re}w\). On the avoiding line \(f_n/r\to1\), including the case \(q_0=0,\ z=0\). Only the finite-index companion matrices need be invertible.

## 5. Triple-root reductions

For \(p_0=-1/3,\ e<0\), the limit \(q_0=1/27\) gives a triple root at \(1/3\). Put \(g_n=3^nf_n\) and \(\Delta g_n=g_{n+1}-g_n\). Substitution into the recurrence gives

$$
\Delta^3g=A g+B\Delta g,\qquad A=9P+27Q+2,\qquad B=9P+3.
$$

The update in \((g,\Delta g,\Delta^2g)\) has rows \((1,1,0),(0,1,1),(A,B,1)\).

### Fractional powers for \(e=-1,-2\)

For \(e=-1\), the coefficient \(9p_1+27q_1=27c_D\) gives \(A\sim-\kappa n^{-1}\), where \(\kappa=-27c_D>0\), and \(B=O(n^{-1})\). For \(e=-2\) only the case \(p_1=0\) occurs, with \(q_1=0\). Here \(9p_2+27q_2=27c_D\), \(A\sim-\kappa n^{-2}\) and \(B=O(n^{-2})\).

Set \(h_{\mathrm{tr}}=\kappa^{1/3}n^{e/3}\). The update in \((g,\Delta g/h_{\mathrm{tr}},\Delta^2g/h_{\mathrm{tr}}^2)\) is

$$
\begin{pmatrix}1&h_{\mathrm{tr}}&0\\0&h_{\mathrm{tr}}/h_{\mathrm{tr}}'&h_{\mathrm{tr}}^2/h_{\mathrm{tr}}'\\ A/(h_{\mathrm{tr}}')^2&B h_{\mathrm{tr}}/(h_{\mathrm{tr}}')^2&(h_{\mathrm{tr}}/h_{\mathrm{tr}}')^2\end{pmatrix}.
$$

Since \(h_{\mathrm{tr}}'/h_{\mathrm{tr}}=1+O(1/n)\), \(1/n=o(h_{\mathrm{tr}})\), and \(B/h_{\mathrm{tr}}^2\to0\), the matrix is \(I+h_{\mathrm{tr}}M+o(h_{\mathrm{tr}})\), where \(M\) has superdiagonal ones and bottom row \((-1,0,0)\). Its eigenvectors are \((1,\xi,\xi^2)\) for the three roots of \(\xi^3=-1\). The roots are \(-1,\ 1/2\pm i\sqrt3/2\).

In this fixed eigenbasis use \(\rho=1-h_{\mathrm{tr}},\lambda=1+(1+i\sqrt3)h_{\mathrm{tr}}/2\). The gap is \(3h_{\mathrm{tr}}/2+O(h_{\mathrm{tr}}^2)\), the angle is \(\sqrt3h_{\mathrm{tr}}/2+O(h_{\mathrm{tr}}^2)\) and the error is \(o(h_{\mathrm{tr}})\). The sums in Section 3 diverge because the exponent of \(h_{\mathrm{tr}}\) is \(-1/3\) or \(-2/3\). The observation is \(g=r+2\operatorname{Re}w\).

### The indicial cubic for \(e=-3\)

Here \(p_1=q_1=0,\ q_2=-p_2/3\) and \(q_3+c<0\). Hence \(A=(9p_3+27q_3)n^{-3}+O(n^{-4})\) and \(B=9p_2n^{-2}+O(n^{-3})\). In \((g,n\Delta g,n^2\Delta^2g)\), the exact update is

$$
\begin{pmatrix}
1&1/n&0\\
0&1+1/n&(n+1)/n^2\\
(n+1)^2 A&(n+1)^2 B/n&(1+1/n)^2
\end{pmatrix}.
$$

It equals \(I+M/n+O(n^{-2})\), where \(M\) has rows \((0,1,0),(0,1,1),(9p_3+27q_3,9p_2,2)\). For eigenvalue \(\gamma\) the first two rows give eigenvector \((1,\gamma,\gamma(\gamma-1))\). The last row gives the characteristic equation

$$
\gamma(\gamma-1)(\gamma-2)-9p_2\gamma-(9p_3+27q_3)=0.
$$

With \(\gamma=1+\tau\) this is \(F(\tau)=\tau^3-\sigma\tau-C=0\) for \(\sigma=1+9p_2=3t^2\) and \(C=9p_2+9p_3+27q_3\). Strict failure becomes \(C+2t^3=27(q_3+c)<0\).

The critical values of \(F\) at \(-t,t\) are \(2t^3-C,-2t^3-C\). For \(t>0\), the three monotone portions meet the axis with three real roots counted with multiplicity if and only if the first value is nonnegative and the second is nonpositive. The resulting bound is \(-2t^3\le C\le2t^3\). For \(t=0\), the cubic has three real roots counted with multiplicity only when \(C=0\), a triple root.

For roots \(\tau_i\), the discriminant \(\prod_{i<j}(\tau_i-\tau_j)^2\) is \(-\prod_i \frac{dF}{d\tau}(\tau_i)\). Since \(\frac{dF}{d\tau}(\tau)=3(\tau-t)(\tau+t)\), it equals \(-27F(t)F(-t)=4\sigma^3-27C^2\). At \(\sigma=2,\ C=4\) it is \(-400\), although the lower bound alone holds.

At \(y=n+1\), \(P=-1/3-1/(9y^2)\) and \(Q=(1+y^{-2}+y^{-3})/27\) give \(p_2=-1/9,\ p_3=2/9,\ q_3=-1/27\) and \(\sigma=C=0\). Here \(q_2=-p_2/3\) and \(C+2t^3=0\), so this is threshold contact outside strict failure.

For strict failure, \(F(\tau)=(\tau-t)^2(\tau+2t)-(C+2t^3)>0\) when \(\tau\ge-2t\). It increases strictly on \((-\infty,-2t)\), giving a unique real root \(\tau_r<-2t\). The conjugate pair has real part \(-\tau_r/2\) and positive imaginary magnitude \(\upsilon\). Their distinct \(\gamma\) values give independent eigenvectors.

In that basis, take \(\rho=1+(1+\tau_r)/n\) and \(\lambda=1+(1-\tau_r/2+i\upsilon)/n\). The error is \(O(n^{-2})\), the gap is \(-3\tau_r/(2n)+O(n^{-2})\) and the angle is \(\upsilon/n+O(n^{-2})\). The required sums diverge. Again \(g=r+2\operatorname{Re}w\).

## 6. Double-root reductions

For \(p_0>-1/3\) and negative \(e\), \(q_0=r_0\) and the only cases are \(e=-1,-2\). Set \(k=3-1/a=s/a\), so \(0<k\le2\). The limiting cubic factors as \((Z-a)^2(Z-(1-2a))\), using \(p_0=3a^2-2a,\ r_0=a^2(1-2a)\).

Use \(g_n=f_n/a^n\) and write

$$
\beta=(P-p_0)/a^2,\qquad
\alpha=((P-p_0)a+Q-r_0)/a^3.
$$

Expanding the third difference gives \(\Delta^3g=-k\Delta^2g+\beta\Delta g+\alpha g\). Write \(x=1/n\), \(\beta=\beta_1x+O(x^2)\) with \(\beta_1=p_1/a^2\), and \(\alpha=\alpha_jx^j+O(x^{j+1})\) for \(j=1,2\) when \(e=-j\). For \(j=1\), \(\alpha_1=c_D/a^3<0\). For \(j=2\), \(q_1=-p_1a\), \(\alpha_2=(p_2a+q_2)/a^3\) and \(q_2+b=c_D<0\).

Set \(U=g+\Delta g/k,\ V=\Delta g+\Delta^2g/k,\ \phi=\Delta^2g\). The update is \((U+V,V+J/k,(1-k)\phi+J)\), where

$$
J=\beta(V-\phi/k)+\alpha(U-V/k+\phi/k^2)
  =\alpha U+B_v V+B_p\phi,
\quad B_v=\beta-\alpha/k,\quad B_p=-\beta/k+\alpha/k^2.
$$

For \(\mu=-\beta/k^3+\alpha/k^4,\ \nu=\alpha/k\), use \(U=Y_0,\ V=Y_1-\mu Y_2,\ \phi=Y_2+\nu Y_0\). This change has determinant one. Since \(Y'_2=\phi'-\nu'U'\) and \(Y'_1=V'+\mu'Y'_2\), the full rows are

$$
\begin{aligned}
N_0&=(1,1,-\mu),\\
N_2&=((1-k+B_p)\nu+\alpha-\nu',\, B_v-\nu',\,
         1-k+B_p-(B_v-\nu')\mu),\\
N_1&=((\alpha+B_p\nu)/k,\, 1+B_v/k,\, B_p/k-(1+B_v/k)\mu)+\mu' N_2.
\end{aligned}
$$

The observation is \(g=(1+\nu/k^2)Y_0-Y_1/k+(\mu/k+1/k^2)Y_2\), from \(g=U-V/k+\phi/k^2\).

The coefficients are convergent power series in \(x\) for large \(n\). Thus \(\beta'-\beta=O(x^2),\ \alpha'-\alpha=O(x^{j+1})\), by replacing \(x\) with \(x/(1+x)\). In \(N_{20}\), the terms \(-k\nu+\alpha\) cancel. In \(N_{12}\), \(B_p/k=k\mu\). Substituting this into the middle row gives

$$
N_{12}=(k-1)(\mu-\mu')-B_v\mu/k+\mu'B_p-\mu'(B_v-\nu')\mu=O(x^2).
$$

The first term has this order since \(\mu'-\mu=O(x^2)\). The other terms contain products of factors of order \(O(x)\). The rows then give

$$
\begin{aligned}
N_{02}&=-\mu=O(x),&N_{12}&=O(x^2),\\
N_{20}&=O(x^{j+1}),&N_{21}&=B_v-\nu'=O(x),\\
N_{10}&=\alpha/k+O(x^{j+1}),&
N_{11}&=1+B_v/k+O(x^2),\qquad
N_{22}=1-k+B_p+O(x^2).
\end{aligned}
$$

### Euler scaling for \(e=-2\)

Use slow variables \((Y_0,nY_1)\) and real variable \(r=n^{1/2}Y_2\). The slow block is \(I+xM_s+O(x^2)\), where

$$
M_s=\begin{pmatrix}0&1\\ \alpha_2/k&1+\beta_1/k\end{pmatrix}.
$$

Indeed its rows are \((1,x)\) and \(((n+1)N_{10},(1+x)N_{11})\). The discriminant of the characteristic polynomial of \(M_s\) is

$$
(1+\beta_1/k)^2+4\alpha_2/k
=\frac{(as+p_1)^2+4s(ap_2+q_2)}{a^4k^2}
=\frac{4s(q_2+b)}{a^4k^2}<0.
$$

The last identity uses \(as=a+p_0\). The eigenvectors are \((1,\gamma)\) for the two distinct eigenvalues of \(M_s\). In their real coordinates the plane multiplier is \(\lambda=1+x\gamma\), with \(\operatorname{Im}\gamma>0\), so \(\psi\sim x\operatorname{Im}\gamma\).

The cross entries are \(x^{1/2}N_{02},(n+1)x^{1/2}N_{12},(n+1)^{1/2}N_{20},(n+1)^{1/2}xN_{21}\). Each is \(O(x^{3/2})\). The real multiplier is \(\rho=(1+x)^{1/2}N_{22}\). If \(a<1\), the gap tends to \(1-|1-k|>0\).

At \(a=1\) one has \(k=2,\ \beta_1=p_1<-2\). The plane modulus is \(1+(2+p_1)x/4+O(x^2)\). Since the real multiplier tends to \(-1\), its modulus is \(1+(1+p_1)x/2+O(x^2)\). The gap is \(-p_1x/4+O(x^2)>0\) on a late tail. In either case, the sums diverge and \(O(x^{3/2})\) suffices for both error bounds.

### Square-root scaling for \(e=-1\)

Let \(\eta^2=-\alpha_1/k>0\), \(h=\eta\sqrt{x}\). Use slow variables \((Y_0,Y_1/h)\) and real variable \(r=n^{1/4}Y_2\). The slow block \(S\) has rows \((1,h)\) and \((N_{10}/h',N_{11}h/h')\). Since \(h/h'=(1+x)^{1/2}\), it is

$$
S=I+\eta\sqrt{x}\begin{pmatrix}0&1\\-1&0\end{pmatrix}
 +x\begin{pmatrix}0&0\\0&c_1\end{pmatrix}+O(x^{3/2}),
\qquad c_1=\tfrac12+\beta_1/k+\eta^2/k.
$$

Let \(J_0=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)\) and \(K=-c_1\sqrt{x}\,J_0/(4\eta)\). Change the slow variables by \(I+K\). Its next-index variation is \(O(x^{3/2})\).

In \((I+K')S(I+K)^{-1}\), the new term at order \(x\) comes from the commutator of \(K\) with the rotation generator. Writing \(K=\kappa_S\sqrt{x}J_0\), the diagonal pair becomes \((-2\kappa_S\eta,c_1+2\kappa_S\eta)=(c_1/2,c_1/2)\).

The retained slow block is diagonalised by \((1,\pm i)\), with multiplier \(\lambda=1+c_1x/2+i\eta\sqrt{x}\). The angle is asymptotic to \(\eta\sqrt{x}\). Before the shear the cross entries are \(x^{1/4}N_{02}, x^{1/4}N_{12}/h', (n+1)^{1/4}N_{20}, (n+1)^{1/4}hN_{21}\). The first and last are \(O(x^{5/4})\), the others \(O(x^{7/4})\). Bounded shears preserve the \(O(x^{5/4})\) bound.

The real multiplier is \(\rho=(1+x)^{1/4}N_{22}\). At \(a<1\) the gap tends to \(1-|1-k|>0\). At \(a=1\), use \(\eta^2=-\alpha_1/2,\ \beta_1=p_1,\ k=2\). The two modulus expansions are

$$
|\lambda|=1+(\tfrac14+\tfrac{p_1}4-\tfrac{3\alpha_1}8)x+O(x^2),
\qquad
|\rho|=1+(\tfrac14+\tfrac{p_1}2-\tfrac{\alpha_1}4)x+O(x^2).
$$

The gap coefficient is \(-p_1/4-\alpha_1/8>0\). Thus the gap and angle give divergent sums at either \(a<1\) or \(a=1\), and the \(O(x^{5/4})\) error meets both smallness bounds.

The coupling example from the necessity study has \(P=1/(n+1)\), \(Q=-4/27-1/(n+1)\), \(k=3/2\), \(\beta_1=9/4,\ \alpha_1=-9/8\). The coefficients of \(x\) in \(N_{02}\) and \(N_{21}\) are \(8/9\) and \(15/4\). In the square-root slow scaling, \(N_{02}\) leads the column into the slow plane and \(hN_{21}\) leads the row into the real coordinate. Their norms have product of order \(x^{5/2}\).

The scaling of the real variable cancels in this product up to factors tending to one. Bounded changes of slow basis with bounded inverses preserve the order. This corrects the universal \(O(x^3)\) product estimate. The individual cross-entry estimates above hold also for this example.

## 7. Observing the avoiding line in the double-root cases

In either slow basis the first unscaled slow coordinate satisfies \(Y_0=2\operatorname{Re}w+o(|w|)\), since the constant eigenvectors have first entry one. The time-dependent shear tends to the identity, and \(Y_1=o(|w|)\) due to the slow scaling. Set \(m=1/2\) in the Euler case and \(m=1/4\) in the square-root case. Since \(Y_2=n^{-m}r\), the observation has the form required in Section 3.

On the avoiding line we need a stronger estimate because the coefficient of \(r\) in the observation tends to zero. Let \(W\) be the real two-vector representing \(w\), so its Euclidean norm is \(|w|\). Write the update as

$$
W'=S_n W+\mathcal B_n r,\qquad r'=\rho_n r+\mathcal C_n W.
$$

Here \(\rho_n=\rho\to1-k\), \(S_n\to I\), \(S_n\) differs from the matrix of multiplication by \(\lambda\) by \(o(\delta)\), and \(\mathcal C_n=o(\delta)\). The column \(\mathcal B_n\) is \(O(n^{-1-m})\) by the cross-entry bounds above.

Every entry of this column is a convergent series in \(n^{-1/4}\) for large \(n\). The rational coefficients expand in \(1/n\), the scaling factors contribute fractional powers of \(1/n\), and next-index factors are powers of \(1+1/n\). Inverting the slow shear uses a denominator tending to one.

A convergent series of order \(O(n^{-1-m})\) has derivative \(O(n^{-2-m})\), by factoring out its first possible power and differentiating the remaining analytic function near zero. Hence \(\mathcal B_{n+1}-\mathcal B_n=O(n^{-2-m})\).

Use \(\widetilde W=W+\mathcal B_n r/k\). The new slow block is \(S_n+\mathcal B_{n+1}\mathcal C_n/k\), still within \(o(\delta)\) of multiplication by \(\lambda\). The new real diagonal is \(\rho_n-\mathcal C_n\mathcal B_n/k=\rho+o(\delta)\). The new forcing column is

$$
\mathcal B_n+\mathcal B_{n+1}\rho_n/k-(S_n+\mathcal B_{n+1}\mathcal C_n/k)\mathcal B_n/k.
$$

The leading terms cancel by \(\mathcal B_n+(1-k)\mathcal B_n/k-\mathcal B_n/k=0\). All remaining terms are \(o(n^{-1-m})\), using \(\mathcal B_{n+1}-\mathcal B_n=O(n^{-2-m})\), \(\rho_n\to1-k,\ S_n\to I\) and \(\mathcal C_n\to0\).

On the avoiding line \(Z_n=|\widetilde W|/|r|\le1+o(1)\), since \(|W|/|r|<1\). Fix \(\theta>0\) and suppose \(Z_n\ge \theta n^{-m}\) at a sufficiently late index. The forcing divided by \(Z_n\) is \(o(1/n)=o(\delta)\) for this threshold, because the gap is bounded below by a positive multiple of \(1/n\).

The slow block thus gives \(|\widetilde W'|\ge(L-o(\delta))|\widetilde W|\), and the real equation gives \(|r'|\le(L-\delta+o(\delta))|r|\) since \(Z_n\le2\). The denominator is positive because \(r'\ne0\).

Consequently \(Z_{n+1}\ge(1+\delta/(2L))Z_n\) for large \(n\). The threshold decreases, so this estimate would persist and the product would diverge. This contradicts \(Z_n\le2\). Since \(\theta>0\) was arbitrary, \(Z_n=o(n^{-m})\). Subtracting the shear \(\mathcal B_n r/k\) proves \(|W|/|r|=o(n^{-m})\).

It follows from the observation in Section 6 that \(g/r=n^{-m}(1/k^2+o(1))>0\) eventually. In the other bounded cases the corresponding ratio tends to one. Hence on the avoiding line the successive signs of the observed solution have ratio \(\operatorname{sign}Q(n)\) eventually.

## 8. Conclusion and exact witnesses

In bounded failure every solution outside the avoiding line enters the cone and hence takes both strict signs infinitely often. On the line, eventual positive \(Q\) makes the sign constant and nonzero, with one choice of orientation positive. Eventual negative \(Q\) makes the signs alternate. Together with the unbounded comparison this proves the theorem.

The ray has empty interior, so the theorem also recovers failure of robust ultimate positivity.

For constant \(P=-1/3\), choose \(z=1/6\) or \(z=-1/3\), and put \(Q=z^3-z^2+z/3\). In each case \(Q<1/27\) and \(f_n=z^n\) is an exact solution. The first gives the positive ray, the second the sign-alternating line for a negative \(Q\). For \(z=1/6\), the sum of the two remaining root powers starts at \((2,1-z,(1-z)^2-2Q/z)\) by Vieta's formulas. It lies off the line and takes both strict signs infinitely often.

For a zero-limit example take \(P=-1/3,\ \xi_0=\pm1/6,\ R_n=\xi_0/(n+1)\), and set \(Q(n)=R_n(R_{n+1}R_{n+2}-R_{n+1}+1/3)\). The bracket is strictly positive since \(|R_{n+1}|\le1/12\) and \(|R_{n+1}R_{n+2}|\le1/216\).

Thus \(Q\) has sign \(\xi_0\) and tends to zero, so \(e=0\) and the limiting real root is zero. The sequence \(\xi_0^n/n!\) has those successive ratios and solves the recurrence exactly.

The six trajectories below start with strictly positive triples. The certificate verifies the range of \(P\), the leading exponent and negative sign of \(Q-R_P\), and the first negative term in each 23-term sample. It checks \(Q(n)\ne0\) through \(n=26\) and bounds the remaining terms of \(Q-q_0\) by less than \(|q_0|\) for \(n\ge27\). In the table \(y=n+1\).

| Regime | \(P(n)\) | \(Q(n)\) | \(e\) | \(c_D\) | Eventual sign of \(Q\) | First negative index |
| --- | --- | --- | --- | --- | --- | --- |
| Triple | \(-1/3+1/y\) | \(1/27-1/(2y)\) | \(-1\) | \(-1/6\) | \(+\) | 3 |
| Triple | \(-1/3\) | \(1/27-1/(54y^2)\) | \(-2\) | \(-1/54\) | \(+\) | 6 |
| Triple | \(-1/3\) | \(1/27-1/(27(y+1)^3)\) | \(-3\) | \(-1/27+2/(81\sqrt3)\) | \(+\) | 6 |
| Double | \(1/y\) | \(-4/27-1/y\) | \(-1\) | \(-1/3\) | \(-\) | 12 |
| Double, \(a=1\) | \(1-3/y\) | \(-1+3/y-1/y^2\) | \(-2\) | \(-7/8\) | \(-\) | 3 |
| Double, \(a=1\) | \(1-3/y\) | \(-1+5/(2y)\) | \(-1\) | \(-1/2\) | \(-\) | 3 |

The first triple-root example uses initial data \((1,1/3,1/9)\). The other five use \((1,2,1)\). These finite witnesses show the loss of positivity in each sample. Sections 2–7 prove the infinite-tail statements.

## 9. Errata to the earlier necessity study

The first two quotations come from the pre-release manuscript *Hagihara's Conjecture 3.3 (arXiv:2611.10920v2): a complete proof of the necessity direction*, SHA-256 `7384d457db1bdec5299ab0979c92ff84669f4ea1a67deb8088bafe98c73030a1`. The links point to the corrected release.

### Erratum 1. The indicial cubic has two discriminant boundaries

Section 7 originally states “Hagihara's (II-3) constant is therefore *exactly* the root-reality threshold of the indicial cubic.” [Corrected Section 7](https://github.com/Foundation-0/math0/blob/709e2d541ed5607249ca1f0fb585a1067e695e09/studies/hagihara-conjecture-3-3-complete/HAGIHARA_CONJ33_COMPLETE_REPORT.md#L344-L351)

Three real roots counted with multiplicity require \(-2t^3\le C\le2t^3\). At \(t=C=0\) they coincide. Hagihara's threshold gives the lower boundary. Strict failure is still \(C<-2t^3\), which gives the dominant conjugate pair used in Section 5.

### Erratum 2. The refined coupling product has two orders

Section 8.2 originally states “After refinement the product is \(O(n^{-3})\), which a power scaling of the fast coordinate can split evenly.” [Corrected Section 8.2](https://github.com/Foundation-0/math0/blob/709e2d541ed5607249ca1f0fb585a1067e695e09/studies/hagihara-conjecture-3-3-complete/HAGIHARA_CONJ33_COMPLETE_REPORT.md#L415-L419)

After the slow rescalings, the product of cross-block norms is \(O(n^{-3})\) in the Euler case and \(O(n^{-5/2})\) in the square-root case. The example in Section 6 attains the latter order. The individual bounds from those rescalings give the small errors needed in the separating-line proof.

### Erratum 3. The failure order must have integer type

The pre-release `verify_conj33_complete.py`, SHA-256 `86d24f8e55058100085975971fa46b6e52f4cb37c56dc7a0e73e3ccf58e7be32`, line 1251, originally tests the failure order as follows. [Corrected verifier](https://github.com/Foundation-0/math0/blob/709e2d541ed5607249ca1f0fb585a1067e695e09/studies/hagihara-conjecture-3-3-complete/verify_conj33_complete.py#L1250-L1251)

```python
need(verdict == "fails" and w["order"] == order, "%s: computed failure order %s" % (where, order))
```

Python treats `False == 0` as true. Require integer type before comparing the order, excluding booleans. Both verifiers reject a boolean in the order-zero witness. This repairs the certificate's encoding of the failure exponent. The mathematical criterion is the same.
