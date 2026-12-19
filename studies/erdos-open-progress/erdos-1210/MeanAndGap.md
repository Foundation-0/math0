# A secondary term and the distribution of the packing premium

Here the premium is measured above the strict self-rough sum \(L\). The argument addresses the secondary-term question in [Li, §13](https://arxiv.org/pdf/2606.17955v2#page=34). It also transfers the finite integrality gap to a positive lower density of centers. No uniform estimate from #1210 is assumed.

## 1. Statements

For \(0\le Y<n\) use distances \(1\le d\le Y\), each of weight \(1/d\). Write \(M_Y,F_Y\) for the integer and fractional optima, respectively. Impose \(0\le x_d\le1\) and
\[
  \sum_{1\le d\le Y,\ d\equiv n\bmod p} x_d\le1\quad(p\le Y,\ p\text{ prime}).
\]
Larger primes hit at most one distance. The binary constraints give exactly the coprimality condition, since a common prime divides a nonzero difference of distances. All finite fractional optima exist by compactness and may be taken rational by elementary linear programming.

Let \(L_Y=\sum_{1\le d\le Y,\ P^-(n-d)>d}1/d\), with \(P^-(1)=\infty\). For \(W=M,F\) write \(D^W_Y=W_Y-L_Y\) and omit \(Y\) for the full interval \(Y=n-1\). All full values are zero for \(n=1\). Set \(P(Y)=\prod_{p\le Y}p\), \(V(t)=\prod_{p\le t}(1-1/p)\), \(b=e^{-\gamma}\), and \(S_Y=\sum_{p\le Y}1/p\).

* The pair \((D^M,D^F)\) for uniform \(1\le n\le N\) converges in distribution and in all fixed positive moments to a pair \((G_M,G_F)\) defined below. In particular \(F-M\) has a limiting law. Its support is exactly the closure of \(\{F(m)-M(m):m\ge2\}\).
* The mean has a secondary term
  \[
    \frac1N\sum_{n\le N}W(n)=b\log\log N+c_L+\mathbb E G_W+o(1)
    \quad(W=M,F).
  \]
  Here \(c_L\) is given in §5 and \(\mathbb E G_W\) is a convergent limit of finite rational averages. Also \(\mathbb E G_F>\mathbb E G_M\).
* For either \(G=G_W\), as \(t\to\infty\),
  \[
    \log\log\log \frac1{\Pr(G>t)}=t-B_1+o(1),
    \qquad B_1=\lim_{x\to\infty}(S_x-\log\log x).
  \]
  This concerns the limiting distribution. It gives no uniform tail estimate at \(t=t(N)\) on the integers.

We use [Mertens' estimates](https://arxiv.org/pdf/2606.17955v2#page=6), including \(V(t)=b/\log t+O(1/\log^2t)\), and \(\pi(t)\ll t/\log t\).

## 2. Monotone periodic approximations

For \(Y\le Z<n\), every newly appearing strict self-rough distance \(e\) is compatible with all earlier distances. A shared prime would divide their difference and be greater than \(e\). Thus append all such \(e\) with coefficient one to an optimum at \(Y\). Conversely restrict an optimum \(x\) at \(Z\) to \(Y\). Subtracting the change in \(L\) gives
\[
 0\le D^W_Z-D^W_Y\le
 \sum_{Y<d\le Z,\ P^-(n-d)\le d}\frac{x_d}{d}.                 \tag{1}
\]
In particular \(D^W_0=0\). Every prefix quantity depends only on \(n\bmod P(Y)\), since the strict test at \(d\) uses primes through \(d\). Thus each is defined for independent uniform residues \(r_p\bmod p\), by the Chinese remainder theorem, taking any representative \(n>Y\). Define \(G_W=\lim_Y D^W_Y(r)\) on this product space.

Taking \(Y=0\) in (1) and charging the least prime \(p\le d\) shows
\[
 D^W_Z\le \sum_{p\le Z}\frac1{p+(n\bmod p)}\le S_Z.          \tag{2}
\]
Indeed \(d\ge p+(n\bmod p)\), and the coefficient charged to \(p\) totals at most one. Equality with \(S_Z\) forces \(P(Z)\mid n\). In that class every prime distance \(p\le Z\) has \(P^-(n-p)=p\). All strict and all prime distances together are feasible, since the larger distance bounds every common prime from below. This gives equality for both optima.

For \(Y\) sufficiently large and \(d>Y\), put \(z_Y(d)=\max(Y,d/\log^2d)\) and
\[
 J_d(Y)=1_{\{z_Y(d)<P^-(n-d)\le d\}} .
\]
Equation (1) gives the deterministic inequality
\[
 D^W_Z-D^W_Y
 \le \frac{\pi(Y)}Y+\sum_{p>Y}\frac1{p\log^2p}
       +\sum_{Y<d\le Z}\frac{J_d(Y)}d.                      \tag{3}
\]
Indeed charge primes \(p\le Y\) by \(1/Y\), and \(Y<p\le d/\log^2d\) by \(1/(p\log^2p)\). The first two terms together are \(O(1/\log Y)\).

### Uniform mean tail on integers

For fixed \(d\), the number of \(d<n\le N\) with \(P^-(n-d)=p\) is at most \(C N/(p\log p)+1\). Divide by \(p\) and count integers through \(N/p\) without prime factors below \(p\), using [Li, Lemma 2.1(ii)](https://arxiv.org/pdf/2606.17955v2#page=5). On \(d/\log^2d<p\le d\) the sum of \(1/p\) is \(O((1+\log\log d)/\log d)\) by partial summation. Consequently
\[
 \frac1N\sum_{d<n\le N}J_d(Y)
 \ll\frac{1+\log\log d}{\log^2d}+\frac{d}{N\log d}.
\]
Divide by \(d\) and sum through \(N-1\). With \(R(Y)=(1+\log\log Y)/\log Y\), this proves
\[
 0\le\frac1N\sum_{n\le N}\bigl(D^W(n)-D^W_{\min(Y,n-1)}(n)\bigr)
 \ll R(Y),                                                    \tag{4}
\]
uniformly in \(N\), including \(N\le Y\) where the left side vanishes.

For fixed \(Y\) the truncated pair has the product-space distribution in the limit, by periodicity. Applying (4) first to the difference of two fixed truncations and then taking the larger truncation to infinity gives
\(\mathbb E(G_W-D^W_Y)\ll R(Y)\) by monotone convergence. In particular \(G_W\) is finite almost surely and
\[
 \mathbb E G_W=\lim_Y\frac1{P(Y)}
       \sum_{m=Y+1}^{Y+P(Y)} D^W_Y(m).
\]
By (4), bounded Lipschitz test functions give joint weak convergence, and the means converge too. The all-moment bounds in [Tails.md, (2)](analysis_upper/Tails.md) for \(W,L\) give uniform bounded moments of every order for \(D^W\) by subtraction and dyadic summation. A final incomplete interval can be bounded by the nonnegative moment sum on the full interval. Truncating each power and bounding the remainder by a higher moment gives convergence of moments, including mixed moments.

## 3. Conditional control and the support of the integrality gap

In the product space, **uniformly in the residues up to \(Y\)**,
\[
 \mathbb E(G_W-D^W_Y\mid r_p,\ p\le Y)\ll R(Y).              \tag{5}
\]
Let \(S_d^*\) indicate survival of the fixed classes at primes through \(Y\). The conditional expectation of \(J_d(Y)\) equals
\[
 S_d^*\frac{V(z_Y(d))-V(d)}{V(Y)}
 \ll S_d^*\,\frac{\log Y(1+\log\log d)}{\log^2d}.
\]
For \(D\ge Y\), at most \(O(D/\log Y)\) integers \(D<d\le 2D\) survive those classes. Use the Selberg square in [Tails.md, §1](analysis_upper/Tails.md) with \(Q=\lfloor Y^{1/3}\rfloor\), with one prescribed class per prime. Its cost is \(O(D/\log Y+Y^{2/3}\log^2Y)\) by CRT. Summing the last display with weight \(1/d\) over doubling blocks therefore costs \(O(R(Y))\). Now apply (3). This also proves the same bound for the conditional mean of the last term of (3) on its own.

Fix \(m\ge3\). Whenever \(Y\ge 2m,\ n>Y\) and \(n\equiv m\bmod P(Y)\), one has the exact identity
\[
 W_Y(n)= W(m)+\frac1{m+1}
      +\sum_{\substack{q\ \mathrm{prime}\\m\le q\le Y-m}}\frac1{m+q}.
                                                                    \tag{6}
\]
Indeed the first \(m-1\) distances have supports from the positive integers \(m-d\), with no extra constraints from primes through \(Y\). For \(d=m\) the support contains all primes through \(Y\). Move its mass to \(m-2\), of support \(\{2\}\), with larger weight. For \(d=m+1\) the support is empty. For \(d=m+k,\ 2\le k\le Y-m\), choose a prime \(q\mid k\). If \(q<m\), move this mass to distance \(m-q\), otherwise to \(m+q\). This shrinks the support or leaves it unchanged and weakly increases the weight. The capacity at \(q\) prevents overfilling even for consolidated fractional masses. Conversely the displayed extension is feasible. This proves (6).

Consequently \(F_Y(n)-M_Y(n)=F(m)-M(m)\) throughout this positive-probability class. By (5) and Markov's inequality, every open neighborhood of this finite gap has positive probability under \(G_F-G_M\), taking \(Y\) sufficiently large. Weak convergence then gives positive lower natural density on the integers, by approximating the neighborhood indicator from below by a bounded Lipschitz function. The zero gap at \(m=2\) also occurs at \(m=3\). Conversely the weak limit is supported on the closure of the finite values. The [matching certificates at 1328](gap/README.md) therefore give a strictly positive limiting mean gap. This rules out asymptotic exactness of the LP in mean. Whether the gap is unbounded remains unsettled.

### Explicit centers retaining a positive gap

There is also a deterministic lower transfer. Take \(m\ge3\) fixed, \(T\ge 2m\) and \(n=m+P(T)\). Then
\[
 F(n)-M(n)\ \ge\ F(m)-M(m)
 - (m-1)\frac{\log n}{T\log T}.
\]
To prove this, split an integral optimum at \(n\) into all distances \(d<m\), the later distances whose numbers have a prime factor below \(m\), and the rest. For the middle group assign each distance one such prime \(p\). Replace it by \(m-p\) at center \(m\), with support \(\{p\}\) and at least the same weight. The primes are distinct and unused among the first group, where \(d=m-1\) corresponds to 1 at center \(m\). The combined weight of these two groups is thus at most \(M(m)\).

Replace them instead by the fractional optimum at \(m\), keeping its distances at center \(n\). Primes through \(T\) on those distances are all below \(m\) and cause no conflicts with the last group. For each prime \(p>T\) on one of the first \(m-1\) distances \(d\), delete any last-group element sharing \(p\). Its distance exceeds \(d\) by a positive multiple of \(p\), so the loss is at most \(1/T\). Each \(n-d\) has at most \(\log n/\log T\) such primes, and no such prime hits two prefix distances. The resulting fractional packing proves the inequality. Since \(\log P(T)=O(T)\) by Chebyshev, the error tends to zero. Thus \(m=1328\) gives an explicit sequence with a positive lower limit of the LP gap. This says nothing directly about growth of the defect against \(S_{n-1}\).

## 4. Tail of the limiting premium

We strengthen (5) using independent coordinates. Fix all residues at primes through \(Y\). For \(Z=Y^2\) put \(B=\sum_{Y<d\le Z}J_d(Y)/d\). Changing one residue at \(p>Y\) can affect this sum only on two progressions, and only for \(d\ge p\). The harmonic mass on each is at most \((1+\log Z)/p\), by ordering its terms. Thus the sum of squares of the individual change bounds is \(O(\log^2 Y/Y)\). By [bounded differences](https://arxiv.org/pdf/1212.5796#page=1), (3) and the conditional mean estimate of §3, for an absolute \(C\) and all sufficiently large \(Y\),
\[
 \Pr\bigl(D^W_{Y^2}-D^W_Y>C R(Y)\mid r_p,\ p\le Y\bigr)
       \le \exp(-cY/\log^4Y).
\]
Here the excess above the conditional mean can be taken at least \(1/\log Y\). Iterate with \(Y_j=Y^{2^j}\), \(j\ge0\). The sum of \(R(Y_j)\) is \(O(R(Y))\), since the numerator grows only linearly in \(j\) and the denominator doubles. The exponents in the probability bound at least double for large \(Y\). The union bound therefore gives
\[
 \Pr(G_W>S_Y+C'R(Y))\le 2\exp(-cY/\log^4Y),
 \qquad \Pr(G_W\ge S_Y)\ge 1/P(Y),                          \tag{7}
\]
where the second estimate uses (2) on the zero residue class.

To invert, fix \(\varepsilon>0\) and use \(Y_\pm=\lfloor\exp(\exp(t-B_1\pm\varepsilon))\rfloor\). For large \(t\), \(S_{Y_-}+C'R(Y_-)<t<S_{Y_+}\). Inserting \(Y_-\) on the left of (7) and \(Y_+\) on the right, using \(\log P(Y_+)\le Y_+\log Y_+\), bounds the triple logarithm in §1 between \(t-B_1-\varepsilon+o(1)\) and \(t-B_1+\varepsilon+o(1)\). Send \(\varepsilon\) to zero.

## 5. Mean of the strict reference sum

For \(\Phi(x,y)=\#\{1\le a\le x:P^-(a)>y\}\) the exact mean is
\[
 \frac1N\sum_{n\le N}L(n)=\sum_{1\le d<N}\frac{\Phi(N-d,d)}{Nd}.
\]
Define
\[
 c_V=\lim_{X\to\infty}\left(\sum_{1\le d\le X}\frac{V(d)}d-b\log\log X\right),
 \qquad
 c_L=c_V+\int_1^\infty\frac{\omega(u)-b}{u}\,du,              \tag{8}
\]
where \(\omega\) is Buchstab's function. The first limit exists by Mertens with summable error and integral comparison. For the second use the rapid convergence to \(b\) in [Li, (2.3)](https://arxiv.org/pdf/2606.17955v2#page=4). In particular \(|\omega(u)-b|\ll 1/u\) for \(u\ge2\).

For \(d\le\sqrt N\), replacing \(N-d\) in the count by \(N\) costs \(O(N^{-1/2})\) overall. For \(2\le d\le\sqrt N\), with \(H=\log N\), the [uniform Buchstab estimate for \(u\ge2\) of Fan and Pomerance](https://arxiv.org/pdf/2306.03339#page=1) gives
\[
 \frac{\Phi(N,d)}N-V(d)
 =\frac{\omega(H/\log d)-b}{\log d}+O(1/\log^2d).
\]
For each fixed \(d\) the remainder tends to zero by periodicity and \(\omega(u)\to b\). Its contribution with weight \(1/d\) thus vanishes by dominated convergence. The \(d=1\) difference is zero. For the displayed main difference, on \(N^{1/A}<d\le\sqrt N\) with \(A>2\) fixed, harmonic Riemann sums with variable \(s=\log d/H\) give the limit \(\int_2^A(\omega(u)-b)\,du/u\), using \(u=1/s\). In detail, \(1/(Hd)\) differs from the mesh \(\log(1+1/d)/H\) by \(O(1/(Hd^2))\), and the integrand \((\omega(1/s)-b)/s\) is continuous there. The remaining part \(2\le d\le N^{1/A}\) costs \(O((1+\log(N^{1/A}))/H)\). Let \(A\) tend to infinity. The contribution of the small distances is consequently
\[
 b\log\log N-b\log 2+c_V+\int_2^\infty(\omega(u)-b)\,du/u+o(1).
\]

For \(d>\sqrt N\), the survivors through \(N-d\) consist only of 1 and primes above \(d\). The unit costs \(O(\log N/N)\). Replacing the prime count by \(\pi(N)\) loses at most \(\pi(d)+\pi(N)-\pi(N-d)\) per \(d\). The weighted first error totals \(O(1/\log N)\) after division by \(N\). For the second, split at \(d=\eta N\) with \(0<\eta<1\) fixed. At smaller \(d\) use the bound \(d\) for an aggregate at most \(\eta\). At larger \(d\) use \(\pi(N)\) for an aggregate \(O_\eta(1/\log N)\). Send \(\eta\) to zero. The prime number theorem gives a limit of \(1/2\) for this range. Since \(\omega(u)=1/u\) for \(1\le u\le2\), we have \(\int_1^2(\omega-b)\,du/u=1/2-b\log 2\). This proves (8) and the mean expansion in §1.

The claims in this note use ordinary analytic proofs. See [the Lean scope table](README.md#lean-scope) for the finite and conditional steps checked in Lean.
