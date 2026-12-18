# From the normalized shear bound to the original measurable-set problem

This is a reconstruction of the geometric and summation steps of Ziyang Qin's
[Lean proof](https://github.com/humanfia/math/tree/c037b16badc8e16c837b85910d387ff23b7449fc/erdos/erdos_352-lean4.35.0-rc3),
with a simplification for indicators. The argument here is conditional only on the
normalized estimate below. We state its precise normalization so its constant
can be checked separately.

Let \(a>0\) be the target triangle area and put \(h=2a\). All measures below
are Lebesgue measures. Write \(e(t)=\exp(2\pi i t)\) and
\[
 \widetilde f(x,\xi)=\int_{\mathbb R} f(x,y)e(-y\xi)\,dy,\quad
 E(f)=\iint w(|\xi|)|\widetilde f(x,\xi)|^2\,dx\,d\xi,
 \quad
 w(u)=\min(u^{1/100},u^{-1/100})\quad(u>0),\quad w(0)=0.
\]
We need only \(f,g\) that are indicators of bounded Borel subsets of the
plane with first coordinates in \(I=[0,1)\) and \(J=[r,r+1)\), respectively,
where \(r=2\) or \(3\). For \(\ell=(m,b)\) let \(L_x=b+mx\),
\(Rf(\ell)=\int f(x,L_x)\,dx\), \(Z=\{\ell:Rf(\ell)=Rg(\ell)=0\}\), and set
\[
 P(f,g)(\ell)=
 \iint_{I\times J} d\, f(x,L_x-1/d)g(u,L_u-1/d)\,dx\,du,\qquad d=u-x.
\]
The analytic input is the following bound for a finite absolute \(C\ge0\),
using \(d\ell=dm\,db\).
\[
                 \int_Z |P(f,g)|\,d\ell\le C\sqrt{E(f)E(g)}.             \tag{1}
\]
Qin uses the double difference obtained by subtracting \(f(x,L_x)\) and
\(g(u,L_u)\) from the respective factors. For these indicators the two versions
agree on \(Z\). Indeed both subtracted functions vanish almost everywhere
in their own horizontal variable for each \(\ell\) in \(Z\). Their products
with the other bounded factors therefore vanish almost everywhere in
\(I\times J\). In particular neither version requires choosing an exceptional
family of lines simultaneously for different representatives. We use the
actual Borel sets throughout.

## Why the integral measures all the pairs

Suppose the union of these two Borel pieces contains no triangle of area
\(1/2\). At any \(\ell\) where \(P(f,g)(\ell)>0\) there exist \(x,u\)
for which the two shifted points belong to the pieces. For every real \(v\)
the determinant for these points and \((v,L_v)\), in that order, is
\[
 d\big(m(v-x)+1/d\big)-md(v-x)=1.
\]
Consequently the whole unshifted line misses both pieces, so \(\ell\in Z\).
This is a pointwise implication about the actual points of the sets.
All displayed integrals here involve Borel integrands, and the parameter
integrals are Borel by Tonelli. For fixed \(x,u\) the map
\((m,b)\mapsto (L_x-1/d,L_u-1/d)\) is affine with absolute Jacobian \(d>0\).
Tonelli and affine change of variables give the finite identity
\[
 \int_Z P(f,g)\,d\ell
 =\int_{\mathbb R^2}P(f,g)\,d\ell
 =\Big(\iint f\Big)\Big(\iint g\Big).
\]
Thus (1) bounds the product of the two areas.

## Removing the normalization

Let \(K\subset\mathbb R^2\) be compact and avoid all triangles of area \(a\).
For \(k,i\in\mathbb Z\) take \(\lambda=2^k\), \(I_{ki}=\lambda[i,i+1)\),
\(K_{ki}=K\cap(I_{ki}\times\mathbb R)\), \(m_{ki}=|K_{ki}|\), and
\[
 E_{ki}=\int_{I_{ki}}\int_{\mathbb R}
 w(h|\xi|/\lambda)|\widetilde{\mathbf1_K}(x,\xi)|^2\,d\xi\,dx .
\]
For any pair \(i,j=i+r\), \(r\in\{2,3\}\), apply the map
\[
 (x,y)\longmapsto(X,Y)=(x/\lambda-i,\lambda y/h).
\]
Its Jacobian \(1/h\) makes the target \(1/2\) and the horizontal windows
\(I,J\). For \(f\) the indicator of the image of \(K_{ki}\), one has
\(\widetilde f(X,\eta)=(\lambda/h)\widetilde{\mathbf1_{K_{ki}}}
(\lambda(X+i),\lambda\eta/h)\). Changing variables in the energy gives
\(E(f)=E_{ki}/h\), and likewise \(E(g)=E_{kj}/h\). Therefore
\[
                      m_{ki}m_{kj}\le Ch\sqrt{E_{ki}E_{kj}}.           \tag{2}
\]

## Summing the energies

At any \(s>0\) choose \(n\) with \(2^n\le s<2^{n+1}\).
For \(k\le n\) bound \(w(s/2^k)\) by \(2^{-(n-k)/100}\),
and for \(k\ge n+1\) use \(2^{-(k-n-1)/100}\).
Their sum is at most
\[
 B=\frac{2}{1-2^{-1/100}}<300,
\]
where the last inequality follows by \(150^{100}<2\cdot149^{100}\).
At \(s=0\) every term vanishes. By partition in \(x\) at each scale, Tonelli,
and one-dimensional Plancherel in \(y\),
\[
                 \sum_{k,i}E_{ki}\le B\iint|\mathbf1_K|^2=B|K|.       \tag{3}
\]
The functions are measurable by parameter integration and each vertical
slice is bounded and supported in a common compact interval.

## Summing the pairs

For \(x<u\) there is a largest \(k\in\mathbb Z\) with
\(\lfloor u/2^k\rfloor-\lfloor x/2^k\rfloor\ge2\).
All sufficiently small scales work, and all scales larger than \(u-x\)
fail. Since the parent indices differ by at most one, the two indices at
this \(k\) differ by either two or three. This gives a cover of \(x<u\).
Disjointness of the cover is unnecessary. The four-dimensional measure of pairs
in \(K^2\) with the same first coordinate is zero by Fubini. The remaining
pairs split equally between the two orders by symmetry. For each fixed
\(k,r\), \(\sqrt{E_{ki}E_{k,i+r}}\le(E_{ki}+E_{k,i+r})/2\).
Using countable subadditivity and (2)–(3) now gives
\[
 \frac{|K|^2}{2}
 \le\sum_{k,i,\ r\in\{2,3\}}m_{ki}m_{k,i+r}
 \le 2Ch\sum_{k,i}E_{ki}\le 2ChB|K|.
\]
Hence \(|K|\le 4ChB=8CaB\le2400Ca\), with the zero case immediate.

Any Lebesgue-measurable avoider \(A\) satisfies the same bound by
inner regularity on bounded squares and continuity from below on an
increasing exhaustion of the plane. This also rules out an infinite
measure avoider. For the exact \(\ge\) quantifier and target \(a=1\),
\(c=2400C+1\) suffices. Nothing in this deduction claims any optimality.
