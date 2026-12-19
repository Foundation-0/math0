# What the one-vertex determinant density can detect

The proof of the main theorem uses variation in the choice of vertex. Here
is a separate check of the proposed pinned approach, including unbounded
sets of finite measure. The issue is the lack of a positive lower bound
at the prescribed value when the vertex is fixed.

Let \(B\subset\mathbb R^2\) have finite Lebesgue measure \(M\). Take a
Borel subset of the same measure, using its indicator \(f\). Write
\(e_\theta=(\cos\theta,\sin\theta)\), \(n_\theta=(-\sin\theta,\cos\theta)\)
for \(0\le\theta<2\pi\), with ordinary angular measure, and
\[
 L(\theta,s)=\int_{\mathbb R} f(x e_\theta+s n_\theta)\,dx.
\]
The signed determinant pushforward of \(f(u)f(v)\,du\,dv\) has density
\[
 T(t)=\int_0^{2\pi}\int_0^\infty
       f(r e_\theta)L(\theta,t/r)\,dr\,d\theta .
\]
Indeed \(u=r e_\theta\), \(v=x e_\theta+s n_\theta\) give determinant
\(rs\), with \(r\,ds=dt\) cancelling the polar factor. The zero vector
in the first variable has measure zero. Applying Tonelli to nonnegative
test functions proves the density formula and \(\int T=M^2\).

One has \(\iint L^3\le6M^2\). Expand the cube, order its three
longitudinal coordinates as \(a<b<c\) and bound the integral in \(b\)
by \(c-a\). Ties are null. The absolute Jacobian of
\[
 (\theta,s,a,c)\longmapsto
 (a e_\theta+s n_\theta,c e_\theta+s n_\theta)
\]
is \(c-a\), as seen by taking derivatives in the rotated frame. Every
distinct ordered pair occurs once, with direction from the first to the
second point. The angular seam can be omitted since its image consists of
pairs of equal second coordinate, a null set. This proves the bound by
change of variables and Tonelli.

For \(t\ne0\), substitute \(s=t/r\). Then \(T(t)=\iint L H_t\), with
\[
 H_t(\theta,s)=\mathbf1_{st>0}\,|t|s^{-2} f((t/s)e_\theta),
 \qquad
 \iint H_t^{3/2}=|t|^{-1/2} M.
\]
Set \(H_t(\theta,0)=0\). On each half-axis,
\(H_t(\theta,s)=|t|^{-1} H_{\operatorname{sgn}(t)}(\theta,s/|t|)\).
Dilation is strongly continuous in \(L^{3/2}\), by approximation with
continuous compactly supported functions and local boundedness of the
dilation norms for positive dilation factors. Thus Hölder gives continuity
away from zero and
\[
 T(t)\le 6^{1/3} M^{4/3}|t|^{-1/3}\le 2 M^{4/3}|t|^{-1/3}.
\]
The continuous representative there is independent of the chosen Borel
subset since equal densities almost everywhere with continuous versions
agree everywhere on that open set. If \(T(t)>0\) there is an actual
determinant pair in the Borel subset by the integral formula. For
\(M>0\), integrating the squared upper bound on \(|t|\le M\) gives
\(24 M^3\). On its complement use \(T^2\le 2M T\). Consequently
\(\|T\|_2^2\le 26 M^3\), also true for \(M=0\).

To see why positivity at 2 cannot follow from the size of \(B\) for this
pin, let \(k\) be a positive integer. Include the ball about zero of
radius \(1/(100k)\), and take all points \((r,rz)\) with
\[
 1<r<2,\qquad z\in\bigcup_{i=0}^{k-1}(10i,10i+1/4).
\]
These sectors contribute \(3k/8\) by Jacobian \(r\). Two sector
points have determinant \(rr'(z'-z)\). In a single sector its modulus
is less than one, and in different sectors it exceeds \(10-1/4\).
Every sector point has norm at most \(2+20k\le22k\), so a pair
involving the ball has determinant of modulus less than one. This gives
\(T(2)=0\) with the pin in the interior, for arbitrarily large measures.
It leaves triangles with three freely chosen vertices unrestricted.
