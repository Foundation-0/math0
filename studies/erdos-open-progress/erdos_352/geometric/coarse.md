# The low and mixed frequency bounds

Use the notation of [global.md](global.md). This reconstructs the low
frequency part of [Qin's approach](https://github.com/humanfia/math/tree/c037b16badc8e16c837b85910d387ff23b7449fc/erdos/erdos_352-lean4.35.0-rc3)
directly on the shifted product. A derivative in the first abscissa costs
a second power of the low frequency. This allows a proof without a further
decomposition of the low band into intervals of unit width.

Take an even \(C^4\) cutoff \(\chi\) on the line, equal to one on
\([-1,1]\), supported in \([-2,2]\), satisfying \(0\le\chi\le1\),
with derivatives through order four bounded by \(2^{40}\).
For example on \(1\le |t|\le2\) use
\[
 1-630\int_0^{|t|-1} s^4(1-s)^4\,ds.
\]
The total integral before the factor \(630\) is \(1/630\).
The zeros of order four at both endpoints give the required matching.
The positive-order derivative bounds follow from \(630\cdot16\cdot8^3<2^{40}\)
by expanding the integrand. Define \(g_{\le H}\) by multiplying its
vertical transform by \(\chi(\xi/H)\), and likewise for \(f\).
Let \(N\ge2\), \(H\ge1\), and suppose \(F_N\) is supported horizontally
in \(I\), in \(L^2\), with vertical frequencies \(N/2\le|\xi|\le2N\).
We prove
\[
\begin{aligned}
 \int_Z|P(f_{\le1},g_{\le1})| &\le 2^{120}\sqrt{E(f)E(g)},\\
 \int_Z|P(F_N,g_{\le H})| &\le
 2^{200}H^2N^{-1/2}\|F_N\|_2\sqrt{E(g)}.                   \tag{4}
\end{aligned}
\]
The mixed estimate in the other order follows from horizontal reflection
\(x\mapsto r+1-x\), swapping the factors. This takes
\((m,b)\mapsto(-m,b+(r+1)m)\), an absolute-Jacobian-one change of
variables. The gap \(d\) is unchanged. Switching horizontal endpoints of
the half-open intervals changes integrals only over null sets.

## A positive majorant on the zero set

Write \(K(t)=(2/\pi)(1+t^2)^{-2}\), and \(Sg=K*_y g\). The kernel has
integral one and first absolute moment \(2/\pi\), by the substitution
\(t=\tan\theta\) for the former and \(v=1+t^2\) for the latter.
In particular \(|\widehat K(\xi)-1|\le\min(2,4|\xi|)\).
For each fixed \(m\), horizontal support of length one gives
\(\|Rg(m,\cdot)\|_2\le \|g\|_2\) by Cauchy–Schwarz, and
\[
 \mathcal F_b(Rg)(m,\xi)=\int \widetilde g(x,\xi)e(mx\xi)\,dx .
\]
Fubini applies directly for \(g\) and \(Sg\), which are in \(L^1\)
as well. Plancherel first in \(b\), then for the transform in \(x\)
with variable \(-m\xi\) when \(\xi\ne0\), gives
\[
 \|\mathbf1_Z RSg\|_2^2\le \|R(Sg-g)\|_2^2
 =\iint \frac{|\widehat K(\xi)-1|^2}{|\xi|}
                    |\widetilde g(x,\xi)|^2\,dx\,d\xi
 \le 16 E(g).                                             \tag{5}
\]
The frequency \(\xi=0\) may be omitted by Tonelli. The last inequality
uses \(16|\xi|\) below one and \(4/|\xi|\) above one. The same estimates
hold for \(f\).

Put \(k=\mathcal F^{-1}\chi\). The \(L^1\) norms of \(\chi\) and
\(2\pi i s\chi(s)\) and their fourth derivatives are at most \(2^{48}\).
Indeed \(4\cdot8(2+4)2^{40}<2^{48}\) bounds each by the product rule.
Four integrations by parts give
\[
 \max(|k(v)|,|k'(v)|)\le 2^{48}\min(1,|v|^{-4})
                  \le2^{50}(1+v^2)^{-2},
\]
using the first bound \(2^{48}\) alone at zero. For \(0\le\delta\le1\),
\(1+t^2\le3(1+(t-\delta)^2)\). Hence both
\(|k(H(t-\delta))|\) and \(|k'(H(t-\delta))|\) are at most \(2^{55}K(t)\).
The kernel of the cutoff is \(Hk(Ht)\). Since \(g\ge0\), for fixed
\(u,\ell\) and \(x\in[0,1]\) the function
\[
 A(x,u,\ell)=(u-x)g_{\le H}(u,L_u-1/(u-x))
\]
therefore satisfies
\[
 |A(x,u,\ell)|,\ |\partial_x A(x,u,\ell)|
                       \le 2^{58}H^2 Sg(u,L_u).           \tag{6}
\]
Here \(1\le d\le4\), \(|\partial_x(1/d)|\le1\), and \(1+4\le8\).
All smoothed functions are evaluated via the absolutely convergent
convolutions of bounded Borel sections. Differentiation under the
integral is justified by boundedness of the differentiated kernel and
compact vertical support of the section. Using the corresponding
undifferentiated estimates at \(H=1\) on both factors and \(d\le4\)
gives the first inequality of (4) by (5) and Cauchy–Schwarz, since
\(4\cdot 2^{110}\cdot16\le2^{120}\).

## A uniform local bound for the high projection

For a horizontal subinterval \(D\subseteq[0,1]\) use
\[
 h_D(\ell)=\int_D F_N(x,L_x)\,dx,\qquad
 U_{u,D}(\ell)=\int_D F_N(x,L_x-1/(u-x))\,dx .
\]
All such integrals can use the representative obtained by vertical
Fourier inversion on the band, setting the null exceptional \(x\)-sections
to zero. This gives an integrable majorant in \(x\), independent of the
ordinate, by Cauchy–Schwarz on the finite band and then on \(I\).
Changing the original representative does not change the output almost
everywhere by translations in \(b\) and Fubini on bounded \(m\)-intervals.

Taking the \(b\) transform and changing \(x\) to \(\omega=x\xi\)
in the inverse transform in \(m\) gives
\[
 \widehat h_D(\omega,\xi)
   =|\xi|^{-1}\mathbf1_D(\omega/\xi)\widetilde F_N(\omega/\xi,\xi),
 \qquad
 \widehat U_{u,D}(\omega,\xi)
   =e(-\xi/(u-\omega/\xi))\widehat h_D(\omega,\xi)
\]
on this support, both zero elsewhere. These identities also follow by
ordinary inverse integration because the transformed expressions are
\(L^1\) by the finite band and the bounded horizontal window. They are
\(L^2\), with
\(\|h_D\|_2\le (2/N)^{1/2}\|F_N\|_2\) by change of variables and Plancherel.

Let \(Q_z=z+[0,1)^2\), \(z\in\mathbb Z^2\). We claim
\[
 \left(\sum_z\sup_{u\in J}\|\mathbf1_{Q_z} U_{u,D}\|_2^2\right)^{1/2}
                  \le 2^{121}\|h_D\|_2.                  \tag{7}
\]
On the support of \(\widehat h_D\) extend the multiplier to
\[
 M_u(\omega,\xi)=\chi(2p-1)(1-\chi(4\xi/N))\,e(-\xi/(u-p)),
                    \qquad p=\omega/\xi ,
\]
setting it to zero off \(-1/2\le p\le3/2,\ |\xi|\ge N/4\). This agrees
on that support, since \(p\in[0,1]\), \(|\xi|\ge N/2\). It is \(C^2\)
across the cutoffs, and \(u-p\ge1/2\) on their joint support.
For either coordinate derivative \(\partial\), one has
\[
 |\partial p|\le2/|\xi|,\quad
 |\partial^2p|\le4/|\xi|^2,\quad
 |\partial(\xi/(u-p))|\le10,\quad
 |\partial^2(\xi/(u-p))|\le96/|\xi|.
\]
The last inequality follows by bounding the three terms by
\(16/|\xi|,16/|\xi|,64/|\xi|\).
As \(|\xi|\ge1/2\), the three factors in \(M_u\) and their first
and second pure partial derivatives are bounded, respectively, by
\(2^{47},2^{43},2^{15}\). For the first use
\((2\cdot4)^2+2\cdot16\le2^7\), for the second \(4/N\le2\),
and for the exponential \(8\cdot192+64\cdot100<2^{15}\).
By Leibniz each full bound is at most \(2^{109}\), allowing nine terms.

Let \(T_u\) have multiplier \(M_u\), so \(U_{u,D}=T_u h_D\).
For \(v\) supported in \(Q_z\), translation to \(z=0\) and Plancherel give
\[
 \|(1+|\ell-z|^2)T_u^*v\|_2\le 2^{115}\|v\|_2 .
\]
Indeed for \(z=0\), \(\|\partial^j \widehat v\|_2\le(2\pi)^j\|v\|_2\)
for \(j=0,1,2\) on either coordinate. The norm of
\((2\pi)^{-2}\partial^2(\overline{M_u}\widehat v)\)
is at most \(4\cdot2^{109}\|v\|_2\) by the product rule.
Sum this over the two coordinates and add the zeroth term.
The moment identity follows in \(L^2\) from the distributional Fourier
derivative identity, since these derivatives are in \(L^2\).
Translation is permitted because a Fourier multiplier commutes with it.
Duality now bounds
\(\|\mathbf1_{Q_z}T_u h_D\|_2\le2^{115}\|h_D/(1+|\ell-z|^2)\|_2\)
uniformly in \(u\). For every \(\ell\),
\[
 \sum_{z\in\mathbb Z^2}(1+|\ell-z|^2)^{-2}
 \le1+8+\sum_{j\ge2} 8j(4/(3j))^4
 \le 73<128.
\]
Use the nearest lattice point coordinatewise, then the \(8j\)
points at max-norm distance \(j\) from that center. For \(j\ge2\)
their distance to \(\ell\) is at least \(j-1/2\ge3j/4\).
Use \((4/3)^4\le4\) and \(\sum j^{-3}\le2\). Tonelli proves (7).

## Integrating the mixed term

On each \(Q_z\), any two lines have ordinate difference at most five
for \(u\in J\). If \(|v-w|\le5\), then
\(1+w^2\le52(1+v^2)\), giving \(K(v)\le2^{12}K(w)\).
Positivity thus compares \(Sg(u,L_u)\) for all \(\ell\in Q_z\)
by this same factor. Set \(W(u,\ell)=Sg(u,L_u)\) and \(B_z=Z\cap Q_z\).
For fixed \(u\) use Cauchy–Schwarz on \(B_z\) to get
\[
 \int_{B_z}\int_J |U_{u,D}|W(u,\ell)\,du\,d\ell
 \le |B_z|^{1/2}\sup_{u\in J}\|\mathbf1_{Q_z}U_{u,D}\|_2
                         \int_J\sup_{\ell\in Q_z}W(u,\ell)\,du.
\]
The final supremum is measurable by continuity in \(\ell\), using a
countable dense subset. The final integral times \(|B_z|^{1/2}\)
is bounded by \(2^{12}\|\mathbf1_{B_z} RSg\|_2\) by the comparison,
also in the zero-measure case. Summing in \(z\) by Cauchy–Schwarz,
(7), (5), and the norm bound on \(h_D\), gives at most
\[
      2^{12+121+2+1} N^{-1/2}\|F_N\|_2\sqrt{E(g)}.
\]

Finally,
\(A(x,u,\ell)=A(0,u,\ell)+\int_0^1\mathbf1_{x\ge s}
\partial_s A(s,u,\ell)\,ds\).
Insert this into \(P(F_N,g_{\le H})\) and integrate in \(x\) first.
For each fixed line this interchange is absolutely integrable by the
majorant for \(F_N\), boundedness of \(Sg\) and (6). It gives the
preceding estimate once with \(D=I\) and once integrated in \(s\)
with \(D=I\cap[s,1]\). All absolute-value bounds use Tonelli.
Multiplying by \(2\cdot2^{58}H^2\) proves (4) with room to spare,
as \(12+121+2+1+1+58=195\).
