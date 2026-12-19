# Localising the quadrature by the first crossing

Let $I=[-1/2,1/2]$, $K_z(t)=e^{-2\pi izt}$, $S(z)=\int_I K_z(t)\,dt$ and $G_\nu=S-\widehat\nu$. Write

$$
M=\frac{10^{12}}{749999999769},\qquad
\tau=\frac14,\qquad
\delta=\frac{231}{10^{12}},\qquad
\beta=1-\frac1M=\tau+\delta,\qquad \epsilon=10^{-6}.
$$

I use the nested certificate of [Tomar, Section 6 and Appendix B](https://hexagonmath.org/pdf/2611.00395v1) and the two-frequency replacement argument of [Kirschenman](https://github.com/willk30/optimization-certificates/blob/c1ead4cfdde623a57d3a60f8b8abe56337095927/c1d-lower/PROOF.md#quantitative-transfer-from-the-published-nested-certificate). [Tiruviluamala](https://github.com/theslyprofessor/opt-certs-2026-12/tree/60e0f649326471dcabdcb41126161139123e6f12/C_1d_v1) observed that the contact polynomial is a square and restricted removal to a centred interval. Here the crossing itself determines the interval, and the change to mass coordinates gives the sharp cell constant.

## 1. The replacement needed

The zero-integral case is immediate. Otherwise normalise $\int f=1$ and suppose $|g|\le M$ almost everywhere for $g=f*f$. Then

$$
d\omega=(1-g/M)\,dt\quad(t\in I),\qquad
0\le\omega'\le2,\qquad \omega(I)=\beta,\qquad G_\omega=\widehat f^{\,2}/M .
$$

All Fourier transforms here are entire by compact support. On the circle $|z-21/20|=3/5$, $S$ has no zero and winding one. The straight segment from $S$ to $G_\omega$ must meet zero somewhere on this boundary since the square has even winding whenever it has no boundary zero. Thus
$\widehat\omega(z_0)=\sigma S(z_0)$ for some $\sigma\ge1$.

Let $T$ be the union of the auxiliary ellipse boundaries in [the header](header.json). For each $z_1\in T$ we will construct a positive measure $\nu$ of mass $\tau$ on $I$ such that

$$
\widehat\nu(z_j)=\widehat\omega(z_j)\quad(j=0,1),\qquad
|\widehat\nu(p)-\widehat\omega(p)|<\epsilon\quad(p\in T).
\tag{1}
$$

The measure can depend on $z_1$. To see why this suffices, use Tomar's Definitions 6.6 and 6.11 and Lemmas 6.5, 6.9 and 6.10. The initial crossing of any replacement excludes type E and gives the required root localisation on a type H arc. The certificate has no pinned values. Retain the actual locations and multipliers of the successive crossings of $\omega$. At an arc split keep the half containing the retained location. Every replacement lies in the resulting node set because each retained location costs less than $\epsilon$. This precludes an empty node.

At a witness with measure $\eta$, deform its odd loop $G_\eta$ to $G_\omega$. For some $z_1$ on that tile and $b\ge0$ we have $G_\omega(z_1)=-bG_\eta(z_1)$, including the case of a boundary zero. Use (1) for this $z_1$. A convex combination of $\nu$ and $\eta$ now has $G(z_1)=0$, which rules out every separated arc containing $z_1$. Take a child containing that location. Record the equality for $\omega$, so the next replacement starts with the full tolerance again. This descent cannot continue in a finite tree. The inductive predicate `Barrier` in Lean records this argument after fixing the crossings, with `hit` for an exact value and `near` for a tube condition.

**Input from the archive.** I use the reported validation of all 2,048 parts and their common coverage in the proof of Tomar's Theorem 1.3. The numerical conclusion $4/3$ alone would be insufficient here. The [format](https://github.com/tejasvi/autocorrelation-lower-bounds/blob/bfabb085b8c4725d2f3f1002341bdeb592cf8979/signed/nested/FORMAT_NESTED.md) specifies the node properties just used. I checked the compressed part `cert_t25_sub_000.json.gz` in [the archive](https://doi.org/10.5281/zenodo.23715661) against the [v13 manifest](https://github.com/tejasvi/autocorrelation-lower-bounds/blob/bfabb085b8c4725d2f3f1002341bdeb592cf8979/signed/nested/PARTS_SHA256SUMS). Its SHA-256 is `fcab49afcbbfce900a814dd97828755bf3546645740d0d251f37f5171f79e30b`. Removing `arcs` and indenting by two spaces gives the included header with 26 names for 23 distinct ellipses.

## 2. Locating the mass

Reflect the spatial variable for a lower-half crossing. This conjugates the frequency argument and leaves all the bounds below valid. Write $z_0=x+iy$ with $y\ge0$. The circle gives $|z_0|^2=2.1x-0.7425$.

Each literal row of `windows` gives the endpoints of an $x$ interval, an upper bound for $y$, the inner and outer endpoints $b,a$ of a spatial interval, the number $n$ of copies, a mass floor $m$, two direction coefficients, then eight cut counts and eight earlier-frequency bounds. Frequencies, spatial endpoints and mass are in thousandths. The window is $J=[b,a]$ if $n=1$ and $J=[b,a]\cup[-a,-b]$ if $n=2$.

The first certificate proves $x>1$ and $\omega(J)>m$ on each applicable row. For instance, $1.15\le x\le1.175$ forces mass greater than $0.059$ on $[0.130,0.344]$. Here is the calculation.

For direction $(d,e)$ use $F(t)=\Re((d+ie)K_{z_0}(t))/(|d|+|e|)$. If $\int_I F\,dt$ exceeds the supremum of $\int F\,d\omega$ over measures of density at most two, mass $\beta$ and window mass at most $m$, and also exceeds zero, a crossing with that window mass is impossible. The check for $x\le1$ drops the window restriction altogether.

Parametrise the upper circle by the two arcs

$$
z(s)=\frac{21}{20}\ \pm\frac35\frac{1-s^2}{1+s^2}
+i\frac65\frac{s}{1+s^2},\qquad 0\le s\le1 .
$$

Use 512 equal subdivisions on each. Test both ends of every subarc meeting a given row, with the same direction at both ends. For the exclusion test choose from $(d,10)$ and $(10,e)$ with coordinates from 0 to 10. Because the test is linear for a fixed measure, the endpoint bounds apply to the chord for every admissible measure.

Interpolate also in $t$ on the grid of spacing $1/1000$. Each segment gives two endpoint slots. Lebesgue mass contributes $1/2000$ per slot, while a density at most two contributes at most $1/1000$ per slot. Endpoints of $J$ lie on this grid. In units of $1/1000$, keep only the largest $1000m$ inside scores, merge with the outside scores and take the largest 250, padding with zeros. This bounds every fractional allocation of at most 250 units by filling the highest scores first. The leftover $\delta$ costs at most $7\delta$. The zero padding also ensures the comparison integral is positive.

For clarity, the uniform error allowance in `primary` is

$$
(1+0.251)\left(\frac{800}{8\cdot1000^2}+
\frac{160}{8\cdot512^2}+10^{-12}\right)+7\cdot10^{-9}.
$$

Indeed $|K|<7$, $|z|\le1.65$, $|z'|\le1.2$, $|z''|\le2.4$ give second derivative bounds 800 in space and 160 in the arc parameter. Linear interpolation costs at most the second derivative bound times the squared mesh divided by eight. The two costs add since interpolation preserves the uniform norm bound.

The verifier brackets $\pi$ by Machin's identity and alternating arctangents. At scale $U=10^{20}$ the exponent for a spatial step has magnitude below $0.011$ and input error below $4/U$. The degree-ten Taylor tail is below $1/U$. Each complex Horner step rounds by less than $2/U$ and multiplies the preceding error by at most $0.011$. Including the input change, the computed step has error below $20/U$. Its norm is at most $1.012$. Starting at zero and multiplying outwards at most 500 times gives error at most $142\cdot500\cdot1.012^{500}/U<10^{-12}$, using $7\cdot20+2=142$. All 1,051 comparisons clear the allowance by more than $0.0000069$.

## 3. Centring the exponential determinants

Fix $z_1\in T$. The four exponents $\Lambda$ are $-2\pi iz_j$ and their complex conjugates for $j=0,1$. They are distinct since the real frequency ranges are disjoint and positive. Use $R=\sum|\Re\lambda|$, $Q=\sum(\Im\lambda)^2$, $V=\sum(\Re\lambda)^2$ over $\Lambda$. On a cell of length $h$ put $H=hR$.

I use Kirschenman's [exponential determinant identity](https://github.com/willk30/optimization-certificates/blob/c1ead4cfdde623a57d3a60f8b8abe56337095927/c1d-lower/PROOF.md#exponential-determinants-on-short-intervals). With $\Delta$ the Vandermonde product, it reads

$$
D_l(s;\xi)=\frac{\prod_{j=0}^{l-1} j!\,\det(e^{s_i\xi_j})}{\Delta(s)\Delta(\xi)}
=\mathbb E\exp\left(\sum_j \xi_j B_j\right).
$$

The law depends only on the nodes $s$. Each $B_j$ lies between their extremes, and $\sum B_j=\sum s_j$. These follow from successive differences of interlacing level sums in that identity. Symmetry gives $\mathbb E B_j=\bar s$. For any real vector $d$, subtracting its mean and using the second-order coefficient of the same identity gives

$$
\mathbb E\left(\sum d_j(B_j-\bar s)\right)^2
=\frac{\sum(d_j-\bar d)^2\sum(s_i-\bar s)^2}{l^2-1}
\le\frac{l h^2\sum d_j^2}{4(l^2-1)}.
$$

These identities extend to confluent nodes by continuity. Take $\xi=\Lambda$ or $(\Lambda,0)$ according as $l=4$ or 5. Set $A+i\theta=\sum\xi_j(B_j-\bar s)$. The two coordinates for each conjugate pair have equal real coefficients. Their sum after centring is $2(l-2)/l$ times the difference of the pair mean and the mean of the other coordinates. Consequently

$$
|A|\le (l-2)H/l,\qquad
c_l=1-e^{(l-2)H/l}\frac{lh^2Q}{8(l^2-1)}.
$$

Since $\mathbb E e^A\ge1$ and $\cos\theta\ge1-\theta^2/2$, the centred determinant is at least $c_l\mathbb E e^A$. It is real by conjugation. Both $c_l$ are positive in the certificate. At order four, Taylor's inequality $e^A\le1+A+e^{H/2}A^2/2$ also bounds the centred determinant above by $1+e^{H/2}h^2V/30$. Adding a fifth node shifts the mean by at most $h/5$. Restoring the removed exponential factors therefore gives

$$
\frac{D_5((s,t);(\Lambda,0))}{D_4(s;\Lambda)}
\ge \frac{c_5}{D},\qquad
D=e^{H/5}(1+e^{H/2}h^2V/30).
\tag{2}
$$

## 4. Removing mass on a cell

Cut each component of $J$ into $k$ equal cells, using the row's count for the band of $z_1$. The cell length is $h=(a-b)/k$. Retain $\omega$ unchanged elsewhere. On a cell of positive mass $w$ take a minimum-mass positive measure $\eta$ matching the four exponential moments of the restriction. For a zero-mass cell take zero.

Here are the details of the quadrature step, following [Kirschenman](https://github.com/willk30/optimization-certificates/blob/c1ead4cfdde623a57d3a60f8b8abe56337095927/c1d-lower/PROOF.md#a-positive-quadrature-removing-mass). Use the real span of the real and imaginary parts of the two exponentials. Rotating the first about the midpoint gives a strictly positive function because $2h\Re z_0<1$. The moment cone is closed by compactness of measures of bounded mass. The given vector is interior since a nonzero supporting functional would give a nonzero analytic function nonnegative on the cell and vanishing on a set of positive length. The minimum exists by compactness. Its value as a function of the moments is convex and homogeneous, so a subgradient at the interior vector gives a function $q$ in the span with $q\le1$ by testing point masses, and $\int q\,d\omega=\eta(\mathrm{cell})$ by homogeneity.

Thus $1-q$ vanishes on the support of $\eta$. Count interior contacts twice and endpoints once. There are at most four conditions by the order-five determinant. If there were at most three, pad at an endpoint to three Hermite conditions. A nonzero member of the four-dimensional span satisfying them has no further zeros or multiplicities by the order-four determinant. It has constant sign on the interior apart from its double zeros. Its integrals against $\eta$ and $\omega$ cannot agree. This proves that there are four contact nodes with multiplicities, denoted by $s$.

Subtract the Hermite interpolant from $e^{\lambda't}$ to get the residual $r_{\lambda'}$. Expanding the interpolation determinant gives

$$
r_{\lambda'}(t)=\frac{\prod_i(t-s_i)\prod_{\lambda\in\Lambda}(\lambda'-\lambda)}{24}
\frac{D_5((s,t);(\Lambda,\lambda'))}{D_4(s;\Lambda)} .
$$

In particular $r_0=1-q\ge0$. By (2) the monic quartic is nonnegative throughout the cell. Two single endpoint contacts would make it negative between the endpoints apart from its other zeros. Hence it is $(t-\alpha)^2(t-\gamma)^2$ and

$$
r_0(t)\ge A_*(t-\alpha)^2(t-\gamma)^2,\qquad
A_*=\frac{(2\pi)^4|z_0|^2|z_1|^2c_5}{24D}.
$$

**Mass coordinates.** Let $F(t)$ be the cumulative mass in the cell. It is continuous and $2$-Lipschitz. Its pushforward of $\omega$ on the cell is Lebesgue measure on $[0,w]$ since a sublevel interval at height $u$ has mass $u$, including across flat portions. Write $s'=F(\alpha)+F(\gamma)$ and $t'=F(\alpha)F(\gamma)$. Then

$$
\int(t-\alpha)^2(t-\gamma)^2\,d\omega
\ge\frac1{16}\int_0^w (u^2-s'u+t')^2\,du
\ge\frac{w^5}{2880}.
$$

Indeed 180 times the last polynomial integral equals

$$
w^5+15w^3(s'-w)^2+5w(6t'-3s'w+2w^2)^2 .
$$

Equality in the polynomial estimate is attained for density two on an interval of length $w/2$ and roots mapping to $w(1\pm1/\sqrt3)/2$. In particular the cell saves at least $A_* w^5/2880$. Summing over $nk$ cells and applying convexity to their masses gives a saving of at least

$$
B=\frac{A_*m^5}{2880(nk)^4}.
\tag{3}
$$

For $p\in T$ put $\lambda'=-2\pi i p$. In the two order-five expectations use the same interlacing variables. The last variable has magnitude at most $a$ in the original coordinates. The numerator is bounded by $e^{2\pi a|\Im p|}$ times the expectation of the real exponential from the first four coordinates. The denominator is at least $c_5$ times that same expectation, since the four imaginary parts sum to zero. Thus

$$
|r_{\lambda'}(t)|\le\frac{L(p)}{c_5}r_0(t),\qquad
L(p)=e^{2\pi a|\Im p|}
\prod_{j=0,1}\frac{|p-z_j||p+\overline{z_j}|}{|z_j|^2}.
\tag{4}
$$

At contact nodes both residuals vanish, and a coincident exponent has zero residual. Integrating (4) against $\omega$ bounds the error because the interpolant integrates equally against both measures and the residual vanishes on the support of $\eta$. Sum over cells. If the actual saving is $B'\ge B>\delta$, mix the modified measure with the original using proportion $\delta/B'$ of the modification. The resulting measure has mass $\tau$ and satisfies (1) provided $\delta L(p)<\epsilon c_5$ on $T$.

## 5. Checking the continuum of frequencies

For the current test, `geometry` checks the eight bands $X\le\Re z_1\le X'$ with heights $Y$. For an ellipse with centre $(c,d)$ and radii $A,B$, the largest possible height is bounded by $|d|+B\sqrt{1-(\mathrm{dist}(c,[X,X'])/A)^2}$ whenever the horizontal ranges meet. The check squares this inequality after testing the sign. For a primary row $[l,r]$ of height $y_*$ use the bounds

$$
\begin{aligned}
|z_0|^2&\ge2.1l-0.7425,& |z_1|^2&\ge X^2,\\
R&\le12.567(y_*+Y),&
Q&\le79(r^2+X'^2),\qquad V\le79(y_*^2+Y^2).
\end{aligned}
$$

For an earlier test set $u=|\Re p|$, $v=|\Im p|$. All such pairs lie below the corner $(5.300,1.078)$ or below the northeast quadrant of one of the following ellipses, given as centre and radii.

| Centre | Radii |
|---|---|
| $(6.440,0.049)$ | $(0.466,1.104)$ |
| $(6.350,0)$ | $(0.670,1)$ |

For each quadrant use 256 equal steps in normalised vertical displacement. Pair the upper height with the horizontal extent at the lower height, rounding outwards to thousandths. Discard dominated corners. The 238 remaining rectangles all start at the origin.

For a factor in (4) let $r_z=|z|^2\ge r_*$ and $|\Im z|\le H_*$. In a rectangle with top height $v_*$ the squared factor is bounded by

$$
\left(1+\frac{u^2+v_*^2+2v_*H_*}{r_z}\right)^2
-\frac{4u^2}{r_z}+\frac{4u^2 H_*^2}{r_z^2}.
$$

This follows by multiplying the two squared distances. The expression is separately convex in $u^2$ and $1/r_z$. Check the four corners of these two intervals, with $1/r_z=0$ giving 1. For $z_0$ use the primary row. For $z_1$ subdivide $|\Im z_1|$ in steps of $0.005$ up to $Y$, using $r_*=X^2+h_0^2$ and $H_*=h_1$ on each subinterval $[h_0,h_1]$. The verifier rounds the square roots and the exponential in (4) upwards at scale $10^{10}$. It checks every integer cap in the witness against the resulting maximum.

All 208 pairs have $c_4,c_5>0$, $B>\delta$ and $\delta\,\mathrm{cap}<10^{-6}c_5$. The rational verifier uses the Taylor sum through degree 24 plus twice the next term for positive exponentials. Lean uses degree ten plus twice the next term rounded up at scale $10^8$. The arguments lie in $[0,4]$, so in both cases the successive ratios in the omitted tail are below $1/2$. Both calculations use $(2\pi)^4/24>64.9$.

The independent calculation gives $B\ge274899/10^{15}$ and error below $997382470/10^{15}$. This proves (1) and completes the contradiction. Taking the infimum gives the claimed lower bound, with no assertion that the infimum is attained.
