# Witt jets, determinant costs and projective auxiliary forms

The package proves integer theorems about weighted jet dimensions, explicit finite-field matrices, rational projective cost estimates and height parameters. It uses Lean 4.36.0 with only Init. The accompanying mathematical argument connects these results to Witt polynomials, exponential distributions and the existing projective abc argument. The formal statements stop at the certificates. There is no formal theorem here about real logarithms of radicals.

| Family | Differential power D | Excess C in M = 2D+C | Slope 2C/3200 | E(2), E(5), E(42) |
|---|---|---|---|---|
| Original parameters, revised determinant | 3200ℓ+6900 | 11799 | 11799/1600 | 85, 109, 389 |
| Varying second-coordinate cost | 3200ℓ+6880 | 11733 | 11733/1600 | 85, 109, 388 |

The last column gives exact minima within the specified revised determinant inequalities. With the weaker requirement of paying for any universal degree bound the corresponding necessary exponents are 84, 108, 388 and 84, 108, 387. These lower bounds concern a proof method. They impose no lower bound on the truth of abc. The new slope is below 22/3. For the two explicit limiting product-distribution cost tests below, slopes through 178/25 and 351/50 respectively are impossible. The exact optimizers of the continuous problems remain undetermined.

## The rank question

Write $A=p^m$, $n=m+1$ and $|\alpha|=\sum_{j=0}^m p^j\alpha_j$. The affine choice $512(\ell+3)$ sets a differential power and a chart range. The auxiliary coefficient equations, interpolation jets, and the determinant for elimination have distinct dimensions.

For a list of positive weights write $H(g)$ for the number of monomials of weight strictly below $g$. The matrix on a line is
$$
J_{(a,I),\alpha}=[U^I](a+_W U)^\alpha,\qquad |I|<g,\quad |\alpha|\le T .
$$
It has $qH(g)$ rows at $q$ centres, and $H(T+1)$ columns. Polynomial coordinates remain independent even over finite fields. For $T\ge qg-1$ and distinct first digits the map is surjective. Interpolate successively, multiplying the next correction by the product of the preceding first-coordinate linear factors to power $g$. This product is a unit in the new local quotient. Divide by it there and translate the representative of weight below $g$ back. Weighted translation preserves the filtration.

The list entries in Count are weights minus one. For $h$ weights, sum $W$, and $P=h!\prod w_j$, the finite-difference theorem gives
$$
g^h\le P H(g)\le(g+W)^h \quad(g>0).
$$
The recursion separates monomials divisible by the leading variable. Thus $q<N^n$ precludes injectivity at $T=Ng$ for some $g=\delta A$. One explicit choice is $\delta=(q+1)nW+1$. The formal collision theorem encodes coefficient strings as integers below $p^{H(T+1)}$ and works even for nonlinear tests. Subtraction gives a nonzero kernel vector for linear jets. Extension of scalars preserves ranks by minors.

At $g=A$, split off the top digit. At least $\sum_{j=1}^N H_{<m}(jA)$ columns remain, where the subscript keeps the lower digits. The weights below $A$ sum to $(A-1)/(p-1)$. The theorem witt_fixed_order gives collisions for every $q<\sum_{j=1}^N j^m$ once $p-1\ge(q+1)m$. For $m\ge1,\ N\ge2$ one may take $q=N^m$. Distinct first digits force degree at least $q$ in any nonzero univariate eliminant. The example extends to several vectors by allowing their other entries to vary freely over the infinite base field.

### A square matrix with a defect

For $g=p$, $T=2p-1$, and three consecutive centres, only $x=X_0,y=X_1$ occur. Rank supplies explicit duals for the first $3p-1$ columns and an expansion of the last column for $p=3,5,7$. Both identities are checked against the integer carry law. The verifier uses independent Gaussian elimination on the full matrix.

Here is the general odd-prime argument. Translate to $-1,0,1$. Vanishing at zero leaves $x^p C(x)+y B(x)$ with both ordinary degrees below $p$. Modulo $(x-a)^p$ the second coordinate becomes $(a+(x-a)^p-x^p)/p$, computed integrally before reduction. At 1 this is $\sum_{i=1}^{p-1}x^i/i$ and at minus one it is the negative reflection. Use $x^p=a$ in the two quotients. Eliminating $C$ gives a skew matrix with diagonal zero and off-diagonal entries $(1-(-1)^{i-j})/(i-j)$ for $0\le i,j<p$. Each opposite-parity block is Cauchy and has all square minors nonzero. Indeed a sum of $s$ simple fractions vanishing at $s$ distinct nonpoles has numerator of degree below $s$, forcing all residues to vanish. There is one extra even column. The one-dimensional kernel has every even entry nonzero. This proves rank $3p-1$. Removing the last column kills the kernel. Adding $x^{2p}$ supplies the missing direction by skew symmetry and the nonzero constant entry. Four consecutive centres would force translation invariance of the leading $y$ coefficient up to scalar, impossible for degree $p-1$ by comparing the top two terms.

For the independent binary support cap $d$ the region is $4g\le3T,\ 2g\le d,\ 8g\le4T+d$. The package proves the equivalence to the integer cone of the three generators with cost triples $(3,4,8),(2,3,4),(1,2,2)$ and the ceilings $\lceil4g/3\rceil,\lceil7g/5\rceil$ for free $d$ and $d=T+g$. The polynomial stripping argument is separate. The verifier checks orders 1 through 36.

## From determinant dimensions to elimination

For retained lower coordinates $S$, the columns are all outside exponents $\beta$ of weight at most $d$. Rows are the coefficients of $Y^\alpha u(X+_W Y)$ at these exponents. There is an identity submatrix from $u=1,\alpha=\beta$. The unshifted outside monomials also give a unitriangular matrix by weight. Full rank of the allowed family does not ensure that every selected determinant survives specialization.

Here is the additional argument needed to interpret the determinant budget. Use the standard Witt disc convention in which type $(y,z)$ means weight at most $y$ and log norm at most $y\sigma-z\rho$ on every specified disc. Suppose an ideal generated by type $(\gamma,\gamma/R)$ polynomials meets the retained ring nontrivially, with $R\ge1$. Fix a nonzero witness $F=\sum v_i g_i$ and put $L=\gamma+\max_i\mathrm{wt}(g_i)$. Take $d>L$ and rows as above with $u$ of type $(y,y/R)$ and $y+|\alpha|\le d$. Choose a basis minimizing the sum of the pairs $(d-y,|\alpha|)$ lexicographically over the fraction field. Exchange shows that every cheaper row is spanned by selected rows no dearer than itself.

Replacing shifts by the unshifted polynomials $uX^\alpha$ changes rows by earlier rows only, by the leading displacement term. Expansion in outside monomials factors the new matrix through the unitriangular matrix above, so its nonzero determinant is retained. Each row has $y+|\alpha|\ge d-L$. Otherwise multiply by $F$, constant in these displacements, and expand the $g_i$ in Taylor series. Every resulting row of $u v_i$ is cheaper and still fits the cutoff, contradicting independence.

The derivative in a column of weight $b$ costs $b-|\alpha|$ when nonzero. Hence the entry has weight at most $d-b$ and log norm at most
$$d\sigma-((d-L)/R-b)_+\rho.$$
Use the ordinary weight bound when the positive part vanishes. At integer $z=(d-L)/R$ the determinant gains order $U(z)=\sum_\beta(z-|\beta|)_+$. This is precisely the strict count with one extra unit weight. Its exact weight costs at most $U(d)$ and the disc estimate costs $d H(d+1)$ on the outside list. Theorems cutoff and determinant_budget show that for $R=N+1/a$ with $a>2(N^{h+1}+1)(h+1)$, $h$ outside digits, one can take $x=L+1+W,\ z=ax,\ d=Nz+x+L$. The two costs are strictly below
$$
(N^{h+1}+1)U(z),\qquad (h+1)(N^{h+1}+1)U(z)
$$
respectively. For the disc application one can instead use integer $R=N+1$ and take $z$ large. The same volume inequalities give cost ratio tending to $(h+1)R^{h+1}$.

To supply the ideal witness for a nonzero $Q$ of weight at most $\gamma=N\theta$, reserve $\lambda=1-N/R$ of the order. Retain one extra minimal missing digit, invoke the standard lower-set eliminant theorem with $N_0=\lceil hN/\lambda\rceil$ and $p>(N_0+2)^{h+1}$, then apply its derivative-ideal consequence. The resulting ideal uses derivatives of weight below $h\gamma/N_0\le\lambda\theta$. They have the required type by the Hasse derivative estimate. This uses the lower-set and ideal theorems of the underlying Witt theory, outside the standalone development.

On a line $h=m$ and exact roots have multiplicity at least $z$ in the determinant. For $p>N^n$ this gives at most $N^n$ projected roots. Combined with the obstruction the least consecutive-centre count for all positive normalized orders lies in $[N^n,N^n+1]$ at sufficiently large primes. For $m=0$ ordinary multiplicity gives $N+1$. The general one-point gap remains open.

For two vectors $h=2m$ and $N>2m$, choose $R=N+1$ and $C_*=(N+1)^{2m+2}$. The ratio is strictly below $C_*$. At a valuation of positive size $\sigma$ use $\theta=A,\rho=Y^2\sigma$. The low-coefficient decay bound and the ordinary high-weight bound supply the disc condition also after constant simultaneous Teichmüller scaling, by homogeneity. Interpolate in the scaling constant over the infinite constant field. A nonzero homogeneous component of the retained determinant has degree at most $C_* z$ and log value at most $(C_*-Y^2)z\sigma$. Divide by the second first digit to that degree. Its inverse costs at most $\sigma$ per power. If $Y^2>2C_*$ the resulting nonzero univariate polynomial has strictly negative log value at the ratio. A ratio of norm above one would give a unique dominant leading term. At zero size the ratio bound is immediate. This replaces the ratio argument and uses the free prime cutoff of the atlas theorem, enlarged to include the earlier descent.

## Projective calculation

Let $L=\log 2$, $B=3200 A$, $\beta=L/B$, $m=2^\ell$, $D=3200(\ell+d)$ and $M=2D+3200c$. Trim each component to have both weights at least $H=(D+3200w)A$. Use
$$
q=2^{-d-w},\quad z=2^{-w},\quad t=(c-2w)L,\quad b=e^{-t},\quad v=qb.
$$
Here $d\ge0,\ w>0,\ t\ge0$. In the limiting product model each centred higher weight has distribution $F(s)=\exp(-e^{-s})$. Integrating feasible first-coordinate allocations gives the available strip $I$ and middle-puncture low cost $J$ in natural units
$$
I=\int_0^t e^{-q e^{-s}-v e^s}\,ds,\qquad
J=\int_0^\infty e^{-q e^s-v e^{-s}}\,ds .
$$
Indeed the two-coordinate unknown count fixes the sum of the first exponents and their individual lower bounds. At a fixed split the two higher weights must independently fit. For the middle low set integrate the split below the left endpoint, with the entire negative tail. Equivalently $I/L$ is the width minus twice the mean excess plus the trim saving, and $J/L$ is mean deficit minus the minimum saving.

For $a_k=q z^{k-1}$ the older constant-retention pole estimate is
$$P_0=e^{-v}\sum_{k\ge2}\operatorname{Ein}(a_k)/k.$$
The improved test uses the actual second degree at each split, keeping the first coordinate between the two trim endpoints,
$$P_1=\int_0^t e^{-v e^s}\sum_{k\ge2}(1-e^{-a_k e^{-ks}})\,ds.$$
Here $\operatorname{Ein}(x)=\sum_{j\ge1}(-1)^{j+1}x^j/(j\,j!)$. The margin is $I-J-3P$. The multiplier 3 pays all punctures. The transforms at zero and infinity preserve the trim up to exchange. At the middle puncture the second degree stays at least $H$ and the low tests remove first degrees below $H$. After those tests each pole slice has a definite second weight $MA-H-j$ for first degree $H+j$. The slice map preserves that second degree. For $k\ge2$ the first higher-weight cutoff is $DA+k(3200wA+j)$. This gives exactly the varying argument above with $s=\beta j$. The charts 0 and 1 cost nothing. The slice cost may be imposed conditionally on low tests by applying it to each multihomogeneous component. This is the same sufficient pullback criterion as in the existing two-variable construction.

### Finite certificate

Take $d=43/20,\ w=7/25,\ c=11733/3200$. The relevant exponents of two for $q,z,v,b$ have magnitudes $243/100,7/25,17717/3200,9941/3200$. Integer powers enclose each to one part in $10^9$ in absolute error. To enclose $L$ sum $2\operatorname{atanh}(1/3)$ through degree 19 and use the geometric tail. For Euler's constant use
$$
1/(2(n+1))<H_n-\log n-\gamma<1/(2n).
$$
Indeed successive differences are the integral of $(1-s)/((n+s)(n+1))$ on $[0,1]$. Bound the first factor of the denominator by either endpoint and sum, using the integral lower bound on the sum of inverse squares. The formal arithmetic uses $n=64$.

Write $A_j=(1-b^j)/j$ for $j>0$ and $A_0=t$. Reflecting about the strip midpoint, the moment of order $j$ for the trim integrand before exponentiation is
$$\sum_{i=0}^j {j\choose i} q^{\max(i,j-i)}v^{\min(i,j-i)} A_{|j-2i|}.$$
Use the Taylor lower polynomial through degree five for $I$. For $J$ put $h_j=\int_0^\infty e^{-q e^s-js}ds$. Substitution and integration by parts give
$$
h_0=-\gamma-\log q+\operatorname{Ein}(q),\qquad
j h_j=e^{-q}-q h_{j-1}.
$$
The identity for $h_0$ follows by differentiation with the integration constant from the mean of the standard Gumbel law. That mean is $\gamma$ by representing the maximum of $m$ independent exponentials by its independent spacings and using the coupling below. Use $J\le h_0-v h_1+v^2h_2/2$, increasing in $h_0$ after substitution. Truncate Ein at degree five from above.

For $P_1$ use the nonnegative upper polynomials $1-e^{-a}\le a-a^2/2+a^3/6$ and $e^{-y}\le1-y+y^2/2$. Integrating against $e^{-ns}$ in the second estimate gives $A_n-v A_{n-1}+v^2 A_{n-2}/2$ for $n\ge2$. Use $k=2,\ldots,40$ and bound the rest by $qz^{40}/(41(1-z))$. These estimates and outward integer rounding give
$$
10^6 I\ge1849545,\qquad 10^6 J\le1271782,\qquad 10^6 P_1\le192371.
$$
The certified remaining margin is at least $650/10^6>5/8192$. The independent rational verifier uses longer alternating series for the first two integrals. Its varying-retention interval encloses a conservative margin after charging the cubic pole estimate.

### Transfer to finite digits

Here is a bound on the errors for $\ell\ge13$ and $p>m$. Normalize the higher weight by multiplying by $\beta$ and subtracting $\log m$. Under exponential level weights the $j$th contribution before centering is an independent rate-$j$ exponential rounded down to a multiple of $\beta p^j$. The unrounded sum has the law of the maximum of $m$ unit-rate exponentials by ordering the sample and using memorylessness. Its centred version can be coupled to $G=-\log Z$ for a unit-rate exponential $Z$ by taking
$$
G+\log\frac{Z/m}{1-e^{-Z/m}} .
$$
The increment lies between zero and $Z/(2m)$, since $2\sinh(u/2)\ge u$. The expected rounding loss is at most $1/m+\epsilon$, where $\epsilon=\beta A/(p-1)<1/(100m)$. Charge the entire last digit by its mean and the others by their mesh. Both comparisons hold in a common coupling by taking the uniform quantile of the unrounded sum.

* The strip length loses at most $1/m$ by the separate one-sided Lipschitz bounds in both variables. The inclusive lattice count times $\beta$ dominates the length.
* The low length increases by at most $2/m+2\epsilon$. Counting integer splits strictly below $H$ costs at most an extra $\beta$.
* For the pole tail let $y=a_k e^{-ks}\le1/5$. Ignoring rounding gives probability at most $1-(1-y/m)^m\le (1+1/(4m))(1-e^{-y})$. This follows from $\log(1-u)\ge-u/(1-u)$ and concavity of $1-e^{-y}$. For retention discard the last digit, using the maximum law with $m-1$ samples and rounding loss at most $\epsilon$ in the others. For $u=v e^s\le1/5$ the probability is at most $\exp(-(1-1/m)e^{-\epsilon}u)\le(1+1/(4m))e^{-u}$. The latter inequality follows from $\exp(x)\le1/(1-x)$ for $0\le x<1$. The product increases by at most a factor $1+1/m$. Each summand decreases in $s$, so the two-endpoint-inclusive rectangle sum costs at most its integral plus $\beta a_k$. Here $\sum a_k=qz/(1-z)<1$ and $\beta<1/(100m)$. Thus the extra cost over three punctures is at most $3(P_1/m+2\beta)$.

The sum of errors is below $5/m$. Strict weighted excess implies an actual nonzero polynomial. The linear tests preserve level filtration, so sum cumulative integer dimension differences with weights $(1-e^{-\beta})e^{-\beta j}$ over levels $j$. A positive sum forces a positive level difference. At that level all higher tests vanish automatically. This last step uses the Witt pullback filtration, rather than an assumption of independence of equations.

### Two minimax obstructions

The following proof explains the continuous scope of the finite envelopes. Normalize the margin by dividing by $e^{-v}$. The low cost is at least
$$
h_0\ge-\log q-\gamma+q-q^2/4 .
$$
For a proposed upper bound $c_*$ let $T=c_*L+2\log z$. Feasibility implies $0\le t\le T$. For constant retention, $I/e^{-v}$ increases with strip width and $P_0/e^{-v}$ is fixed. For varying retention write the normalized strip minus its three pole charges as
$$
\int_0^t \exp[-q e^{-t}(e^s-1)]\,
\left(e^{-q e^{-s}}-3\sum_{k\ge2}(1-e^{-a_k e^{-ks}})\right)\,ds .
$$
If positive, this increases on extending the width. The bracket increases and is positive at the right endpoint. On the old interval the ratio of new to old weights is increasing and at least one. Split at the possible sign change to see the old integral does not decrease. Thus both tests may use width $T$ for the upper estimate on the surplus before the low charge.

At $T$ the normalized unknown integrand is $e^{-q f(s)}$ with $f=e^{-s}+e^{s-T}-e^{-T}$ between 0 and 1. Its integral is at most
$$T-q(1-q/2)B,\qquad B=2-(2+T)e^{-T}.$$
The constant pole charge after normalization is at least $q(1-q/4)\sum_{k\ge2}z^{k-1}/k$. For the varying charge write $h=e^{-T}$. Using $1-e^{-y}\ge y-y^2/2$ and keeping the full quadratic loss, the normalized term for $k$ is at least
$$
\frac{a_k}{k}\big(1-h^2-qh(1-h)^2-q/4\big).
$$
Indeed the expectation of the decreasing function $\mathbf1_{s\le T}(1-qh(e^s-1))$ under a rate-$k$ exponential is smallest at $k=2$. Direct integration there gives $1-h^2-qh(1-h)^2$. The quadratic loss is at most $a_k^2/(4k)$.

Use $c_*=89/25$ or $351/100$ respectively. Divide $z$ into cells $[i/80,(i+1)/80)$ starting at $i=22$, sufficient by $T\ge0$. In a cell put $u=i/80$, $h'=100/(1131u^2)$. Since $B$ increases for nonnegative width, it is bounded below by
$$
\max(0,2-(243/100+2u)h').
$$
Use width $(7/2)L+2\log u$, $\log u\le u-1$ and $2^{7/2}>1131/100$. When that reference width is negative the displayed lower bound is zero. For $q\in[l,r]$ retain a fraction
$$
\eta=\max(0,1-((h')^2+r h'(1-h')^2)/(1-r/4))
$$
of the constant pole lower bound in the varying case. This follows since $h\le h'$ and $h^2+r h(1-h)^2$ increases on $[0,1]$ for $0\le r\le1$. If $h'>1$ take zero. In the constant case take $\eta=1$.

Let $A'=1+3\eta\sum_{k=2}^{24}u^{k-1}/k$, rounding the terms and coefficients down as in the code. Feasibility requires
$$
-\log q + (A'+B)q -(A'+2B)q^2/4 < T+\gamma .
$$
The chord of this quadratic part on $[l,r]$ is $Cq+O$ with $C=A'+B-(A'+2B)(l+r)/4$ and $O=(A'+2B)lr/4$. Since $C>0$, the minimum of $-\log q+Cq$ on positive arguments is $1+\log C$. Hence the score
$$
C(1+O+O^2/2)/((i+1)/80)^2
$$
must be strictly less than $2^{c_*} e^{\gamma-1}$. The checked exact minima after flooring scores in units of $1/10000$ are 77456 and 74854. The upper guards are $(11795/1000)(656/1000)$ and $(114/10)(656/1000)$ respectively. Both contradict feasibility. For varying retention the code skips cells with $l\ge(i+1)/80$ since $q\le z$. The results concern the displayed product models with a common symmetric trim, and allow all real parameters in that domain. They do not exclude other level profiles, stronger rank estimates, or other auxiliary families.

## Threshold interpretation

For an index $s$ corresponding to the multiplier $1+1/(s+1)$, use
$$
D=3200\ell+d_0,\quad M=2D+C,\quad
r=\left\lceil\frac{8D(s+2)}{D-C(s+2)}\right\rceil,\quad
K=\left\lceil\frac{(20(r+m)+1)r}{D}\right\rceil ,
$$
requiring $D>C(s+2)$. Put $N=KM$, $u=\lceil\log_2(N+1)\rceil$, $y=1+(m+1)u$, $Y=2^y$, and $b_*=2^{35}\cdot25(15r+18)(m+1)$. The sufficient exponent is $\lceil\log_2(b_* y)\rceil$. The formal theorem sufficient checks depth, width, multiplier, clearing, determinant and height inequalities from each short witness.

The lower comparison only needs $Y^2>N^m$ and $Y^{b_*}\le2^{2^E}$, hence $2^{E+1}>b_* m v_0$ for $2^{v_0}\le N$. For $Y^2>(N+1)^{2m+2}$ one gets an extra bit. The six floor theorems cover all integers $\ell$ with positive gap, treating initial values separately and using $r\ge8(s+2)$ on the entire tail. The weaker homogeneous floor uses $Y^2>80^m$ and forces $E>2\ell+46$. In particular the two requested point targets cannot be met under that condition. For the asymptotic upper bound choose the least admissible $\ell\ge13$. The positive integer gap gives $r=O((s+2)^2)$ and $u=O(\ell+\log(s+2))$. The other degree tests hold eventually because $Y$ dominates every fixed power of $m+r+D$. Thus $E=2\ell+O(\log(s+2))$. The lower comparison gives the same leading coefficient.

To apply the arithmetic argument for coprime positive integers with $a+b=c_{\rm abc}$, use the two-vector auxiliary with power $K$, and the ratio proof above. The chart multiplier uses $K(D-Dk)+(r+m)$. The local rounding estimate, averaged, costs at most $6D h/r+2D$ beyond the radical and local order terms, where $h=\log c_{\rm abc}$. With $a\le b$ the order sum is $\log b+2h\ge3h-1$. Under the contradictory height assumption, $3D\le D h/r$ and the slope inequality leaves at least $Dh/r$ per power beyond $Mh$. The scale-height loss is at most $20(r+m)h$. The condition on $K$ leaves surplus at least $h$. The existing direct projective atlas argument with height parameter $Y^2h$ then gives the contradiction for
$$
h>(1+1/(s+1))\log\operatorname{rad}(abc_{\rm abc})+2^{2^E}.
$$
This inference uses the existing arithmetic and Witt theory and the mathematical extensions described above. The result in Lean is sharp_boundaries for the parameter inequalities.

## Reproduction

Run the following from this directory.

~~~sh
lake build --wfail
lake env leanchecker -v WittWall
for module in Count Rank Budget Envelope Retained Threshold
do
  lake env leanchecker --fresh "WittWall.$module" || exit 1
done
lake env leanchecker --fresh WittWall
python3 -I -B verify_abc_witt_wall.py
python3 -I -O -B verify_abc_witt_wall.py
python3 -I -B -W error verify_abc_witt_wall.py
~~~

The verifier builds translations by integer ghost recursion and uses one bitmap per residue in Gaussian elimination. Each jet row of the report gives $p,m,g,T$, dimension, rows per centre, ranks for consecutive centre counts and outside rank. Each threshold row gives $C,s,E,\ell,r,K,u$, the previous dyadic schedule at that tuple and the universal floor. The verifier has no package dependency or input data files.
