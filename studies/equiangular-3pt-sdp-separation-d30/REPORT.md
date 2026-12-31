# Equiangular lines at cosine \(1/7\): the three-point optimum and a local parity bound

**Main results.** For \(14\le d\le40\), the two-point LP, the spherical three-point SDP and its one-anchor switching reduction all have exact optimum \(48d/(49-d)\) in line units, even with **every harmonic degree**. Their integer floors exceed the upper bounds proved below in **16 dimensions**. In particular,

\[
\begin{array}{c|rrrrr}
d&29&30&31&36&38\\\hline
\text{exact SDP}&348/5&1440/19&248/3&1728/13&1824/11\\
\text{integer floor}&69&75&82&132&165\\
\text{fixed-angle upper bound}&68&\mathbf{74}&81&131&164
\end{array}
\]

**Dimension 30** improves the public baseline by one: Barg-Yu Table 3 and the sibling study (Foundation-0/math0#524, commit a32c8bca46ae) both give 75, and this report proves 74. The proof uses a subset of vertices selected by the diagonal of a cubic in the Seidel matrix. This information disappears under three-point averaging. The result concerns only \(N_{1/7}(30)\). No claim about unrestricted \(N(d)\) is made anywhere in this report.

**Source correction.** The sibling study (Foundation-0/math0#524, commit a32c8bca46ae, Theorem 1.2 and Section 4) and its verifier give \(90\to89\) for \(d=32\). We certify 89 independently, leave 88 open, and exhibit feasible three-point moments even at 90. The exact rational SDPs below require neither optimization software nor numerical reconstruction.

## 1. Which three-point problem?

Write \(a=1/\alpha\), \(\alpha>0\), and \(P_k^m(1)=1\) for the zonal spherical polynomial in ambient dimension \(m\). Use \(P_0=1,\ P_1=t\) and
\[
 (m+k-3)P_k^m(t)=(m+2k-4)tP_{k-1}^m(t)-(k-1)P_{k-2}^m(t).
\]
For an ordered code of \(M\) points let \(p_t\) count ordered pairs divided by \(M\), and \(z_{uvt}\) count ordered triples divided by \(M\), where \(u=x\cdot y,\ v=x\cdot z,\ t=y\cdot z\). Include coincidences. Take \(A=\{1,\pm\alpha\}\) for representatives and add \(-1\) for the spherical problem allowing antipodes.

**Spherical program.** Maximize \(M=\sum p_t\) for representatives, or \(M/2\) for the enlarged alphabet. Impose nonnegativity, \(p_1=1,\ z_{1tt}=p_t\), full permutation symmetry of \(z\), and zero mass unless \(1+2uvt\ge u^2+v^2+t^2\). Put \(T=\sum_{u,v,t\ne1}z_{uvt}\), with all three entries different from 1. Impose
\[
 \begin{pmatrix}1&M-1\\M-1&M-1+T\end{pmatrix}\succeq0,\qquad
 A_j=\sum_t p_tP_j^d(t)\ge0,\qquad
 H_k=\left[\sum_t z_{uvt}Q_k(u,v,t)\right]_{u,v\in A}\succeq0 .
\]
Here \(X=t-uv,\ Y=(1-u^2)(1-v^2)\) and \(Q_k=Y^{k/2}P_k^{d-1}(X/\sqrt Y)\). Use the polynomial recurrence with multipliers \(X,Y\) on the two previous terms, so the value at a pole is zero for \(k>0\). For the usual truncation \(D\) use \(1\le j\le2D,\ 0\le k\le D\) and \(V H_k V^t\) with \(V_{iu}=u^i,\ 0\le i\le D-k\). The full indicator matrices above strengthen short radial truncations. Interpolation recovers each from sufficiently many powers. At prescribed \(M\) one may further require \(\sum_{v,t}z_{uvt}=Mp_u\). All our witnesses satisfy these equalities. The free problem allows \(p_{-1}\le1\). The antipodal problem fixes \(p_{-1}=1\) and requires invariance under reversing any point, which negates its two incident inner products.

For validity, the spherical addition formula makes \(P_j\) a Gram kernel. At fixed \(x\) project onto \(x^\perp\), normalize and multiply degree-\(k\) features by \((1-u^2)^{k/2}\). Sum them separately on each shell and take their Gram matrix, then average over \(x\). This gives \(H_k\). The cardinality block is the outer product of \((1,M-1)\) on a code. This is [Bachoc-Vallentin](https://arxiv.org/abs/math/0608426) in the finite basis of [Kao-Yu, Theorems 2.3 and 3.8](https://arxiv.org/pdf/2203.05828).

**Finite switching problem.** Write \(S_{ij}=\pm1\) off the zero diagonal. Actual lines are equivalent to \(S+aI\succeq0\) of rank at most \(d\), by Gram factorization. For three distinct labels the switching orbit is determined by \(\sigma=S_{ij}S_{ik}S_{jk}\). Switch the two neighbors to be positive towards the anchor. Their projected product is \(r_+=1/(a+1)\) or \(r_-=-1/(a-1)\) according to \(\sigma\). Let \(h=n-1\), and let \(U_+,U_-\) be ordered distinct triple counts divided by the number \(n\) of lines. The finite one-anchor program maximizes \(1+h\) over \(h,U_\pm\ge0\) with
\[
 \begin{pmatrix}1&h\\h&h+U_++U_-\end{pmatrix}\succeq0,\quad
 1+hP_{2j}^d(\alpha)\ge0,\quad
 h+U_+P_k^{d-1}(r_+)+U_-P_k^{d-1}(r_-)\ge0\quad(k\ge1).
\]
For fixed size impose \(U_++U_-=h(n-2)\). Write \(b=U_+/h,\ q=U_-/h\) and \(B_k=1+bP_k^{d-1}(r_+)+qP_k^{d-1}(r_-)\). The displayed block is the degree-zero moment matrix. At integer \(n>2\) averaging the projected kernel over labels also gives the matrix with diagonal 1 and constant off-diagonal \(e_k=(B_k-1)/(n-2)\). Its two eigenvalues are \(B_k,1-e_k\). The latter is nonnegative since \(|P_k|\le1\). This explicitly checks the constant and orthogonal subspaces of the finite label action.

Here “Terwilliger” means the one-anchor shell and switching constraints just defined. A prescribed finite ambient association scheme with intersection numbers or a complement block requires additional data. Arbitrary Seidel matrices do not supply such a scheme. Exact rank and arithmetic restrictions on the characteristic polynomial are extra conditions. Individual Seidel eigenvalues may be irrational. The dimension enters this relaxation through the spherical kernels. Four-point constraints, or exact rank imposed on an unknown sign matrix, are outside the equivalence proved here.

## 2. An all-degree primal and dual

**Theorem 1.** For real \(a\ge5\) and integer \(a\le d\le a^2-2\), the programs above, the corresponding pair LPs and every indicated truncation \(D\ge2\) have common value
\[
 R=\frac{d(a^2-1)}{a^2-d}.
\]
The free spherical optimum measured in points is \(2R\). Rational \(a\) gives rational witnesses.

**Dual.** Write \(w=R-1=-1/P_2^d(\alpha)>0\). For representatives or switching, \(R-n=w[1+(n-1)P_2^d(\alpha)]\). In the free spherical problem,
\[
 R-M/2=(w/2) A_2+(R/2)(1-p_{-1}).
\]
For the antipodal program the last term vanishes. Even without an explicit antipode cap, \(1-p_{-1}=uA_1+(1-u)A_3\) for \(u=-P_3^d(\alpha)/(P_1^d(\alpha)-P_3^d(\alpha))\in[0,1]\), since \(P_3^d(\alpha)<0\). These are PSD scalar duals with all other multipliers zero. If only pair degrees through 2 are used in the free model, retain the cap. The proof covers the raw spherical problem with no antipodal equality.

**Primal.** Take \(n=R,\ h=R-1\) and
\[
 b=\frac{(a+1)^2(d-a)}{2(a^2-d)},\qquad
 q=\frac{(a-1)^2(d+a)}{2(a^2-d)} .
\]
They are nonnegative, \(b+q=n-2\), and \(B_1=B_2=0\). In fact at fixed size \(R\) these two inequalities force the split, since their slopes in \(b\) have opposite signs. In the spherical lift let \(c=1\) for one representative and \(c=2\) for doubling. Set \(M=cn\), \(p_{\pm\alpha}=ch/2\), with \(p_1=1\) and \(p_{-1}=c-1\) where available. Fill all \(z_{1tt}\) by the pair rule. In the doubled model give every permutation of \((-1,\alpha,-\alpha)\) mass \(h\). For three nonpolar entries use mass \(c^2hb/4\) for each positive product and \(c^2hq/4\) for each negative product. All other masses vanish. This assigns four orientations to each orbit. The determinant constraint holds since \(1-3/a^2-2/a^3>0\) on distinct lines, and triples involving poles are consistent. Direct summation gives the required marginals and a rank-one cardinality block.

Let \(v_k=(1,(-1)^k)^t\) on \(+\alpha,-\alpha\), extended by zeros at poles. The exact shell factorizations are
\[
 H_0=pp^t+(2-c)h\,v_1v_1^t/4,\qquad
 H_k=\frac{h(1-\alpha^2)^k}{4}
 \left[c^2B_k v_kv_k^t+(2-c)v_{k+1}v_{k+1}^t\right]\quad(k>0).
\]
Indeed the same-line contributions give the diagonal in the representative model and the two signed copies in the doubled model. Switching signs multiplies a projected kernel by the corresponding character. Even pair sums are \(c(1+hP_j^d(\alpha))\), odd ones \(2-c\). Conversely, contracting an indicator block against \(v_k\) projects onto the switching sum for representatives. This explains why the extra orientation blocks can be satisfied. The proof compares optimal values and need not identify the feasible sets of short truncations.

**Direct Seidel check.** One can also retain the anchor in the switched, label-averaged harmonic Gram matrix. For \(p=P_j^d(\alpha)\), put \(r=p(b+(-1)^jq)/(n-2)\). On the anchor and sum of its neighbors, and on the neighbor contrasts, respectively, the tests are
\[
 \begin{pmatrix}1&hp\\hp&h(1+(n-2)r)\end{pmatrix}\succeq0,\qquad 1-r\ge0.
\]
At \(j=1\) this is the switched Gram matrix \(I+S/a\) after averaging and compression. Its Schur complement in the displayed block is \(h(1-\alpha^2)B_1\). For general \(j\), projecting the harmonic features orthogonally off the anchor feature gives the zonal PSD kernel \(P_j^d(\alpha^2+(1-\alpha^2)t)-p^2\) on \(S^{d-2}\). By the spherical addition formula its expansion in \(P_k^{d-1}\) has nonnegative coefficients (integrate the kernel against a degree-\(k\) harmonic in both arguments). The Schur complement is therefore \(h\) times a nonnegative combination of the \(B_k\), including \(B_0=h\). Also \(|r|\le1\). The verifier checks these unprojected matrices separately.

**Uniform degree proof.** For a coordinate \(Z\) of a uniform point on \(S^{m-2}\),
\[
 P_j^m(t)=\mathbb E(t+\mathrm i\sqrt{1-t^2}\,Z)^j,\qquad
 \mathbb E Z^{2i}=\prod_{\ell=1}^i\frac{2\ell-1}{m+2\ell-3}.
\]
The first identity follows by averaging the harmonic polynomial \((x_1+\mathrm i x_2)^j\) over rotations fixing the first coordinate. The resulting zonal harmonic is normalized at the pole. The moments follow by integrating the coordinate density proportional to \((1-z^2)^{(m-4)/2}\) by parts. The modulus inside the expectation is at most 1. Hence for \(j\ge6\) all pair and projected evaluations at nontrivial arguments are bounded in absolute value by
\[
 L=\mathbb E\left[t^2+(1-t^2)Z^2\right]^3
 \quad(m=d-1,\ t=1/(a-1)).
\]
The expression increases with \(|t|\) and decreases with \(m\) by its nonnegative moment expansion. So it suffices that \(1-hL\ge0\).

A reproducible polynomial sign certificate covers every remaining step. Let \(V=a^2-d,\ g_k(m)=\prod_{i=2}^k(m+i-3)\). Clear the following expressions by the positive factors shown. For each numerator \(F(a,d)\) of degree \(e\) in \(d\), expand
\[
 (1+z)^e F\left(5+w',\frac{a+(a^2-2)z}{1+z}\right),\qquad a=5+w'.
\]
All nonzero coefficients are positive. This covers \(w',z\ge0\), with the upper endpoint by continuity.

|Expression|Clearing factor|Nonzero terms|Sum of coefficients|
|---|---|---:|---:|
|\(1+hP_4^d(1/a)\)|\(Va^4g_4(d)\)|46|2574028800|
|\(B_3\)|\(2V(a^2-1)^3g_3(d-1)\)|36|3941481600|
|\(B_4\)|\(2V(a^2-1)^4g_4(d-1)\)|62|5076628300800|
|\(B_5\)|\(2V(a^2-1)^5g_5(d-1)\)|114|7832512235520000|
|\(1-hL\)|\(V(a-1)^6(d-2)d(d+2)\)|67|27729128448|

For example, writing \(r=(a-1)^2-1\), the numerator of \(L\) over \((a-1)^6(d-2)d(d+2)\) is \((d-2)d(d+2)+3rd(d+2)+9r^2(d+2)+15r^3\). The verifier expands each polynomial directly over the integers, checks every coefficient, and checks the zero polynomials for the mass identity, pair degree two and \(B_1,B_2\). This proves PSD at every degree. ∎

**Infinite separation.** For any odd integer \(a\ge5\), let \(h_2\) be the largest power of two dividing \(a^2-1\), \(u=(a^2-1)/h_2,\ d=a^2-h_2\). Then \(u\ge3\), since the only powers of two differing by two with smaller one at least two are 2 and 4. Thus \(a\le d\le a^2-2\), and \(R=du\) is odd. Equality for actual lines would force \(S+aI\) to have \(d\) equal nonzero eigenvalues by trace Cauchy-Schwarz. The even integer \(a(u-1)\) would have multiplicity \(d\) in \(S\), impossible since \(S\equiv J-I\bmod2\) has characteristic polynomial \(x(x+1)^{R-1}\) modulo 2. The case \(a=7\) gives \(d=33\). This uses the classical parity test at equality.

## 3. Exact sweep and controls

At \(a=7\), \(b=4(R-8)/7,\ q=3(R+6)/7\). The table specifies the entire rational primal and the only nonzero representative dual weight \(w\). The antipodal weight is \(w/2\). The integer column \(f\) is \(\lfloor R\rfloor\). At size \(f\), the separate primal in §4 uses the displayed number \(T_-\) of unordered negative triples. “Old” denotes the public baseline of the sibling study (Foundation-0/math0#524, commit a32c8bca46ae), including the relative floor on its unresolved rows. “Here” is an upper bound proved in this report. A dash denotes no baseline exclusion.

<!-- exact-rows -->
|d|R|b|q|w|f|T−|Old|Test|Here|
|---:|---:|---:|---:|---:|---:|---:|---:|:---:|---:|
|14|96/5|32/5|54/5|91/5|19|594|18|P|18|
|15|360/17|128/17|198/17|343/17|21|804|21|-|21|
|16|256/11|96/11|138/11|245/11|23|1036|23|-|23|
|17|51/2|10|27/2|49/2|25|1311|25|-|25|
|18|864/31|352/31|450/31|833/31|27|1633|27|-|27|
|19|152/5|64/5|78/5|147/5|30|2218|29|D|29|
|20|960/29|416/29|486/29|931/29|33|2921|32|P|32|
|21|36|16|18|35|36|3780|36|-|36|
|22|352/9|160/9|58/3|343/9|39|4739|38|P|38|
|23|552/13|256/13|270/13|539/13|42|5898|41|D|41|
|24|1152/25|544/25|558/25|1127/25|46|7678|45|P|45|
|25|50|24|24|49|50|9800|50|-|50|
|26|1248/23|608/23|594/23|1225/23|54|12252|53|P|53|
|27|648/11|320/11|306/11|637/11|58|15110|58|-|58|
|28|64|32|30|63|64|20160|64|-|64|
|29|348/5|176/5|162/5|343/5|69|25114|68|C|68|
|30|1440/19|736/19|666/19|1421/19|75|32055|75|-|74|
|31|248/3|128/3|38|245/3|82|41712|81|Z|81|
|32|1536/17|800/17|702/17|1519/17|90|54870|89|D|89|
|33|99|52|45|98|99|72765|98|P|98|
|34|544/5|288/5|246/5|539/5|108|93922|108|-|108|
|35|120|64|54|119|120|128520|120|-|120|
|36|1728/13|928/13|774/13|1715/13|132|170320|131|U|131|
|37|148|80|66|147|148|239316|148|-|148|
|38|1824/11|992/11|810/11|1813/11|165|330137|164|K|164|
|39|936/5|512/5|414/5|931/5|187|479089|186|P|186|
|40|640/3|352/3|94|637/3|213|706330|212|P|212|
<!-- exact-rows -->

**Sharp controls.** The checker builds \(S\) entry by entry for all four systems. In dimensions 21 and 35 take the \(Q=1\) points of \(\sum x_{2i}x_{2i+1}\) over \(\mathbb F_2\) on 6 and 8 bits respectively, adding \(x_0+x_1\) only on 6 bits. For dimension 28 take all 6-bit points with the unmodified form. Use \(S_{xy}=2Q(x+y)-1\) off diagonal. For dimension 25 take the Paley conference matrix indexed by \(\{\infty\}\cup\mathbb F_7[\mathrm i]\), \(\mathrm i^2=-1\), with positive infinity row off diagonal and the quadratic character of differences elsewhere. The checks give
\[
 (S+7I)(S-(n-1)I/7)=0,\qquad
 (d,n)=(21,36),(25,50),(28,64),(35,120).
\]
They test every pair's split, then verify PSD and rank \(d\) of \(S+7I\) by rational \(LDL^t\). These constructions attain the dual.

## 4. What global arithmetic adds

**Theorem 2.** For \(14\le d\le40,\ d\le n\le\lfloor R\rfloor\), a real abstract spectrum of \(S\) satisfying
\[
 \operatorname{tr}S=0,\quad \operatorname{tr}S^2=n(n-1),\quad
 G=S+7I\succeq0,\quad \operatorname{rank}G\le d
\]
already yields feasible all-degree three-point moments with the same cubic trace. Moreover, at each floor there are feasible moments with the triangle totals of an actual two-graph.

**Proof.** Put \(s=\operatorname{tr}S^3/[n(n-1)]\) and \(b,q=(n-2\pm s)/2\), in that order. Every eigenvalue \(\theta\) satisfies \(|\theta|\le n-1\) by Cauchy-Schwarz on the other \(n-1\) eigenvalues. Summing \((n-1-\theta)(\theta+1)^2\ge0\) and repeating with \(-\theta\) gives \(|s|\le n-2\). The first two projected inequalities reduce exactly to
\[
 L_1=(n-50)/7\le s\le L_2=
 \frac{2204+50n-2304(n-1)/(d-1)}{14}.
\]
Let \(A=(n+48)/7,\ F=48d-(49-d)n\). Pad the nonzero eigenvalues \(\lambda\) of \(G\) to length \(d\) with zeros. Expansion gives
\[
 n(n-1)(s-L_1)=\sum\lambda(\lambda-A)^2,\quad
 \sum(\lambda-A)^2=AF/7,\quad L_2-L_1=24F/[7(d-1)] .
\]
Since \(0\le\lambda\le\sqrt{n(n+48)}\), it suffices that \(24n(n-1)/(A(d-1))\ge\sqrt{n(n+48)}\). Over the 1,353 integer pairs the minimum difference of squares is \(548828/961>0\). The third block decreases with \(s\). At \(\min(L_2,n-2)\) its minimum is \(4809/19456\).

For \(j\ge4\) the fourth-moment version of §2 gives the bound
\[
 C(m,t)=t^4+\frac{2t^2(1-t^2)}{m-1}+\frac{3(1-t^2)^2}{(m-1)(m+1)} .
\]
The minimum over the sweep of \(1-(R-2)C(d-1,1/6)\) and \(1-(R-1)C(d,1/7)\) is \(28031/196992>0\). Pair degree two holds by \(n\le R\). Thus **any** admissible split in the interval works by the spherical lift.

For the second assertion, use disjoint negative-edge cliques of the sizes in the verifier's ROWS table, with all other edges positive. A negative triple has three vertices in one clique, or exactly two there. Thus
\[
 T_-=\sum_{\ell}\left[\binom{\ell}{3}+(n-\ell)\binom{\ell}{2}\right],\qquad
 s=n-2-\frac{12T_-}{n(n-1)} .
\]
These are actual sign patterns and obey two-graph parity on every four labels. The checker verifies \(L_1\le s\le L_2\) for all 27 and uses \(q=6T_-/[n(n-1)]\) in the full matrices. The clique graphs certify only triangle totals. ∎

**Hybrid test.** Arithmetic conditions imposed on an abstract spectrum can exclude sizes. Once such a spectrum passes the stated rank and trace tests, the global SDP cannot exclude it by matching its third moment. Even requiring the global triangle total to be realized by a sign graph leaves the following examples. Superscripts are multiplicities.

|d|n|Formal Seidel spectrum|Negative cliques|\(T_-\)|\(\operatorname{tr}S^3\)|
|---:|---:|---|---|---:|---:|
|30|75|\((-7)^{45},9^9,11^{20},14\)|26,21,4,4|32055|20490|
|32|89|\((-7)^{57},11^{12},13^{18},16,17\)|35,16,10,5,4|53034|44976|

Both have a single even eigenvalue, the required half-integrality in §5, and pass the global cubic and residue tests below. The graph and spectrum in each row are **separate witnesses** matched through order three. Identifying their matrices would require more information. The local PSD and parity argument in §6 rules out the first size. It works independently of the averaged BV inequalities, so the improvement is attributable to the local cut.

## 5. Exact spectral enumeration and comparison

The common inputs to the parity proofs are as follows. For a putative excluded \(n=\lfloor R\rfloor\) in the table, the checker first verifies \(n(50-d)>48(d-1)\), forcing full span by the relative bound. Any larger system contains an \(n\)-line subsystem. Write \(N=(S+7I)/2\) with \(d\) positive eigenvalues \(\nu=m+x\), where \(m=\lfloor7n/(2d)\rfloor\), and write \(c=2m-7,\ y=x(x-1)\). The traces give
\[
 \sum x=7n/2-dm,\qquad
 \delta=\sum y=n(n+48)/4-(2m+1)7n/2+dm(m+1).
\]
Factor away \(x=0,1\). For the remaining \(g\) roots put \(p(X)=l\prod(X-x)\), \(l=1\) for even \(n\), \(l=2\) for odd \(n\).

**Why \(p\) is integral.** With negative-edge adjacency matrix \(A\), \(N=C+J/2,\ C=3I-A\). The characteristic polynomial changes by \(-\mathbf1^t\operatorname{adj}(XI-C)\mathbf1/2\). Modulo 2 the numerator reduces to the derivative of the characteristic polynomial of \(C\), since the adjugate is symmetric. For even \(n\) this vanishes, as odd-order principal minors of \(A\) vanish modulo 2 by alternation and the remaining powers of \(X-3\) are even. Removing monic linear factors and translating by an integer proves the claim. For odd \(n\) the exceptional sum is half-odd.

**Exhaustion.** If \(i\) of the \(g\) values \(y\) are negative, their absolute values are at most \(1/4\). For \(j=g-i>0\), AM-GM gives a necessary condition
\[
 l^{-2}\le |p(0)p(1)|/l^2 =\prod |y|
 \le 4^{-i}((\delta+i/4)/j)^j,\qquad \delta+i/4\ge0 .
\]
With all negative use \(4^{-g}\), and with \(g=0\) require \(\delta=0\) and even order. Test every \(0\le g\le d\). For \(g>0\), the root sum \(t\) lies strictly between \(-\delta\) and \(g+\delta\) by the two sums of squares. The coefficient of degree \(g-2\) is \(l(t^2-t-\delta)/2\), interpreted as zero for \(g=1\). For index \(j\) bound the absolute coefficient by \(l\binom gj((t+\delta)/g)^{j/2}\), by Cauchy-Schwarz on the products and Maclaurin's inequality on the squares. All endpoints are decided by squaring.

Each coefficient prefix gives a derivative up to scaling. Reject non-real-rooted derivatives by the Hermite matrix of Newton sums. This matrix is PSD for real roots by a Vandermonde factorization. A conjugate nonreal pair would give a negative quadratic form by real interpolation with values \(\pm\mathrm i\) there and zero at all other distinct roots. Finally require \(p(0)p(1)\ne0\), recover multiplicities of 1 and 0 from the sum and degree, and test positivity of \(m+x\). For a polynomial \(f\), positivity at every real root is tested by positivity of all coefficients of \(\prod_x(Z+f(x))\), obtained from Newton sums. Indeed a nonpositive \(f(x)\) gives a nonnegative zero.

**Replay of the 15 sibling-study comparison rows.** Define
\[
 Q=(S+7I)(S-cI)(S-(c+2)I),\quad
 M_0=(S+7I)(S-cI),\quad
 M_1=(S+7I)((c+2)I-S).
\]
Their eigenvalues on the positive part of \(N\) are \(8\nu y,4\nu x,4\nu(1-x)\), respectively. They vanish on its kernel. Write \(\kappa_0=n-1-7c,\ \kappa_1=14-\kappa_0\) for the two quadratic diagonals.

* **P and C.** At odd order \(Q\equiv J^3\equiv J\bmod2\). For P the lists are empty except at \(d=14\), where \(p=2X-1\) makes \(-Q\succeq0\) with trace 9 below 19. For C at \(d=29\) both spectra give \(Q\succeq0\) of trace 45 or 57 below 69. Positive odd diagonal entries contradict each trace.
* **K.** At odd order switch the vertices of odd negative degree. Their number is even and all resulting degrees are even. Expanding \(S=J-I-2A\) gives \(S^2\equiv(n-2)J+I\bmod4\), hence \(M_j\equiv\kappa_jJ\bmod4\). For \(\kappa_j=3\), every entry \(v\) satisfies \(v^2\ge3+2v\). Summation requires \(\operatorname{tr}M_j^2\ge3n^2+2n\lambda_{\min}(M_j)\). At \(d=38\), all 32 spectra violate it for \(j=0\). With \(s_0=(3n^2-\operatorname{tr}M_0^2)/(2n)\), the checker tests \(s_0>0\) and \(4(m+x)x+s_0>0\) on every exceptional root.
* **Even order.** Put \(F_j=M_j/2\) and \(H=Q/4\). The negative-degree parity classes have even sizes. Expanding \(S^2=(n-2)J+I-2(AJ+JA)+4(A^2+A)\) shows \(F_j\) is integral with entries of the diagonal's parity inside the classes and of opposite parity across them. For U at \(d=36\), \(F_1\) has diagonal 1, so \(\operatorname{tr}F_1^2\ge n^2/2=8712\), whereas the maximum over 44 spectra is 8208.
* **D.** At \(d=19,23,32\) the sole spectrum has no exceptional roots. The \(F_j\) with odd diagonal \(\gamma\) has a single distinct nonzero eigenvalue \(\Theta\), with multiplicity \(\rho=n\gamma/\Theta\). Hence \(F_j^2=\Theta F_j\). Row norms modulo 4 force each nonempty class size to be \(\gamma\Theta\bmod4\). Two such even sizes contradict \(n\equiv2\bmod4\). All entries are therefore odd, forcing \(\rho(n+\gamma^2-1)\le\gamma^2 n\), which fails in all three cases.

**Z at \(d=31\).** Here \(n=82,\ m=9,\ F_0\) has diagonal 2 and \(H\succeq0\). If \(t_i\) counts negative triples through vertex \(i\), then \((S^3)_{ii}=(n-1)(n-2)-4t_i\), with \(t_i\equiv |E|+(n-3)\deg_A(i)\bmod2\), where \(E\) is the negative edge set. Substitution in \(H\) gives an integral diagonal with opposite parities on the two classes. Its trace \(\tau<82\) ensures a nonempty zero set \(Z\). Each such coordinate misses the exceptional eigenspaces. On its row, \(F_0\) equals 20 times the projector onto \(x=1\), of rank \(\rho\). Off diagonal the squared norm is 36 and the dot product with the corresponding Seidel row is 26.

Let \(q'\) be the other class size, \(W\) the within-class off-diagonal squared norm and \(B=36-W\). Then \(B\ge q'\), \(B\equiv q'\bmod8,\ 4\mid W,\ 2B+W\ge52\), using the absolute-value bounds \(v^2\) on odd entries and \(v^2/2\) on even entries. If both classes met \(Z\), each would have size at most 36, impossible. On the class containing \(Z\) each nonzero diagonal of \(H\) costs at least two and on the other class at least one. Thus \(2|Z|\ge164-q'-\tau\). On \(Z\) the projector columns scaled to squared norm 2 have mutual products \(0,\pm2\). Thus there are at most \(\rho\) orthogonal directions and at most \(1+W/4\) copies per direction using maximal \(W\). For \((\rho,\tau)=(9,32),(6,44),(7,38)\), the minimum of \(164-q'-\tau-2\rho(1+W/4)\) over the 24 admissible pairs is respectively \(8,32,26\). Each is a contradiction. This completes the replay of the sibling study comparison rows (Foundation-0/math0#524, commit a32c8bca46ae, Sections 2-5).

## 6. A vertex subset obstruction in dimension 30

**Theorem 3.** \(N_{1/7}(30)\le74\).

**Proof.** Suppose \(n=75\). We have full span, \(m=8,\ c=9,\ \delta=15/4\). Use \(Q\) as above, \(M=M_1\), and \(X=(S-9I)/2\). In the even-degree switching of §5,
\[
 M=77I+4S-S^2\equiv3J\pmod4,\qquad
 M^2=32M+(14I+2X)Q .                                      \tag{1}
\]
Indeed on a nonkernel eigenvector the two values are \(M=4(8+x)(1-x)\) and \(Q=8(8+x)x(x-1)\). Also \(Q+G=G(2X-I)^2\succeq0\), where \(G=S+7I\). Thus \(Q_{ii}\ge-7\), with equality requiring that the positive spectral support of that coordinate have \(x=1/2\) alone. That would imply \((G^2)_{ii}=17G_{ii}=119\), whereas it is 123.

Let \(t=\operatorname{tr}Q\) and \(k=\#\{x:0<x<1\}\), with multiplicity. By the formula for \(t_i\) in §5, all the diagonal entries of \(Q\) are congruent modulo 8 since \(n\) is odd. Their common residue is \(3t\bmod8\). Write \(Q=Q_+-Q_-\) for the positive and negative parts. Each negative eigenvalue has magnitude \(8(8+x)x(1-x)<18\), so \(\operatorname{tr}Q_-<18k\) for \(k>0\) and it is zero for \(k=0\).

**Finite certificate.** The degree test gives \(1\le g\le5\). The following is the complete enumeration summarized by the only statistics needed. In the first two rows every exceptional \(x\) satisfies \(x\le5/2\) and \((x-1)(x-5/4)>0\).

|Diagonal residue|k|Number|Maximum \(t\)|Argument|
|---:|---:|---:|---:|---|
|1|0|8|315|subset|
|1|1|6|291|subset|
|5|0|4|303|negative trace|
|5|1|10|303|negative trace|
|5|2|3|279|negative trace|
|5|2|1|327|isolated eigenvalue|

The verifier counts \(k\) by subtracting sign variations for \(p(X+1)\) from those for \(p(X)\), omitting zeros. Descartes' rule is exact here since all roots are real and neither endpoint is a root. The test at \(5/2\) allows equality only for \(p=2X-5\). A second enumeration uses \(Y=2x-1\), \(\sum Y^2=15+g\) and \(2^{g-1}p((Y+1)/2)\). Its coefficient of index \(j\ge1\) equals \(2^{j-1}p_j+\binom gj+\sum_{i=1}^{j-1}2^{i-1}p_i\binom{g-i}{j-i}\), where \(p_i\) is the descending coefficient of \(p\). Bound it by \(\binom gj((15+g)/g)^{j/2}\), impose the square sum, and prune derivatives by Sturm counts, recursing on the gcd for multiplicities. The two sets of 32 factors agree exactly. The global K test of §5 alone excludes 18. The receipt includes the 32 factors, multiplicities, traces and branch decisions under verification.new.ledger. Its final column gives the minimum contradiction margin for a subset, the upper bound on negative entries for the trace argument or the isolated eigenvalue.

**Residue 5.** The only possible negative diagonal is \(-3\). Each such entry uses at least 3 of the negative trace. There are at most \(b_k=\max(0,6k-1)\) such entries. Therefore \(t\ge375-8b_k\), which exceeds the maxima in all three negative-trace rows. For \(t=327\) the unique factor is
\[
 p=2X^3-7X^2+5X-1=(2X-1)(X^2-3X+1).
\]
The matrix \(Q(4X^2-12X+4I)\) has just one nonzero eigenvalue, 17, at \(x=1/2\). Its second factor is \(S^2-24S+139I\equiv J\bmod2\), hence the product has positive odd diagonal entries. Trace 17 is impossible.

**Residue 1.** Put \(W=\{i:Q_{ii}=1\}\), \(\ell=|W|\), \(v=\mathbf1_W\), and let \(\operatorname{tr}_W\) sum the indicated diagonal entries. The remaining diagonal entries are at least 9, so \(\ell\ge(675-t)/8\ge45+3k\). Set \(D=\operatorname{tr}_W Q_+\le\ell+18k\).

On \(x>1\), we have \(-M/Q=1/(2x)\le2/5\). Elsewhere \(M\ge0\). Consequently \(M\succeq-(2/5)Q_+\). Also \(XQ\preceq(5/2)Q_+\), since on the negative part \(x>0\). Applying (1), and bounding the Rayleigh quotient on \(W\) by the trace of the PSD compression, gives
\[
 \operatorname{tr}_W M^2\le110\ell+5D,\qquad
 v^tMv\ge-(2/5)\ell D.
\]
Every entry square is at least 1, and inside \(W\times W\) it is at least \(3+2M_{ij}\) by the congruence in (1). Summing over rows in \(W\) and **all** columns gives
\[
 75\ell+2\ell^2-\tfrac45\ell(\ell+18k)
 \ \le\ 75\ell+2\ell^2+2v^tMv
 \ \le\ \operatorname{tr}_W M^2
 \ \le\ 110\ell+5(\ell+18k).
\]
The leftmost expression exceeds the rightmost by \(\frac65\ell^2-(40+\frac{72}5k)\ell-90k\). Its minimum on the indicated integer ranges is 630 for \(k=0\) and \(318/5\) for \(k=1\). This eliminates the last 14 spectra. ∎

## 7. Scope, priority and reproduction

**Boundary and falsification checks.**

|Question|Resolution|
|---|---|
|Could orientation, antipodes or missing diagonal terms account for the gap?|The ordered atoms satisfy all marginals. The four exact constructions and the shell factorizations fix the normalization.|
|Could a higher degree eliminate 82, 132 or 165?|The polynomial and moment inequalities give a simultaneous witness in every degree. The integer witnesses also have genuine two-graph totals.|
|Which information separates the bounds?|At 31 a zero diagonal forces projector rows, at 36 odd entries force a squared-norm minimum, and at 38 a common residue forces a Rayleigh inequality. At 30 the decisive subset depends on the individual cubic diagonals.|
|How far does the conclusion extend?|It covers the stated averaged one-anchor constraints. Stronger label-dependent conditions, four-point relaxations and existence at the remaining ceilings are separate questions. Section 5.2 of arXiv:1812.06045v2 reports numerically that \(\Delta_6=\Delta_3\) for \(d\le3a^2-16\) (\(d\le131\) at \(a=7\)), which qualifies the four-point remark.|

**Novelty accounting.**

* **N0.** The relative bound, the Bachoc-Vallentin kernels, [Barg-Yu specialization](https://arxiv.org/abs/1311.3219), [Okuda-Yu](https://arxiv.org/abs/1409.6995), [Glazyrin-Yu, §2.2](https://arxiv.org/pdf/1611.09479), and the Kao-Yu switching reduction are prior work. Barg-Yu Table 3 lists 75 for angle \(1/7\) at \(d=30\), the public baseline improved here from 75 to 74. [De Laat, Machado, de Oliveira Filho and Vallentin, Sections 5.1.2 and 5.2](https://arxiv.org/abs/1812.06045) already describe coincidence with the relative bound in the relevant regime (section numbering follows arXiv:1812.06045v2; the publisher numbering was not inspected), and Section 5.2 reports numerically that \(\Delta_6=\Delta_3\) for \(d\le3a^2-16\) (\(d\le131\) at \(a=7\)). [De Laat, Machado and de Muinck Keizer, Section 6](https://arxiv.org/abs/2211.16471) reports bounds for \(N_{1/7}(d)\), with las3 improving the LP bound at \(a=7, d=13\) from 17 to 16. [Greaves et al.](https://arxiv.org/abs/1403.2155) and [Greaves](https://arxiv.org/abs/1612.03644) supply arithmetic methods. [Balla et al.](https://arxiv.org/abs/1606.06620) study large-dimensional fixed angles by graph methods. These sources do not define one common stronger rank-constrained SDP. The four constructions and all 15 sibling-study comparisons are credited to prior work or the sibling study (Foundation-0/math0#524, commit a32c8bca46ae).
* **N1.** The explicit simultaneous rational lifts, the elementary polynomial verification, the sign-graph witnesses, the infinite parity comparison and the spectral implication in §4 supply proofs and reproducible certificates. No priority is claimed for the observation of coincidence.
* **N2_provisional.** The local subset argument and \(N_{1/7}(30)\le74\) improve the public baseline from 75 to 74 (Barg-Yu Table 3 and the sibling study Foundation-0/math0#524, commit a32c8bca46ae). Targeted searches for 75 lines in dimension 30, fixed cosine \(1/7\), and Seidel parity, including [Lin-Yu](https://arxiv.org/abs/1801.04502) and [Djaljapayan-Liao-Yu](https://arxiv.org/abs/2611.34855), located no corresponding exclusion. This is a limited literature check. Priority remains provisional. No optimality claim is made at 74.

**Reproduction.** From this directory run

~~~sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_c5_3pt_sdp.py
python3 -I -B mutate_c5_3pt_sdp.py
python3 -I -B run_r4.py --check
sha256sum -c SHA256SUMS.txt
~~~

The verifier is standalone. In addition to the all-degree proof it forms 7,020 indicator matrices, 7,020 pair scalars and 3,510 each of the projected and unprojected Seidel tests for degrees 0 through 64 at both \(R\) and the integer floor. Every zero pivot must have zero residual row. It checks 85 comparison spectra, the 32 additional spectra and 1,353 spectral size tests. The mutation suite requires the first diagnostic to match for each of 83 single faults: 72 structural-guard mutants that break a proof step or an input check, and 11 pin/constant sanity mutants that only alter an expected constant or hash pin, so their kills are automatic. The seidel.label check verifies an algebraic identity that holds by construction. The R4 driver checks byte parity and empty stderr for both programs in all three modes, the AST, CLI behavior, the main 27-row summary table and six release hashes; the remaining prose tables are not machine-checked. Use its write mode only to regenerate the receipt and manifest after an intentional change. The manifest omits only itself.
