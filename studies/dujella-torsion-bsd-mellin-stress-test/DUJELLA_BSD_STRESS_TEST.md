# What survives from conductor 389 at rank 18?

## Results and scope

|Verdict|Claim|Evidence|
|---|---|---|
|**VERIFIED**|ICARM 5641 has rational rank at least 18 and trivial torsion. Over $\mathbb Q(\sqrt{-3})$ the same curve has rank at least 36 and trivial torsion.|Two independence arguments, 18 explicit twist images and two split reductions.|
|**VERIFIED**|The regulator of the listed subgroup rounds to all 52 posted fractional digits.|A rational enclosure of all 171 independent entries, two exact shifted determinants and an independent numerical check.|
|**OBSTRUCTION**|Paper 6's absolute Mellin estimate cannot give the odd-square certificate for this model at rank 18.|Even the first summand in the termwise absolute bound exceeds 23 times the most permissive threshold.|
|**VERIFIED**|Three Benamara lower bounds of 10 and the Costa–Lozano-Robledo lower bound of 34 with sign $-1$.|Supplemental public point data, independent local tests, and standard local root-number formulas.|
|**PARTIAL**|The four parity upgrades remain conditional here.|Two base ranks and four isogeny descent pairs are certified. The two Adzaga field labels lack numerical definitions in the harvest.|
|**PARTIAL**|No exact rank, full index, value of $L^{(18)}(1)$ or order of Sha is claimed for 5641.|The height determinant concerns the supplied list. The analytic computation below is a bound on a method.|

“Verified” denotes reproducible arithmetic and deductions using the specified mathematical theorems. The only Lean result in this package is the final odd-square implication and its sharp endpoint. I use the December 25 papers as supplied texts. Their global theorems and formal libraries were not re-proved here.

The primary inputs are the five original Dujella/ICARM files, the two supplied Why-Peel reports and the TeX of Papers 3 and 6. The `inputs` object pins their exact bytes. I separately followed public references for examples where the table lacks equations. `EXTRA_WITNESSES.json` contains transformed numerical data, local test inputs and primality certificates.

Neither executable reads the other's source or output, the receipt, or any network resource.

## 1. The rational curve and the field of degree two

### 1.1 Model, normalization and local data

`icarm_curve_5641.html:32-49,55-81` gives

$$
 E\colon y^2=x^3+k,\qquad k=10214076922742683600412098584941792089884,
$$

$(a_1,a_2,a_3,a_4,a_6)=(0,0,0,0,k)$, $(c_4,c_6)=(0,-8824962461249678630756053177389708365659776)$, and $j=0$. The stated specialization of rank-4 family 5569 is $(-7/8,-5/8,-1/4,3/16,2822744/6978815)$. This is recorded provenance. The family's parametrization is absent. Both the plot payload and displayed point list are read.

The text's shortened metadata conductor is superseded by its full table value.

Let $P=196375809688292829164869970064773$. Then

$$
 k=2^2 3^3\cdot401\cdot1201\cdot P,\qquad
 \Delta=-432 k^2,\qquad N=2^4 3^2(401\cdot1201\cdot P)^2.
$$

|Quantity|Exact integer|
|---|---:|
|$\Delta$|−45069422709760408338272244268879697993644447062530954664726119966482591248777652992|
|$N$|1287992189922279616434391982992675411341005002930125590555730451717037930063376|

|$p$|$v_p(k)$|$v_p(\Delta)$|Kodaira|geometric components|$f_p$|$c_p$|
|---:|---:|---:|---|---:|---:|---:|
|2|2|8|$I_0^*$|5|4|2|
|3|3|9|$III^*$|8|2|2|
|401|1|2|$II$|1|2|1|
|1201|1|2|$II$|1|2|1|
|$P$|1|2|$II$|1|2|1|

Primality is deterministic. The primary chain proves full multiplicative order modulo each large candidate using a completely factored predecessor, then trial division. The other chain uses one prime factor exceeding the square root at each step by Pocklington. Both finish at trial division. Minimality follows since every discriminant valuation is below 12.

Outside the table the discriminant is a unit.

The decisions in Tate's algorithm use Ogg's formula $f_p=v_p(\Delta)+1-m_p$. See [Barrios and Roy, Local data of rational elliptic curves](https://arxiv.org/abs/2104.10337) and [Tate's algorithm and Ogg's formula](https://mathworld.wolfram.com/TatesAlgorithm.html).

* At 2 substitute $y=Y+2$. Then $a_3=4$ and $v_2(a_6)=v_2(k-4)=3$. The step-six cubic $T^3+1$ is separable with one residue root. Thus $c_2=1+1$.

* At 3, $k/27\equiv1\bmod9$. The cubic has a triple root at $-1$. Translate $x=X-3$ to get $(a_2,a_4,a_6)=(-9,27,k-27)$ with valuations $(2,3,5)$. The rescaled quadratic at the $IV^*$ test has double root 0. The exact valuation 3 of $a_4$ gives $III^*$ and $c_3=2$.

* At each other bad prime $v_p(a_6)=1$ gives $II$. Hence $C=\prod c_p=4$.

The real differential is $dx/(2y)$. The heights in the source agree with $\log\max(|c_4|^3,c_6^2)\simeq197.7723$ and $-\frac14\log(\Omega^4/12)\simeq14.5387$, rounded to four decimals. The latter uses the complex area convention $\operatorname{area}=\Omega^2/(2\sqrt3)$. Indeed the imaginary period comes from the negative-$k$ real integral, of length $\Omega/\sqrt3$ by beta reflection.

For negative discriminant the real and imaginary axes span a rectangular sublattice of index two in the conjugation-stable period lattice. This convention check does not identify a site-wide definition by inference from one curve.

### 1.2 Exact group audit

Write $x=A/D$ in lowest terms with $D>0$, $M=\max(|A|,D)$. The naive logarithmic height is exactly $\log M$. The receipt stores its integer argument for every point and every pair. $H$ denotes the canonical height for $2[O]$. Each last column below is a lower truncation with error less than $10^{-6}$.

|$i$|$x$|$y$|$M$|$H(P_i)$|
|---:|---:|---:|---:|---:|
|1|-21652808368755|7892100391708490247|21652808368755|29.609321|
|2|-9854441545755|96213886342323047253|9854441545755|29.546793|
|3|7225262160306|102913883877020459850|7225262160306|28.849161|
|4|-3849056858622|100782201933718648506|3849056858622|28.833607|
|5|69637522047090|589841669725718453622|69637522047090|29.728053|
|6|123572700422245|1377387180706732352747|123572700422245|32.556473|
|7|19878763092649/4|813361124524639254805/8|19878763092649|32.565627|
|8|56194807750737/4|911677606052418486873/8|56194807750737|30.989998|
|9|385016132690521/16|9945383762345233600675/64|385016132690521|34.172883|
|10|-516913375504451/25|4634219309061454640657/125|516913375504451|34.470371|
|11|1308681389864749/25|48999022258462444687193/125|1308681389864749|35.069453|
|12|42299376732650005/9|8699633835814451608106669/27|42299376732650005|38.286387|
|13|76053773064421753/16|20973995349582934818387379/64|76053773064421753|38.873024|
|14|9142824626056410/289|1005387016864680119242386/4913|9142824626056410|34.854073|
|15|19240938228165529/400|2788720124181945673670333/8000|19240938228165529|37.781576|
|16|-29039195056474398/4489|29991012836170762212096402/300763|29039195056474398|37.250143|
|17|-486125058851751950/52441|1165397594079687063294234158/12008989|486125058851751950|41.366541|
|18|22873662331470946698/58081|109405679363324934633653856606/13997521|22873662331470946698|42.269357|

For the 153 unordered pairs both signs are evaluated. For distinct abscissae the slope is $(\pm y_j-y_i)/(x_j-x_i)$, then $x'=s^2-x_i-x_j$, $y'=s(x_i-x')-y_i$. Vertical lines give $O$. The tangent uses $3x_i^2/(2y_i)$. The first verifier checks the two parallelogram identities as group identities.

The other clears denominators, uses the line coefficients and checks the product of its three intersection abscissae. As a compact regression test,

$$
 P_1-P_2=(437464138283665/4,\ 9185496421862019582649/8).
$$

`VERIFICATION_RECEIPT.json` stores every `[i,j,plus,minus]` in `pairs`, with `[x,y,M]` triples, and all 324 signed matrix floors in `bounds.gram_floor_80`.

### 1.3 An independence proof which needs no heights

At an odd good prime and a simple root $r$ of the reduced cubic $f$, let $\chi_{p,r}$ be the square class of $x-r$, written as a bit. At $O$ use 1 in the multiplicative group, at $(r,0)$ use $f'(r)$. This is the usual 2-isogeny descent function after translation. For a nonvertical line its three values multiply to a square by evaluating the intersection cubic at $r$.

At a line through $(r,0)$ cancel the linear factor and the other two values multiply to $f'(r)$. Vertical pairs cancel. This proves additivity, including tangent multiplicities. A reduced denominator divisible by $p$ gives $O$.

The 18 rows $(p,r)$ with columns in the order above are

$$
\begin{aligned}
 &(5,1),(11,1),(17,13),(19,5),(19,16),(23,10),\\
 &(29,10),(41,36),(43,21),(43,25),(47,11),(53,48),\\
 &(59,32),(67,27),(67,46),(71,30),(83,41),(97,13).
\end{aligned}
$$

`square_classes` gives the little-endian masks. Binary elimination has rank 18. Independently, the column subset sums fill a set of size $262144$. Good split primes 7 and 31 in $K=\mathbb Q(\sqrt{-3})$ give orders 13 and 43. For each primary component use prime-to-residue-characteristic injectivity, with the opposite prime for 7 and 31. This proves trivial torsion already over $K$.

Consequently a relation divided by its coefficient gcd still holds and must have some odd coefficient, impossible by the matrix. The image is also independent modulo 2 in the free lattice, so the index in its saturation is odd by Smith normal form. **No 2-Selmer upper bound for 5641 follows from these 18 rows.**

### 1.4 Base change, twist and the rank-36 row

For any rational short model $y^2=x^3+ax+b$ use the twist $(d^2a,d^3b)$ and map

$$
 (X,Y)\longmapsto (X/d,Y/(d\sqrt d)).
$$

Its rational points are exactly the anti-invariant points of the original curve over the quadratic field. The inverse on the negative eigenspace and the fixed point description on the positive one give

$$
 E(\mathbb Q(\sqrt d))\otimes\mathbb Q
 \simeq (E(\mathbb Q)\otimes\mathbb Q)\oplus(E^d(\mathbb Q)\otimes\mathbb Q)
$$

by $(1\pm\sigma)/2$. Integral recovery can have a 2-primary defect since only twice each point necessarily splits. A curve defined solely over a quadratic field need not have this presentation.

Here $\zeta=(-1+\sqrt{-3})/2$ gives $\rho(x,y)=(\zeta x,y)$. Three points on a horizontal line give $1+\rho+\rho^2=0$. Thus $\rho-\rho^2$ is anti-invariant and its square is $[-3]$. It carries the 18 independent points injectively after tensoring to the minus space. The rational twist coordinates are

$$
 (X,Y)=((x^3+4k)/x^2,\ y(x^3-8k)/x^3),\qquad Y^2=X^3-27k.
$$

The first implementation computes conjugate differences in the exact field. The second composes the two degree-three maps and checks tripling after rescaling. This independently realizes the first row of `torsquad.html:52`. In fact the rational ranks of the two factors agree by isogeny.

## 2. A rational replacement for the Gram corner

### 2.1 Rigorous height intervals

Use $H(T)=\lim_m4^{-m}\log M(2^mT)$. This is the $x$-height normalization in Paper 6, twice the convention with a prefactor $1/2$. The standard canonical height theorem supplies quadraticity. For background on homogeneous duplication see [Müller and Stoll](https://arxiv.org/abs/1509.08748). Here the model permits a short proof of the entire finite correction.

The lift on primitive coordinates is

$$
 (F,G)=(A(A^3-8kD^3),4D(A^3+kD^3)).
$$

A prime dividing $D$ cannot divide $F$. At any other prime, simultaneous vanishing of $F,G$ forces both partial derivatives to vanish at the reduction, since at $D=1$ the expressions are $(3x^2)^2-2x(2y)^2$ and $(2y)^2$. Conversely a singular reduction makes both vanish. Every component quotient has order dividing two by §1.1, so $2T$ and all later doubles have smooth reduction everywhere.

Thus $g=\gcd(F,G)$ is needed **once**. Both the first duplication and the next gcd are checked.

Choose $B=2^{45}$, $c=k/B^3\in(1/5,1/4)$, $M_B=\max(|A|,BD)$. The two log norms differ by at most $\log B$, immaterial in the limit. Initialize $(X,Z)=(A,BD)/M_B$ and iterate

$$
 (U,V)=(X(X^3-8cZ^3),4Z(X^3+cZ^3)),\quad q=\max(|U|,|V|),\quad (X,Z)\gets (U,V)/q .
$$

Homogeneity and telescoping give

$$
 H(T)=\log M_B-\tfrac14\log g+\sum_{j\ge1}4^{-j}\log q_j .
$$

On the max-norm unit sphere, $1/4\le q\le5$. If $|X|=1$ and $|Z|\le1/2$ use $|U|\ge3/4$, otherwise for $|X|=1$ use $|V|\ge3/2$. If $|Z|=1$ and $|V|<1/4$, then $|X|>1/2$ and $X^3,cZ^3$ have opposite signs, giving $|U|>4/5$. The omitted tail after 165 steps is at most $\log(5)/(3\cdot4^{165})<2^{-330}$.

**Rounding proof for `verify_dujella_bsd.py:181-248`.** Let $\eta=2^{-1680}$ and let $e_j$ be the sup error of the normalized vector. The integer implementation floors scaled products, including signed products. Its normalized coordinates stay in the unit box. At fixed input the $X^3$ and $cZ^3$ errors are at most $2\eta$ and $3\eta/2$, respectively.

Both output errors before normalization are at most $16\eta$. Row sums of absolute derivatives are at most 12 and 20 on the box. The norm error is at most $20e_{j-1}+16\eta$. Normalizing costs at most $2/q\le8$ times this, plus $\eta$ for division. Hence

$$
 e_0\le\eta,\qquad e_j\le160e_{j-1}+129\eta\le2\cdot256^j\eta .
$$

At the last norm evaluation $e_{164}\le2^{-367}$. The computed norm exceeds $1/5$, so the log error from the orbit is bounded by five times the norm error.

For logs the unit is $u=2^{-360}$. Reduce by $2^e$ to $1\le t<2$, $|e|\le1024$. With $v=(t-1)/(t+1)$ use 116 odd powers through degree 231. The omitted log is at most $2(1/3)^{233}/(233(1-1/9))<u$. The stored $v$ and $v^2$ have errors at most $u$ and $2u$. Each power update adds at most $3u$ to the previous error because all factors lie in $[0,1]$.

Including term divisions, doubling and tail gives less than $2^{17}u$ per unit log. Including $\log 2$ gives less than $2^{-332}$ per reduced log. Weighting, the 166 final shifts, orbit errors and truncation together cost less than $2^{-328}$ per height. Polarization costs at most $3/2$ times that.

The code demands that a radius $2^{-325}$ lie strictly inside one decimal cell before outputting its floor. All these bounds use rational operations.

The other implementation uses $H(P_i-P_j)$ instead of $H(P_i+P_j)$, a shift of $10^{14}$ to keep $x+\text{shift}>0$, and 166 Decimal iterations at 158 significant digits. Its real correction is the log of $4(x^3+k)(x(2T)+s)/(x+s)^4$. This is a numerical check, with the proof supplied by the preceding enclosures.

### 2.2 Positive definiteness, conditioning and precision

Put $H_{ii}=H(P_i)$, $H_{ij}=(H(P_i+P_j)-H_{ii}-H_{jj})/2$ for $i\ne j$. Let $S=10^{80}$, $J=\lfloor SH\rfloor$ entrywise. For symmetric errors smaller than $1/S$ the spectral norm is below $18/S$ by the row-sum bound. Therefore

$$
 0\prec(J-18I)/S\prec H\prec(J+18I)/S .
$$

Positive leading minors of the left endpoint certify the first inequality. Congruence by the inverse square root of a positive matrix proves determinant monotonicity in this order. Fraction-free Bareiss and reverse-order rational Schur elimination independently give

$$
 \det(J-18I)/S^{18}<R_W=\det H<\det(J+18I)/S^{18}.
$$

The two ends lie in the same interval $[r,r+10^{-55})$, where

`4560850669596653123947.2839472155444997380181107198846937101502138684250154717`

is $r$. In particular they give the same nearest multiple of $10^{-52}$ as the HTML,

`4560850669596653123947.2839472155444997380181107198846937101502138684250155`.

The same shifted minors bracket the extreme eigenvalues by $0.721<\lambda_{\min}\le0.722$ and $105.111\le\lambda_{\max}<105.112$. Thus $105111/722\le\kappa_2<105112/721$. Exact perturbations of both symmetric positions by $+10^{-6}$ decrease the determinant at $(1,2)$ and increase it at $(1,3)$, even allowing the full enclosure error. This rules out a universal increasing-entry rule here.

The two positive-definite endpoints repair that failure without enumerating corners.

For entrywise absolute error $2^{-b}$, set $\delta=18000/(721\cdot2^b)$. When $\delta<1$, conjugation by $H^{-1/2}$ puts the determinant ratio in $[(1-\delta)^{18},(1+\delta)^{18}]$. These are the **least** $b$ satisfying the particular sufficient inequality $(1+\delta)^{18}-1<2^{-t}$.

|relative target $t$|1|10|53|80|128|240|
|---|---:|---:|---:|---:|---:|---:|
|absolute fractional bits $b$|11|19|62|89|137|249|

The table concerns error in the assembled entries. An enclosure of each raw height should allow the polarization factor $3/2$. The condition bound depends on the basis. A unimodular shear can make it arbitrarily worse with unchanged determinant.

### 2.3 Real period

There is one real component. Substitution $x=k^{1/3}t$ on both branches gives $\Omega=k^{-1/6}\int_{-1}^\infty(1+t^3)^{-1/2}dt$. The negative and positive pieces are $B(1/3,1/2)/3$ and $B(1/3,1/6)/3$. Reflection makes their ratio $1/2$. Substitute $t=1/u^2$ above 1. With $I_m=\int_0^1(1+u^m)^{-1/2}du$ this gives $\Omega=3(I_3+2I_6)/(2k^{1/6})$.

Expand about 2. The terms for $\sqrt2 I_m$ start at 1 and have successive ratio $(2n+1)m/[4(m(n+1)+1)]$ by beta integration. Each ratio is below $1/2$. Floor 320 terms of each weighted series at scale $2^{360}$, add 640 units and $6\cdot2^{-320}$ in real units for the upper error. Bracket $(8k)^{1/6}$ by integer bisection. Both bounds give the same floor in units of $10^{-80}$,

`90307916138744566006170190457866759084353276023656470792938694993133600816`.

For a separate check translate $t+1=\sqrt3\,u^2$ and set $u=\tan\theta$. The resulting quartic integral is a complete elliptic integral with squared modulus $(2+\sqrt3)/4$, so

$$
 \Omega=\frac{\pi}{k^{1/6}3^{1/4}\operatorname{AGM}(1,\sqrt{2-\sqrt3}/2)}
 \simeq 9.03079161387445660061701904578668\cdot 10^{-7}.
$$

## 3. Why the rank-two Sha test stops

### 3.1 Replaying the small example

The supplied `WHY_PEEL_PAPERS_5_8.md:86-103` and Paper 6 TeX `14134-14293` use $y^2+y=x^3+x^2-2x$, $P=(0,0)$, $Q=(1,0)$. Their primitive doubling bounds are

$$
 \tfrac12\log(A^2+4D^2/3)\le H(T)\le\log M+\tfrac13\log17 .
$$

They follow by bounding the duplication polynomials by $17M^4$ and the first numerator below by $(A^2+4D^2/3)^2$, with no removed gcd on this model. Two doublings give $x(4T)=114/121,1431/961,47503/16641$ in the order $P,Q,P-Q$. Dividing the bounds by 16 encloses the three heights in $(.324,.36),(.468,.52),(.677,.74)$. The partials of $hk-(h+k-l)^2/4$ are half the three triangle differences.

All are positive throughout the box. The lower corner is

$$
 593303/4000000>147/1000.
$$

Using the paper's $\Omega>4.4$, basis, local factors and analytic estimate gives

$$
 \#\mathrm{Sha}<\frac{389}{4\pi^2e(4.4)(.147)}
 <\frac{60781250000}{10801364343}<9 .
$$

Both verifiers reproduce the arithmetic. Oddness requires the 2-primary input from that example. Squareness uses finiteness and Cassels–Tate duality. The paper's descent, basis argument, analytic comparison and strong BSD identity remain cited hypotheses for this replay. Without oddness 4 survives. Without squareness 3 survives. At a non-strict 9 the odd square 9 survives.

### 3.2 The general gate and the missing index

Assume the list has full rank $r$, index $I$ in the free part, and torsion order $T$. Write $L^*=L^{(r)}(E,1)/r!$. Granting the leading coefficient identity,

$$
 R_W=I^2R_E,\qquad
 \#\mathrm{Sha}=\frac{L^* I^2 T^2}{C\,\Omega R_W}.
$$

For an inclusive analytic upper bound $U$ and positive lower bounds $\omega,R_-$, the exact test is $U I^2 T^2<9C\omega R_-$, given odd square order. `SquareGate.lean:5-19` proves the cleared natural-number form. A strict analytic upper bound can itself supply the strictness at equality. If only squareness is known replace 9 by 4.

The threshold is optimal for those inputs. At $L^*/(C\Omega R_W)=1$ and $T=1$, $(I,\#\mathrm{Sha})=(1,1)$ and $(3,9)$ yield the same observation. These are algebraic alternatives, with no existence claim about two particular curves. A numerical example of this index problem appears in §5. Multiplying one basis vector by 3 multiplies its Gram determinant by 9 and preserves mod-2 rank.

The exact cancellation factor is $\gcd(C,I^2T^2)$ in the integer part. For 5641, $C=4$, $T=1$, and any full-rank index is odd. Nothing cancels. Even with $I=1$ the height calculation cannot certify oddness of Sha.

### 3.3 A quantitative obstruction even in the best case

Temporarily impose $r_{\rm an}=r_{\rm alg}=18$, the BSD identity, $I=1$ and odd square order. Set $D_*=4\Omega R_W$. Strict rational endpoints give

$$
 16475236791650862<D_*<16475236791650863,\qquad
 148277131124857758<9D_*<148277131124857759 .
$$

These are prospective scales. No leading coefficient has been measured. For index $I$ both relevant scales divide by $I^2$.

With $A_N=\sqrt N/(2\pi)$, `lem:additive-coefficient` at Paper 6 lines 14159 onward gives two upper bounds. To reproduce them put $F(u)=\sum_{n\ge1}(a_n/n)e^{-nu/A_N}$. The integrated formula below and integration by parts turn $|F|<c/u^\lambda$ into $|L^*|<2c/\lambda^{18}$. The elementary majorant $|a_n|\le n$ gives $|F|<2A_N^2/(eu^2)$.

Additivity at 2 deletes the even terms, giving $|F|\le1/(2\sinh(u/A_N))<A_N/(2u)$.

|Bound $B$|least $b$ for $B2^{-b}<9D_*$|for $8D_*$|for $D_*$|
|---|---:|---:|---:|
|$A_N$|71|71|74|
|$A_N^2/(2^{16}e)$|180|180|183|

The code brackets $\sqrt N$ by consecutive integers and uses $3.14<\pi<22/7$ and $2.71<e<2.719$. For instance the alternating Machin formula $\pi=16\arctan(1/5)-4\arctan(1/239)$ through the $x^7$ term with next-term error, and $\sum_{j=0}^7 1/j!$ with tail below $9/(8\cdot8!)$, suffice. The tests prove *both* neighboring power-of-two inequalities.

These bits quantify required improvement of a bound or a fixed absolute error budget relative to that scale. An actual center $m$ with error $\epsilon$ needs $m+\epsilon<9D_{*,-}/I^2$. At the hypothetical center $D_*$ the ideal margin is $8D_*$. For arbitrary centers approaching the threshold there is no uniform precision.

For the unnormalized derivative multiply center, scale and margin by $18!=6402373705728000$. Additional rounding precision alone never shrinks a mathematical majorant.

**First-term obstruction.** Under the rank assumption the functional equation has positive sign and the completed Mellin halves contribute equally in degree 18. Lower Taylor coefficients vanish. The integral is

$$
 L^*=-\frac{2}{18!}\int_1^\infty F'(u)\log^{18}u\,du .
$$

The series is absolutely integrable there for fixed $N$. In a bound which takes absolute values term by term *before any cancellation*, the $a_1=1$ term alone contributes

$$
 \frac{2}{18!}\int_{1/A_N}^{\infty} e^{-v}\log^{18}(A_Nv)\,dv
 >\frac{2\cdot88^{18}}{9\cdot18!}
 =\frac{277872442529900378309313691648}{79930202625}>23(9D_*).
$$

Restrict to $[1,2]$, use $A_N>(2.719)^{88}>e^{88}$ and $e^{-2}>1/9$. This proof applies even with exact Fourier coefficients and infinite working precision. It is a lower bound on an **absolute majorant**, never on $L^*$. Signed grouping, other integral representations or new arithmetic information could avoid it.

Paper 7's smooth-test bounds in the supplied audit give no explicit constant and cutoff for this computation.

## 4. Audit of the quadratic records

The 26 types are the cyclic groups of orders $1,\ldots,16,18$, the six $C_2\times C_{2m}$, $1\le m\le6$, and $C_3^2,C_3\times C_6,C_4^2$. The rational list uses orders $1,\ldots,10,12$ and the first four products with $C_2$. These are theorem inputs, checked as finite sets against the pages.

See [Kamienny and Najman on quadratic torsion](https://arxiv.org/abs/1103.5906) and [Dujella's table](https://dujella.github.io/tors/torsquad.html). For invariant factors $a\mid b$ we test order $ab$, exponent $b$, $t=\dim T[2]=[2\mid a]+[2\mid b]$ and the necessary Weil pairing condition $\mu_a\subset K$. The last three types force $d=-3,-3,-1$, respectively.

`torsquad.html:32-112` controls the reading of `torsquad_parsed.json`. The two agree on bounds and primary field labels. Several bracketed references, three alternative field labels and their associations are lost in the parsed file. Only $d_{20}=23527693330602837355$ and $d_{38}=-13080202451791728142732419552620039421$ are defined. The parsed numeric substitutions 250 and 173 are unsupported.

$d_{235}$ is also undefined. The column gives **radicands**. A squarefree radicand $d$ has field discriminant $d$ for $d\equiv1\bmod4$, otherwise $4d$. All resolved values pass trial squarefreeness tests. Unresolved values remain null.

Here $n$ means $C_n$, 0 is trivial, the dot means outside Mazur's list, and Q and K are **reported lower bounds for the type**, potentially on different curves. Parentheses mark conditional entries. A slash separates source reference groups. `tors.html:46-88` and `rankhist.html` supply the rational comparison. No historical assertion of exact rank in those files is used as a certificate.

|type|order|$t$|Q|K|field label|references|
|---|---:|---:|---:|---:|---|---|
|0|1|0|32|36|-3|Li2,Vo|
|2|2|1|22|28|-1|Wa,ACP,ADJBP|
|3|3|0|15|22|-3|Na,ER|
|4|4|1|13|16|605113|Vo|
|5|5|0|10|13|367327|EK1,Vo|
|6|6|1|10|15|330374|EK1,Vo|
|7|7|0|6|10|30781|DK,Vo|
|8|8|1|6|10 (11)|1680281 (d20)|DP1,Vo / Si2,Vo|
|9|9|0|4|8|408729|Du,Vo|
|10|10|1|4|8|234649|Ra2,Vo|
|11|11|0|·|3|12601|Vo|
|12|12|1|4|8 (9)|d250|Ad|
|13|13|0|·|2|193|Ra1|
|14|14|1|·|3|430|HH|
|15|15|0|·|2|190|Vo|
|16|16|1|·|4|-183443183|Vo|
|18|18|1|·|2|9049|BBDN / Vo|
|2×2|4|2|15|22 (23)|d173 (d38)|Li1 / Li1,Vo|
|2×4|8|2|10|15|9739|Si1,Vo|
|2×6|12|2|6|10 (11)|624341 (d235)|ADJBP / Ad|
|2×8|16|2|3|8|31230597|ADJBP|
|2×10|20|2|·|5|2740223761|He,Vo|
|2×12|24|2|·|5|-295935|Du,Vo|
|3×3|9|0|·|10|-3|Be / Be,Vo|
|3×6|18|1|·|6|-3|JB / At,Vo / At,Pe,Vo|
|4×4|16|2|·|8|-1|Pe|

### Records still lacking matching witnesses

* **Adzaga.** The bibliography (`torsquad.html:127`) identifies an order-12 preprint. The $8\ (9)$ row has one label $d_{250}$. The final reference in the $C_2\times C_6$ row accompanies the alternative $d_{235}$, distinct from 624341. There are no coefficients or point lists here for either Adzaga claim. The supplied data support attribution and the conditional labels only.

* **Helm and Voznyy.** Lines 94 and 233 attribute the order-20 type to `[He, Vo]` and record Helm's personal communication. $d=2740223761$ is valid as a field parameter. No matching model or rank-five witnesses were located. The example in §6 proves the type on another field.

## 5. Additional public witnesses, separated from the harvest

The supplement uses only numerical facts, transformed to $Y^2=X^3+A X^2+B X+C_0$. Its first six models follow the three pairs in [Benamara, Appendix A](https://www.preprints.org/manuscript/202611.2235), and its seventh follows [ICARM 4239](https://elliptic-rank.icarm.cloud/curve/4239). For $y^2+a_1xy+a_3y=x^3+a_4x+a_6$ take $X=4x$, $Y=8y+4a_1x+4a_3$.

This gives $(A,B,C_0)=(a_1^2,16a_4+8a_1a_3,64a_6+16a_3^2)$. For each list the receipt includes an independently reproducible full-rank binary minor as in §1.3. The two programs find or check roots independently and use binary elimination versus an odd integer determinant.

### 5.1 Benamara's three examples

|pair|rational point counts in the two lists|good split primes|orders|K lower bound|
|---|---|---|---|---:|
|1|6 + 4|13, 19|18, 27|10|
|2|6 + 4|7, 43|9, 54|10|
|3|5 + 5|61, 97|72, 99|10|

For every pair depress the cubic. The coefficients become $(B-A^2/3,C_0-AB/3+2A^3/27)$ and the partner multiplies them by $(9,-27)$. Thus the second list maps to the anti-invariant part for $d=-3$. Each curve has a rational flex $(0,\sqrt{C_0})$, as $B^2=4AC_0$ and $C_0$ is a positive square.

The two flexes give independent order-three directions because conjugation has opposite signs and 2 is invertible modulo 3. The split reductions bound torsion by 9. This proves exactly $C_3^2$ and the lower bounds, independent of the preprint's claimed upper bounds.

**A genuine index warning.** In the transformed coordinates of model 1,

$$
 R=(-72267437088,28326549880798092),\qquad
 3R=P_2-P_4-P_5+P_6+(0,\sqrt{C_0}).
$$

Both programs evaluate the relation from Benamara §4.2. Independence forces the free coordinates to be the indicated coefficients divided by 3. Hence the saturation index of that list is divisible by 3 despite full mod-2 rank. For that list the determinant exceeds the saturated determinant by a factor at least 9.

### 5.2 Costa and Lozano-Robledo

`torsquad.html:141-142` cites this result in the bibliography. It is separate from the rank-36 row. I used [the paper, §§2–5](https://hexagonmath.org/pdf/2610.00280v1) and the 32 public points of Elkies, Klagsbrun and Li on the ICARM 4239 page. The 32 independent binary columns and the torsion check below certify the input lower bound.

In model 7 put $a=81B-27$, $b=729C_0-243B+54$, from $(X,Y)\mapsto(9X+3,27Y)$. Set

$$
 D=-10ab(91^3 b^2+8100a^3),\quad
 X_0=-91bD/(10a),\quad Y_0=D^2/(100a^2).
$$

The two points $(X_0,Y_0),(X_0/9,Y_0/27)$ satisfy $y^2=x^3+aD^2x+bD^3$. The exact 411-digit $D$ is in `supplement.D`. It is positive with $v_5(D)=15$. Good-prime tests $(p,r)=(61,15),(47,37)$ of $x-Dr$ give masks 1 and 2. The field's split primes 19, 47 give orders 27, 58 on the base curve. Thus torsion is trivial over the field, and the two eigenspaces give $32+2=34$ independent directions.

**Root numbers.** I use the local formulas in that paper's Proposition 4.1 and Remark 4.2. The original discriminant has prime support listed in `EXTRA_WITNESSES.json` under `bad`, in ascending order with exponents

$(14,9,6,4,2,2,2,2,3,5,2,2,2,1,1)$. These valuations and $c_4,c_6$ certify multiplicative reduction except at 5 and 11. At 5 the short coefficients have valuations $(2,4)$, so type $I_0^*$ becomes good after a ramified quadratic twist and scaling. Both signs are $+1$. At 11 the valuations are $(2,2)$ and type $IV$ gives $(-3/11)=-1$ on both models.

At 2 the base is split by $-c_6\equiv1\bmod8$, and $D/2^8\equiv5\bmod8$ reverses the sign. At odd multiplicative primes the sign is $-(-c_6/p)$ and is multiplied by the Legendre symbol of the local unit of $D$ since the valuations there are even.

The factor $M=D/(2^8 3^{12}5^{15}11^8)$ is prime to the entire bad support, $M\equiv1\bmod4$. Outside the support the twist contributes $(-1/M)=1$ by multiplicativity, including square factors. The negative finite signs on the support are at $2,3,11,37,41$ for the base and $11,31,41,89$ for the twist. Including infinity gives $(+1,-1)$. The quadratic base-change factorization gives $-1$.

Rank at least 35 would follow from parity. No factorization or assertion of squarefreeness of the large residual cofactor is needed.

**Primality evidence.** PARI/GP 2.17.2 generated certificates for the two large bad primes of 4239. Neither runtime uses PARI. Each row $(n,t,s,a,(x,y))$ sets $b=y^2-x^3-ax\bmod n$, $m=n+1-t=sq$. Require nonsingularity at every prime divisor, $[s]P$ finite nonzero in each reduction and $[m]P=O$.

With certified prime $q>(\lfloor\sqrt{\lfloor\sqrt n\rfloor}\rfloor+2)^2$, any prime divisor $\ell\le\sqrt n$ would have $q\mid\#E(\mathbb F_\ell)$, violating Hasse. This proves the chain by induction from its trial/Lucas leaves. One program uses only invertible-denominator group arithmetic. The other evaluates the division polynomials modulo $n$ and checks a unit at $s$ and zero at $m$.

See `verify_dujella_bsd.py:641-679` and `independent_crosscheck.py:525-558`.

## 6. Torsion, isogeny and parity tests

### 6.1 Six small exact controls

On $y^2=x^3+A x^2+B x+C_0$, the first point has the larger cyclic order displayed. Here $s=\sqrt d$. The last column gives split primes followed by their orders. All upper bounds follow by prime-to-characteristic injection. One implementation enumerates the generated subgroup in a quadratic field. The other uses division polynomials, splitting of the cubic and independent point counts.

|type|$d$|$(A,B,C_0)$|first point|second point|primes / orders|
|---|---:|---|---|---|---|
|8|1680281|49,256,0|$(-8,-24)$|none|5,7 / 8,8|
|12|5|48457,269485056,0|$(-36936,-2400840)$|none|11,29 / 12,36|
|2×2|5|0,−1,0|$(0,0)$|$(1,0)$|11,19 / 12,20|
|2×6|17|−23,128,0|$(8,8)$|$((23+s)/2,0)$|13,19 / 12,24|
|2×10|−95|−2327,1368576,0|$(1056,5280)$|$((2327+25s)/2,0)$|13,37 / 20,40|
|3×3|−3|0,0,16|$(0,4)$|$(-4,4s)$|7,13 / 9,9|

These six checks establish exact torsion on test models. They carry no record-rank claim.

### 6.2 From a local squareclass to the two isogeny Selmer groups

Use $F(a,b)\colon y^2=x(x^2+ax+b)$ and its partner $F'=F(-2a,a^2-4b)$. The quotient by $(0,0)$ takes

$$
 (x,y)\mapsto(x+a+b/x,\ y(b-x^2)/x^2).
$$

The dual uses the same formula on the partner then divides coordinates by 4 and 8. Their composite is doubling. For $F(0,-25)$ the point $(25/4,75/8)$ maps to $(9/4,-123/8)$, and both paths agree.

On either target the connecting function $\alpha$ is the square class of $x$, with $\alpha(O)=1,\alpha((0,0))=b$ using that target's coefficient. Substituting $x=d u^2/v^2$ yields the homogeneous space

$$
 w^2=d u^4+a u^2v^2+(b/d)v^4 .
$$

Example $F(0,-4)$ has all four possible classes $\pm1,\pm2$ already on rational torsion. On $F(0,16)$ real solubility excludes negative classes, and for $d=2$ the right side $2u^4+8v^4$ at a primitive 2-adic pair takes only residues $2,8,10\bmod16$. Hence the two Selmer orders are 4 and 1, certifying rank zero.

This also shows why the two torsion dimensions must be accounted for before a rank conclusion.

**Local completeness certificate for the record examples.** At each place compute the two images $L_v,L'_v$ from $b$, its partner and the extra abscissae stored under `gaps.local`. For each nonzero abscissa check that its ordinate square is zero or a local square. At odd $p$ this uses even valuation and a square unit. At 2 it uses even valuation and unit 1 modulo 8.

For real $F(a,b)$ a negative class occurs exactly when $b<0$ or $a>0$ and $a^2>4b$. The sizes provide both lower and upper certificates by

$$
 \dim L_v+\dim L'_v=2+\dim F(\mathbb Q_v)/2F(\mathbb Q_v)-\dim F(\mathbb Q_v)[2].
$$

Indeed compose the two quotient maps. The kernel term has order $4/\#F(\mathbb Q_v)[2]$. The local multiplication-by-two index gives sums 2 at odd primes, 3 at 2 and 1 at infinity. For the finite places this follows on an open formal subgroup from multiplication by 2 on $\mathbb Z_p$, with finite quotient contributing equal kernel and cokernel orders.

At infinity use the circle identity component. Each computed pair reaches the required sum, so neither image can be enlarged.

Include 2 and every prime dividing $b(a^2-4b)$ for both twists, verified by repeated division and primality certificates. Outside this support both images are exactly the unit classes by good reduction, equivalently both have valuation parity zero and their dimensions sum to two. Global candidates therefore have basis $-1,p$ for $p$ in the support.

Intersect their images with all local requirements. The primary computation eliminates linear equations from annihilators. The other concatenates the local spaces, takes the rank with and without adjoining global columns, and subtracts the increase from the dimension of the candidate space.

Let $s,s'$ be these two global dimensions, indexed by **target**. The same composition argument on rational points gives $\operatorname{rank}F(\mathbb Q)+2\le s+s'$. The local product check gives $s-s'=\sum_v(\dim L_v-1)$. The 2-isogeny parity theorem gives $s+s'-2\equiv\dim\mathrm{Sel}_2(F)-\dim F[2](\mathbb Q)\pmod2$.

These uses of local duality, Cassels' formula and the isogeny parity theorem are described in [Klagsbrun §3, Theorems 3.5–3.6](https://arxiv.org/pdf/1201.5408) and [Dokchitser and Dokchitser on isogenies](https://arxiv.org/abs/0906.1815). The parity statement also follows by summing the two isogeny Kummer dimensions and using the isogeny Cassels–Tate pairing on the nondivisible quotient.

It does not assume finite Sha.

### 6.3 Two actual examples over the conditional fields

|source|factor|$s$|$s'$|rank upper $s+s'-2$|parity of 2-Selmer rank|
|---|---|---:|---:|---:|---|
|4119|base|6|18|22|even|
|4119|$d_{38}$ twist|5|10|13|odd|
|6675|base|11|1|10|even|
|6675|$d_{20}$ twist|3|2|3|odd|

These results use the public ICARM curves cited on the original page. I constructed explicit models in their isogeny classes. The table itself does not specify a unique model. `supplement.parity` records the radicand, rational rank, target torsion order, split counts, and for each factor the two dimensions and the first local dimensions in prime order with infinity last.

**[ICARM 4119](https://elliptic-rank.icarm.cloud/curve/4119).** Complete the square as in §5 and translate by the cubic root $t=-33583432010219324455942980953$. This gives

$$
 a=-100750296030657973367828942858,\quad
 b=10272164646412473465237666992529585982542276704020582262041 .
$$

The ratio $(a^2-4b)/d_{38}$ is a positive integer square. Over the quadratic field the cubic splits and the counts at 53,73 are 64,84. The torsion is exactly $C_2^2$. Over $\mathbb Q$ append the rational order-two point to the 22 listed points. The resulting 23-column Kummer matrix is invertible. Thus the free rank is at least 22, and the first descent makes it exactly 22.

This also gives an independent realization of the unconditional lower bound over the *conditional* field. It does not resolve the label $d_{173}$.

**[ICARM 6675](https://elliptic-rank.icarm.cloud/curve/6675).** Its $C_2\times C_4$ cannot inject into a cyclic group. Write $u=33661279586$, $v=5418397845$. The translated cubic is $x(x+u^2)(x+v^2)$. Append $(uv,uv(u+v))$ and $(-u^2,0)$ to the 10 points in these coordinates. The first doubles to $(0,0)$ and the second has order two. The 12 columns are independent modulo 2.

Consequently the free rank is at least 10 and the descent gives equality. In both examples the torsion contribution to $E(\mathbb Q)/2$ is exactly the number of appended columns since it equals the dimension of the rational two-torsion.

Translate the root $-v^2$ to zero, giving $a=u^2-2v^2,\ b=v^2(v^2-u^2)$. Take the 2-isogenous partner $F(-2a,u^4)$. With $h=3\sqrt{d_{20}}$ we have $h^2=v(u+v)$. On this partner

$$
 x=u^2+2uv+2uh,\qquad y=2xh
$$

gives order 8. Its double has abscissa $u^2$ with nonzero ordinate, and one more doubling gives $(0,0)$. Counts 64,120 at 53,113 force exact torsion $C_8$. The rational isogeny preserves rank on base change and on twists. Thus the lower bound of 10 also holds here over $d_{20}$.

### 6.4 What closes each gap

For the actual target field write $t=\dim E(K)[2]$, $s_2=\dim\mathrm{Sel}_2(E/K)$ and $h=\dim\mathrm{Sha}(E/K)[2]$. Kummer exactness gives $s_2=r+t+h$. The dimension $h$ is even if the 2-primary Sha group is finite by the nondegenerate alternating pairing. Without that input an odd divisible corank is a possible defect.

For instance the same $s_2=t+r_0+1$ fits both $(r,h)=(r_0,1)$ and $(r_0+1,0)$ at the level of the sequence. This ambiguity is algebraic and does not exhibit an elliptic curve with infinite Sha.

|type|reported step|$t$|minimum $s_2$ if upgraded|sufficient additional evidence|
|---|---|---:|---:|---|
|8|10 to 11|1|12|One nontorsion rational point on the $d_{20}$ twist above, or exclusion of odd 2-primary divisible corank there.|
|12|8 to 9|1|10|Recover $d_{250}$, model, exact torsion and an eight-point lower certificate. Add a ninth independent point or certify odd rank there.|
|2×2|22 to 23|2|25|One nontorsion rational point on the $d_{38}$ twist above, or exclusion of odd 2-primary divisible corank there.|
|2×6|10 to 11|2|13|Identify the $d_{235}$ example, exact torsion and ten-point lower certificate on it. Add one independent point or certify odd rank there.|

The displayed minima are necessary dimensions for the full target Selmer group, never asserted measurements. For either unresolved row another sufficient test is an exact $s_2$ and proved $h\le s_2-t-r_{\rm target}$. For the two computed twists, granting 2-primary finiteness as in the supplied FullSha dependency forces odd rank, hence the upgrades.

This last implication is explicitly conditional on accepting that dependency. No equalities of ranks across different table fields have been assumed.

## 7. Recursive Why-Peel and the limit of the transfer

The objects left after removing curve-specific names are a positive quadratic form on a lattice, its determinant on a marked list, a scalar ratio constrained to a discrete set, and lengths of quotients in a tower with two arrows. The T1–T4 tests below use the convention in `WHY_PEEL_PAPERS_1_4.md:25` and `WHY_PEEL_PAPERS_5_8.md:18`.

Each row asks whether the previous conclusion can be reached from weaker data.

|Layer|T1, operative identity|T2, threshold|T3, choice or symmetry|T4, falsifier or stopping point|
|---|---|---|---|---|
|1. Membership|$Y^2=X^3+kZ^6$|integer residual zero|lowest terms, sign|a changed ordinate fails, a duplicate still passes|
|2. Independence|$m\mapsto(\chi_j(m))_j$|full column rank over $\mathbb F_2$ with torsion accounted for|choice of roots and primes|duplicated column loses rank, odd index invisible|
|3. Metric|$H(2P)=4H(P)$|norm and gcd tail proved in §2|change bounded log norm|omitting the first gcd corrupts the limit|
|4. Volume|$J-18I\prec SH\prec J+18I$|positive lower minor chain|basis change squares its determinant|entry monotonicity fails on two measured directions|
|5. Quotient|$Q=L^* I^2T^2/(C\Omega R_W)$|positive odd square and $Q<9$|index and torsion enter quadratically|$I=3$ can replace 1 by 9 with identical raw ratio|
|6. Analysis|completed central coefficient equals signed integral|strict error margin to next square|group terms before bounding|the first absolute term alone exceeds the budget|
|7. Descent|$s_2-t=r+h$|known parity of $h$ or proved size bound|local conditions and Kummer images|odd divisible defect can imitate a rank direction|
|8. Tower|$\Delta b_m$ is a sum of nonnegative integers|one genuine plateau|fixed list, fixed prime, compatible arrows|no preset positive depth detects every free direction|

### The precise Paper 3 stop

Paper 3 `def:point-quotient` and `c:spanning`, TeX lines 30406–30498, and the supplied audit at lines 198–223 require quotienting by marks of the **given** list $W$. Write $C_0=E(k)/W$ here and $\mathcal T=\mathrm{Sha}(E/k)$. For ordinary Kummer groups the finite lengths satisfy

$$
 b_m=\log_p|C_0/p^m C_0|+\log_p|\mathcal T[p^m]|,\qquad
 \Delta b_m=\operatorname{rank}C_0+
 \dim_{\mathbb F_p}(p^m C_{0,p}/p^{m+1} C_{0,p})
 +\log_p[\mathcal T[p^{m+1}]\mathbin{:}\mathcal T[p^m]].
$$

On the right $C_{0,p}$ is the primary torsion subgroup. Exactness after quotienting the Kummer sequence proves the first formula. Finite generation gives the second. At equality all three terms vanish. An element of order greater than $p^m$ in a primary group would produce one of order $p^{m+1}$, so such a plateau also bounds the exponents.

Eventual equality in the other direction needs bounded primary Sha when the list spans. A divisible copy of $\mathbb Q_p/\mathbb Z_p$ grows forever.

With finite primary exponents $e_i$ across the two terms, $b_m=m r+\sum\min(m,e_i)$ for missing rank $r$. Rank two with no torsion gives $(0,2,4,6,8,10)$, whereas zero rank and two factors of order $2^4$ give $(0,2,4,6,8,8)$. Replace 4 by any proposed cutoff. Ascent acts by $p$ on the quotient and inclusion on Sha, descent by reduction and $p$ respectively.

Equal lengths alone cannot identify the embedded subgroups. At $p=2$ for 5641 the saturation calculation removes the finite 2-index ambiguity, yet the unknown free rank and Sha terms remain. No plateau was measured on this curve.

### Dependency boundaries across the eight texts

* Papers 1 and 2 in the first audit distinguish positive representatives and data lost by deletion. Here forgetting the subgroup index is an explicit many-to-one operation. Paper 4's comparison and Paper 5's absolute calibration require common normalizations across places. The only transferred calculation is the actual change of lattice determinant and the full real differential.

* Paper 6's specialization and calibration in `WHY_PEEL_PAPERS_5_8.md:71-84,403-407` explain why a balanced ratio alone cannot fix an absolute scalar. Even granting its headline formula, no value or upper enclosure for the required signed coefficient follows from the point list.

* Paper 7 at lines 124–177 and 409–421 gives a central unit on an unspecified disk and a smooth-window estimate. A sharp tail here would require effective constants, uniformity under changing tests and control of the omitted range. The cited finiteness result and its correction are separate inputs at lines 423–443.

* * Paper 8 at lines 199–271 records a multiplicity statement with idempotents and inertia on the tensor product. The quadratic projections here give a rational splitting. Integral gluing has a separate obstruction. For $a+b\sigma\in\mathbb Z[C_2]$ the two coordinates $a+b,a-b$ have equal parity. The pair $(1,0)$ cannot lift.

    On a lattice with a transposition of two coordinates, the plus and minus integral eigenvectors span index two. Neither a determinant norm nor a complex rank resolves this defect.

## 8. Reproduction and falsifiability

The receipt is an array-based certificate with exact rational strings and signed integer floors. The programs have no imported project modules or optimization-sensitive assertion statements. The first method gives rigorous intervals. The second recomputes the continuous quantities with Decimal and then uses exact rational matrix checks.

Actual numerical input hashes detect byte changes on comparison with the saved receipt. External manuscript hashes/URLs are recorded separately; optional label verification is available for locally supplied copies, and is distinct from semantic input checks. The companion study is referenced via Math0 #369 rather than duplicated.

* `local` rows give prime, valuation of $k$, discriminant valuation, type, conductor exponent, Tamagawa number. `records` rows give type, order, exponent, two-rank, rational bound, quadratic bound, conditional bound, primary label and value, conditional label and value, then reference groups.

* `gaps` gives type, old and target ranks, two-rank and necessary full Selmer dimension. `toys` gives invariant factors, field, order and both reduction counts. `descent` includes the small cover and finite tower comparison.

* * `supplement.characters` holds the seven extra binary minors. `EXTRA_WITNESSES.json` has two further blocks in `gaps`. Each contains the model before root translation, its shift, appended torsion generators at the end of the point list, a root test per column, prime support and two lists of local evidence in base/twist order.

    At each prime the two arrays are abscissae on the model and its partner, supplementing the canonical zero-point classes.

* * Both scripts reject 13 of 13 negative controls, including duplicate columns, wrong twist sign, changed prime evidence, missing local classes and equality at nine. Zero warnings and identical JSON were required across all six runs. `README.md` gives the exact commands. Lean 4.37.1 replayed `SquareGate` with `leanchecker --fresh`.

    The nontrivial lemma reports only `propext`, `Classical.choice` and `Quot.sound`. No upstream Lean proof was imported.

Numerical point data are credited to their cited authors and ICARM, supported by NSF Grant DMS 2425401. Additional numerical witnesses were derived from the public sources linked in §§5–6 for offline replay. Only the arithmetic and deductions delimited above carry the verified verdict.
