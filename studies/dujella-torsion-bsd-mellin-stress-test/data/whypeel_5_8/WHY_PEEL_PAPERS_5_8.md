# Family 387 · From local measurements to a central coefficient

**Law 5 · Papers 5–8 · Audit of the supplied December 25, 2026 texts**

The four arguments recover different information. Paper 5 fixes an **absolute modulus**. Paper 6 calibrates an elliptic quotient and, in a separate argument, moves period columns independently. Paper 7 selects a **positive branch** by cancellation on smooth windows. Paper 8 isolates individual complex components, where a modulus alone leaves a phase. Two results are immediately testable in the hardware studies. One formula determines exactly when a particular bank shift misses the balanced optimum. A second checks whether all integer Walsh channels can arise from a single integer input. Pairwise parity first fails to decide that question at four channels.

## Evidence and conventions

Numbers such as **7:4630–4639** denote inclusive physical lines in the files below, relative to `../../raw_t0/dec25_tex/` from this document. Section numbering follows the authors, including the manual counter at 7:124,297–300. Names in parentheses such as `rg:averaged` are literal TeX labels. The receipt records source digests and a searchable index of theorem-like environments. The four texts contain 70,387 lines. The index was built from the TeX. I read selected statements and proof passages directly. This is a dependency and seam audit, with exact checks of specified reductions. It does not independently certify the papers, their cited theorems, the release provenance or the full Lean library.

| Key | File | Lines |
|---|---|---:|
| 5 | `Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026.tex` | 27,104 |
| 6 | `The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026.tex` | 16,442 |
| 7 | `The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026.tex` | 8,790 |
| 8 | `Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026.tex` | 18,051 |

**Status language.** “States” attributes a result to the local text. “Follows” gives a deduction with the named inputs granted. “Test” means a reproducible, limited calculation. “Open” is relative to these sources. A dropped assumption can invalidate a proof step without falsifying the conclusion. The T4 column tests that step. Each row is one candidate stop, with T1 giving the operative identity, T2 its scale, T3 its symmetry or choice, T4 a deletion test. The final rows mark where this audit stops.

Write $z=s-1$, $r=\operatorname{rank}A(K)$, $g=\dim A$. Retain all finite factors, omit gamma factors and take geometric Frobenius on inertia invariants of $H^1$. Define
$$
 {\cal B}(A/K)=\frac{\Omega_K(A)R_K(A)\#\mathrm{Sha}(A/K)}
 {\#A(K)_{\rm tors}\#A^\vee(K)_{\rm tors}}\prod_{v\nmid\infty}c_v(A),\qquad
 \Omega_K=|D_K|^{-g/2}\prod_{v\mid\infty}\int_{A(K_v)}|\omega|_v
 \prod_{v\nmid\infty}|\omega/\omega_v^{\min}|_v .
$$
Use all real components, squared complex modulus and $2\,dx\,dy$ per complex coordinate, $|\varpi_v|_v=q_v^{-1}$, arbitrary nonzero invariant top form, residue-field component counts, summed heights and the absolute determinant of the Poincaré pairing on the two free lattices. The empty determinant is one. See 5:207–250 (`eq:B`, `eq:period-K`), 7:141–191. These choices matter even for one omitted factor (5:174–182).

## 1 · Paper 5: removing the last scalar

### A. Claims and proof mechanism

**§1, Theorems 1.2–1.3**, 5:271–350, 1777–1806. There is a **unique** additive Galois-invariant real function on geometric isogeny classes such that for every number field $K\subset\overline{\mathbb Q}$ and every $A/K$, continuation from absolute convergence is possible in $1+O$ along every path avoiding a finite set. Here $O=\phi(\Re t>1/2)$, $\phi(t)=t-1+\sqrt{1+t}-\sqrt2$ with principal root. Each arriving branch near 1 extends as $z^r u(z)$ with a holomorphic unit and
$$
 [K:\mathbb Q]^{-1}\log(|u(0)|/{\cal B})=\delta(\bar A)=0.
$$
The last equality is the additional absolute comparison. If there is a holomorphic zero-free continuation on $\Re s>1$, this right-hand choice has $u(0)>0$. The text invokes Paper 7 for positivity, including its stated case of geometric products of elliptic curves. Additivity alone leaves one free constant per orbit of simple factors. Restriction of scalars repeats that constant $[K:\mathbb Q]$ times.

**Analytic chain.** For any finite list over $\mathbb Q$ and common system including the two tori, every $S\supset S_0$ finite gives the same restored half-potential $P_A=\Phi_{A,S}/2-\log|D_{A,S}|$, harmonic off a finite set in $O$ and locally finitely exceptional on the plane. It equals the log modulus in absolute convergence (Theorem 1.4, 5:497–510, 3865–3904). Opening a prime changes both unhalved terms by $2\log|D_{A,p}|$. Fix a right subchart first. On $D(T,T/4)$ omit through $\exp(100T)$ and one prime with log in $[150T,160T]$. The remaining Euler log is $O(e^{-cT^2})$. Proposition 11.1 supplies $\int|\Phi_{A,S(T)}|\le e^{-aT}$ for **each fixed** $a>0$ eventually. A nonzero polynomial-area-growth harmonic discrepancy has an exponential lower bound there, so it vanishes (5:3760–3863). The estimate uses an alternating sum of pivot log determinants $\sum_{n\ge1}(-1)^{n+1}v_n$ dominated in area by $e^{-3aT}$ at the end of §§12–25 (5:13852–13913). The pivot estimates are major inputs.

Theorem 1.6 (5:807–830, 21004–21023) gives $Q_A=2\partial P_A=L'/L$ meromorphic on the plane for $A/\mathbb Q$, simple poles with real residues $b_\lambda$ in $\Re z\le1/2$, residue $r$ at 0, removable if $r=0$. Integrating around a pole multiplies a branch by $\exp(2\pi i b_\lambda)$. For every integer $m\ge1$, $L^m$ is globally meromorphic iff all $m b_\lambda$ are integral. Integer central residue suffices locally. The text also bounds the pole count and characteristic by $O_A(R^3)$, and the sum of absolute residues in radius $R$ by $O_A(R^2)$.

**Decisive construction: Theorem 26.3, `hd:descent`** (5:13996–14062). Prescribe a finite diagram of semiabelian varieties over $\mathbb Q$ with split toric parts and the common system of §26. For **each** entry and **each** admitted pool there is a unique arithmetic isomorphism
$$
 c_G:J_P(G)=D_P(H_1G)/F_0\ \simeq\ W\otimes_{\mathbb Q}\operatorname{Lie}G
$$
realizing **all** $c_{G,v}$, natural and compatible with pool changes. In fixed rational bases one positive clearing integer works for both directions over the supported rings, jointly tame for the whole diagram and all pools. This ordering precludes unrelated choices of local units.

The number-field version, Theorem 1.5 (5:711–728), takes any finite diagram over $K$ splitting its tori with a joint system. Each admitted pool has an arithmetic $K$-action $\alpha_P$ on $W$, and naturally $J_P(G)\simeq W\otimes_{K,\alpha_P}\operatorname{Lie}(G)$. Realization gives Betti–Lie comparison at infinity and the intrinsic jet comparison at each finite place. For the leading coefficient the argument needs just the rational version and restriction of scalars.

### B. Bare operator

Input a filtered projective object with quotient $J$, a line $W$, a $d$-dimensional rational space $D$, prescribed local comparisons $J_v\to W_v\otimes D_v$, separated integral charts, detection on lattice targets, a dual pairing on disjoint supports, and the approximation and entropy inequalities below. Also give a harmonic measurement with a known log singularity and regular part equal to a target log volume plus the degree of the determinant line. Lift the comparisons to one invertible arrow. On determinant lines the sum of normalized log shifts is zero. Thus a germ with the measured modulus has order $r$ and leading norm the target volume. A change of basis multiplies all local determinants by the same rational scalar. With only a monomorphism, the residual counting length need not vanish.

### Recursive peel

| Why | T1 · exact step | T2 · threshold | T3 · symmetry | T4 · deletion |
|---|---|---|---|---|
| 1. Why identify the measured germ? | The fixed discrepancy has every exponential decay rate, 5:3810–3857. | The chart is fixed before $T$. | Restoring the same factors on both sides keeps the discrepancy fixed. | $\Re e^{-z}$ decays at one exponential rate on those disks and is nonzero. |
| 2. Why is the ambiguity scalar? | $H_A^{reg}(0)-\log {\cal B}=d(A)=\sum_v\lambda_v(A)$, `eq:pure-shift`, 5:1021–1038. | The local sum is absolutely convergent. | Equal-orbit comparisons remove a common additive shift. | Giving one unseen simple orbit value 1 and all others 0 passes the relative tests. |
| 3. Why approximate in both topologies? | Theorem 26.5 gives $\nu_v=Dc_v$, pairs $(B_j,f_j)$ with $\nu_vB_j\simeq f_j I$, $\sum L_j f_j=p^K I$, 5:14178–14211. | At $p^n$ error length and real cost $\le e^{-(\log n)^3}$, real radius $\le e^{-n}$, growth $\exp(\mathrm{poly}(\log n))$. | Disjoint columns commute across blocks. $Y\operatorname{adj}Y=fI$ needs no same-column commutation, 5:17895–17931,17988–18031. | With $E_{12},E_{21}$ in opposite columns the off-diagonal commutator is $\operatorname{diag}(-1,1)$. |
| 4. Why do approximations become exact? | At $m$ digits division forces radius $<1$, so $fx=By$. Recovery raises precision to $3m-K\ge2m$, 5:14677–14697,14766–14788. | $0<s<\min(1,\log p)/2$, $m\ge n\ge K$. Costs sum over $m=2^j n$. | A common left recovery bound prevents loss in a hidden kernel. | $f=p^m I$ kills the entire reduction mod $p^m$. Without bounded $K$ recovery gives no uniform gain. |
| 5. Why do the graphs agree? | A real discrepancy of positive cost $c$ adds $\lfloor sn/\log M\rfloor c$ to entropy, contradicting $dsn+o(n)$, 5:14789–14821. | Choose $M$ with $b_0/(M-1)<\eta$. | Projection to the second coordinate is injective on the exact graph. Chart equality outside a fixed finite set gives one denominator, 5:15162–15184. | A free second lift doubles fiber cardinality. Local scalars $1/p$ for every $p$ have no common clearing integer. |
| 6. Why is the inverse arithmetic? | Dual evaluation $u$ has finite-length quotient. Any proper rational image costs $\ge c\lfloor\log_2(R+1)\rfloor$, Cor. 27.5, 5:14375–14420,15253–15299. | A single missing axis with $\gamma_i>0$ gives $c=(\max\gamma_i)\log2>0$. | Commuting disjoint-pool entries allow insertion of $u^{-1}$. Pairings $\delta_{ij}$ detect both identities. | $2\mathbb Z\subset\mathbb Z$ has the same rational rank but index 2. Rank alone cannot replace the digit-cost lemma. |
| 7. Why zero defect? | Apply the synthetic product formula to the isomorphism. For only the inverse-coordinate mono $f$, the defect would be $\operatorname{len}(\operatorname{coker} f)$, 5:1790–1833. | No positive residual length is allowed. | One determinant, all normalized places. | Test `determinant` gives $(6/5)(1/2)(1/3)5=1$. Doubling just the real comparison gives 2. |

**Stop.** The last scalar calculation is exact conditional on descent. The cost dichotomy is special to the stated rational sheaves. I did not verify the full tower comparison, digit theorem, detection functor or long-window summability from first principles.

## 2 · Paper 6: exact samples and independent motion

### A. Claims and proof mechanism

**§1, Theorem 1.1**, 6:161–210 (`eq:bsd`). For every elliptic curve $E/\mathbb Q$, with $r=\operatorname{rank}E(\mathbb Q)$, the text states finiteness of Sha, order $r$, and
$$
 L^{(r)}(E,1)/r!=\Omega_E\operatorname{Reg}_E\#\mathrm{Sha}(E/\mathbb Q)
 \prod_p c_p(E)/\#E(\mathbb Q)_{\rm tors}^2.
$$
Global minimal differential, full real locus, $c_p=[E(\mathbb Q_p):E_0(\mathbb Q_p)]$, height for $2[0]$. Modularity gives an entire function in this setting. The normalization of the Poincaré pairing is checked at 6:12886–12920.

**Harmonic input shared with Paper 5.** Theorem 1.4 (6:436–455) takes any finite list of primary coefficients for arbitrary varieties over $\mathbb Q$, the split torus and the norm-one torus of $\mathbb Q(i)$, with common system and base punctures. For a finite family of finite enlargements there is a conjugation-stable finite exceptional set in $O$ containing zero. The potentials have harmonic representatives on its complement, with a punctured disk and a right subchart. This step uses no leading coefficient formula. The text distinguishes that dependency from the rank-zero and rank-one examples used by the relative comparison.

**Decisive step for the headline theorem: exact specialization, Lemma 18.1**, 6:12532–12648. Fix $S=S_0$ and a common neat level with its finite support. Reserve the modular marks for **all** integers $n\ge2$ for the finite list and reference curve before taking samples. For each curve use one parameter for both parities and the same rational polarization basis up to twist. For any pair on the list and every integer $n\ge2$, the omitted-factor ratio at $1+n$, volume ratio and exponential of the half-potential difference agree. On a suitable subprogression of any supplied infinite progression, the positive discrepancy ratio to $E_*:y^2=x^3-x$ belongs to $b^{-1}\mathbb Z$ for a fixed $b$, and tends to one. For each prime $p$ and integral $k\ge0$ at which both differentials are rationally surjective, the smoothing denominators and determinant sections nonzero, the two integral determinant valuations agree. This applies to all $k\ge2$, with valuations zero outside the common exceptional set. Theorem 1.7 gives $\sum a_iP_{E_i}=\log|\prod L_i^{a_i}|$ in local $L^1(O)$ for every integer vector of sum zero. Theorem 1.8 further requires the positive and negative products to be geometrically isogenous and have equal rational ranks. Then $U(1)=\prod{\cal B}_i^{a_i}>0$ (6:608–669,12850–12886,12921ff.). Equal dimension cancels the common discrepancy, equal rank cancels the torus term, and the differential norm handles the remaining relative volume.

**Absolute calibration.** In the split-period proof (Theorem 19.6, 6:13466–13512,13526–13573), same-parity samples give $g_A(t+1)-g_A(t-1)\in(\log2)\mathbb Z-2\rho(C)$. Decay and discreteness force eventual equality, then the center of the untwisted circle gives $\rho(C)=0$. Choose a twist $T$ with $L(T,1)\ne0$. Its rank is zero by the cited theorem. At each $p$, $n=(p-1)p^j\to0$ on the trivial branch. Regular nonzero determinant coordinates give locally constant valuations. All finite valuations of the positive rational $L(T,1)/{\cal B}(T)$ vanish. Thus $d(T)=d(E)=0$ by geometric invariance. The remaining term per rank is $\log b_S-\log|\zeta^S(1+z)|=\log|z|+o(1)$. Comparison in planar density with the actual Taylor expansion fixes the order and modulus. Positivity from the right fixes the sign. This path still uses one-sided divisibility and external nonvanishing.

#### An arithmetic check at conductor 389 · 389A1 (6:13578,14134)

The models are $E:y^2+y=x^3+x^2-2x$, $F_0:y^2=x^3-2x^2-8x-2$, $F_1:y^2=x^3-4x^2-32x-16$. Lemma 20.1 (6:13575–13711) gives ranks $(2,0,1)$ and vanishing 2-primary Sha. The quotient $L_E L_{F_0}/L_{F_1}^2$ uses exponents $(1,1,-2)$, of both total degree and weighted rank zero. Its central value times $L'(F_1,1)^2/L(F_0,1)$ gives $L''(E,1)/2$.

* In the cubic order $\theta^3+2\theta^2-8\theta+2=0$, Eisenstein at 2 and discriminant $4\cdot389$ give the asserted maximal order. The totally real Minkowski bound is $<9$, with principal primes of norms 2 and 3. The norm-one unit square classes number four. The signs $+--$ of $P=(0,0)$ distinguish it from $Q=(1,0)$, whose representative $u=1+2\theta^2-4\theta$ satisfies $v_\theta(u-1)=5$, impossible for a square since $v_\theta(2)=3$. Twists lose the two $+--$ classes. The point $(13,33)$ on $F_1$ realizes $u$. On $F_0$ the local image of size two is generated by $5+\theta\equiv1+\theta\bmod\theta^2$, excluding $u$. The Kummer sequence then gives the asserted ranks and 2-primary conclusion.
* Proposition 22.1 and Lemma 22.2 (6:14145–14293). For $P,Q,P-Q$, doubling twice gives abscissae $114/121,1431/961,47503/16641$. From `eq:err` on $4T=[A:D]$ the bounds for $H(T)$ are $\log(A^2+4D^2/3)/32$ and $(\log\max(|A|,|D|)+\log(17)/3)/16$. Test `curve389` computes strict enclosures $(.324,.36),(.468,.52),(.677,.74)$ by bounding the six-term odd log series with $2v^{13}/(13(1-v^2))$ after dyadic reduction. All triangle inequalities hold throughout. The Gram determinant $hk-(h+k-l)^2/4$ increases in all three variables there. Its lower corner is $593303/4000000>147/1000$.
* Rounding coefficients leaves height $<\log2$, hence $A^2+4D^2/3<4$ for an affine remainder. Only $x=-1,0,1$ occur, giving the indicated points and negatives. Thus $P,Q$ are a basis and torsion vanishes. All $c_p=1$. Integrating both real components and using convexity gives $\Omega_E>\sqrt2\pi>4.4$. With $A_N=\sqrt N/(2\pi)$, the Mellin bound $|F(u)|<2A_N^2/(eu^2)$ gives $|L^*|<389/(4\pi^2 e)$. Hence
$$
 \#\mathrm{Sha}<\frac{389}{4\pi^2 e(4.4)(.147)}
 <\frac{60781250000}{10801364343}<9.
$$
Finiteness and the perfect alternating pairing make this order a square (6:14139–14143). The 2-descent makes it odd. Only 1 survives, so the coefficient is $\Omega_E$ times the Gram determinant at the **actual heights**. The rational corner above bounds that determinant from below. The executable checks cubic arithmetic, height enclosures and the last sieve, assuming the descent interpretation, local minimality, height, period and analytic bounds and the square-order input.

#### A different theorem in §24

Theorem 24.2 (6:14988–15031). Choose one representative in **each rational isogeny class**. All $L(E,m)$, integers $m\ge2$, are jointly algebraically independent over $\mathcal P$. This means every finite list of distinct pairs, even when curves become isomorphic after base extension. The field is generated over $\overline{\mathbb Q}$ by $\pi$, all smooth projective periods, smooth quasi-projective periods through degree two, periods relative to a smooth divisor through degree one, and compatibly presented mixed Tate periods over number fields. “Pure periods” alone understates the theorem.

Put $n=m-1$. The extension $0\to V=H_1(E)(n)\to U\to1\to0$ gives $r=h(b)-f$ and $L(E,n+1)\in{\cal P}^\times\det(h(y),r)$ (6:15141–15157). For $n=1$ the integral mark and finite conditions require a separate argument, including the split multiplicative valuation and the functional equation linking $L'(E,0)$ to $L(E,2)$ (6:15036–15139,15175–15204). The period comparison gives independence from the split mark in strict Selmer cohomology at two. Forgetting infinity has only the split line as kernel, hence the extension is nonsplit (6:15203–15221). Compatible presentations use $d=2m-1$, path modules, transverse faces, simultaneous suspensions and saturated subquotients (6:15222–15294). This independence proof is separate from the argument establishing the leading coefficient.

### B. Bare operators

1. On a right chart take a conjugation-symmetric harmonic discrepancy with polynomial area growth, tending to zero on the ray, and discrete exponential ratios with one fixed denominator on progression tails. Snap to equality by distance $<1/b$. Uniqueness of the derivative extends it. Apply a balanced integer functional annihilating common and rank-proportional shifts. Calibration fixes the residual degree. Losing the mesh or reflection breaks the implication.
2. In characteristic zero take finitely many extensions of the unit by pairwise inequivalent simple planes, nonsplit in a faithful realization, semisimple on the pure sum. Require a comparison orbit carrying polynomial relations, an equivariant lift onto the translation Lie algebra with disjoint auxiliary weights, fixed nonzero first columns $a_i$, and nonzero fixed factors. The radical surjects onto each plane, hence onto their direct sum by multiplicity one. In the kernel fixing auxiliary data, translations act by $r_i\mapsto r_i-h(v_i)$. Each map $v_i\mapsto a_i\wedge h(v_i)$ surjects onto the determinant line. No nonzero polynomial in these coordinates over the fixed field can vanish throughout the orbit.

### Recursive peel

| Why | T1 · exact step | T2 · threshold | T3 · symmetry | T4 · deletion |
|---|---|---|---|---|
| 1. Why exact values? | $e^{g_A-g_*}\in b^{-1}\mathbb Z_{>0}$, 6:12582–12598. | Strict distance $<1/b$ on a tail. | One comparison curve for the finite list. | $1+1/j$ tends to 1 without equality. |
| 2. Why uniqueness from sparse samples? | Rolle and reflection kill $h_x-i h_y$ between zeros. Its bounded normalization has a divergent Blaschke sum, 6:9012–9066. | Preimages $t_j\sim aj$, so $\sum1/t_j=\infty$. | Reflection gives the missing transverse derivative. | $h=\Im z$ vanishes on the entire ray without reflection. |
| 3. Why the absolute value and sign? | Zero finite valuations imply a rational unit $\pm1$. The right ray selects $+1$, 6:13526–13565. | Specialize only at regular nonzero points. | Common period and torsion normalization. | Without positivity the negative unit has identical valuations. A missing prime permits its powers. |
| 4. Why two and why $m\ge2$? | Strict comparison at 2 excludes the split line, 6:15203–15221. | The cited orbit theorem descends connected **2-adic** monodromy, 6:15020–15034. Translation weights $1-2m\le-3$. | Keep the lift at infinity until the kernel is identified. | For $m=1$, weight $-1$ overlaps auxiliary differences. A split extension may have zero translations. No intrinsic uniqueness of 2 is shown. |
| 5. Why independent motion? | The full-group radical projects nontrivially on each simple plane. Purity and rational Hom-vanishing make the sum multiplicity-free, 6:15294–15327. | Take the finite list **before** passing to a finite-index subgroup. | Connected monodromy alone can merge quadratic twists. | A diagonal plane surjects on two isomorphic factors but has half the dimension. |
| 6. Why are coefficients fixed? | Lift on generalized eigenspaces. Pure endomorphisms have weight 0, mixed Tate differences are even, the remaining differences lie in $[-2,2]$, 6:15327–15362. | One common good place away from two, finitely many coefficient systems. | Lie surjection persists on the identity component. A closed vector subgroup with full Lie algebra is full. | A shared weight permits only diagonal lifts $(v,v)$, whose kernel on the second factor is zero. |
| 7. Why no polynomial relation? | $r_i\mapsto r_i-h(v_i)$ independently, 6:15362–15391. Clear fixed denominators, then a polynomial vanishing on all of $\mathbb C^k$ is zero. | Each first column and multiplier is nonzero. | The exterior product changes only by a fixed basis determinant. | Test `columns` gives 49 pairs versus 7 on the diagonal, where $x-2y+9=0$. |

**Stop.** The orbit-to-polynomial implication is elementary once the full translation kernel is established. The period orbit theorem, strict comparison and compatible presentations carry the substantive risk. The 49 points test loss of dimension only. No finite grid proves transcendence.

## 3 · Paper 7: what the energy drop actually buys

### A. Exact scope

* **Theorem 1.1**, 7:141–191,314–338,5593–5645. For each abelian variety over each number field, Sha is finite by the cited FullSha result. There exists $\epsilon_{A,K}>0$ such that $L(A/K,s)/(s-1)^r$ extends as a single-valued holomorphic unit on $\{\Re s>1\}\cup D(1,\epsilon_{A,K})$, with value ${\cal B}$ at 1. There is no numerical or uniform radius in the statement. The disk is open. No conclusion on its circumference as a whole follows.
* **Theorems 1.2–1.3**, 7:519–565. For every continuous finite-image complex $\tau$, tensor before inertia. There is a zero-free holomorphic continuation on $\Re s>1$, with holomorphic logarithm normalized at positive infinity of polynomial growth on closed vertical strips. A real-valued character gives positivity for real $s>1$. For every complex class function $b$ on a finite Galois quotient, smooth compactly supported $\psi$, every $\varepsilon>0$, all $X\ge2$,
$$
 \sum_{v\ {\rm good,\ unramified}}\frac{\log q_v}{q_v} a_v b(\mathrm{Frob}_v)
 \psi(\log(q_v/X))\ll_{A,K,b,\psi,\varepsilon}X^\varepsilon .
$$
Here $a_v$ is the unnormalized weight-one trace. Constants on fixed support use finitely many $L^2$ derivative bounds. The comparison is with $O(\sqrt X)$ by individual Weil bounds and prime counting, a factor $X^{1/2-\varepsilon}$. This is a smooth-window theorem. Corollary `cor:sharp`, 7:1124–1169,1250–1274, under its frequency-band hypothesis with $U=Z+2-\beta$, gives exponent $\alpha+1-1/U+\varepsilon$ for $\sum_{q_v\le X}(\log q_v)d_v$, $d_v=O(q_v^\alpha)$.
* **Underlying input** (Proposition 1.4, 7:780–806,905–932,1853–1880). Take a central matrix coefficient of a continuous finite-dimensional $E_\lambda$-representation of $G_{\mathbb Q}$, unramified outside finite $S\ni\ell$, with integral Frobenius values in $\mathcal O_E$ of polynomial growth at every embedding. No nonnegative power of the cyclotomic character may occur in the translate span. At the chosen embedding assume $O(p^{\alpha_*})$. For fixed compact support, chosen $\alpha_*\ge0$ and each $\varepsilon>0$ some finite derivative order suffices for exponent $\alpha_*-1/2+\varepsilon$. The varying-test Theorem 2.3 (7:862–917) fixes $\alpha_j\ge0$ at every archimedean place, $A=\sum_j [E_j:\mathbb R]\alpha_j$. Uniformly for $a\ge0,\ X\ge2$ and such smooth tests it adds $(rA+1)a/2$ in the scaled norm $\max_{j\le\lceil(rA+1)/2\rceil}X^{-aj}\|\psi^{(j)}\|_2$. Fixed tests suffice for the headline theorem. Induction to rational primes, higher residue degrees, finite omissions and local compatibility are addressed at 7:996ff.,1705ff.,1853–1880. The induced determinant is $\prod_{v\mid p}\det(1-T^{f_v}F_v)$. For a twist use $b(g)=\operatorname{tr}\tau(g^{-1})$ with arithmetic Frobenius.
* **Further scope.** Theorem 9.2, 7:5991–6038, for a continuous finite-dimensional representation unramified off finite $S$ including $\ell$, integral good polynomials and all roots bounded at each embedding by $q_v^{w/2}$ for nonnegative integer $w$, gives $L^S(V,\tau,w/2+s)=\zeta_K^S(s)^m\exp H(s)$ on $\Re s>1/2$ after omitting ramification. Here $m=0$ for odd $w$, otherwise $\dim\operatorname{Hom}_{G_K}(\tau_\ell,V^{ss}(-w/2))$. A root 1 at every place does not imply a joint fixed vector (7:5965–5987). Theorems 9.7–9.8 (7:6214–6234,6339–6353) include the joint law and, for $A/K$, a common rational similitude group with full local monodromy and Haar equidistribution of normalized good conjugacy classes in a maximal compact of the multiplier kernel, including intervals $Y\le X,\ Y=X^{1-o(1)}$. These are downstream statements, outside the executable checks.

### Decisive construction: Lemma 4.5, allocation of digits

Take $q=\#(\mathcal O_E/\lambda)$, $n=\log_q X$, $r$ the **translate rank** here, $A=\sum_j d_j\alpha_j$, $d_j$ the real local dimensions, $u=k+1,\ N=r+u$. Use $0<\eta,\sigma,\kappa<1$, $\theta>0,\ \kappa=A\eta+[E:\mathbb Q]\theta$, $d\to0,\ d\gg X^{-\eta}$. The factorization $c(g^{-1}h)=R(h)C(g)$ has integral rows and primitive columns. Set $b_0=\sigma n+O(1),\ b'=b_0+\kappa n+O(1),\ M=b_0+s_0,\ Q=q^{b_0}$, with $s_0$ the translation reserve (7:1951–2079). These are digit precisions, distinct from the polynomial degree $k$.

At each source $W_y=(e^{-t_y}-1)/d$, and an edge to $z$ adds $\log p$ and multiplies the color by a Frobenius lift. Its weight $f_e$ includes sink density, $(\log p)/p$ and the normalized local degree mass (7:2130–2203). For $1\le\nu\le k$ take uniformly bounded degree-$\le k$ responses whose first $\nu$ coefficient columns form a uniformly invertible matrix in each component. For each allocated row,
$$
 S_i^{-1}\sum_{e=(y,z)} f_e\,\iota_*(c_p)a_{i,z}=P_i(W_y)_*+O(Q^{-2}),\qquad |a_{i,z}|\le A_i .
$$
For any sequence $X\to\infty$ with $0\le e_i\le b_0$ integers and $\gamma=\liminf(\sum_i e_i/n-r\kappa)>0$, **some** active row must satisfy the lower bound in
$$
 \max_{i:e_i>0} n\,\epsilon\, X^{\alpha_*}q^{e_i/d_*}A_i/S_i\gg1,\qquad
 \epsilon=n^3/\sqrt{Xd}.
$$
See 7:2205–2262 (`rg:response`, `rg:unequal`). The maximum matters. A large list does not give the same bound separately on every component.

#### The two sides of the contradiction

1. **Translate and read.** In the fixed-test proof normalize the Taylor polynomial of $\mathcal L_X(\psi(\cdot-\log(1+dW)))$ through degree $k-1$ by its largest coefficient, of magnitude $S$, dividing samples by its phase. Replace row $i$ of the monomial basis by this polynomial. The diagonal coefficient is 1, hence the inverse is bounded. A linear functional taking $C(g_y)$ to 1 picks the hidden word $m$ from $v$. Read
$$
 o=v-C(g_y)m\bmod\lambda^M,\qquad x-[wm]\bmod\lambda^{b_0},
 \qquad R(h_z)v=R(h_z)o+c_pm\bmod\lambda^M .
$$
Here $w$ consists of responses and remaining powers. Brackets round in a fixed half-open fundamental domain. Over $\mathbb Q$ in the one-row case they round to nearest with upward ties. Only row $i$ changes from $x_i$ to $x_i-[P_i(W)m]$. The others already shift. In general only the top $e_i$ digits move, the low part already shifted, with bounded carries. Each fiber has $q^{b_0+s_0}$ strings (7:2332–2395,4521–4629, `rg:words`). The common shorthand mod $\ell^k$ hides both the choice of ideal and the distinction between degree and depth.

2. **Why there is a gap.** On the normalized subobject lattice put $d(U)$ equal to the average integrated score on $U$. With clipping height $h$, use the actual functional (7:3440–3517)
$$
 Z(t)=\sup_U\{d(U)-t|U|\},\qquad
 \mathsf E=2\int_{-h}^{h}\big[Z(t)-{\bf1}_{t<0}(d(V)-t|V|)\big]dt .
$$
There need not be one simultaneous coordinate system. With $T=rM+2ub_0$, the untested positions number $F_0=rb'+ub_0-\sum e_i$. The auxiliary high-word and spare tests with weight $b_0/F_0$, then the pairing inequality, give $\mathsf E_0\ge(T-2b_0+b_0^2/F_0)/n-o_*(1)$. The common-coordinate intuition is $\sum\pi_j^2\ge b_0^2/F_0$ for omission probabilities summing to $b_0$. Actual justification uses the score comparison and common-prefix lemmas (7:3542ff.,4114–4139,4257–4277,4658–4745).
3. **Why the final directions spread.** A common domain permutation at each sink shears into spares. Roundoff has only polynomially many possible values, so conditional entropy is $O(\log n)$. Undo the response basis. The substitution $t\mapsto e^{t_z}(1+dt)-\lfloor e^{t_z}\rfloor$ reads $p-a_z$ to mesh accuracy. Undo the offset and divide by $\chi(h_z)$, since $\chi(h_z)=\chi(g_y)p$. The columns become $(C(g),1,\chi(g)^{-1},\ldots,\chi(g)^{-k})$. A linear dependence would put a power in the translate span by interpolation at the distinct eigenvalues $1,p,\ldots,p^k$ (7:1981–2001,4779–4856). Weight one versus weights $2j$ excludes that. This argument uses **full lattice rank**, allowing fixed index, not invertibility mod $\lambda$ in the ambient coordinates.
4. **Compare.** Choose a basis in that lattice, discard only a fixed number of digits, and interleave coordinate layers with common prefix partitions. Each side omits its own coordinate. Then $\mathsf E_1\le(T-2b_0+b_0/N)/n+o_*(1)$ and $\limsup F_0/b_0=N-\gamma/\sigma$. Proposition 7.3 (7:4630–4639,4716–4745,4860–4953) yields
$$
 \mathsf E_0-\mathsf E_1\ge
 \sigma\left((N-\gamma/\sigma)^{-1}-N^{-1}\right)-o_*(1).
$$
5. **Why far transport is cheap under the contrary hypothesis.** At the far width $H\asymp\sqrt{X/d}$ the rank errors $n/(dH)$ and $nH/X$ balance. The near scale is $n^{10}/d$, width $n^4/d$. The incidence/erasure lemma supplies ranks $\mu_y(\min(1,a_y)+O(\epsilon_H))$ for arbitrary incident subsets, and repeated near-to-far kernel loss $O(n/(dH_{\rm near}))$ (7:2104–2124,2458–2514). Sorting by marginal cost per edge weight and testing the cheaper half yields $\sum_e|m_e-f_em_{y(e)}|\ll_h\epsilon$, **including adaptive orders** (7:5111–5195). Differentiate the threshold average $\sum a_y m_y$. A shared order produces precisely these marginal differences times weight derivatives (7:5407–5460).
6. **Why the derivative vanishes up to that error.** One phase per sink time cell and integral basis element keeps parameters matched across colors. Each local direction integrates to $F_z(\zeta'+\xi\mathbf c_z)-F_z(\zeta')=0$. Hence $|\partial_V\overline F|\ll_h n\epsilon\max_e\|\omega_e\|_w$, with velocities bounded by $O(q^{e_i/d_*}X^{\alpha_*}A_i/S_i)$ (7:5332–5347,5461–5539,5544–5589). If the maximum in Lemma 4.5 tends to zero on a subsequence, each of finitely many steps changes full cost by $o(1)$ uniformly in $|t|\le h$. Integrate the strike functional and transfer back. This contradicts the near gap. The notation $o_*(1)$ means take the large-$X$ limsup first, then let $h$ grow. Choose a sufficiently large **fixed** $h$ before using the transport estimate.

### B. Bare operator

Input a compact family of bounded-rank pairings on filtered finite modules, a separate multiplicative time label with distinct powers outside their translate span, bounded representatives, and two weighted incidence diagrams with the erasure and comparison bounds above. Work on the quotient by a free word along a primitive direction. Translate a test and normalize a maximal polynomial coefficient. Extend the direction by the power evaluations through a common shear. The average support function of the score flags forces a positive difference if the allocated dimension exceeds the rank cost. A periodic derivative integral bounds the same difference by a term inversely proportional to response strength. Comparing gives the displayed maximum inequality. A short-scale Taylor approximation yields a half-power saving up to an arbitrary positive exponent. In notation independent of a realization, for weighted samples of size $O(X^\alpha)$ the readout against a fixed test is $O_\varepsilon(X^{\alpha-1/2+\varepsilon})$ for each $\varepsilon>0$. If rank, prefix compatibility, strict surplus, or synchronized periods are removed, the respective lower or upper estimate is lost.

### Recursive peel and endpoint

| Why | T1 · exact step | T2 · threshold | T3 · symmetry | T4 · deletion |
|---|---|---|---|---|
| 1. Why positivity? | On a right half-disk $L/(z^r e^h)$ has constant modulus 1, hence is constant, 7:5618–5643. | Shrink to avoid other singularities and restored-factor zeros. | Reflection fixes the logarithm on $s>1$, $h(0)=\log{\cal B}$. | Multiplication by $i$ preserves order and modulus, destroys this normalization. |
| 2. Why just $\Re s>1$? | With $X=e^m,\ u=\log(q_v/X)$, insert $\omega(u)e^{(1-s)u}/(m+u)$. First-power blocks are $O((2+\lvert\Im s\rvert)^l e^{-m\delta/2}/m)$ on $\Re s\ge1+\delta$ in a closed strip, 7:1548–1576. | Choose $\varepsilon=\delta/2$. Higher powers cost $\sum q_v^{-1-2\delta}$. | Partition of unity, then exponentiation. | At $\delta=0$ the majorant $1/m$ diverges. If $r>0$, $\log L$ itself cannot extend holomorphically through 1. |
| 3. Why $X^\varepsilon$? | Allocate all $b_0$ digits to the maximizing row. $S\ll n^4X^{\alpha_*-1/2+\eta/2+\sigma/d_*}$, 7:2332–2382. | First $r\kappa<\sigma,\ \eta/2+\sigma/d_*<\varepsilon$, then $d=X^{-\eta}, k\eta>3$. Relative Taylor and sampling errors $O(X^{1/2-k\eta-\varepsilon}+X^{2-K-\varepsilon})=o(Q^{-2})$. | $\alpha_*=1/2$. Normalize phase along with magnitude. | Zero slack cannot absorb $n^4$. The positive model $c_p=\sqrt p$ has the same magnitude and no cancellation, 7:5602–5618. |
| 4. Why full rank? | Interpolation isolates any overlapping power. | Distinct characteristic-zero eigenvalues suffice, with fixed index loss. | The parity is of weights. Actual traces $a_v$ need no oddness. | Taking $c=\chi^j$ repeats a column, 7:927–932. |
| 5. Why positive gap? | $b_0^2/F_0>b_0/N$. | $\gamma>0$ fixed, before clipping. | Common prefixes suffice, arbitrary edgewise input permutations do not. | At $F_0=Nb_0$ equality is attained by disjoint omissions. |
| 6. Why does transport contradict it? | The derivative integral telescopes along complete periods, with only the uniform marginal error left. | $n\epsilon\max\lVert\omega_e\rVert_w=o(1)$ on the contrary subsequence. | Matching edge parameters and one phase per sink time cell and basis direction are essential. | Periodic costs $(1,4,0,2,3)$ give total increment 0, but 2 if the closing edge is dropped. |
| 7. What remains at finite size? | The exact support-function calculation below gives gap $1/6$. | Three directions, five residues, all subspaces. | Break only the last coordinate relation. | Gap 0 with the odd coordinate, despite unchanged fiber sizes. |

**Independent finite model, test `prime_graph`.** In $\mathbb F_5^3$ use labeled edges $(p,t)=(11,1),(31,-1),(19,2),(29,-2)$, so $p\equiv t^2$. On the first three source sides take $v=tm$, read $(x-m,y-Wm)$, and forget $m$. The initial, final and broken choices of $W$ are respectively $0,t^2,t$. All give 25 cells of size 5. The zero fibers are lines $(t,1,W)$. Use their annihilator planes as indicator scores in the dual. The energy is computed from **all** 31 lines, 31 planes and both endpoints using the strike integral above. For dimensions $0,1,2,3$ the best average intersections are $(0,1,4/3,2)$ initially and after breaking the relation, versus $(0,2/3,4/3,2)$ with the even relation. Integrating the upper envelope of $d_j-jt$ gives $3/2,4/3,3/2$ in experiment order. On the four paired signed labels the lifted weighted response $\sum t(p\bmod5)=0$ becomes $\sum t^2=10$. This last comparison uses ordinary integers, since both sums are zero modulo 5. The paired sum illustrates symmetry only. Actual prime traces are not paired this way.

The test `parameters` sets $A=1/2,[E:\mathbb Q]=d_*=1$, $\sigma=\varepsilon/3,\ \eta=\sigma/(2r),\ \theta=\eta/2,\ \kappa=\eta,\ k=\lfloor3/\eta\rfloor+1$. For each of nine combinations of three ranks and three tolerances the strict inequalities hold. Here $\gamma=\sigma/2$ gives a limiting lower bound $\sigma/[N(2N-1)]$ before error. This is positive for each fixed choice and shrinks as the tolerance tightens.

**Stop.** The digit-to-exponent deduction checks conditionally. The vulnerable inference is uniform erasure for arbitrary chosen edge sets at growing precision, then common-prefix stability and marginal control after smoothing. A pointwise distribution theorem for fixed labels would not suffice. The inputs explicitly include Artin holomorphy, Dedekind zeta RH and a Gaussian lift (7:824–835,2673ff.). Global continuation and a functional equation for the target are bypassed, not supplied. A finite example cannot verify uniformity.

## 4 · Paper 8: splitting before loss of precision

### A. Exact scope and engine

**Theorems 1.1 and 7.2** (8:147–193,2590–2641). For every number field $K$, abelian variety $A/K$, finite Galois extension $F/K$ with group $G$, idempotent $e\in\operatorname{End}^0_K(A)\otimes\mathbb C$ and finite-dimensional complex representation $\tau$ of $G$, take a common algebraic model up to inner conjugacy and use inverse factors
$$
 \det(1-q_v^{-s}F_v\mid(H^1_\ell(A)e\otimes\tau_\ell)^{I_v}).
$$
Pullback acts on the right, points on the left. For these data the text gives holomorphy on the right half-plane $\Re s>1$ union a disk about 1, no zeros in that half-plane, meromorphic logarithmic derivative on the plane and
$$
 \operatorname{ord}_{1}L(A/K,e,\tau,s)=\dim_\mathbb C\operatorname{Hom}_G(\tau,e(A(F)\otimes\mathbb C)).
$$
Reduce to irreducibles by addition. In the regular representation use a **rank-one matrix idempotent** in the relevant block, multiplied by $e$, then dualize and restrict scalars. A central projector would retain $\dim\tau$ copies. For a simple factor with division algebra of degree $d$ over its center, a maximal subfield gives $d$ rank-one embedding projectors per split block. Conjugate and add to recover the desired rank (8:2934–2986,3025–3048).

**Decisive construction: Lemma 8.7** (8:3233–3387). Analytic propagators act from rate $s$ to $s'>e^{-\rho a}s$, with $\rho=1/2$ or 1, delay $a$, and $sK<1$ for exponential levels. Here rates are unrelated to the complex variable. The precision quotient uses polynomial sequences of degree $O(N)$, moderate size at most $e^{o(N)}$, modulo size at most $e^{-N+o(N)}$. At ordinary Banach level set
$$
 V_b=\ker(1-b:V\longrightarrow V^+)
$$
with the induced ball. The map 1 is inclusion at slightly larger rate. Require a delay-zero, parameter-independent idempotent $b$ commuting with $d=d_0+\Delta$, acting identically on each head and echo, with $sK_b<1$ at exponential levels and strict perturbation inequalities. For inclusion $j$, echo homotopy $h_0$, put
$$
 x=1-dh_0-h_0d=-\Delta h_0-h_0\Delta,\quad u=bx,\quad uj=x|_{C_b},\quad ju=bx .
$$
Every term of $x$ gains enough rate for $b$ to spend it. Hence $uj\simeq1$, and $ju$ induces $b$ on ambient cohomology. The bounds $\ell(cF|_b)\le\ell(cF)$ and $\omega(cF|_b)\le\omega(cF)$ follow from restriction of input balls and induced output balls. The comparison survives closed and point disks, holomorphic substitution and a single pivot. It is an image statement on **cohomology of the union**.

**Simultaneous labels.** Proposition 9.2 (8:3542–3632) forms the finite étale algebra $J=E[\pi^{-1}]$ at a good prime *before* selecting an embedding. A separating unit of the algebra (invertible element with distinct images) fixes the joint characteristic multiplicities. On each field factor $L$, tower rank $m_L[L:\mathbb Q]$ doubles after complexification. Conjugate ranks agree, and
$$
 \sum_{\iota:L\to\mathbb C} r_\iota\log|\iota(\epsilon)|=0
 \quad(\epsilon\in{\cal O}_L^\times)
 \quad\Longrightarrow\quad r_\iota=2m_L .
$$
The unit-log span is the sum-zero hyperplane **in the conjugation-fixed space**. Thus each joint label $(\sigma,\alpha)$ has real rank $2m_{\sigma,\alpha}$, and deleting a factor adds $2\log|D_{b,p}|$. Separate marginals would permit a swap.

**Central computation.** Proposition 8.9 (8:3425–3457) gives the harmonic germ
$$
 \Phi_{A,b,S_0}/2-r_b\log|z|=\Psi_{G,b,S_0}/2-r_b\log|z\zeta^{S_0}(1+z)|.
$$
The marked fold is acyclic at the center, including its summands. The split term contributes the entire singularity. Theorem 9.3 identifies the Euler measurement by the moving-disk argument (8:3672–3699). Paper 7 supplies the weight-one log on the right. The open mapping theorem then fixes the extension up to a constant unit phase on the half-disk (8:3823–3871). The projected modulus (8:3872–3892) is
$$
 |L_h^*(A,b)|=\exp(\Psi_{G,b,S_0}(0)/2)\,|D_{b,S_0}(0)|^{-1}
 \prod_{p\in(S_0)_f}(1-1/p)^{-r_b}.
$$
Multiply over the embedding decomposition. For $e=1$ and **integral virtual** $\tau$ with rational-valued character, write $\chi_\tau=\sum b_D\chi_{\mathbb C[G/D]}$ with rational $b_D$. Its leading Laurent coefficient is $\prod_D{\cal B}(A/F^D)^{b_D}$ with the real logarithm, including when the virtual order is negative (8:194–222,2183ff.). The special quintic calculation (8:4828ff.) does not determine the general arithmetic phase. For the integral comparison underlying intermediate fields, Proposition 1.3 (8:457–471) identifies both point lattices, their pairing and Sha under restriction of scalars, and equates the product of periods and finite component factors even at ramified places.

### Three further results with different quantifiers

**Prescribed groups.** Theorem 12.7 (8:5925–5956) fixes **any** finite abelian group of exponent $N$ and **any** cyclic $L/\mathbb Q$ of degree $N$. It produces a self-dual variety with this group as a summand, each class split by the subfield of degree its order. A dual contact of full order defines the retraction by pairing. The optional orthogonal pairings are nonsingular symmetric in odd order with skew identification, or nonsingular alternating with principal polarization.

For the **entire** primary part, Corollary 16.5 (8:8682–8696) is existential in the real cyclic field of prime conductor. Fix any $p$, any finite abelian $p$-group $D$. Some $Z/\mathbb Q$ becomes a power of $F_1$ over such a field and $\mathrm{Sha}(Z/\mathbb Q)[p^\infty]\cong D$. For nontrivial $D$ of exponent $d$, choose $n=d$ at odd $p$, $n=2d$ at 2. Require $q\equiv1\bmod 2n,\ q\ne389,\ p\nmid\#F_1(\mathbb F_q)$. For $e=\gcd(n,2)$, $n>2$, Theorem 16.3 uses the full-order test $v_{1-\psi(s)}(\theta_\psi)=e$ for a character of order $>e$, with $\theta_\psi=g(\bar\psi)L(E,\psi,1)/\Omega(E)$. Equivalently $\Theta$ generates $(1-s^e)\Lambda$. Relative density is $1-1/p$ among eligible primes, with the same outcome through eligible degrees $>2$ at fixed $q$ (8:8266–8316,8515–8555). In this paragraph $E=F_1$, $P=(13,33)$ and $s$ is the inverse cyclic shift (8:8266–8316). Full order is equivalent to $E(K)=E(K_e)$ with vanishing primary group over $K$, and to contact pairing of order $n/e$, for $K$ the degree-$n$ field and $K_e$ its degree-$e$ subfield. The controlled quotient has the norm $1+\cdots+s^{n-1}$ on $e$ letters. The matrix is $(n/e)\mathbf1\mathbf1^t$, giving free rank $e-1$ and cyclic torsion $n/e$ (8:8410–8422,8574–8597, test `trace_norm`). The quadratic rank gain costs the factor 2. Take subfields and products of trace kernels, or $F_1$ for the trivial group. The failure example at 8:8673–8681 has extra torsion.

**Simultaneous nonvanishing.** Theorem 14.1 (8:7069–7091) fixes a **finite** list $A_i/F_i$. For every sufficiently large prime $\ell$ there is a Chebotarev set of primes $q\equiv1\bmod\ell$. With $L$ the maximal $\ell$-power degree subfield of $\mathbb Q(\zeta_q)$, for every $i$,
$A_i(F_iL)=A_i(F_i)$, $\mathrm{Sha}(A_i/F_iL)[\ell^\infty]=0$, and every nontrivial character of $\operatorname{Gal}(F_iL/F_i)$ has nonzero central twist. Relative density has liminf at least $\binom{4g}{2g}^{-1}$, $g=\sum_i[F_i:\mathbb Q]\dim A_i$, and is $1-O(1/\ell)$ among primes also splitting in a suitable fixed finite Galois $H$ that may contain any prescribed finite extension. Apply restriction and polarization to the list. The contact and residual tests are $d=0,\det C_q\ne0$. Nilpotent $T=s-1$ with $\ker T^\ell=\ker T$ must vanish. Exterior-power translates of $\det(1-x)$ span dimension at most $\sum\binom{2g}i^2$, giving the density floor (8:7111–7142,7146–7189,7270–7299). This is no assertion for every conductor.

**Cyclotomic main conjecture.** Theorem 17.3 (8:8698–8781). Any prime $p$, elliptic $E/\mathbb Q$ with newform $f$, any stable lattice $T\subset V_pE(-1)$, $\Lambda=\mathbb Z_p[[\mathbb Z_p^\times]]$. At every height-one $\mathfrak p$ with $2\notin\mathfrak p$,
$$
 Z(f,T)_{\mathfrak p}\subset\mathbf H^1(T)_{\mathfrak p},\qquad
 \ell_{\Lambda_{\mathfrak p}}(\mathbf H^1(T)_{\mathfrak p}/Z(f,T)_{\mathfrak p})
 =\ell_{\Lambda_{\mathfrak p}}(\mathbf H^2(T)_{\mathfrak p}).
$$
Here cohomology is the corestriction limit over cyclotomic layers and the submodule is generated by Kato classes of lattice vectors. The determinant section generates on **each** integral parity quotient, even over 2. The extra step from branches to lengths uses cancellation of real and support terms, and at two only after inversion (8:9436–9492).

The critical unit argument (Lemma 17.5, 8:8897–8922,9149–9160,9412–9447) first needs horizontal regularity $f_i\in\mathbb Z_p[[U]][1/p]$. Write $f_i=p^{\mu_i}h_iP_i$ with unit $h_i$ and distinguished degree $d_i$. For unbounded $e_j=(p-1)p^{j-1}>\max d_i$, the norm test gives $e_j\sum\mu_i+\sum d_i=0$. Thus each $d_i=0$. A unit value at some point of $p\mathbb Z_p$ on each branch kills its $\mu_i$. Neither test alone suffices. The remaining integral map
$$
 R[c]/(c^2-1)\to R^2,\quad a+bc\mapsto(a+b,a-b),\qquad R=\mathbb Z_2[[U]]
$$
has image $r_+\equiv r_-\pmod{2R}$ by solving for the two half-sums. Even two units can fail, for example $1,1+U$. The corresponding congruence in a common integral trivialization is left open. This is distinct from complex phase ambiguity.

### B. Bare operators

On a paired filtered complex with a contracting unperturbed differential, take a commuting idempotent that can spend arbitrarily small positive growth slack. Impose its fixed equation on the original domain with induced norm. The perturbation homotopy buys slack, giving a retract after passing to the precision quotient. Jointly diagonalize a commuting separable algebra before projecting. Equalize conjugate multiplicities by annihilation of every sum-zero log vector. Read the singular order as the rank of the retained block and the regular norm as its determinant volume. The norm forgets a unit circle factor. Integral recovery additionally requires divisibility of inverse transform numerators.

On a cyclic module with **exactly** the relations $s^e=1,\ e\mid n$, quotient by the $n$-term norm to obtain free rank $e-1$ and a cyclic group of order $n/e$. On a nilpotent module, stabilization of the first and $\ell$-th kernels for $\ell>1$ forces zero action. For integral power-series lines up to scalar denominators, unbounded evaluation indices plus one unit evaluation per line remove all distinguished factors and vertical powers. Additional relations, loss of nilpotence, or only aggregate evaluations defeat these conclusions.

### Recursive peel

| Why | T1 · exact step | T2 · threshold | T3 · symmetry | T4 · deletion |
|---|---|---|---|---|
| 1. Why an individual rank? | Right multiplication by $E_{11}$ selects one column, 8:2945–2977. | One per irreducible before addition. | Opposite actions on pullbacks and points. | $I_2$ keeps two columns of $M_2$, doubling the count. |
| 2. Why before germs? | At depth $h_N$ the new norm is multiplied by $e^{-(s'-s)\sqrt{h_N}}$, 8:3264–3305. | $(s'-s)\sqrt{h_N}\ge N$ suffices. | Inclusion injective on ordinary objects only. | Test `fixed_level` gives size 1 then $4^{-N}$ at $h_N=N^2$. The finite quotient also loses 4 of 8 fixed residues. |
| 3. Why does the fixed complex compute the image? | $uj\simeq1,\ ju=bx$, 8:3344–3387. | Strict lower-output slack and exponential budget $sK_b<1$. | Same action on echo and head makes $bh_0=h_0b$. | $b=((1,1),(0,0))$ is idempotent and fails to commute with $\operatorname{diag}(0,1)$. |
| 4. Why adjoin the extra operator? | Joint ranks are perpendicular to the unit-log hyperplane, 8:3590–3628. | Total rank $2m_L[L:\mathbb Q]$ fixes the scalar. | Conjugate before choosing one embedding. | Identity and swap $2\times2$ tables have identical margins, different cells. |
| 5. Why only modulus? | The quotient of equal-modulus units is constant, 8:3858–3867. | The regular term fixes its absolute value exactly. | A complex component need not be real on the ray. | $(3\pm4i)/5$ both have norm one and product one. |
| 6. Why both branch tests? | Affine norm identity kills degrees, unit tests kill individual powers, 8:8897–8922. | Two distinct indices above every degree suffice algebraically. | Dual factors permute evaluations. | $p,p^{-1}$ cancel in aggregate. $U/p$ is a unit at $U=p$ but vanishes at 0. |
| 7. Why exclude primes over two? | Inverting the sign map divides by 2, 8:8764–8779. | Coefficientwise congruence includes the $U$-term. | A common integral basis is required. | Test `gluing` finds only 32 of 64 ordered unit pairs lift in $(\mathbb Z/4)[U]/U^2$. |

**Stop and cutoff.** Characterwise values do not compare the integral equivariant determinant with the lattice and correction terms (8:118–136,2792–2812). For the unsmoothed original product $\Pi_A(y)=\prod_{q_v\le e^y}d_v(1)$ of inverse factors set $C_A=e^{r_A\gamma}2^{\tau_A/2}/L_A^*$ with Rosati trace $\tau_A$ (8:694–724,10131–10148). For every such variety and field, Theorem 19.2 (8:10161–10183, `eq:product-tail`) bounds the measure of $|y\log(\Pi_A/(C_Ay^{r_A}))|>V$ on each unit log interval by $O(e^{-c\sqrt V})$. This gives relative error $O((\log y)^2/y)$ off finite log measure and a limiting law. A supremum estimate would require further input. Proposition 19.3 (8:10299–10315) requires precisely $x^{-1}\sum_{q_v\le x}a_{v,1}\to0$, equivalently the weighted pole sum over $-3\log y/y\le\Re\lambda\le0,\ 0<|\lambda|,\ |\Im\lambda|\le e^{y/2}y^3$ must be $o(y)$. A unit-height spike of width $e^{-j}$ at each integer $j$ defeats inference from finite exceptional measure.

## 5 · Retrodiction from 2036

This is a counterfactual exercise. Assume the cited mechanisms have become reliable tools. The “dogmas” below are heuristics to retire. This exercise makes no historical claim about a consensus.

| Looking back | What would have changed the 2026 search? | Wall still visible from the texts |
|---|---|---|
| 5 | A relative determinant does not have to be calibrated against a known example in each simple orbit. Seek the inverse arrow and price each missing direction. | Uniform denominators, support and finite entropy must coexist. Integrality of arbitrary pole residues still stands between the logarithmic derivative and single-valued global continuation. |
| 6 | Higher samples can force exact values when their denominators are controlled. Dependence of first columns need not force dependence of moving second columns. | The split period and mark comparisons are deep inputs. Enlarging the coefficient field until translation weights overlap invalidates the lift argument. |
| 7 | A central formula need not wait for a global functional equation of the target. Build a unit on an overlap and fix its constant there. | Other spectral theorems enter. No endpoint uniformity as $\delta\downarrow0$, no all-cutoff inference, no general functional equation or global meromorphic continuation of $L$ here (Paper 7 README:5–7). |
| 8 | Total ranks and permutation characters miss individual columns. Keep the norm, the projector and both local labels together before precision is lost. | One must still recover complex phase, integral character congruences and two-adic gluing. Neither spectral moments nor the limiting law control every cutoff. |

## 6 · Executed seven-pillar sweep

**Retrieval.** I ran `python3 -I -B tools/portal_ingest_interpose.py` with the requested title, domain-stripped text and JSON flag. Its own taxonomy returned **2/7** positives (architecture/silicon, pure math/formal), eight RAG rows but only five distinct IDs, and eight archive nodes. Caelis initially lacked `transformers` under system Python. A CPU-only, accelerator-masked retry in the installed Python environment returned eight geometric matches, led by S61, S130 and S259. The receipt preserves both commands, errors, timestamps, raw rankings and text. Retrieval scores are floating-point metadata. They never enter a test. Automatic matches, including repeated P667 and generic risk cards, are search leads only. I made the following **manual seven-pillar** pass independently, including the categories with no automatic hit. The unmatched retrieval cards did not supply a further specified source–target operator pair. Raw hits are preserved separately from the 34 decisions.

**Source keys.** `P` means the projects root, `E=P/expedition`, `S=E/scratch/sprint_dec24`, `M=S/math0_eim1_math_upgrade/studies`, `Vj` abbreviates the corresponding `S/frontier_vj_…/deliverable` directory. Local PR receipts include `S/ORDA_ASKA_BATCH_REVIEW_RECEIPT_DEC27.md:4–26`, `S/SILIC0N_REVIEW_RECEIPT.md:3–10`, `S/frontier_v3_qldpc_breakthrough/PR_SHIP_RECEIPT.md:1–8`. For gaps in local checkouts I read the indicated PR study READMEs through GitHub. Linked line ranges pin the file to the observed commit. Full paths, heads and blob IDs are in `target_readmes`. The PRs' proof, performance and CI claims were not rerun.

**Four-step rule.** Each row gives the exact source operation, the target contract, the narrowest defensible verdict and the independent executable experiment, or a reason to reject before implementation. `EXACT_TRANSFER` refers only to the specified restriction or identity. `SHARP_OBSTRUCTION_OR_UPGRADE` requires a shared mathematical operation and an explicit separating witness. `KILLED_VOCABULARY_ONLY` carries no proposed transfer. A name in the last column is a function in `verify_convergences_5_8.py`.

### Pillar 1 · SiliQuant, SphereMap-v3 LUT4 and Weft

| ID and step 1 | Step 2 | Step 3 | Step 4 |
|---|---|---|---|
| 1a · 5:1027–1035,1790–1801, a coherent determinant change has zero global log shift. | `P/siliquant/lattice/lattices.py:5–12` uses orthonormal zero-sum coordinates. `S/dory2_4b_lut4_rtx3080/METHOD.md:15–19` uses $H_{64}D/8$, nearest codes and scale refit. Levels at `S/dory2_4b_lut4_rtx3080/codebook.json:1`. See [Moissanite-Labs/quant#226, studies/m1max-nanbeige43-3b-metal-ih4-lut4/README.md:13–15](https://github.com/Moissanite-Labs/quant/blob/1931c5dde11d22364b7c26762bdcfce0cf351d88/studies/m1max-nanbeige43-3b-metal-ih4-lut4/README.md#L13-L15) and `S/gemma4_e4b_lut4_rtx3080/model_card.template.md:12–14,22–24`. | **SHARP_OBSTRUCTION_OR_UPGRADE** | `hadamard` checks $H^tH=64I$. With scale fixed to 1 the actual level table maps $(1/8,3/8,-1/2)$ to codes summing to $263/2048$. A coherent isometry does not force zero quantization drift. This isolates a single assignment step. |
| 1b · 7:5503–5538, periodic first differences telescope. | [Moissanite-Labs/weft-loom#59, studies/nilpotent-shear-coboundary/README.md:11–17](https://github.com/Moissanite-Labs/weft-loom/blob/4e62955b1f5f2463522ee24984b696a6849748e8/studies/nilpotent-shear-coboundary/README.md#L11-L17) tests periodic nilpotent shears with $EW=E^2=0$ and $(z-1)^r\mid f$, $r=\min\{a:W^aE=0\}$. | **SHARP_OBSTRUCTION_OR_UPGRADE** | `weft` takes $W=E_{12},E=E_{23},H=\operatorname{diag}(1,1,-1)$. Both $+-$ and $+--+$ have zero mean and all steps determinant one. At 48 steps drift in entry 13 is 24 versus 0. The missing first moment is decisive. |
| 1c · 8:3295–3332, preserve a complementary pair by idempotents. | `E/track-s164-fourier-mux-holosphere-v5/REPORT.md:45–61` uses opposite/equal 256-block channels before Monarch-3. | **EXACT_TRANSFER** | `hadamard` decomposes $(a,b)$ by $(I\pm\mathrm{swap})/2$, verifies reconstruction and zero cross term. This transfers a rational split only. No claim that a trained head preserves the split or whitens covariance. |
| 1d · 7:1981–2000, distinct powers force column independence. | `E/track-s164-fourier-mux-holosphere-v5/REPORT.md:25–41,54–61` counts butterfly gates and Monarch paths. | **KILLED_VOCABULARY_ONLY** | A path count supplies neither the character exclusion nor an incidence rank bound. |

### Pillar 2 · HoloSphere, SiliKernels, SiliSense and FWHT_256

| ID and step 1 | Step 2 | Step 3 | Step 4 |
|---|---|---|---|
| 2a · 7:4552–4629, translation by a rounded product on each fiber. | [Moissanite-Labs/kernels#63, studies/banked-sram-gather-threshold/README.md:20–23](https://github.com/Moissanite-Labs/kernels/blob/6f6124915adfe7c9fe2586665be3f25ea5171aed/studies/banked-sram-gather-threshold/README.md#L20-L23) uses $B=qh$, $x=Br+c$, and within each block $c\bmod h\mapsto(c+(Br\bmod p))\bmod h$. | **EXACT_TRANSFER** | `bank` takes $w=-1,\ m=(Br\bmod p)\bmod h$ on the tested prime-power blocks. All rows permute. For $(p,h)=(41,16),(41,8),(66,8),(66,16)$ measured $(H,W)=(16,4),(8,6),(8,9),(16,5)$. |
| 2b · 7:4630–4639,4716–4722, local balance needs a global capacity condition. | [Moissanite-Labs/kernels#63, studies/banked-sram-gather-threshold/README.md:5](https://github.com/Moissanite-Labs/kernels/blob/6f6124915adfe7c9fe2586665be3f25ea5171aed/studies/banked-sram-gather-threshold/README.md#L5) and [Moissanite-Labs/kernels#63, studies/banked-sram-gather-threshold/README.md:20–36](https://github.com/Moissanite-Labs/kernels/blob/6f6124915adfe7c9fe2586665be3f25ea5171aed/studies/banked-sram-gather-threshold/README.md#L20-L36) require $p>B,\ k=\lceil p/h\rceil<B,\ d=kh-p,\ g=\gcd(h,d)$. Under $H\le h$, minimum $W=k$ iff $h\le qd+g$, else $k+1$. | **SHARP_OBSTRUCTION_OR_UPGRADE** | `bank` checks the interval-overlap criterion across 22,309 triples and measures four complete layouts. At 41/16 the local partition $9+9+14=32$ exists but $15<16$. A reversible row cannot remove the global deficit. |
| 2c · 8:8764–8779, integral image of the sign map. | [Foundation-0/silic0n#19, studies/hadamard-rna-rne-radii/README.md:7–14](https://github.com/Foundation-0/silic0n/blob/edff945609daa154bf811afbc2ed9b9c04148948/studies/hadamard-rna-rne-radii/README.md#L7-L14) and [Foundation-0/silic0n#20, studies/hadamard-minimax-int8-rne/README.md:30–34](https://github.com/Foundation-0/silic0n/blob/32124e45e82f09b199549e40653be40eff3462f3/studies/hadamard-minimax-int8-rne/README.md#L30-L34) use signed integer Walsh spectra before rounding. `E/track-s164-fourier-mux-holosphere-v5/REPORT.md:54–56` provides the two sectors. | **EXACT_TRANSFER** | `gluing` and `walsh_glue` prove by recursion below and check sign-image membership on 4, 16, 256 sign vectors at lengths 2, 4, 8. Exactly 4, 8, 16 respectively lift. |
| 2d · 8:3285–3305, changing precision can identify distinct vectors. | [Foundation-0/silic0n#19, studies/hadamard-rna-rne-radii/README.md:11–14](https://github.com/Foundation-0/silic0n/blob/edff945609daa154bf811afbc2ed9b9c04148948/studies/hadamard-rna-rne-radii/README.md#L11-L14) gives binary16 radius boundaries. [Foundation-0/silic0n#20, studies/hadamard-minimax-int8-rne/README.md:7–18](https://github.com/Foundation-0/silic0n/blob/32124e45e82f09b199549e40653be40eff3462f3/studies/hadamard-minimax-int8-rne/README.md#L7-L18) studies continuous versus Boolean extrema. | **SHARP_OBSTRUCTION_OR_UPGRADE** | `hadamard` uses zero-padded $(1026,1026,1,0)$, $(1026,1026,0,-1)$ with $D=I$. Both squared norms are 2,105,353. Half the outputs are the same, the rest are 2051 vs 2053, both rounded to 2052 under ties-to-even. Ties-away gives 128 differences. This pair is outside int8. The odd-dimensional maximin transition is not derived here. |
| 2e · 7:3500–3515, integrated score energy. | [Foundation-0/silic0n#21, studies/interconnect-double-phase/README.md:3–11](https://github.com/Foundation-0/silic0n/blob/6e3cdd15599df6a94b14d2583e5181b60aafdd08/studies/interconnect-double-phase/README.md#L3-L11) compares delay-insensitive and causal 1-strobe costs as a function of coupling. | **KILLED_VOCABULARY_ONLY** | Wire transition energy is a policy cost. No matching score lattice, erasure estimate or period averaging identity. |
| 2f · 8:3344–3387, chain retraction. | [Foundation-0/silic0n#22, studies/clockless-prover-di-verifier/README.md:3–5](https://github.com/Foundation-0/silic0n/blob/506ad38f22fee9058ae74fa7c3ddda3a3390b4ea/studies/clockless-prover-di-verifier/README.md#L3-L5), `FINDINGS.md:1–4` rely on the fork timing rule. `P/silisense/README.md:27–37` gives a telemetry governor and asymmetric gate. | **KILLED_VOCABULARY_ONLY** | Retry, latch and delay rules give no commuting linear idempotent or induced norm. |

**Why the hardware obstruction is sharp in its own model.** In a balanced $B\times p$ record tile each bank carries $p$ words. $H$ is maximum bank-field multiplicity and $W$ maximum distinct fields in a bank. If $W=k$, each bank uses exactly $k$ fields, with total shortfall $d$ from $h$ per occupied cell. For $d>0$, form the graph of strictly deficient cells. Every touched field has total shortfall a positive multiple of $h$ because it contains $B=qh$ words. If $n'$ fields are touched, $n'\le qd$. Each component contains a multiple of $h/g$ banks, so there are at most $qg$ components. Edge count is at least $B+n'-qg$, at most $qn'+qd$, giving $h\le qd+g$. For $d=0$ the condition is automatic. In the interval construction the most length-$d$ chunks hit by a length-$h$ interval is $\lceil(h+d-g)/d\rceil$, by starts modulo $d$. It is at most $q+1$ exactly under the same condition. The verifier enumerates these overlaps for $2\le q\le8,2\le h\le18,qh\le64,q<k<B,0\le d<h$. Of 22,309 parameter triples, 18,431 pass, 3,878 fail, 472 fail despite $h\le(q+1)d$. This independently chosen range differs from the PR's 5,501-row table. The loop tests the interval criterion, not an exhaustive optimization over layouts. General attainability and the universal $k+1$ layout are attributed to #63. Its companion non-affine separation concerns a different stride model. Neither gives universal conflict freedom.

**Exact width for the specific row shift.** Here is a separate deduction from [Moissanite-Labs/kernels#63, studies/banked-sram-gather-threshold/README.md:22](https://github.com/Moissanite-Labs/kernels/blob/6f6124915adfe7c9fe2586665be3f25ea5171aed/studies/banked-sram-gather-threshold/README.md#L22), which gives the upper bound. Retain $h\mid B$, $p>B$, and **require** $t=\gcd(B,p)\mid h$. The row starts $a=Br\bmod p$ run through $0,t,\ldots,p-t$, each $t$ times. Fix block $j$ and output lane $0\le b<h$. Its field is $jh+y\bmod p$ where $y$ is the unique integer in $[a,a+h-1]$ congruent to $b\bmod h$. These intervals cover $[0,p-t+h-1]$ without gaps. Two eligible $y$'s cannot differ by $p$ unless $h\mid p$, in which case $t=h$ and the range ends at $p-1$. They cannot differ by $2p$ either. Thus every such $y$ yields a distinct field. Taking the largest residue-class count gives
$$
 W(F_h)=\left\lceil\frac{p+h-t}{h}\right\rceil
 = k+\mathbf1_{d+t<h},\qquad
 W(F_h)-W_{\min}=\mathbf1_{d+t<h\le qd+\gcd(h,d)} .
$$
Indeed $t\mid d$ so $d+t\le qd+\gcd(h,d)$. Each $y$ meets at most $h/t$ starts, with equality at $y=h-1$, giving $H=h$. This proves the first formula without an optimality assumption. The second invokes the target minimax theorem. Independent flat-address enumeration at $B=32,\ h=4,8,16,\ 33\le p\le96$ leaves 14 pairs outside the gcd hypothesis, 122 attaining the minimum and 56 with excess one. At $(h,p)=(16,35)$, $14<16\le27$, so $4>3$. This refutes extending optimality of the four showcased tiles to all eligible tiles. It agrees with the stated PR bound. No uniqueness or literature priority is claimed.

**Walsh lift lemma.** In the unnormalized Sylvester convention $H_{2n}=\left(\begin{smallmatrix}H_n&H_n\\H_n&-H_n\end{smallmatrix}\right)$, a prescribed integer spectrum $(a,b)$ lies in $H_{2n}\mathbb Z^{2n}$ iff $a\equiv b\bmod2$ and **both** half-sums $(a\pm b)/2$ lie in $H_n\mathbb Z^n$. This follows by block multiplication in both directions with base $H_1=1$. Equivalently $H_N y\equiv0\bmod N$, since $H_N^2=NI$. Signed column gauges permute the integer domain. Pairwise congruence alone accepts $(1,1,1,-1)$ at $N=4$ although its inverse has halves. For a sign spectrum, Parseval forces any integral preimage to have norm 1, hence it is a signed coordinate vector. Exactly $2N$ sign spectra lift. At $N=256$ one flipped sign gives DC 254. The bent pattern $(-1)^{\langle i_{\rm hi},i_{\rm lo}\rangle}$ has all magnitudes 16, so it lifts through $H_{256}/16$ but fails the unnormalized test. This distinction prevents a factor-of-16 error in using the criterion.

### Pillar 3 · Pure mathematics and formal verification

| ID and step 1 | Step 2 | Step 3 | Step 4 |
|---|---|---|---|
| 3a · 7:4552–4629, inverse shifts in a cyclic fiber. | [Foundation-0/math0#366, studies/cyclic-css-qldpc-frontier/README.md:1–11](https://github.com/Foundation-0/math0/blob/ca80a2b30a767e6e3d7c0cdf561e97f90df0a948/studies/cyclic-css-qldpc-frontier/README.md#L1-L11), `FINDINGS.md:8–11`, `codes.py:129–149` and `certificates/P17.json:1`. An edge adds $s_a$ to a layer $j$. Matched overlaps satisfy $s_a-s_b-s_c+s_d=0\bmod17$. | **EXACT_TRANSFER** | `css` uses the inverse indexing $j\mapsto j-t$, coefficient 1, one full orbit of each of ten seed rows. Both ranks 85, $204-170=34$, all 7,225 cross products even. Increase just one seed shift by 1. Every weight remains 6 but 102 products are odd. This verifies the translation rule and the need for matched differences. No distance check. |
| 3b · 8:3590–3628, recover a joint rank table via a common operator. | [Foundation-0/math0#365, studies/spherical-sdp-obtuse-phase/README.md:13–15](https://github.com/Foundation-0/math0/blob/1cbd79a7c59ce96fc122b1463c0a214a2b6588c0/studies/spherical-sdp-obtuse-phase/README.md#L13-L15) gives pair value $(d+k)^2/d$, a three-point support constraint and a forced-clique obstruction at $\lfloor d/k\rfloor+2$ for nondivisible cases in the stated hierarchy. | **KILLED_VOCABULARY_ONLY** | Pair information can indeed miss triples. For $d=3,k=2$ the putative constant off-diagonal $-2/3$ triple has determinant $(5/3)^2(-1/3)=-25/27$. A sign of a Gram determinant is a different test from annihilating a hyperplane of logarithms. |
| 3c · 8:8764–8779, sign components of an involution. | `M/selectors-walks-majority/SELECTORS.md:7–19`. Exchange preserves a bit, disjointness toggles it. Linearize the **sheet action alone**. | **EXACT_TRANSFER** | `gluing` enumerates $aI+b\,\mathrm{swap}\mapsto(a+b,a-b)$ at nine moduli from 2 to 32. The image is precisely congruence modulo $\gcd(n,2)$. This does not diagonalize a shortest-path recurrence over the min-plus operations. |
| 3d · 7:3500–3515, upper envelope of flag scores. | `E/track-s105-dual-chow-matroid-tomography/REPORT.md:15–19` tests $(\kappa^*)^{-1}=(\kappa^*)^{\mathrm{rev}}$ by incidence convolution. | **KILLED_VOCABULARY_ONLY** | No averaging, support function or shared loss bound follows from an incidence inverse. |
| 3e · 7:5503–5538, complete-period integral of a derivative vanishes. | `E/track-s204-gemma4-farkas/run_s204_farkas_gemma4.py:2298–2324`, `E/repos/quotient-lp-bounds/PROOF.md:26–34`. Reduced cost $w+h(v)-h(u)$. | **EXACT_TRANSFER** | `coherence` integrates the piecewise linear interpolant of a potential on a closed walk. Two quotient lifts yield $(3/2,1,7/2)$, sum 6. With an unmatched endpoint the sum is $1537/256$. No implication for empirical success, see `E/track-s204-gemma4-farkas/STAGE1_REPORT.md:6–21`. |
| 3f · 7:5618–5643, analytic extension on overlap. | `E/track-s21d-point-charges-n7-n8-frontier/POINT_CHARGES_N7_N8_REPORT.md:35–41` requires strict box inclusion and operator norm below one. | **KILLED_VOCABULARY_ONLY** | A holomorphic unit on a disk gives no contraction constant or validated interval Hessian. |
| 3g · 5:1027–1036,1790–1801, normalized determinant product. | `S/astra_eim1_bare_chip_and_laver/EIM_BARE_CHIP_BINARY_THEOREMS.md:297–303,53–67`. Modular return is controlled by content, growth by the Perron root. | **SHARP_OBSTRUCTION_OR_UPGRADE** | `historical` compares all four matrix entries with the recurrence for $m=1,2,3,\ 1\le n\le24,\ 2\le b\le33$. Equal unit determinants at $m=1,n=2,6$ give different contents 1 and 4. |
| 3h · 7:2458–2496, loss under erasing observations on selected edges. | Kolin Huang, `S/portal_batch_dec27_a/raw_t0/kolin_target/COUNTEREXAMPLE.md:25–33` contrasts degree $8g_m+5$ and $16g_m+6$ at 16 in a dimension estimate. | **KILLED_VOCABULARY_ONLY** | Dimension at one evaluation space cannot give the required uniform loss for arbitrary subsets across growing precisions. |
| 3i · 7:1981–2001, separating distinct power columns. | Kintali, `S/portal_batch_dec27_b/raw_t0/kintali/NEXP.tex:1135–1156` packs a polynomial injectively and bounds bad evaluations by $J(v-1)$. | **KILLED_VOCABULARY_ONLY** | Univariate root counting alone cannot supply the direct sum of disjoint translate spaces or the transport estimate. |
| 3j · 6:12582–12598, decay below one fixed mesh forces equality. | §2 at `E/repos/quotient-lp-bounds/PROOF.md:15–27` compares rational feasible objectives. On a **fixed** common denominator $b$, gap $<1/b$ implies zero gap. | **EXACT_TRANSFER** | `coherence` checks $u\to\mathrm{goal}$ of cost 2 and demand 1, dual flow 1, $h(u)=j/b$ feasible for $0\le j\le2b$, at $b=2,4,16,128,256$. The preceding grid point misses by exactly $1/b$. No bound on a changing denominator follows. |

For 3g, put $Q_m=\left(\begin{smallmatrix}m&1\\1&0\end{smallmatrix}\right)$, $U_0=0,U_1=1,U_{j+2}=mU_{j+1}+U_j$. Then $Q_m^n=U_nQ_m+U_{n-1}I$. A modulus $b$ sees a return precisely when it divides $g_n=\gcd(U_n,U_{n-1}-1)$, since those two entries occur and generate all four. In contrast $\det Q_m^n=(-1)^n$. For $g(x)=\sum_{i=1}^B x^i,\ B\ge2$, $\lambda_B=\min_{x>1}g(x)/(x-1)$. At $B=2$ the minimizer is $1+\sqrt2$. The matrix $I+2Q_2$ up to a coordinate swap has characteristic polynomial $z^2-6z+1$, determinant 1 and largest eigenvalue $3+2\sqrt2$. Neither return time nor growth is encoded by a product of normalized norms.


### Pillar 4 · Physics, continuum and certificates

| ID and step 1 | Step 2 | Step 3 | Step 4 |
|---|---|---|---|
| 4a · 8:3285–3305, loss of injectivity after a quotient. | [Foundation-0/definition#37, studies/carbon-cert-q/README.md:3–5](https://github.com/Foundation-0/definition/blob/20727ade3469c78aa581a98b32594c4c86488ed8/studies/carbon-cert-q/README.md#L3-L5) and `S/civ_strike19_carbon_cert_q/deliverable/FINDINGS.md:3–9`. A zone reaches at least 115.132 °C with mean at most 94.926 °C in the cited scenario. | **SHARP_OBSTRUCTION_OR_UPGRADE** | `boundary` gives $(116,90,90,90,90,90)$ and the constant vector at their mean $283/3<95$. The projection agrees while only the first has a value above 115. This tests observability, with no physical simulation. |
| 4b · 5:1813–1833, finite cokernel length accounts for the local factor. | [Foundation-0/definition#38, studies/definition-depth-spectrum/README.md:15–35](https://github.com/Foundation-0/definition/blob/098bc7ec1790eceb4814c4f62213e3da1fe4c012/studies/definition-depth-spectrum/README.md#L15-L35) and `P/definition/lean/Definition/PlaceLattices.lean:299–304,991–1000`, truncated index of an integral map. | **EXACT_TRANSFER** | `depth` takes multiplication by 12. The index modulo $p^n$ is $p^{\min(n,v_p(12))}$, by counting images. Initial sizes at 2 are $1,2,4,4$, at 3 are $1,3,3,3$, and at 5 all 1. The saturated sizes multiply to 12, precisely canceled at infinity with reciprocal finite norms. |
| 4c · 8:3307–3329, commuting linear fixed spaces. | [Foundation-0/definition#39, studies/gfm-grid-sync-cert/README.md:3–5](https://github.com/Foundation-0/definition/blob/88a56a61dce30bed92cdbe118112ecaf812f8108/studies/gfm-grid-sync-cert/README.md#L3-L5) and `FINDINGS.md:5–9` remove the positive outward drive on the current limit. | **SHARP_OBSTRUCTION_OR_UPGRADE** | `operating_domain` sets $u=I=1$ and real drive $F$. The fixed-state map is $F-\max(0,F)$. It is idempotent. On $3,-1$ it averages to $-1/2$, while applying it to the mean gives 0. No linear decomposition follows. |
| 4d · 7:1561–1576,5618–5643, identify a germ on a genuine overlap. | `THEOREM_AND_LEAN_BLUEPRINT.md:54–69` tests $r+V_t+V_xF+\sum p_k l_k\le0$ on the full admissible box at both time ends of each affine segment. | **SHARP_OBSTRUCTION_OR_UPGRADE** | `boundary` checks the endpoint restriction in the affine case $x'=-x,\ r=V=x$. For $x'=0,\ r=x(1-x), V=0$ on $[0,1]$ both spatial endpoints pass and the middle violates by $1/4$. Only the variable with certified interpolation may be reduced to endpoints. |
| 4e · 5:1790–1801, determinant ratios cancel across normalized places. | `THEOREM_AND_LEAN_BLUEPRINT.md:7–14` gives work minus reversible work including $rJ^2$, salt diffusion and films. `FINDINGS.md:1–7` records a liquid concentrate. | **KILLED_VOCABULARY_ONLY** | The nonnegative dissipation in the ideal model need not vanish. The duty omits final water recovery and solids separation, so it supplies no zero-liquid-discharge identity. |
| 4f · 5:1027–1036, basis-independent volume. | `E/track-s110-geosphere-weft-conservation/REPORT.md:22–23,66` has $\mathbf1^tT=D\mathbf1^t$. `S/arch_genesis_v4_carbon/ARCH_GENESIS_SPEC.md:27–33` uses convex interpolation in an invariant ball. | **KILLED_VOCABULARY_ONLY** | A rank-one averaging matrix preserves total mass and the unit cube with zero determinant. Neither condition supplies an inverse. The quotient-flow identity that does transfer is 3e. |
| 4g · 8:3344–3387, image retraction needs compatibility. | `P/continuum/studies/schur-omitted-gauge-invariance/README.md:8–12`, omitted term $a(\hat\beta-\beta)=\gamma b$ and Schur complement. | **SHARP_OBSTRUCTION_OR_UPGRADE** | `boundary` takes diagonal 2, off-diagonal $-1$. Coordinate restriction leaves 2. Eliminating the coupled direction leaves $3/2$. The missing $1/2$ is exactly $b^2/a$. |

In 4b the simple finite-place profile has steps 1 up to the valuation and 0 thereafter. The target's **general** antitone bounded rational steps can have an infinite tail. The scalar transfer gives no universal finite stopping depth. In 4d the other conditions matter as well. Inward faces, nonnegative multipliers and terminal $V(T,x)\ge\phi(x)$ give $\int r+\phi\le V(0,x_0)\le J^*$ by integrating along every admissible trajectory. For the adverse example take unit time, $x_0=1/2,\phi=0,J^*=0$. The trajectory stays in the box.

### Pillar 5 · Verification and systems

| ID and step 1 | Step 2 | Step 3 | Step 4 |
|---|---|---|---|
| 5a · 8:3307–3387, if the coordinate projector commutes, its image is preserved. | `E/track-s102-drosophila-malecns-connectome/REPORT.md:80–82` eliminates five positive pivots to get $S=L_{BB}-L_{BI}L_{II}^{-1}L_{IB}$. | **SHARP_OBSTRUCTION_OR_UPGRADE** | `boundary` checks the nonzero commutator in 4g. For symmetric positive interior the correction vanishes iff $L_{IB}=0$, by squaring $L_{II}^{-1/2}L_{IB}$. In S102 the source reports a 13.5524% trace correction. |
| 5b · 8:2945–2977,3307–3329, apply the projector in the original representation. | `P/verge/docs/STABILITY.md:52–73,117–126` multiplies shifted target velocities by characters. Remove free translations only in the trivial sector, count conjugates together. | **EXACT_TRANSFER** | `boundary` checks the four-site cycle Laplacian and translation by two. The commuting involution splits eigenvalues as $0,4$ on plus and $2,2$ on minus. Removing the constant vector in the first sector is legitimate. Checking that sector alone misses two directions. |

For 5b the finite transfer is exact for a fixed periodic quotient. A finite set of Bloch phases supplies no positivity bound between them. To give a continuous boundary certificate one still needs a verified enclosure or an interpolation theorem on the whole phase region. Likewise 5a requires the interior inverse even if only boundary responses are requested.

### Pillar 6 · OptiFab and the Aletheia method

Let `R=E/publish/aletheia-corpus/expedition/plugins/aletheia-research/skills/aletheia-research/references`.

| ID and step 1 | Step 2 | Step 3 | Step 4 |
|---|---|---|---|
| 6a · 8:3330–3350, use the original induced ball. | `E/repos/aska-optifab/formal/SPEC.md:7–16,77`, squared Euclidean change at most squared headroom $r^2$, plus a separate cost check. | **SHARP_OBSTRUCTION_OR_UPGRADE** | `operating_domain` fixes budget sufficient, rescales to base $(8,7,6)$, limit 10, $r=2$, deltas in $[-5,5]^3\cap\mathbb Z^3$. Keeping two coordinates admits 143 of 1,331 with 13 over limit. Adding the omitted square admits 33, all safe. |
| 6b · 7:1548–1576,5618–5643, a right-side bound plus overlap pins down the target observable. | `R/RETRODICTIVE_RECURSIVE_WHY.md:44,64` asks for destructive controls and a precise terminal wall. | **KILLED_VOCABULARY_ONLY** | A research protocol has no analytic identity theorem. Its actionable restriction here is 4d and 6a, each with a refutation of a weaker certificate. |

**Reusable proof plan.** Specify the queried observable and its entire operating domain. Construct a cheap representation there. Prove it agrees with the original on enough inputs for an identified extension or domination principle. Carry norms and units through that comparison and test the omitted directions. For 6a, if $P$ is an orthogonal projector and $\rho\ge\|(I-P)\Delta\|^2$, the check $\|P\Delta\|^2+\rho\le r^2$ suffices by Pythagoras. The implication to each coordinate follows from $\|\Delta\|_\infty\le\|\Delta\|_2$. A source of certified residual bounds is essential. This is a way to reduce the proof obligation to an operating region, with no claim of stability elsewhere.

### Pillar 7 · historical operators

| ID and step 1 | Step 2 | Step 3 | Step 4 |
|---|---|---|---|
| 7a · 8:8764–8779, linear integral image modulo 2. | `P/bayt-al-hikma/heritage-exact-operators/REPORT.md:117–120`, $a^3-3ab^2-b^3$ for a Khayyam cubic. | **KILLED_VOCABULARY_ONLY** | `historical` evaluates 1 modulo 2 on all three nonzero residue pairs. This is a primitive-root exclusion, with no inverse sign matrix or common determinant line. |
| 7b · 5:13996–14062, one simultaneous choice across observations. | `E/repos/fractals/studies/expedition-mult-farkas-dsi/MULTIPLICATIVE_FARKAS_DSI_NOTE.md:14–22` gives all-pairs multiplicative interval feasibility. | **SHARP_OBSTRUCTION_OR_UPGRADE** | `coherence` takes scales $1,2,4$, exponent interval $[0,0]$ and value intervals $[1,1],[1,2],[2,2]$. Each adjacent pair intersects. The middle choice would have to be both 1 and 2. Local feasibility with separate witnesses is insufficient. |
| 7c · 5:1027–1036,1790–1801, determinant volume of a single basis change. | `P/incentre-lattices/studies/brocot-unimodular-lattices/README.md:2–9`, Stern–Brocot left and right integer shears. | **EXACT_TRANSFER** | `historical` checks all 256 length-eight words. Each generator has determinant one, so every word $M$ has $\det(M^t M)=1$ and every normalized local factor equals one. Only the unimodular restriction transfers. |

The golden recurrence in 3g gives $g_{24}=144$, while the Pell unit $1+\sqrt2$ belongs to the silver recurrence. The genuinely cyclic operations here are the translation in 3a and the character split in 5b. A quadratic eigenvalue of real size above one cannot be a root of unity. No cyclotomic weight separation in Paper 7 follows from these numerical recurrences.


## 7 · Adversarial seam audit

The numbering here follows the assignment. The family guide lists the strong elliptic paper before SAC IV (`../../raw_t0/lean_doc_387.md:5–12`). Thus a TeX citation to `VI` in Paper 7 can refer to our Paper 5. The reliable join is the title and theorem label.

### What survives a hostile reading

**5 · Existence of the comparison.** The composition 5:13996–14062 → 1790–1805 → 301–345 is clean if the arrow is in the advertised category. The determinant in a rational basis can change, but the *same* basis change acts at every place. The final product formula is the referenced synthetic Theorem 7.10, stronger than a calculation with rational numbers. Two distinct attacks matter here. Independent clearing denominators might grow with the pool. Also, a realization functor may miss a quotient of positive counting length. The proof addresses them separately by the integral chart argument and the dual digit lower bound (5:15162–15184,15253–15299). A rereview should trace the supports of the inverse entries through disjoint pools and verify the common denominator before invoking detection. A left inverse after realization would leave exactly the failure in 5:1813–1833. On the analytic side the moving omitted set must cancel from the discrepancy *before* applying the fixed-subchart lower bound (5:3760–3863). I found no contradiction in these implications. The specialized comparison and pivot estimates remain unverified inputs here.

**6 · Two potentially circular shortcuts.** First, a quotient of rank-balanced twists is not by itself an absolute formula for an arbitrary curve. The nonzero twist and branchwise rational unit remove a remaining calibration (6:13526–13573). Second, independence of the individual extensions alone cannot rule out a diagonal subspace. The full-group argument at 6:15304–15319 rules this out by rational Hom-vanishing. Only then is it safe to restrict to a common coefficient field. At 6:15320–15391 the lift must fix *every coefficient and multiplier*, including mixed periods and the first columns. A translation that moves a multiplier would not contradict a relation with that multiplier among its coefficients. The weight separation checks out with the stated range. The finite grid tests the diagonal trap. It does not test compatibility of the presentations, the strict two-adic comparison, or descent of relations along the orbit. In the 389A1 calculation, dropping oddness leaves 4 under the upper bound, and dropping the square condition leaves other odd integers. The arithmetic conclusion uses both.

**7 · Uniformity under selection is the highest priority for independent review.** The incidence lemma (7:2458–2514, `rg:diagram`) has three different strengths. Whole-side near-isomorphism gives an aggregate bound. For **any** selection $\mathcal A_y$ one needs a normalized image length $\mu_y(\min(1,\sum_{\mathcal A_y}f_e)+O(\epsilon_H))$. Finally there must be a common repeated near object mapping onto the far quotients with summed loss $O(n/(dH_{\rm near}))=O(n^{-3})$. The group varies with $X$ even though $\log\#G=O(n)$ (7:2082–2093). A constant that depends uncontrolledly on the group or selected subset would invalidate the last comparison.

Here is the precise pressure on the second estimate. For pooled weights $s_y=\sum f_e$, costs $M_y=\sum m_e$ and weighted median $\hat m_y$ of $m_e/f_e$, write
$$
 \Delta_y=\sum_e |m_e-f_e\hat m_y|,\qquad
 2\,\mathrm{cost}(\text{cheaper half by weight})=M_y-\Delta_y.
$$
Subtract the median on both halves. They have equal weight, with opposite signs of the centered ratios. The chosen set depends on all the marginals. Split the last edge for this identity only. For the erasure lower bound drop the fractional edge, using nonnegative marginal and individual weight $O(n/(X\sqrt d))$. With the **original** activation order, the lower estimate on the cheap half and the upper bound $\sum M_y\le2\sum m_y+O_h(\epsilon)$ imply
$\sum\Delta_y+\sum|M_y-2m_y|=O_h(\epsilon)$. Recentering uses $s_y|\hat m_y-m_y|\le\Delta_y+|M_y-2m_y|+|2-s_y|\,|m_y|$. This checks the algebra at 7:5127–5215. It would be circular to recompute marginals in cheap-first order.

Test `transport` checks 256 cost vectors at weights $1,2,3,4$, including 188 fractional splits, by an independent expansion into unit weights. It also checks 75 balanced fibers for $x-[P(W)m]\bmod25,\ P(W)=1+W+W^2,\ W\in\{-1/2,0,1/2\}$, and exhibits full rank two for the family $e_1,e_1,e_2,e_2$ but rank one on a selected pair. The full degree and fiber size tell us nothing about such a loss. Controls on common prefixes (7:4860–4953), smoothing differentiated costs with shared parameters (7:5407–5460) and averaging an entire period (7:5520–5539) must be uniform at each fixed clipping height. The paired example is a finite rank obstruction. It neither proves the comparison theorem nor finds a violation of it. A falsifying sequence would keep the strict surplus and observation hypotheses while forcing the maximum in `rg:unequal` to zero. No such sequence was found or ruled out independently.

**8 · Keep three distinct issues separate.** The growth change can annihilate classes. In Lemma 8.7 the slack comes from $\Delta$ inside $x$, and the fixed equation is evaluated at ordinary level. The identities are consistent when $b$ commutes and both paired factors have the same action. To recheck the full estimate one must bound $bx$ on every relevant disk with the original induced ball, including after the pivot. Independently, a real determinant norm cannot distinguish reciprocal unit phases. Independently again, parity components can be units without lifting to the integral group ring. The last is an image-of-lattice question even for perfectly known phases. The exact counterexamples in `gluing` test failures of inference, not failure of the conjectures. In particular they do not exhibit arithmetic Kato generators violating congruence. The smooth estimate of Paper 7 and the tail law of Paper 8 still leave the exceptional cutoffs in 8:10299–10321.

### FullSha and formal coverage

At `../../raw_t0/dec25_readmes/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026.md:5–9,11–23` the December 25 correction to Proposition 18.3, p. 479, restricts moderateness at $S$ to the **station list**. For the generator count $G\le e_{18}^{C}$, fixed $C$, it uses
$$
 \log G\le C\log e_{18}=O((\log d)^{18}),
$$
which fits **Mid** query length. Inputs per added operation are separately moderate at **High**. The theorem statement is unchanged. The address estimate is valid as stated given the scale. If $G=2^{j^{18}}$, indexing takes $j^{18}$ bits, while reading every item takes at least $G$ accesses. A proof needing to materialize the entire list at $S$ could not use this fix. The README alone cannot audit the query schedule, per-operation bound or fan-in over the whole proof. I treat finiteness as an external dependency, explicitly invoked at 7:155–161,5630–5643.

In `../../raw_t0/lean_387/` the eleven Comparator targets have explicit `sorry` at the following lines. These are statement files. Their placeholders neither check the results nor diagnose a gap in separately implemented proofs.

| Target file | Line | Target file | Line |
|---|---:|---|---:|
| `AbelianVarietyLFunctionNonvanishing.lean` | 188 | `ConjugateEigenformRanks.lean` | 35 |
| `EllipticCurveRiemannHypothesis.lean` | 19 | `EquivariantBSDRank.lean` | 190 |
| `FCStrongBSD.lean` | 224 | `KatoMainConjecture.lean` | 775 |
| `MonodromyIndependence.lean` | 314 | `NumberFieldBSD.lean` | 632 |
| `PrescribedSha.lean` | 165 | `SatoTate.lean` | 288 |
| `StrongBSD.lean` | 175 | | |

The implementation excerpt `BirchSwinnertonDyer.lean:15–29` obtains arithmetic data and a leading germ from `strong` and `exists_with_leading`, then transports order and derivative by `eq_near_one`. `MinimalEquation.lean:7–11,72–100` imports the interpolation finish and uses `P6.Interpolation.bsd`, quantifying over every allowed minimal equation and basis. See also `Comparator.lean:26–35` and `WeakBSD.lean:84–92`. `MonodromyIndependence.lean:297–314` concerns compatible systems across primes. It cannot serve as a formal certificate for 6:15013–15034. The guide `../../raw_t0/lean_doc_387.md:16–24,28–40` describes the rank Comparator and distinguishes period-characterized zeta classes from comparison with the original Kato classes outside Lean. This audit inspected the files and did not build or independently type-check the imported library.


## 8 · Three ranked unlocks

I rank these by how directly an exact witness can decide the engineering question. The five steps follow composition, invariant, crossover, reverse use and a second falsifiable experiment (`R/QUICK_REFERENCE.md:45–47`). They include the threshold, dual, mode, exception and opposite-control probes in `R/NEIGHBOR_EXCAVATION_PROTOCOL.md:17–27`. The second experiments are **proposals**. Neither hardware nor external repos were changed.

### 1 · Select the SRAM layout from the exact width: Moissanite-Labs/kernels #63

* **U-1.** Compose the cyclic row translation with the capacity test from 2a–b. Enumerate $d$ immediately below, at and above both $h-t$ and the balanced threshold with the gcd recomputed.
* **U-2.** Use the dual counts of occupied fields per bank and multiplicity per field. For every eligible tile the excess indicator is $\mathbf1_{d+t<h\le qd+g}$.
* **U-3.** The first miss in the $B=32,h=16,p>32$ sweep occurs at $p=35$. There the observable cost is 4 against a balanced optimum of 3. At 41 the excess disappears because 3 is impossible even for the unrestricted balanced problem.
* **U-4.** Reverse the test to select only excess cases for a row-preserving alternative. For each row and block choose one of $h$ cyclic translations. Encode a binary choice per shift, exact predicted bank-field counts, cap $h$, and at most $k$ positive cells per bank. Distinguish failure of this restricted family from failure of the minimax theorem.
* **U-5 · Kill gate.** Start with $(32,35,16)$. Reject any witness failing one of the 1,120 address checks, row bijectivity, $H\le16$ or $W\le3$. A checked infeasibility certificate for these binary constraints kills the proposed cyclic remedy for this tile. If it passes, repeat on the other 55 misses with the 122 achieved pairs as controls. No speedup claim without a separate hardware study.

### 2 · Integral Walsh recovery before rounding: Foundation-0/silic0n #19–20

* **U-1.** Compose the two-sheet image criterion from 3c with each butterfly. Test both the raw integer transform and the explicitly scaled $H_{256}/16$ convention.
* **U-2.** The dual divisibility test $H_N y\in N\mathbb Z^N$ is independent of the order of recursive tests when basis permutations are carried through. For normalized outputs $y=H_Nx/\sqrt N$, require $H_N y\in\sqrt N\,\mathbb Z^N$ when $\sqrt N$ is integral.
* **U-3.** The one-level parity test first misses at four channels. At 256 a single flipped sign fails even the DC test. The balanced quadratic sign example passes the normalized test and fails the raw test.
* **U-4.** Work backwards from each binary16 bin to its permitted integer coordinates, keeping tie inclusions. Propagate the integral image constraints to exclude impossible spectra. A recovery claim needs exactly one preimage inside the declared input shell.
* **U-5 · Kill gate.** For $N=4,8$ compare the unrounded filter with direct inversion on every $y\in\{-2,-1,0,1,2\}^N$. Any false accept or reject kills the filter. For the rounded 256-channel control at squared norm 2,105,353, a unique answer under ties-to-even is already falsified by 2d. A sound decoder must retain both witnesses there and separate their observed vectors under ties-away. This does not claim the same obstruction on int8 inputs.

### 3 · A verified residual bound for reduced operating models: Foundation-0/definition #37 and Foundation-0/verge

* **U-1.** Combine a commuting sector restriction with the full-domain inequalities and the OptiFab headroom test. Request the original norm, the projector and a certified bound for its complement.
* **U-2.** Compare the energy decomposition with its dual coordinate bound. For a unit coordinate vector $e_j$, $\langle e_j,\Delta\rangle\le \langle Pe_j,P\Delta\rangle+\|(I-P)e_j\|\sqrt{\rho}$. Check signs before squaring. This may retain safe proposals discarded by the uniform ball test.
* **U-3.** In the six-zone mean model the missing factor is $\sqrt{5/6}$. With mean $a\le L$, a sufficient and sharp worst-case test is $5\rho\le6(L-a)^2$, where $\rho$ bounds the sum of squared deviations. Equality is attained by a multiple of $e_1-\mathbf1/6$. For 4a the deviations are $65/3,-13/3,\ldots,-13/3$, attaining equality at $L=116$.
* **U-4.** Use the worst omitted direction as a destructive control in each cell. For coupled linear boundary elimination use the Schur correction from 5a. A projector cannot silently replace elimination. For nonlinear dynamics carry the residual enclosure through the full certified region.
* **U-5 · Kill gate.** Enumerate all $5^6=15,625$ vectors with entries in $\{90,94,95,96,116\}$, limit 95, with exact $\rho$ and with a rounded-up bound. Reject the proposal on a single over-limit acceptance. Require admission of the constant-95 vector and rejection of 4a. Then test the same contract on the corresponding cell with a certified residual enclosure. A sample mean alone or endpoint-only validation of a nonlinear spatial remainder fails the gate.

## 9 · Reproduction and scope of the receipt

There are **34** transfer decisions across all seven pillars. Ten preserve an exact restricted operator, twelve exhibit an obstruction or upgrade, and twelve are killed. The non-killed rows all name executable functions. Tests reuse published **data** such as the P17 seed rows and the LUT4 table. They import no target code, use one process and require only the Python standard library. The receipt records the separate interposition attempts, the source index, pinned PR files, exact case results, counts, execution times in UTC and stdout digests. All three invocations returned zero with empty stderr and identical stdout, **19 experiments and 27,634 checks per run**. The verifier has no assertion statements or floating-point literals. No GPU was used and no upstream Lean build was run.

Run from the parent of `deliverable/`.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -I -B deliverable/verify_convergences_5_8.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B deliverable/verify_convergences_5_8.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error deliverable/verify_convergences_5_8.py
(cd deliverable && sha256sum -c SHA256SUMS)
```

The manifest covers the four payloads. As usual it excludes itself. The executable is a deterministic check of finite reductions, limiting-case failures and particular transfers. Uniform asymptotics, descent theorems, orbit comparison, proof-assistant dependencies and performance claims lie outside its scope.

