# Papers 1–4 of Family 387

**Local source audit, four operator reductions and an independent finite verification suite**  
December 25, 2026 edition · analysis dated December 27, 2026

## Main finding

The three unary differences in Paper 2 leave one number free on a triangle. **A different operation fixes it on a class of examples.** Two incident edges can force a guard on the third pair of vertices. If that guard has no local contact with the actual third edge, the three-cut complex is acyclic. Inclusion–exclusion then gives $\chi=-2$ at zero widths for the unit-mass example below, while the positive-root determinant is strictly positive. A rescaled example has **$\chi-\det M=-2$ exactly**. This is a deduction here from the paper's frame rules. The general triangle constant remains unevaluated. The sign, scale and use of the extra rules matter.

Other distinctions that affect replication are that the interpolation data may be infinite, equal lengths need not give equal groups or invertible transition maps, and the central limit is a statement in planar density. A numerical volume example below uses rational test data. The test of zero rational Hom uses the actual curves in the source.

### Evidence key

Use one-based lines from `raw_t0/dec25_tex/`, relative to the family directory two levels above this report. P labels index this assignment. TeX labels in backticks identify statements and equations independently of the PDF pagination.

|Key|Exact file|Lines|
|---|---|---:|
|P1|`Artin-holomorphy-and-positive-interpolation-December-25-2026.tex`|2,840|
|P2|`Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026.tex`|37,905|
|P3|`Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026.tex`|45,983|
|P4|`Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026.tex`|54,150|

I indexed the four complete files and read the statements and load-bearing proof passages directly. The receipt pins the bytes, section spans and selected statement ranges. The appendix includes verbatim source blocks. “Paper” means a result as stated, conditional on that manuscript's argument and cited inputs. “Deduction” means an argument below. “Witness” means independently executable algebra. The checks do not reconstruct the large analytic or categorical proofs. The 2036 perspective is a counterfactual used to identify assumptions.

The six rows in each peel are successive candidates for stopping. T1 demands the precise operation, T2 challenges its threshold, T3 exposes a choice, and T4 tests a converse or missing premise. Early rows may point to a later decisive test. A condition sufficient in a proof need not be logically necessary. In particular, enlarging a feasible output set cannot destroy an existing solution.

## P1 · From signed samples to positive representatives

### A. What the paper actually claims

* **§1 `main`, 136–162.** For every number field $F$ and every continuous finite-dimensional complex representation $V$ of $G_F$ with finite image, set $a=\dim V^{G_F}$. With arithmetic Frobenius, ramified factors and induction normalization, $[s(s-1)]^a\Lambda_F(s,V)$ is entire, nonzero at 0 and 1 and has zeros only on $\Re s=1/2$. If $a=0$ both the uncompleted and completed functions are entire. The authors disclaim priority.
* **§1 `halfline`, 122, 204–239.** Fix finite Galois $K/\mathbb Q$ with group $G$, a closed half-line $I$ and $B>0$. For every real compactly supported smooth $h$ there exists **one** nonnegative smooth $P$ supported in $I\times G$, with every $\partial_x^jP=O_j(e^{-B|x|})$. For every unitary irreducible $\rho$, every completed zero $s_\gamma$ of order $m$ and every $0\le l<m$, $F_\rho^{(l)}(s_\gamma;P)=F_\rho^{(l)}(s_\gamma;h)$. Here $F_\rho(s;h)=\int e^{(s-1/2)x}h(x,g)\rho(g)^{-1}dx\,dg$ and $dg$ is probability measure. Each jet is finite. The collection of nodes generally is not.
* **§6 `padding`, `artinjets`, 1775–1907.** The stronger labelwise statement is in B below. For the union of zero ordinates take the **maximum**, not sum, of the orders at a shared node. At zero a common scalar change projects onto the invariant part, zero in nontrivial types. The trivial type has no central zero. Thus all requested matrix jets agree. In `mass` 2336–2379 one may prescribe either positive $m_-$ on a right half-line or positive $m_+$ on a left half-line. This does not prescribe both.
* **Separate proof of `main`.** The interval estimate `arithbound` 706–735 has cost $-C(1+\sum t_i b_i^2)$ uniform in list length and labeling, with gaps at least 3, $b_i=m_i e^{-t_i/2}$, $t_i^3\le m_i\le2e^{t_i/2}$ with $m_i$ a power of two, and small endpoint enlargements. In §4, 1364–1459, a linear correction makes each label nonnegative and bounds it by $|G|$ times the mean. The mean selects the trivial character. Laplace continuation and the absence of a real strip zero there eliminate off-line residues, then reflection applies. In §5, 1506–1590, almost periodic returns with $\int_1^\infty dt/W(t)=\infty$ allow amplitude to diverge with quadratic error only linear in accumulated amplitude when $b\asymp1/W$. Dividing by amplitude squared proves cone positivity. At 1591–1641 the nonnegative selector $k+\Re(e^{-ivt}\chi_\tau(g))$, $k=\dim\tau$, leaves
  $$q(Y)=\frac{n_{\tau,v}|M_I(1-s_v)|^2}{4d^2k}\big(1+\mathbf1_{(\tau,v)=(\bar\tau,-v)}\big).$$
  The multiplier is strictly positive. Induction at 1652–1669 completes the passage to $F$. The interpolation application takes this location and sign result as input.

**Selected construction.** §6 `lem:tail` 2147–2277. The crucial feature is the simultaneous estimate with loss on the retained function and a gain on the discarded one. A positive majorant on the entire line alone would not impose the support.

### B. Bare operator

Take an oriented Euclidean line with origin, a finite nonempty label set $J$, symmetric discrete $\Gamma\subset\mathbb R$ with positive integral $m_\gamma=m_{-\gamma}$ and
$\sum_{\gamma\in[u,u+1]}m_\gamma\le D\log(2+|u|)$ for every $u$. Fix $0<a<B$. A closed $E$ must contain for each $L\ge1$ an interval of length $L$ centered within $CL$ of $T$, $C\ge1$. Write $\|f\|_{a,j}=\max_{l\le j}\sup_{x,h}e^{a|x|}|\partial^l f(x,h)|$. Define
$$J_{\gamma,l} f=\int x^l e^{i\gamma x} f(x,\cdot)\,dx,\quad 0\le l<m_\gamma.$$
Project the zero-node outputs to $\mathbb R^J/\mathbb R\mathbf1$ and leave all other outputs unchanged. Denote this combined map by $J_*$. For every real smooth $f$ finite in all input norms construct $P\ge0$ supported in $E\times J$ such that
$$J_*P=J_*f,\qquad \|P(T+\cdot)\|_{B,j}\le C_j e^{a|T|}\|f\|_{a,j+k}.$$
The same $k$ works for every $j$, depending only on $a,B,C,D$. The $C_j$ may also depend on $j$ and a lower bound $\delta>0$ on nonzero absolute frequencies. This is a cone lifting problem. It neither assumes arbitrary independently assigned sequences are attainable nor specifies a linear positive inverse. A linear map on signed inputs with only nonnegative outputs must vanish.

1. At 1943–1996, set $X=\sum_{\gamma>0,l\le m_\gamma}\epsilon_{\gamma l}\pi/(2\gamma)$, with $l$ starting at one and independent fair signs. The variance sum is finite. The moment estimate uses $\log\cosh v\le\min(|v|,v^2/2)$. Smoothing its law by $\exp(-b\sqrt{1+x^2})$ and scaling yields $q_b\ge e^{-b|x|}$. Each factor $\cosh(\pi z/(2\gamma))^{m_\gamma}$ kills exactly the required order or more in the product.
2. At 1998–2129 pair the factors of $U(z)=\prod_\gamma((z-i\gamma)/(z-i\gamma+4(b+1)))^{m_\gamma}$. On cluster rectangles $\mathcal C_n$ with vertical sides $\Re z=\pm a/2$, $\lvert 1/U\rvert\ll r_n^M$, $r_n=2+|n|$. Apply the contour operator at 2084–2090 with kernel $(U(w)-U(z))e^{(w-z)^2}/((w-z)U(w))$ to $e^{-wu_n}\widehat f(w)$. Undo the translation after inversion. This gives the desired cluster, zero jets elsewhere and an envelope $e^{a|u_n|}r_n^{M+j}M_n e^{-b|x-u_n|}$, with $M_n$ the contour bound for the input transform. Take the real part and add one label-independent multiple of $q_b(x-u_n)$ large enough for every label (2123).
3. At 2161–2182 and 2226–2312 use $b=B+4+8aC$, $L_n=A+(M+5)\log r_n$ and cutoffs equal to one on the middle halves. For $T=0$ the tail exponent is $[2aC-(b-a)/4]L_n\le-L_n$. Thus, writing $f_0=f$, the retained $P_l$ and residual $f_l$ satisfy
   $$J_*(P_l+f_l-f_{l-1})=0,\quad \|f_l\|_{a,j}\lesssim_j e^{H/\delta-A}\|f_{l-1}\|_{a,(j-1)_+}.$$
   Choose $A=A_0+H/\delta$ to contract the zeroth norm by at most $1/2$. Sum and induct on $j$. The loss $k=\lceil M+2+(a+B)C(M+5)\rceil$ occurs only on retained terms. Jet evaluations are continuous with bound $2l!/a^{l+1}$ times the zeroth norm. Hence $P=\sum_lP_l$ works. Translation back multiplies transform differences by $e^{zT}$ (2134–2141).

**Failure boundary.** Lack of local finiteness can force equality of analytic transforms by accumulation at a finite point, impossible for a nonzero negative bump. The specific logarithmic density is sufficient here. The proof does not show that every faster density fails. Reflection closure lets the real part keep the data. A nonsymmetric finite set can be symmetrized. For non-real prescribed inputs, the reality relation between opposite samples can fail, for instance $i$ times a real even bump. An infinite label family without a uniform bound need not admit a common finite offset, as masses $-n$ show. Lack of room need not always fail but one short support can already be impossible. Loss of input integrability can make the map undefined. Removing a constraint **on the output** preserves every previously feasible $P$.

**Bridge back.** For a seam $a$ put $f=e^{x/2}a$. Lift $-f$ and $f$ on the same side to $P,P'$. Then $p=e^{-x/2}P$ is effective, $a+p$ is null and $p\le e^{-x/2}(P+P')$ with null right side. On a disjoint side obtain $q$. The curve identity $H^0(D)=H^0(D+p)\cap H^0(D+q)$ is `eq:intersection` P1:170–178. The synthetic recovery needs common ambient sections, separated corrections and sufficiently large poles in the construction (181–200, P2:5653–5664,6075–6107,7766–7781). At arbitrary twists one uses the finite Čech comparison P2:5845–5857. The downstream balanced thickness requires decay $>1/2$ for the two mass integrals in general. This is distinct from P1's arbitrary $B>0$.

### 2036 inversion and six-layer sieve

From the hypothetical later viewpoint the discarded assumption was that moving a signed signal to one side and making it positive requires corrupting its observed modes. The residual restriction is quantitative control as the first observed mode approaches zero and as permissible supports thin out.

|Layer and why|T1 · equation|T2 · threshold|T3 · choice|T4 · falsifier or boundary|
|---|---|---|---|---|
|0. Why preserve the samples?|$J_*P=J_*f$|$l<m$ means divisibility by $(z-i\gamma)^m$|Real inputs tie conjugate nodes|A simple zero of $1+e^z$ at $i\pi$ fails the first derivative test|
|1. Why can one add mass?|$J_{\gamma,l}q_b=0$ for $\gamma\ne0$|One fair sign per zero order suffices|Uniform offsets lie in the trivial label line|At DC a target of mass $-1$ is impossible|
|2. Why clusters?|$\lvert 1/U\rvert\ll r_n^M$ on boundaries|No minimum pairwise gap away from zero|Contours enclose whole clusters|Separate linear Lagrange weights at $1,1+\epsilon$ contain $1/\epsilon$|
|3. Why longer windows?|$e^{-L_n}r_n^M=e^{-A}r_n^{-5}$|Any summable remainder with the derivative gain works|Room controls the translation cost|On $[0,1/4]$, $\Re J_{\pi,0}P\ge0$|
|4. Why iteration closes?|$\sum_{l=1}^N J_*P_l=J_*(f-f_N)$|Any zeroth contraction $<1$ works|Same seminorm scale each time|Identity residual gives no convergence, and unsummable separated bumps give no absolute transform|
|5. Why the obstruction is sharp?|The one-sided phase cone has a separating functional until phase $\pi$|For one conjugate pair the least exponential cost has rate $B\pi$ in the example below|The endpoint and orientation are fixed|Negative real sample forces a tail reaching phase $\pi-o(1)$, a translate attains the rate|

**Deduction for the last row.** Let $\phi$ be an even nonnegative smooth bump of integral one supported in $[-1/8,1/8]$, for example normalized $\exp[-1/(1-64x^2)]$ on the interior, zero elsewhere. For $f=-\phi$, one pair $\pm i\delta$ of simple nodes and $E=[0,\infty)$, write $J_{\delta,0}P=-c_\delta$, $c_\delta\to1$. For $0<\epsilon<\pi/2$ the integral of $\sin(\delta x+\epsilon)P$ equals $-c_\delta\sin\epsilon$. Thus
$$\|P\|_{B,0}\ge B c_\delta\sin\epsilon\,e^{B(\pi-\epsilon)/\delta}.$$
The translate $\phi(x-\pi/\delta)$ has the desired samples and norm at most $e^{B\pi/\delta}\|\phi\|_{B,0}$ for small $\delta$. First let $\delta\downarrow0$, then $\epsilon\downarrow0$. This proves $\lim\delta\log\inf_P\|P\|_{B,0}=B\pi$ **for this problem**. P1:2314–2334 gives worst-case order $\log C_0=\Theta(1/\delta)$ and leaves the general exponent open.

**Witness `interpolation`.** At $\pm i\pi$ take $P=\sum_{k=1}^4\binom4k\phi(x-k)$. Then $\widehat P-\widehat f=(1+e^z)^4\widehat\phi$. The multiplier derivatives are $(0,0,0,0,24)$. The support lies in $[7/8,33/8]$ and any finite decay rate works. The rational bound $\cos(\pi x)\ge1-(22|x|/7)^2/2$ separates this target from positive outputs on $[0,1/4]$. The locally finite smooth sum $\sum_{k\ge1}\phi(x-2k)$ drops input decay and has divergent moments at $i\pi$. For the infinite zeta data even arbitrary compact output support fails for this negative bump by the exponential-type zero count versus $\gg r\log r$ (P1:1909–1924).

## P2 · Which information survives deletion?

### A. The stated system and formula

**§2 `main:sections` 944–975 and `main:rr` 819–871.** There exists one rational linear abelian symmetric monoidal category, tensor exact separately, with faithful additive finite nonnegative multiplicative real length and gap-complete subobject lattices. Inclusions exist simultaneously for all pole increases at all levels. The one-axis object has length $w(B)_+$, meets agree with pointwise minima, and drops on disjoint cells impose total rank $\min(w(B)_+,u)$ for total mass $u$. On two axes effective seam conditions commute with restriction. For null effective seams the remaining length is $(w_1)_+(w_2)_+$. The same objects have the joint jet filtrations, two-axis laws and entropy inequality of `cr:joint` 35428 ff.

For every finite nonempty set of $n$ axes and every divisor there are functorial complexes in the ind-category, naturally modeled on **each finite diagram** by finite complexes in the section category. Degrees are $0,\ldots,n$, lengths finite. Rectangles give tensor products in degree zero. On two axes subtracting a compact effective seam gives the joint kernel in degree zero. The existence and degree assertions include cycles.

At 639–656 the levels for cells are totally imaginary finite Galois $F/\mathbb Q$. A pole is a finite real combination of place and bounded half-open time-cell indicators with masses $[F_v:\mathbb Q_{v|\mathbb Q}]/[F:\mathbb Q]$ and duration divided by $[F:\mathbb Q]$, compared after refinement. For each ordered pair $i<j$, signed real $p(t,g)$ must have $e^{t/2}p$ smooth of some decay $a>1/2$ with all derivatives. At 670–699, 736–766, 785–791,
$$\mu p=\int p,\quad \nu p=\int e^t p,\quad w_i=w(B_i)+\sum_{j>i}\mu p_{ij}+\sum_{j<i}\nu p_{ji},$$
$$E(p)=\tfrac12\sum_{\pi,\gamma}\left\|\int e^{(1/2+i\gamma)t}p(t,g)\pi(g)^{-1}\,dt\,dg\right\|_{\rm HS}^2.$$
Use probability on labels, completed zeros with orders, and no extra dimension factor. Nonzero energy defines the edges. A null seam can still change both widths. The symmetric matrix has diagonal $w_i$ and off-diagonal $\sqrt{E_{ij}}$. On forests $\chi=\sum_j(-1)^j\ell H^j=\det M$. In the general frame the right side is multiplied by $\lambda$, the length on a unit rectangle (8090–8110,9207–9224). The constructed system has $\lambda=1$ (35904–35926).

For two axes and every signed seam the only possible degree is 0 for both widths sufficiently large, 2 for both sufficiently negative, and 1 for $w_1w_2\le0$, with length $|w_1w_2-E|$ in these regimes. For fixed level a sufficient positive threshold is $\min w_i\ge C\|e^{t/2}p\|_{1/4,k}$ (8194–8207). Width signs alone do not suffice. In the scalar case with seam $-p$ this gives `intro:zeta` 478–494. At 8894–8903, given a zero of order $m$, an effective half-line test isolates its conjugation orbit with energy $m$. At 8984–9004 one may instead choose a single small support test in advance, cycle the labels and translate through $2\pi(n+\sqrt2 n^2)$. The **infinite** sequence of degree-one lengths divided by positive $\lambda$ at a zero adjusted width recovers all zero divisors at that level.

**Selected construction.** §13, 8550–8555, 8674–8689, 8769–8814, determination of the star coefficient by separated packet splitting. Deletion would work with many fictitious edge weights. This is where the specific squared Fourier norm becomes forced.

### B. Bare operator

Start with essentially small abelian categories carrying finite additive lengths zero only at zero, a countably incomplete ultrafilter and families of uniformly bounded length. Quotient by the Serre subcategory with ultralimit length zero. At 1586–1659, the exact functor $Q$ gives
$$\ell(QX)=\lim_{\mathcal U}\ell_i(X_i),\qquad
d(U,V)=\ell(U+V)-\ell(U\cap V)=\ell(U/(U\cap V))+\ell(V/(U\cap V)).$$
Subobjects lift to families. For a Cauchy sequence take decreasing large sets with empty intersection controlling the first $k$ representatives within $1/k$, and on successive differences take representative $k$. This proves completeness. A separately exact tensor with multiplicative length and unit length one descends because negligible objects form a tensor ideal. Scaling degree one by $s$ requires degree $k$ scale $s^k$. Without quotienting, a sequence of lines of normalized size $1/N$ has zero limiting distance to zero but remains nonzero. Without additivity, squared dimension gives $4\ne1+1$ on two lines. Uniform $1/N$ scaling even in degree two makes the normalized tensor of two full $N$-spaces length $N$, not one. Faithfulness is essential for detecting vanishing from length, though the numerical star identity tolerates nonfaithfulness (8118–8125).

Now give a finite vertex set one real weight per vertex, edge vectors $\alpha_{ij}$ in Hilbert spaces, and $E_{ij}=\|\alpha_{ij}\|^2/2$. The associated symmetric form on the orthogonal sum of vertex lines is intrinsic given their unit rays. Define the alternating size $X$ of a bounded complex by the alternating sum of sizes of its cycles modulo boundaries. It equals the alternating sum of term sizes by two short exact sequences per degree. The extra input is a diagram with cuts, cones and the frame rules (5653–5664,5690–5712,5744–5816). Length axioms alone imply no graph formula.

* The star polynomial first has an unknown penalty $c(p)$ per arm (8417–8477). For separated positive compact increments $r,s$, propagation and the polarized contact formula give $\Delta_r\Delta_s\Psi\ge0$ where $\Psi=c-E$ (8478–8555). Every representative $f$ of the packet satisfies $|\Psi|\le C\|f\|_{\eta,k}^2$ at fixed level, $0<\eta<1/2$. Pad the increments into a rectangle of changes with corners represented by tails. The corner errors tend to zero. All six mixed increments are nonnegative, so the selected one vanishes (8769–8783).
* Split the opposite packet into $m$ equal mutually distant pieces. With $Y_L=p+\sum_i U_{i,L}$ the vanishing mixed differences imply $\Psi(p)=\sum_i\Psi(Y_L-U_{i,L})-(m-1)\Psi(Y_L)$. First let the cutoff $L\to\infty$ at fixed $m$, obtaining $|\Psi(p)|\le C\|e^{t/2}p\|_{\eta,k}^2/m$. Then let $m\to\infty$. The uniform constant and superlinear exponent are decisive. An additive linear functional survives a merely linear bound.
* For a leaf $i$ adjacent to $j$, increasing its width by $t$ gives a slot of normalization $t\lambda$. At zero width the paired deletion shifts degree by one with normalization $\lambda E_{ij}$, established by turning off the remaining active edges and using the star formula (9375–9415). The two identities give
  $$X=\lambda[w_i\,\mathfrak m(G-i)-E_{ij}\mathfrak m(G-i-j)],\qquad
  \mathfrak m(G)=\sum_{S\ {\rm matching}}\prod_{e\in S}(-E_e)\prod_{i\notin V(S)}w_i.$$
  Start at $\mathfrak m(\emptyset)=1$. Isolated vertices multiply by $w_i$. The determinant agrees since its only surviving permutations are fixed points and transpositions. This holds with either sign per edge on a forest by vertex sign changes. For zero leaf width it also works if forced pair deletions eventually leave a forest (9488–9508).

**Inverse operation.** For a wide positive-length forest, $M+tI$ is nonsingular for $t\ge0$ by monotonicity of the wide sections. Thus $M>0$. With $N=M^{-1}$ and lengths $L,L_i,L_{ij}$ from independent unit pins, $N_{ii}=L_i/L-1$, $N_{ij}^2=(L_iL_j-LL_{ij})/L^2$. Bipartition signs make $M$ a positive definite matrix with nonpositive off-diagonals, whose inverse is entrywise nonnegative by a convergent geometric series. Hence $|N|^{-1}$ recovers the signed form and the energies (9417–9447). Witness `forest_sweep` obtains $(43,59,58,54,79,74,72)$ on weights $(3,4,5)$ and edge roots $(1,2)$. A singular zero-width singleton already prevents inversion.

### The triangle at three different levels of information

**1. What unary data determine.** Write $a,b,c$ for the edge roots on $12,13,23$. With $\lambda=1$,
$$\mathfrak m=xyz-a^2z-b^2y-c^2x,\quad \det M=\mathfrak m+2abc,\quad
\chi-\det M=C(p_{12},p_{13},p_{23})-2abc.$$
P2:9459–9486 gives the mixed difference on deleting a feedback vertex set and explicitly leaves $C$ open. Each single deletion of a triangle gives a forest, so all unary differences of $\chi-\mathfrak m$ vanish. On eight binary corners their incidence matrix has rank seven. At unit edge roots and zero widths, $0$ and $2$ are the matching sum and determinant. Equating the former with $\chi$ would beg the question.

**2. Two different triangles in the text.** §§24–25 deal with a two-axis region $R_{v,b}(p)$. Under bounded rank and stability under duplication (16447–16472), `edges:rule` gives $\lim_b |R_{v,b}(p)\cap(T_v\otimes X_b)|=\nu(p)r(X)$ for $v>\nu(p)$ and `edges:subadd` gives $r(X\cap(Y+Z))\le r(X\cap Y)+r(X\cap Z)$ (16473–16524). Three distinct lines in a plane violate this last inequality without stability. For a compact nonnegative bounded-variation profile per color, `edges:affine` gives $-\deg K_b(p)=(b-\mu(p))\nu(p)+E(p)$ for $b>\mu(p)$, $x(p;d)=\mu(p)$ for $d>\nu(p)$ (16814–16823). Neither computes a three-edge slot. The relevant **three-axis** triangle rule is §11 Rule 4, 5806–5815, established in the construction at 7930 ff.

**3. Deduction using the three-axis rule.** Here is an explicit class for which the missing mixed difference can be calculated. Write $A,B,C$ for compact effective edges on $12,13,23$ and $R$ for the frame. Write $D=D_0+A+B+C$ with unary $D_0$. Use the edge and slot definitions 5630–5638,5690–5712. At any twist the slot has alternating size
$$s=\chi(K_{A,B,C}R(D))=\sum_{S\subseteq\{A,B,C\}}(-1)^{3-|S|}\chi(D_0+\sum_{e\in S} e).$$
All seven proper corners are forests. In the third difference of $\mathfrak m$, the terms $-E_{ij}w_k$ involve at most two different edges per monomial. Only the two assignments using each edge once in the width product survive. Consequently, **for arbitrary such positive edges**
$$\boxed{\chi(D)-\det M_D=s-\mu A\,\mu C\,\nu B-\mu B\,\nu A\,\nu C-2\sqrt{E_A E_B E_C}.}$$
The boxed formula reduces the unknown to one slot. It gives an evaluation as soon as this slot is known. Unary variation cannot compute it.

**An acyclicity criterion.** Suppose an edge $T$ on $23$ guards $A,B$ and the zero pin guards $T,C$. By 5774–5781 the identity on $H^*K_{T,C}$ vanishes for every twist. Thus increasing by $T$ on $K_C$ is a quasi-isomorphism. Apply $K_A,K_B$, using finite totalization and permutation of slots (5706–5711,5853–5857). The $T$ increase on $K_{A,B,C}$ is an isomorphism on every group. On the other hand it is zero on $H^*K_{A,B}$ at all twists. In the long exact sequence forming the cone of the $C$ increase, each group of the triple slot is an extension of a kernel by a cokernel. One $T$ increase kills both subquotients, hence two successive increases kill the group. A composite which is simultaneously zero and an isomorphism forces the group to vanish. This argument avoids inferring that one zero action on the endpoints kills an extension. Independently, regularity for the two-edge forest (6433–6441) and `int:incidence` 6130–6159 give the stronger derived vanishing after $K_C$ directly. Thus $s=0$.

**Concrete admissible supports.** Take $F=\mathbb Q(i,\sqrt2)$, label group $V_4$ written by XOR, conjugation $1$ flipping $i$, element $2$ flipping only $\sqrt2$. Take $r=1/64$. Let $u(t)$ be the even bump $\exp(-1/(1-(t/r)^2))$ inside $(-r,r)$ and zero outside. Form each edge by multiplying the following profiles by $e^{-t/2}$ and normalizing its $\mu$ mass to one using label probability $1/4$.

|Edge|Profile before weighting|Label|
|---|---|---|
|$A,B$|$u(t)$|0|
|$C_0$|$u(t-8r)+u(t+8r)$|2|

Evenness gives $\nu=\mu=1$ on each edge. Take $C=q C_0$ with $q>0$. For both $A,B$ active, $t_{23}=t_{13}-t_{12}\in[-2r,2r]$ and $g_{23}=0$. Choose smooth $T$ on label 0 equal to $4\|A\|_\infty$ there with support in $[-3r,3r]$, nonnegative. In common units the required sum divided by $e^{t_2}$ is at most $2e^r\|A\|_\infty<4\|A\|_\infty$. Thus Rule 4 applies.

For $T,C$ the absolute time gaps lie in $[4r,12r]\subset(0,1/2)$, strictly below $\log 2$ by integrating $1/x$ on $[1,2]$. No pair lies in the same finite-place orbit, even above 2, since $h\log p$ is either zero or has absolute value at least $\log2$ (2508–2537). At infinity the two labels of a chart are a coset of $\{0,1\}$, which never contains both 0 and 2 (2424–2436,2498–2506). There are no pins in these prescriptions. The empty cost is zero (2491–2496). The edges are disjoint, so Rule 3 at 5797–5802 makes zero a guard. The proof applies to the actual frame at 35904–35923.

**Nondegeneracy check.** If one edge were null the full graph would be a forest and the alternating sum of all eight values would be $2q$, contradicting $s=0$. Independently, on the same pair place the profiles of $A,C_0$. The identical separation argument makes the local contact integrals vanish (2444–2469,8510–8547), so $E(A+C_0)-E(A)-E(C_0)=2$. Cauchy–Schwarz gives $\sqrt{E_A E_{C_0}}\ge1$. Both checks rule out a disguised path. In the first check every proper corner already has the forest formula, so adding the putative forest value at the last corner alone would produce the contradiction.

Put $e=\sqrt{E_A}=\sqrt{E_B}$ and $f=\sqrt{E_{C_0}}$. Choose poles of widths $(-2,-1-q,-1-q)$, possible by taking real multiples of a unit pole. Then all adjusted widths vanish and
$$\chi=-2q,\qquad \det M=2qe^2 f,\qquad \chi-\det M=-2q(1+e^2 f).$$
For $q=1$ the **Euler value** is $-2$. For $q=(1+e^2f)^{-1}$ the **gap** is $-2$. This second input is defined spectrally, with no numerical approximation to any zero. To match the equal-energy example in P2:9481–9486 one may instead divide $A,B,C_0$ by $e,e,f$ respectively and readjust the poles. Then all three energies are one, $\det M=2$ and the gap is $-2-2/(e^2 f)$. This does not assign a universal value to every equal-energy triangle.

`separated_triangle` certifies the support inequalities, chart exclusion, the two-step filtration algebra and the seven proper corners over $\mathbb Z[e,f,q]$. It computes the determinant independently by permutations. Applying the frame rules is a mathematical inference above. An active opposite-color pair in a common chart or finite orbit requires a new cost check and invalidates this empty-test argument.

### 2036 inversion and six-layer sieve

The lost default was that a length law must count discrete composition factors, or that identifying pair penalties suffices to reconstruct every graph. The remaining wall is the lack of a general evaluation for the higher mixed slot. A forest assumption is sufficient for dropping all cycle terms. It is not a complexity boundary for exact solvers.

|Layer and why|T1 · equation|T2 · threshold|T3 · choice|T4 · falsifier or boundary|
|---|---|---|---|---|
|0. Why an Euler determinant?|$\chi=\lambda\det M$ on forests|$\lambda=1$ needs unit normalization|Scale each tensor degree coherently|Double the frame length and the unnormalized formula fails|
|1. Why exact edge price?|$\lvert\Psi\rvert\le C\lVert f\rVert^2/m$|Any power $>1$ beats $m$ pieces|Constants must ignore positions|A linear residual adds without decay|
|2. Why two deletions?|$\Delta_iX=t\lambda\mathfrak m(G-i)$ plus the zero-width value|One neighbor permits paired deletion|Degree shift supplies the minus sign|One edge at zero widths has value $-E$, lost by single deletions alone|
|3. Why positive square roots?|Vertex signs gauge all forest signings|First cycle in a simple graph has length 3|Cycle sign is invariant|Unit triangles with opposite products have determinants $2,-2$|
|4. Why an undetermined constant?|Unary incidence has kernel $\mathbb R\mathbf1$|Rank 7 on 8 corners|Fixed seams under all unary shifts|Adding 17 changes no unary difference|
|5. What extra measurement suffices?|$\chi-\det=s-\mu A\mu C\nu B-\mu B\nu A\nu C-2abc$|Zero guard plus triangle guard forces $s=0$|Label cosets, relative orientation and both masses enter|The explicit three-edge example above violates universal determinant equality, minimally in vertex count|

## P3 · Local diagrams, defects and stopping precision

### A. Exactly which data suffice?

**§1 `main:cc` 164–194,237–265,289–315,344–383.** For a number field $k$, take a finite set $S$ of rational places including infinity, 2 and every prime ramified in $k$. Choose prolongations of the places above $S$. Let $M$ be a finite continuous $G_{k,S}$-module supported at primes of $S$ in the sense of its order. On a positive rectangle $D$ (each factor has nonzero sections), use $1\le r\le n$ active axes. $W_D(B)$ consists of Boolean partitions labeled by $B$ modulo those defined over the common subalgebra. It is exact, $\lambda W_D(B)=\log |B|$. Direct tensoring with a rational section would give zero (225–231).

Let $\mathcal M_S$ be the complex with poles allowed above $S$ and $L_w$ the local completion with poles allowed. In §14, 7583–7598 completion goes to deeper quotients, while poles use a union. The arrow takes expansions of **the same** section. Compact objects $R_c^j$ come from the fiber. Evaluation
$$\alpha^j:W_D H_c^j(k,S;M)\longrightarrow R_c^j(k,S;M)$$
is natural, an isomorphism for $0\le j<r$ and monic for $j=r$. For $M\ne0$ it never surjects at $r$. In fact its cokernel has quotients of arbitrarily large length (14826–14840). For ordinary global and local comparisons two active axes give isomorphism at zero and injection at one, three give isomorphism at one and injection at two (29056–29074).

**All degrees require changed coefficients.** §§23,51–52. The direct comparison reduces via short edges and the dyadic case to an odd-prime length comparison, with the list and cutoff fixed before the exponent grows (13663–13701,28512 ff.,29028–29054). In `cl:compact-range` 14787–14810 adjoin reference factors then omit vertices, keeping passive factors. With auxiliary finite coefficients two active vertices recover the localization triangle after $W_D$ up to natural quasi-isomorphisms, and the ordinary localization diagram up to **noncanonical derived isomorphism**, simultaneously for finite diagrams of bounded complexes and their connecting maps. For two vertices include one sufficiently high finite cyclotomic layer per coefficient prime. A uniform choice works at fixed exponent and finite action quotient. Three can omit these layers, not all coefficient changes (29637–29656,30096 ff.).

**Selected construction.** `c:ordinary` 29658–29805, extraction of the correct final subobjects by killing classes under auxiliary embeddings. Take the largest kernel of $H^{r-1}L_w(M)\to H^{r-1}L_w(B)$ over finite embeddings. Coinduction over a finite quotient carrying representatives attains the kernel. The compact top image is recognized by mapping into the incoming local image after an embedding killing global $H^2$ on two axes. Truncate to cycles over these subobjects. Recover the global complex by taking a cone of the shifted local arrow. At real places the resolution of $M$ by $\operatorname{Map}(\operatorname{Gal}(k(i)/k),M)$ alternates $1-T,1+T$ when the group has order two. On two vertices, orbit sizes divisible by the exponent kill the missing map, giving $H_c^3(M)=\operatorname{coker}(H_c^2(B)\to H_c^2(B/M))$ in the stated construction (385–407). For ordinary recovery, `c:composition` 30140–30209 exhausts by tests $Q_s$, then kills the potential phantom-map cokernel of $(x_s)\mapsto(x_s-x_{s+1}|_{Q_s})$ by compactness and finite solvability. One needs precomposition, not just a list of object sizes.

**Integral case.** `main:int` 505–542, `c:integral` 29326 ff., `c:length` 29410–29433. Fix $p\in S$ and a finite free continuous $\mathbb Z_p$-module $T$ with this action. Put $L^j=H_c^j(k,S;T)$. For $j<r$, the systems of $W_D(L^j/p^mL^j)$ and $R_c^j(T/p^m T)$ are naturally isomorphic as pro-objects. The levelwise extra quotient $W_D(L^{j+1}[p^m])$ dies under repeated reductions acting by $p$. Three active axes recover all ranks and elementary divisors for a single module. Two with auxiliary tests at all precisions and reduction maps recover the integral derived diagram, also for bounded complexes. For a complex in $[a,b]$ the direct length bound is $r\ge b-a+3$ (29410–29423). A degree-one term of order two at a real place need not lift even one step (532–542).

### B. Bare operators

**Diagram reconstruction.** Take a positive product of finite-measure label spaces, an exact partition functor $W$ preserving log sizes, transported face restrictions satisfying the cosimplicial identities, and a compatible system of global and completed local coefficient tests as specified above. A face with $j+1$ active vertices contributes in degree $j$ with alternating restriction, transporting values before subtraction. For expansion $u:X^\bullet\to Y^\bullet=\bigoplus Y_w^\bullet$ form
$$F^j=X^j\oplus Y^{j-1},\qquad d(x,y)=(dx,ux-dy).$$
Then $d^2=0$ exactly by $ud=du$. Retain the map, top image tests, the omitted degrees via extensions, and $\operatorname{Hom}(P,-)$ with precomposition on bounded finite projective tests. These data determine the derived arrow under finiteness at vertices and the comparison hypotheses. Abstract simplices alone do not entail the input comparison. Forgetting arrows makes $0$ and $\mathrm{id}$ on the same one-dimensional spaces indistinguishable by their endpoint dimensions, though their fibers differ.

**Finite sign test.** `V:965-1029` puts the constant system on the simplex of two or three vertices over $\mathbb F_3$. A test section $a/t+b+ct$ goes to $(a,b,c)$ at zero and $(c,b,a)$ in the inverse coordinate at infinity. On each face this expansion is injective, with three-dimensional cokernel. The augmented simplex contracts by inserting a fixed vertex, so only that cokernel, shifted into degree one, remains in the fiber. Explicit elimination gives differential ranks $(6,6)$ and $(9,15,6)$, hence dimensions $(0,3,0)$ and $(0,3,0,0)$. Flipping the restriction sign on one local edge produces $d^2\ne0$ in both cases. This models the cochain convention in P3:289–315,7583–7596. It does not implement the comparison on the full site.

**Defect.** In P3 §7 `ad:product`, `ad:defect`, `ad:defect-formula` (3056–3067,3155–3212) the objects are in the paper's rational category $\mathsf Q$ with exact realizations $B_v$, compatible lattice models, Haar lines and rank detection. For a map $F:C\to D$ of bounded cochain complexes, a local quasi-isomorphism at **one** place gives one at every place by rank zero of each residual group. With $Z^j=\ker d^j$, $I^j=\operatorname{im}d^{j-1}$ write $H^j=Z^j/I^j$ and
$$E^j=D^j\oplus C^{j+1},\quad d_E(y,x)=(d_Dy+Fx,-d_Cx),\quad
d_v=\mu_v(D)-F_{*,v}\mu_v(C).$$
Then
$$\sum_v|d_v|<\infty,\qquad \sum_v d_v=\sum_j(-1)^j\ell H^j(E).$$
Here $F_{*,v}$ transports the source origin by the induced maps on the cycle quotients. At 3215–3260 the realized flag gives diagonal maps $d_D,H^{j+1}(F),-1$ on successive quotients. The two exact sequences defining $Z^j,I^j$ cancel boundary origins in the alternating product. The remaining rank-zero terms are uniquely divisible **finite in the paper's size theory**. An ordinary nonzero finite abelian group is never uniquely divisible. The statement also covers positive even periodic grading (3205–3212). An odd period reverses the sign on choosing the next representative.

* At 2628–2634 the rational line on the indicated test site has size one and zero real realization. Call it $J$. P3:3300–3306 gives $0\to J$ of defect one and $0\to[J\xrightarrow0J]$ of defect zero with both groups surviving. Single parity and faithful length restore the converse. In degree zero with lattice source the paper gives a nonnegative isomorphism test. Without local invertibility the transport defining $d_v$ may not exist.
* Witness `cones` uses $C=(J\to J^2)$ with differential $(1,0)^t$, $D=(J^2\to J)$ with differential $(0,1)$, $F^0=(1,0)^t,F^1=(0,1)$. The two composites vanish. The cone ranks are $1,4,1$ in degrees $-1,0,1$, differentials of ranks $1,1$, so the defect is 2. On copies of $J$ rational row reduction splits the maps. In contrast, multiplication by 12 on a rank-one ordinary lattice gives exponentiated local changes $12,1/4,1/3,1$ at infinity, 2, 3 and elsewhere (3166–3174,3313–3322). Summing only the integral real term would manufacture a defect.

**Subgroup extraction and termination.** For prescribed subgroups $U_w\subset H^1(k_w,M)$, encode generators as off-diagonal cocycle columns in an extension by a trivial $(\mathbb Z/e)^{d_w}$ where $eM=0$. The connecting image is exactly $U_w$, hence membership is a kernel after changing coefficients. Evaluation identifies the degree-one kernel independently of the extensions on two axes (P3:416–443,30330–30397). In the smallest model the unipotent involution $(x,y)\mapsto(x+y,y)$ over $\mathbb F_2$ makes $(1,0)$ a coboundary.

For $M=A[p^m]$ include $p$ and all primes below bad reduction in $S$, use local Kummer conditions, and quotient by the marks of the **given list** generating $P$ (30406–30433). Put $C=A(k)/P$ and $\mathcal T=\Sha(A/k)$. In abstract form take a finitely generated abelian group $C$, a group $\mathcal T$ with finite layers and a tower
$$0\longrightarrow W(C/p^mC)\longrightarrow B_m\longrightarrow W(\mathcal T[p^m])\longrightarrow0,\qquad b_m=\lambda(B_m)/\log p,\quad B_0=0.$$
Ascent acts by $p$ and inclusion, descent by reduction and $p$ on the respective ends. The order of the arrows is essential. For every $m\ge0$,
$$b_{m+1}-b_m=\operatorname{rank}C+\dim_{\mathbb F_p}(p^m C_p/p^{m+1}C_p)+\log_p[\mathcal T[p^{m+1}]:\mathcal T[p^m]].$$
All terms are nonnegative. A zero difference forces rank zero and $p^m C_p=p^m\mathcal T_p=0$. Higher order elements would give one of order $p^{m+1}$. Conversely eventual equality for rank zero uses bounded torsion, here external finiteness of $\Sha$ (`c:spanning` 30445–30498 and 487–495). An unbounded union of cyclic layers with $\#\mathcal T[p^m]=p^m$ breaks that direction. A divisible $C=\mathbb Q$ breaks rank detection if finite generation is discarded. Equality compares **lengths**. Removing every global point instead of the supplied list erases the missing rank.

For finite primary parts of exponents $p^{e_i}$ across both lists,
$$b_m=m\,\operatorname{rank}C+\sum_i\min(m,e_i),\qquad
2b_j-b_{j-1}-b_{j+1}=\#\{i:e_i=j\}.$$
The first plateau starts at $\max_i e_i$ in rank zero (empty maximum zero). A skipped comparison $b_{m+h}=b_m$, $h>0$, works too, by monotonicity. Adjacent levels minimize the positive spacing. If $b_1=0$ one already knows $b_0=0$. For a nonzero ambiguous reading take $p=2,m=1$, $\mathcal T=0$, and $C=\mathbb Z/2$ versus $\mathbb Z$. Both observed quotients are $\mathbb Z/2$, then orders are 2 and 4. Even two finite choices $\mathbb Z/2,\mathbb Z/4$ disagree on saturation at the next level. Through any prescribed $N$ the lists $(0)$ and $(p^Nx)$ on a rank-one group with generator $x$ agree on marks (30568–30593). Relations bounding the list rank by $d$ and extra marks of length $>(d+\dim A(k)[p])\log p$ can instead certify nonspanning.

At a plateau the original level-one kernel gives $\operatorname{rk}A(k)=\lambda K_U/\log p-\dim_{\mathbb F_p}A(k)[p]-c_m$, where $c_m$ is the length of the adjacent descent cokernel divided by $\log p$ and the middle term comes from degree zero. Also $I=\operatorname{im}(B_{2m}\to B_m)=\ker(B_m\to B_{2m})\simeq W(C_p)$ and $B_m/I\simeq W(\mathcal T_p)$. Adjacent ascending kernel and descending cokernel lengths through $m+1$ separate the two lists by first differences (30535–30565). With the lists known, the least diagram depth determining **the embedded subgroup** is $m+\min(a,b)$ for exponents $p^a,p^b$ (30649–30698). At shorter depth $N$ the shear $x\mapsto p^{N-j}f(x)$ from the first term to the second commutes with both arrows and moves $I$, for $f$ with image exponent $p^{\min(a,b)}$. `tower` enumerates this for $a=b=m=2$, $p=2$. The shear survives through 3, but the double descent image at 4 equals the double ascent kernel.

### 2036 inversion and six-layer sieve

The overturned assumption was that identifying low-degree groups or observing stable sizes recovers an arrow. What remains expensive is producing **exact** normalized lengths and compatible tests. There is no fixed coefficient precision for all lists.

|Layer and why|T1 · equation|T2 · threshold|T3 · choice|T4 · falsifier or boundary|
|---|---|---|---|---|
|0. Why the degree cutoff?|$\alpha^j$ bijective for $j<r$|Top is only monic|Passive axes stay in normalization|Nonzero input has unbounded top cokernel|
|1. Why change coefficients?|$U=\ker(H^1(M)\to H^1(E))$|Take generators, redundant ones allowed|Changing the splitting adds a coboundary|A split extension kills no nonzero class|
|2. Why carry the arrow?|$d_F^2=ud-du$ on the second component|A one-dimensional noncommuting square suffices|Alternating signs and degree shift|Replace one identity path by zero and $d^2\ne0$|
|3. Why test composition?|$\operatorname{Hom}(X,Y)=\lim_s h_Y(Q_s)$ under compactness|Finite or finite-type vertex groups|Tests and restrictions must match|Identity and zero have the same endpoint sizes|
|4. Why can total defect vanish?|$\sum d_v=\ell H^{even}-\ell H^{odd}$|One parity suffices|A shift flips the sign, real 2-torsion must be retained|$J\xrightarrow0J$ cancels with both terms present|
|5. Why is a plateau decisive?|$\Delta b_m=r+\#\{e_i>m\}$ for finite primary parts|One extra level, possibly $m=0$|Prime-specific and list-specific|At level one orders $2,2$ hide $2,4$ at level two. A flat pair of arbitrary interval labels has no such theorem|

## P4 · A comparison without rational arrows

### A. The claim and its normalizations

At §1 153–182 and §2 763–789 define
$$\mathcal B(A/\mathbb Q)=\Omega(A)R_A\,\frac{\#\Sha(A/\mathbb Q)\prod_p c_p(A)}{t_A t_{A^\vee}}.$$
Use all real components, a Néron top form, the absolute Poincaré pairing determinant on integral bases modulo torsion, empty determinant one, rational torsion orders $t$ and all finite factors. The paper uses the external finiteness theorem for $A$ and its dual. It omits gamma factors here. At 227–266 the primary potential is an alternating sum of real log determinants of delayed blocks $1-T_j(z)$, with signs $(-1)^{j+1}$ and weights $e^{-zu}$. Restoring the finite factors gives
$$P_A(z)=\Phi_{A,S}(z)/2-\log|D_{A,S}(z)|,\quad D_{A,S}(z)=\prod_{p\in S_f}L_p(A,1+z)^{-1}.$$
Complex multiplication has real determinant $|z|^2$, explaining the half.

**`main:relative` 268–298 and `joint` 51641–51670.** Take any two finite lists of abelian varieties over $\mathbb Q$, repetitions allowed, with geometrically isogenous products and equal total rational Mordell–Weil ranks. Use a common realization and base $S_0$, including the component maps of a geometric isogeny, an integral multiple of its inverse, and their conjugates. Then
$$\operatorname{ap\,lim}_{z\to0}\left(\sum_{\mathcal X}P_A-\sum_{\mathcal Y}P_A\right)
=\log\left(\prod_{\mathcal X}\mathcal B(A)/\prod_{\mathcal Y}\mathcal B(A)\right).$$
For every $\epsilon>0$ the proportion of the shrinking disk where the error exceeds $\epsilon$ tends to zero. If the difference has a harmonic representative on a punctured disk it extends harmonically with this value. The locally finite curvature measure leaves at most a log pole, ruled out by the finite approximate limit (52336–52369). A pointwise conclusion for arbitrary representatives would fail on changing a null set. Zero rational Hom is permitted, never required. Comparison with the actual quotient of $L$-functions is assigned to the companion at 206–211.

**`main:decomposition` 485–494.** With the common choices $\Psi_G=\Phi_A+r\Phi_+$ and $\Psi_C=\Phi_C$ almost everywhere on the plane and wherever the defining series are absolutely convergent, hence off a polar set. The disk exact sequence gives the curvature identity at 51988–52012. Growth of the absolute disk integrals and decay of the far-right means (51364–51381) fix the harmonic part (52030–52088). Equal curvatures alone allow an arbitrary constant.

**Different positive-twist result.** For integer $n\ge1$ use the positive marked data on two elliptic curves, with the finite local condition at $n=1$, nonzero real determinants and fullness at some finite prime for each curve, possibly different primes. Include the rank-zero quadratic twists and comparison data in common choices (548–582,51832 ff.). No geometric isogeny between the two curves is needed here. The differences $d_\ell=m_\ell(E,n)-m_\ell(E',n)$ have finite support and the approximate limit of the marked half-difference is $\log((D_\infty(E,n)/D_\infty(E',n))\prod_\ell\ell^{d_\ell})$, with the harmonic extension clause (52431–52453). Individual finite support is a stronger condition.

**Selected construction.** §74 `gh:iso` 45678–45743. Ordered marks full at one finite prime give a **global** quasi-isomorphism $\bigoplus W[-1]\to\dot C^\bullet$ for the specified marked coefficient and simultaneous realization. The proof first obtains generic exactness, then uses vanishing on disjoint blocks via transport and packing, monicity and path vanishing for the same transfers, invoking P3:32822–32838. This licenses traversing the mark path backwards. A local inverse could still have the P3 defect.

**How the numbers enter.** At 786–817 take bases $P_j,Q_i$ on the two free quotients and the Bloch extension $0\to\mathbf G_m^r\to G\to A\to0$ from the $mQ_i$. The torus is split. The extension need not split. Choose $m$ even and divisible by the image orders of the local norm characters so all rational points have lifts of finite norm one (902–935). Those characters vanish at good primes. The remaining log norm of the lift is $-m\langle P_j,Q_i\rangle$. Doubling enters the identity component. The fixed period lattices agree and $c_{\infty,G}=2^r c_{\infty,A}$ (978–986). In Néron coordinates and torus logarithms the row shear has determinant one. Thus `ar:period` 1065–1099 gives
$$P_G\sim\begin{pmatrix}U&*\\0&-2mH\end{pmatrix},\quad
\lvert\det P_G\rvert=(\Omega(A)/c_{\infty,A})(2m)^rR_A.$$
Corrected residue columns really give this matrix in the paper's coordinates (50688–50701). For the same marks the inverse strict determinant lattice is $\ell^{\beta_{\ell,G}}\mathbb Z_\ell\bigwedge_b\xi_b$. At 1950 ff.,1987–2041, the signs over the origin and doubled free columns supply separate powers of two. Using the component formula gives
$$\prod_\ell \ell^{\beta_{\ell,G}}=\frac{c_{\infty,A}\#\Sha(A)}{(2m)^r t_A t_{A^\vee}}.$$
Filling in the local lattices replaces $\beta$ by $m_{\ell,G}$. For every finite $S$ containing $2,\infty$ and all bad primes, `eq:sel-index` and `ar:data` 2159–2174,2248–2283 give finite support for the exponents and
$$\mathcal V_S(G)=|\det P_G|\prod_\ell\ell^{m_{\ell,G}}
=\mathcal B(A)D_{A,S}(0)b_S^r,\quad b_S=\prod_{p\in S_f}(1-p^{-1}).$$
For the marked circle $P_C=2\pi$, strict index product $1/8$ and punctured volume $(\pi/4)\prod_{p\in S_f}(1-\chi(p)/p)$.

### B. Bare operator

Take two finite lists of filtered real spaces $0\to T\to V\to U\to0$, with volume forms, full loop lattices on $U$ and path columns projecting to a nonsingular pairing matrix on the remaining quotient after a determinant-one shear. Give the same ordered columns signed integral determinant indices $\beta_\ell$ of finite support. Denote connected volume by $\omega$, component count by $c$, pairing matrix by $H$, dimension of $T$ by $r$, and scale by $s=2m$. The exterior-power isomorphism $\det V\simeq\det T\otimes\det U$ gives
$$|\det P|=\omega s^r|\det H|,\quad \prod\ell^{\beta_\ell}=c\,u/s^r,\quad
|\det P|\prod\ell^{\beta_\ell}=c\omega|\det H|u.$$
Here $u$ is the residual finite order ratio. This requires compatibility of finite lattices with the columns. Arbitrary indices do not enforce cancellation. Adding a loop to a path is a column transvection, changing lifts a row shear. Orientation affects the signed wedge, not volume. Replacing an integral basis by an index-$d$ sublattice multiplies the wedge by $d$ and requires the reciprocal finite correction.

For each list additionally require the same unit, exact comparison paths, a comparison after finite scalar extension and its conjugates, absolute summability of the resulting shifts and the stated normalized analytic expansion. Taking all conjugates makes the comparison determinant $q=N_{K/\mathbb Q}(\det df)\in\mathbb Q^\times$ (52142–52162). Scale one reference coordinate by $q$. At both ends the shift is $\log|q|_v$. For the intervening paths $a_X,a_Y$, reference arrow $k$ and comparison $h$, the loop has shift
$$\operatorname{trans}(h_v^{-1}a_{Y,v}^{-1}k_va_{X,v})=\sum_X\rho_{v,G}-\sum_Y\rho_{v,G}.$$
Sum around the exact loop, cancel intermediate origins and divide by the number of copies. P3:3056–3067,3113 ff. gives zero, including at primes of bad denominator (P4:50967 ff.,52247–52278). In particular it is global exactness that rules out a hidden additive contribution.

**Relative versus absolute.** P4:51607–51618,500–505 give $P_A-\log\mathcal B(A)=r(\log b_S-\Phi_+/2)+\sum_v\rho_{v,G}+o(1)$. At 52921–52953, with an extra unequal-rank geometrically isogenous pair and maps, the decomposition becomes $r_A\gamma_S+d(A)+o(1)$ with $\gamma_S=\log b_S+d_+-\Phi_+/2$ and $d(A)=\sum_v\lambda_v(A)$. The marked circle is an alternative at 53034 ff. The degree is additive and invariant on included geometric isogeny comparisons. The two terms cancel for different reasons. There is no universal numerical $\delta$ identified by this relative theorem. Changing a common rank term is invisible on equal ranks, as is changing a common degree on the compared class. A constant function of value one has zero curvature, yet shifts an unnormalized leading factor by $\exp(1)$.

### 2036 inversion and six-layer sieve

The overturned default was that one must send rational generators on one side to generators on the other. Separate full sets of marks suffice. What remains is the common integral realization and normalization needed to pass from relative to individual central terms.

|Layer and why|T1 · equation|T2 · threshold|T3 · choice|T4 · falsifier or boundary|
|---|---|---|---|---|
|0. Why compare lists?|$\sum_Xr=\sum_Yr$|Equality cancels every common rank function|Total ranks, not individual matches|One extra rank leaves $\gamma_S$|
|1. Why a square matrix?|$g$ independent loops and $r$ additional columns|$\det U\det H\ne0$|Integral free bases and dual order|A repeated point column gives determinant zero|
|2. Why are paths immaterial?|$\det(P\cdot\mathrm{shear})=\det P$|A lift can add any loop|Orientation reverses sign|Scaling a single column by 2 without compensation doubles volume|
|3. Why $2m$?|$(2m)^r(2m)^{-r}=1$|A common multiple suffices, no minimum claimed|Real components and sign torsion at 2|Omit a component of count two and halve the answer|
|4. Why a global inverse?|$\sum_v\operatorname{trans}=0$|One finite prime needs the other hypotheses of `gh:iso`|Same unit at every repeated occurrence|P3's $0\to J$ is locally invertible with defect one|
|5. Why a relative invariant?|$\Delta r\,\gamma_S+\Delta d=0$|Only a density limit is automatic|Log absolute determinant and Haar origins|Unmatched scalar 6 at infinity leaves $\log6$ without $1/2,1/3$ at finite places|

**Witness on the stated pair.** P4:184–211,52311–52334 takes $E:y^2+y=x^3+x^2-2x$ and twists $E_0,E_1$ by $-2,-1$. Ranks $2,0,1$ are an input cited there to Paper V, Lemma 20.1. The surfaces $X=E\times E_0$, $Y=E_1^2$ become isomorphic after adjoining square roots. For $d=1,-2,-1$ count points on $v^2=d(4x^3+4x^2-8x+1)$ at 3. The affine cubics have no common root with their linear derivative and infinity is smooth. Counts with infinity are $6,6,2$, traces $-2,-2,2$. A nonzero map of elliptic curves is an isogeny and would identify rational prime-to-3 Tate spaces with Frobenius, forcing equal traces. All matrix entries of a rational homomorphism between the products therefore vanish in either direction.

In product bases write the connected periods as $u,u_0,u_1$, the symmetric pairing on $E$ as $(h_{ij})$, and the pairing on $E_1$ as $h_1$. `volumes` expands both wedges symbolically after removing the common $(-2m)^2$. Take a common admissible $m$ on both sides and the product polarization on each. The ratio is
$$\frac{|u u_0(h_{11}h_{22}-h_{12}^2)|}{|u_1^2 h_1^2|}
\frac{\prod_\ell\ell^{\beta_{\ell,X}}}{\prod_\ell\ell^{\beta_{\ell,Y}}}
\frac{\prod_p c_p(X)}{\prod_p c_p(Y)}
=\frac{\mathcal B(E)\mathcal B(E_0)}{\mathcal B(E_1)^2}.$$
Separately, for rational block data at $m=6$, volumes $4320,14400$, strict multipliers $1/72,1/144$ and component products $3,4$ give $180/400=9/20$. With test Euler factors $5/6,7/6$ the punctured ratio is $9/28$, restored to $9/20$. The same calculation passes at $m=2,4$. These illustrative numbers are not assigned to the curves.

## Stage 5 · Reproducible seven-pillar transfer ledger

The required portal invocation ran with the exact title and bare query in `VERIFICATION_RECEIPT.json`. Its guard says candidates only. Eight global hits, scores 3 architecture, 3 pure math and 2 optimization, four zeros. These are the tool's categories. The manual sweep below uses the requested seven. Caelis initially lacked `transformers` under system Python. An existing environment ran its unmodified CLI with the same bare text, lock and invariant fields recorded in the receipt, CPU only, no model checkpoint. Its eight matches include P628 (top score 0.792895), a history node and P056. Neither scores nor archive membership count as mathematical evidence. A retrieved title without an identified pair of operations was never promoted to a transfer candidate.

Paths below use `P` = the projects root, `E` = `P/expedition`, `X` = `E/scratch/sprint_dec24`, `M` = `X/math0_pr_spherical_stage/studies`. `V` means `verify_convergences_1_4.py`. Each row specifies the source operation and lines, target operation and lines, verdict, then independent execution or reason for rejection. Exact transfer applies only to the explicitly named suboperation. An upgrade is tested in isolation, with no claim of production performance. Local PR receipts and task descriptions have lower evidentiary status than local code. In particular the requested checkouts of kernels #63, math0 #365 and definition #38 were absent in the searched trees. Their review brief at `X/PROMPT_VIBE_CI_FIXES_AND_ORDA_REVIEWS.md:39-41` identifies the targets but cannot certify them. No remote PR was substituted.

### 1 · Optimization and quantization

|P source|Local target|Verdict|Test or rejection|
|---|---|---|---|
|P1:1952–1956 positive translate factor repeated four times|`E/track-s77-mellin-glu-wsp-quantization-tomography/s77_mellin_wsp_tomography.py:183-233`, $s\phi_2(s)=1/(1+s^2)-1/(1+4s^2)$|SHARP_OBSTRUCTION_OR_UPGRADE|`V:60-115`. On $s=2^k$, $-2\le k\le2$, original sum $1023/1105$, alternating value $48/1105$. Convolution of these **evaluated weights** by $(1+T)^4/16$ preserves mass and kills four log-grid Nyquist jets. The fourth derivative survives. This changes the weights and proves no arbitrary quadrature exactness.|
|P1:1894–1901 common label line|`X/gemma4_e4b_lut4_rtx3080/gemma4_lut4.py:24-65`, SphereMap signed diagonal before 64-coordinate butterflies|SHARP_OBSTRUCTION_OR_UPGRADE|`V:911-917`. For $D_{ii}=(-1)^i$, $H_{64}D\mathbf1=64e_1$. In original coordinates the safe offset direction is $D\mathbf1$, which fails positivity.|
|P1:216–228 nonnegative cone lifting|`P/siliquant/tests/test_siliquant_v2_kv_codecs_cpu.py:98-108`, signed and unsigned crest factors|REJECTED_VOCABULARY_ONLY|No observed-mode exclusion, half-line or smooth lift follows from an inverse and a crest ratio.|
|P1:1943–1956 averaging translated copies|`E/repos/siliconcordat-weft/src/weft/tangent.py:75-88`, unit direction of a componentwise product|REJECTED_VOCABULARY_ONLY|“Hadamard” here means pointwise multiplication with exponent scaling. There is no translation filter.|

### 2 · Architecture and finite-state checks

|P source|Local target|Verdict|Test or rejection|
|---|---|---|---|
|P1:1894–1901 projection to invariants|`E/track-s164-fourier-mux-holosphere-v5/s164_fourier_mux_loop_oracle.py:185-200` and `P/silisense/silisense/lenses.py:918-937`, plain Walsh transform and DC-preserving signs|EXACT_TRANSFER|`V:116-147`. On $(\mathbb Z/2)^8$ the character sum is $256\mathbf1_{k=0}$. Adding seven changes DC by 1792, fixes 255 other components, and the original squared transform norm is 261632. The sign stage leaves DC separate.|
|P1:1898–1901 annihilation of a constant|`P/silikernels/cuda/sm86/run_smem_canary_folded_fwht_bpb_study.py:144-157`, paired 256-column banks|EXACT_TRANSFER|`V:918-926`. XOR permutes the columns. Each second-bank coefficient is the negative of the first, so the row kills the constant. No SRAM throughput inference.|
|P1:1793–1806 sampling density|`E/track-s164-fourier-mux-holosphere-v5/s164_fourier_mux_loop_oracle.py:215-237` and `E/track-s164-fourier-mux-holosphere-v5/s164_fourier_mux_loop_oracle.py:369-378`, FiniteFourier cost proxy and Monarch all-ones stage|REJECTED_VOCABULARY_ONLY|$m<C\lceil\sqrt{1+m}\rceil$ compares gate models. At $m=8$ it reads $8<3C$. Neither a complexity lower bound nor a positivity guarantee for Monarch-3 follows.|
|P1:1813–1825 room|`X/PROMPT_VIBE_CI_FIXES_AND_ORDA_REVIEWS.md:41`, kernels #63 reported threshold $\min W(f)=k\iff h\le qd+\gcd(h,d)$|REJECTED_VOCABULARY_ONLY|A cyclic occupancy inequality supplies neither transform moments nor the required interval embedding. Only the brief was available. No claim about its reported 5,501 triples.|
|P3:30485–30501 monotone three-term slope|`X/ORDA_ASKA_BATCH_REVIEW_RECEIPT_DEC27.md:10-14` and `X/ORDA_ASKA_BATCH_REVIEW_RECEIPT_DEC27.md:22-26`, silic0n #19 rounding radii and #20 Boolean/rounding differences|REJECTED_VOCABULARY_ONLY|The receipts give finite counts and fault checks, no compatible quotient maps.|
|P2:9375–9415 elimination|`X/SILIC0N_REVIEW_RECEIPT.md:3-11`, silic0n #21 lower envelope in load, and `X/civ_strike2_asynccore_di/deliverable/check_asynccore_independent.py:691-738`, receiver and fault replay|REJECTED_VOCABULARY_ONLY|Delay and reset events have no demonstrated matching recurrence. The receipt says the PR checkout was removed.|
|P3:3300–3306 cancellation of opposite defects|`X/frontier_v2_silic0n_pareto_break/deliverable/ClocklessPareto.lean:51-61`, silic0n #22 row equality versus batch sum, linked by `X/frontier_v2_silic0n_pareto_break/VIBE_SILIC0N_REVIEW.log:4497`|SHARP_OBSTRUCTION_OR_UPGRADE|`V:573-582`. The same kernel occurs after negating one error coordinate. $(10,10)$ and $(11,9)$ aggregate equally, two rows are minimal. Exhaustive canonical row comparisons for moduli 2 through 12 are injective. This tests an arithmetic check only.|

### 3 · math0, finite geometry and exact determinant certificates

Let `B` denote `X/math0_eim1_math_upgrade/content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md`.

|P source|Local target|Verdict|Test or rejection|
|---|---|---|---|
|P3:3184–3191,3223–3258 cone grading and cancellation of boundaries|`X/frontier_v3_qldpc_breakthrough/deliverable/codes.py:129-156` and `X/frontier_v3_qldpc_breakthrough/deliverable/codes.py:227-234`, the cyclic CSS construction, linked to `studies/cyclic-css-qldpc-frontier` by `X/frontier_v3_qldpc_breakthrough/PR_SHIP_RECEIPT.md:1-9`|EXACT_TRANSFER|`V:600-686`. Use only the finite complex identity on $0\to X$ with $X=(H_Z^t,H_X)$. Reconstruct all four lifts from orbit representatives, verify every binary overlap and eliminate independently. Degree dimensions P14 $(0,28,0)$, P17 $(0,34,0)$, P24 $(0,48,0)$, Q20 $(2,44,2)$. No assertion of local invertibility or distance certification.|
|P2:9225–9245 missing long cycles|`M/spherical-schur-lp/SPHERICAL_SCHUR_LP_THEOREM.md:5-10`, Gram determinants of unit configurations|SHARP_OBSTRUCTION_OR_UPGRADE|`V:330-350`. Equilateral triangle, diagonal one and $-1/2$ elsewhere, rank 2 and determinant 0 versus matching $1/4$. At $\pm1/3$ off-diagonal the determinants are $16/27,20/27$. Only the negative choice is obtuse.|
|P2:9459–9486 unary differences|`X/PROMPT_VIBE_CI_FIXES_AND_ORDA_REVIEWS.md:40`, #365 reported clique cutoff $\lfloor d/k\rfloor+2$|REJECTED_VOCABULARY_ONLY|A three-cycle coefficient does not imply a dimension-dependent forced clique or an SDP transition. The checked Gram example is independent of #365.|
|P2:9225–9239 cycle sign|`M/selectors-walks-majority/SELECTORS.md:5-13`, exchange and disjoint signs|EXACT_TRANSFER|`V:333-346`. For $h=4,t=8$ replace $0,1,2,3$ successively by $4,5,6,7$. The four exchanges have product $+1$, the closing disjoint edge flips. The isolated five-cycle signed adjacency determinants are $2,-2$ with zero matching sum. No assertion about the spectrum of the entire host.|
|P2:9417–9447 inverse from pins|`E/track-s105-dual-chow-matroid-tomography/s105_dual_chow_matroid_oracle.py:884-898`, flag-polynomial discriminant and interlacing slack|REJECTED_VOCABULARY_ONLY|The observed polynomials are not paired principal minors of a supplied positive definite forest matrix.|
|P2:8769–8811 mixed-difference peeling|`E/track-s204-gemma4-farkas/run_s204_farkas_gemma4.py:2237-2260`, quotient Farkas LP with pre-solve flooring|REJECTED_VOCABULARY_ONLY|Flooring need not preserve additivity, e.g. two halves on the unit grid. No uniformly quadratic residual bound was identified.|
|P2:9225–9245 and 9481–9486 determinant expansion|`E/track-s21d-point-charges-n7-n8-frontier/point_charges_n7_n8_oracle.py:486-506` and `E/track-s21d-point-charges-n7-n8-frontier/point_charges_n7_n8_oracle.py:553-565`, determinant and congruence. `E/track-s21h-point-charges-lean-compiler/PointChargesExactCert.lean:41-46`, symmetric integer determinant|EXACT_TRANSFER|`V:256-305`. Two $abc$ terms in the target polynomial. Opposite unit signs at zero widths give eigenvalues $(2,-1,-1)$ versus $(-2,1,1)$ by an explicit rational eigenbasis. A determinant sign alone does not determine inertia. No Lean replay.|
|P3:29410–29433 truncating cyclic factors|`B:144-150`, $g_n=\gcd(U_n,U_{n-1}-1)$|EXACT_TRANSFER|`V:447-460`. Return times form a cyclic grid. Its $p^m$ kernel has order $\gcd(g_n,p^m)$. At $m_{\rm recurrence}=1,n=24$, $g=144$, orders for $p=2$ are $1,2,4,8,16,16$, for $p=3$ they are $1,3,9,9,9,9$.|
|P2:9393–9411 tree reduction and 9481–9486 orientation terms|`B:875-887`, rooted tight-predecessor count $\det L$|SHARP_OBSTRUCTION_OR_UPGRADE|`V:245-255,300-315`. Direct enumeration gives 3 for two jobs. With three jobs each choosing a start or any other job, diagonal 3 and off-diagonal $-1$ give 16 valid stories out of 27. Matching gives 18, positive roots give 20. The sign convention matters even in this symmetric specialization.|
|P2:9207–9224 real-rooted shifts|`B:720-730`, burst growth $\lambda_B=\rho(g'(A))$|REJECTED_VOCABULARY_ONLY|A generally nonsymmetric companion polynomial and its spectral radius supply no forest form or all-roots-real hypothesis.|

### 4 · Definition and exact certificates

|P source|Local target|Verdict|Test or rejection|
|---|---|---|---|
|P3:30485–30501 absorption at zero slope|`X/frontier_v6_universal_cert_metatheory/deliverable/theorem_checks.py:70-91`, $\dot x=\theta$ and strict enclosure at 1|SHARP_OBSTRUCTION_OR_UPGRADE|`V:583-590`. For $\epsilon=1/1024$, nested parameter intervals $1+\epsilon[-2,2],1+\epsilon[-1,2],1+\epsilon[1,2]$ give unresolved, unresolved, unsafe by the exact endpoint $x(1)=\theta$. A repeated verdict does not certify closure.|
|P2:487–494 two-axis determinant|`X/frontier_v1_gfm_grid_theorem/deliverable/GFMTheorem.lean:74-91`, positive quadratic storage|EXACT_TRANSFER|`V:316-329`. With $a>0$, $aQ=(ax-by)^2+(ac-b^2)y^2$. Edge price $b^2$ is exactly the Schur penalty in the determinant. $(x,y)=(b,a)$ attains zero on the boundary. No dynamic conclusion.|
|P3:30535–30553 discrete second differences|`X/civ_strike19_carbon_cert_q/deliverable/verify_carbon_certs.py:722-740`, peak and accumulated damage bounds|REJECTED_VOCABULARY_ONLY|One-sided interval comparisons supply no integer annihilator filtration. A mean bound cannot replace the zone maximum.|
|P3:29410–29433 truncated lengths|`P/definition/explorations/lean/Explorations/CoreBridge.lean:505-546` and `P/definition/explorations/lean/Explorations/CoreBridge.lean:553-564`, two depth spectra at 5|EXACT_TRANSFER|`V:431-446`. $5I$ and the matrix with rows $(3,-4),(4,3)$ have Gram $25I$ and determinant 25. Enumerated kernel orders through depth 3 are $(1,25,25,25)$ and $(1,5,25,25)$, distinguishing $(1,1)$ from $(0,2)$. This is a direct local example. The wider `definition-depth-spectrum` classification mentioned in the brief at line 39 is unverified.|
|P4:52151–52157 rational norm of a comparison determinant|`X/definition_convergence/DefinitionPhiQuotient.lean:562-579`, integral quadratic norm|EXACT_TRANSFER|`V:794-797`. Multiplication by $a+b\phi$ on $(1,\phi)$ has determinant $a^2+ab-b^2$. Norms of $\phi,2\phi-1$ are $-1,-5$. The absolute norm loses orientation. No claim about a quotient-flow optimizer.|
|P3:3192–3195,3300–3306 one-sign requirement for a zero sum to force termwise vanishing|`X/wave2/qlp/studies/exact_farkas_delsarte_bench/verify_exact_farkas_delsarte.py:791-840,1186-1215`, exact flow and cap inequalities on the 48-vertex cyclic product, a companion checkout outside definition|SHARP_OBSTRUCTION_OR_UPGRADE|`V:1032-1118`. Exact distance and descent flow give $535/4$ on both sides. Move $1/2$ between two tight edges of equal cost. Objectives stay equal while minimum balance becomes $-1/2$ and residuals are $-1,-1/2,1/2,1$. The original verifier checks feasibility. The weaker objective-only check fails.|

For the last test let $D$ be oriented incidence, positive at a tail, $w$ costs, $h$ the vertex function, $u$ caps (zero at goals), $y,z$ nonnegative edge and cap multipliers and $\mu$ demand. The duality gap is exactly
$$w^ty+u^tz-\mu^th=y^t(w-D^th)+z^t(u-h)+h^t(Dy+z-\mu).$$
Every scalar summand is nonnegative under feasibility. Clearing denominators realizes each as a counting length, with negative residuals in opposite parity when feasibility is dropped. This transfers the cancellation obstruction alone. The calculation uses directed circular distance separately on each of the $6,4,2$ coordinates, then takes the smaller sum over the two goals. Every selected descent ends at a goal since costs are strictly positive.

### 5 · S102 and Verge

|P source|Local target|Verdict|Test or rejection|
|---|---|---|---|
|P2:9459–9486 unsigned energy versus cycle sign|`E/track-s102-drosophila-malecns-connectome/s102_malecns_connectome_oracle.py:373-404`, symmetric signed Laplacian|SHARP_OBSTRUCTION_OR_UPGRADE|`V:292-305`. Orient each unit edge once to realize either sign. Same absolute degrees 2 and squared edges 1 give determinants 0 and 4. One matrix has a constant kernel. Any rule forgetting signs misses it.|
|P2:9393–9411 zero leaf pair|`P/verge/verge/stability.py:96-131`, hyperbolic pivot|EXACT_TRANSFER|`V:937-945`. For rows $(0,2,0),(2,3,5),(0,5,7)$ an explicit unit determinant congruence isolates the block with zero diagonals and coupling 2, leaving 7. Determinant $-28$, one sign of each kind from the pair.|
|P3:30445–30459 equality of lengths|`P/verge/verge/stability.py:169-221`, parameter pencil and search with stability labels|REJECTED_VOCABULARY_ONLY|Repeated inertia signs do not identify an ordered tower of quotients. Neither consecutive probes nor finite replay imply eventual stability here.|

### 6 · OptiFab and the compositional ceiling

|P source|Local target|Verdict|Test or rejection|
|---|---|---|---|
|P2:9393–9411 leaf deletion and 9481–9486 triangle term|`E/repos/aska-optifab/studies/schur-metrology-closure/optifab_schur_metrology_oracle.py:331-357`, $S=A-BD^{-1}B^t$|SHARP_OBSTRUCTION_OR_UPGRADE|`V:306-315`. For the triangle with diagonal 3, elimination leaves diagonals $8/3$ and off-diagonal $-4/3$ or $2/3$. Keeping it recovers $3\det S=16,20$. Dropping it gives $64/3$ in both cases.|

The sharp barrier applies to any solver whose retained state is invariant under changing edge signs independently. It cannot return both determinant values from identical state. On a forest such changes are vertex gauges. On a unicyclic graph one additional sign bit suffices for a fixed nonzero symmetric weighting because all tree edges can be gauged positive. In larger graphs the independent cycle signs give a sufficient description after fixing a spanning forest. That solution is for determinants. A general section diagram also needs the mixed-slot data above. The obstruction does not bound solvers retaining coupled Schur blocks.

### 7 · Historical operators and lattices

|P source|Local target|Verdict|Test or rejection|
|---|---|---|---|
|P1:1952–1956 paired phases|`P/bayt-al-hikma/heritage-exact-operators/HeritageExactOperators.lean:45-55` and `P/bayt-al-hikma/heritage-exact-operators/HeritageExactOperators.lean:91-99`, the local al-Ṭūsī reconstruction of paired rotations|EXACT_TRANSFER|`V:927-936`. In its own terms transverse components cancel and longitudinal ones add. $(R_++R_-)/2=aI$ for conjugate matrices with rows $(a,\mp b),(\pm b,a)$. After division by the radius the multiplier is cosine. At $(0,1)$ the entire operator vanishes. No historical attribution of the interpolation theorem.|
|P3:30489–30498 consecutive plateau|`E/repos/fractals/studies/expedition-mult-farkas-dsi/verify_mult_farkas_dsi.py:78-115`, all-pair scale constraints|SHARP_OBSTRUCTION_OR_UPGRADE|`V:946-955`. Exponent fixed at 1, point intervals $x=(1,2,4),y=(1,2,5)$ yield prefix feasibility true, true, false. A pair of equal labels has no absorption property.|
|P4:1077–1096 shear invariance|`P/incentre-lattices/studies/polytope-tknn-bravais-braid/verify_polytope_tknn_bravais_braid.py:300-323`, unimodular Gram congruence|EXACT_TRANSFER|`V:786-793`. Basis determinant $60$ becomes $-60$ while the Gram determinant stays 3600.|

Scope here is the local mathematical reconstruction. The historical text, priority, hardware timings and empirical outcomes are outside the equality tests.
