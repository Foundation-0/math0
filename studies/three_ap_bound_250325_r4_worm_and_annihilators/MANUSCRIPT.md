# A folded-seam bound for three-term progressions, a four-side worm obstruction and cyclic differences

## Findings and scope

**Verification status**

Changing one mark in the two-sheet recursion gives
$$
 r_3(N)\ge N\,2^{-(\sqrt{8\log_2(10^7/5810415)}+o(1))\sqrt{\log_2 N}},
 \qquad \sqrt{8\log_2(10^7/5810415)}<2.50325689500.
$$
The data-only replay independently reproduces the full Collatz–Wielandt inequalities, including both slack floors, and checks 16 five-coordinate paths. The verifier derives the integration operators separately from the prose and reads only the 5,221 witness integers. The accompanying independent arithmetic checks cover the logarithm comparison, polygon calculation and the forward and reverse prime-power examples. The manifest identifies the exact file versions. The unrestricted worm bounds are unchanged. The novelty labels compare with the supplied baselines.

|Level|Claim|Boundary|
|---|---|---|
|N0|The earlier work supplies the original two-sheet recursion and the block transfer. The comparison baseline lists the bounds 0.244600 and 0.2473294827. The earlier excavation identifies the prime-period question.|These are comparison inputs. No priority claim, external certificate replay or Lean audit.|
|N1 A|Changing the lower mark to $-27/1000$ gives $.5810415\le\rho\le.5810417$ and $C_{4c}<2.50325689500$.|Computer-assisted proof for one specified chart.|
|N2 A|The previous upper witness .5810384 fails as a universal ceiling. For the specified class of higher-degree scalar replacements, even partial fibres give $\rho<.5810408$.|The present chart cannot certify 2.503 via its rate. A different chart could.|
|N1 B|A rational three-segment arc forces area greater than .24732437929651657568 in the homothety class of de Winter's R4 polygon. Four specified sides determine the minimum scale.|Exact optimum for this **one arc** in that shape family, including all rotations.|
|N2 B|Uniform shrinking to .24732 passes the segment test and fails the worm test. The first worm also fails a local optimality test.|The unrestricted constant remains open.|
|N1 C|A prime-power cyclic norm relation gives an exact top residue and sharp universal nilpotence index for every exponent. The sharp reverse annihilator extends to every period.|An operator result. Novelty labels refer to this board's supplied baselines only.|
|N2 C|Using the prime case with the period substituted for the prime gives a wrong sharp index. A prime-to-characteristic factor can even prevent nilpotence.|No arithmetic rank conclusion.|

All finite decimals in the proofs are rationals. Each N1 claim has a mathematical proof below, with the finite arithmetic delegated where indicated. The manifest specifies independent coverage. The transfer and general theorems are proved in prose. The programs check the indicated finite steps.

## A. The altered recursion

Let $r_3(N)$ count the maximum number of elements in a subset of $[1,N]$ avoiding nonconstant three-term progressions. Write $C_{4c}=\limsup_N\log_2(N/r_3(N))/\sqrt{\log_2 N}$. We change the lower mark $l$ of the earlier two-sheet recursion from $-.025$ to $-.027$, including every dependent limit, and recompute both witnesses. The new seam therefore reaches $r=.054$ at the top level. The new lower endpoint exceeds the previous upper endpoint .5810384. This comparison uses the earlier interval as supplied. All definitions needed to prove the new bound follow here.

### Definition

Use a unit torus in each coordinate, an initial state 1 in $I=[-1/2,1]$, and open phase intervals. Discard ambiguous phase boundaries. Fix comparisons at all state boundaries as below. Define
$$
 b=1.3,\quad g=-.204,\quad l=-.027,\quad j=.131,\quad c=2/3,\quad
 A=-g/6,\quad H=B=1/2-b/6=17/60,
$$
$$
 L_0=1-2(B-A),\quad c_0=3/2-2B,\quad x_0=c-2(A+j)-L_0,\quad
 \kappa=c-x_0-c_0=-51/500,\quad \beta_i=(301/1000)\kappa^{i-1}.
$$
With one coordinate left accept and record just $(.08,.12)$. Otherwise the ordinary row at state $p$ records a representative $q\in(M,C_p)$, where
$$
 m(p)=\max(gp/2,\min(bp/2-1/4,0)),\qquad M=m(p),\qquad C_p=\min(1/2+bp/2,3/4).
$$
A forced ordinary row can override the floor. Below $M+1/2$ use low and above it use high. The respective triples $(\sigma,o,Z)$ are $(1,0,2q-1/3)$ and $(-2,1/2,8/3-4q)$. Replace each remaining input $W_i$, renumbered from one, by $\sigma W_i+o+\beta_i Z\pmod1$ and reset the state to $Z$.

When unforced with at least four coordinates, use the largest index $i\in[0,20]\cap\mathbb Z$ with $p\ge p_i=(1/2+2h_i)/b$, where $h_i=-.0165+.0015i$. If none applies use ordinary, also the default at depths two and three. For a selected $h=h_i$ put $r=2h-l$. Use the successive intervals with marks
$$
 l,\quad 1/2+l,\quad 1/2+r,\quad 3/4+l,\quad 3/4+h.
$$
In order use low, seam, high, restricted high. Restricted high uses the high map and forces a direct low row next on $(j-2gy,H-2by)$ for $y=q-3/4$.

On the seam $q=1/2+t$ put
$$
 d=(L_0-2(b-g)t-1/2)_+,\quad L=L_0-2(b-g)t-d,\quad U=(1+L)/2,
$$
$$
 K=2(L_0-H+j)-d,\quad c_t=c_0-2bt-d,\quad T=(x_0+2bt+d+1/3)/2.
$$
For next input $w$, write $\theta=w+\beta_1(c+2t)$, $\phi=-2w+1/2+\beta_1(c-4t)$. Record $u=(c_t-\phi)\bmod1$ in $(0,U)$. The identity $2T=1/2+2\beta_1-c_t$ gives $\theta\equiv T+u/2+e/2$, $e=0,1$. Require $u<K$ for sheet one. Below $t=.012$ set $(a,a',k)=(-.335-.45t,-.19-1.7t,1.63)$, elsewhere $(-.36+2.8t,-.235+1.6t,1.74)$. Define
$$
 X=2T+u-1/3,\quad Y=2(c_t-u)-1/3,\quad
 F=\min(X,a+ku),\quad E=a'+ku,\quad G=\min(Y,-a-a'-k(2u-1)).
$$
For $u<L$ force an ordinary row with state $F$ or $E$ respectively, using the common floor $\max(m(F),m(E))$ except when $F\le-.04$, when each takes its own. For $u>L$ resume normal selection at $G$. Exclude equality. Apply to the inputs after $w$ the map
$$
 W_i\longmapsto \sigma W_i+o+\beta_{i+1}Z+\beta_i R_0,
$$
using the parent's low triple and $R_0=X$ below $L$, the high triple and $R_0=Y$ above. Thus the raw transformation is independent of the hidden sheet.

### Why the carries are excluded

The range checks in `prover_chart.py` use endpoints on the ordinary partition $-1/2,0,J=1/(2(b-g)),D=1/(2b),1$, every level, and vertices of polygons split at the bend of $d$, at .012 and at the defining affine switches. These tests suffice since each comparison is affine on its cell. States stay in $I$, $0<L\le1/2<K$, $F<E$, and separate floors entail $E<J, bF\le gE$. Every nonterminal starting row has floor at least $gp/2$, cap at most $1/2+bp/2$, width between .1 and 1, and direct low below its floor plus half. The restricted state is $-1/3-4y$, so the cap condition implies **exactly** $H\le B$ for that cap formula. Both new and old marks respect the same cap. Forced children always have at least two coordinates left.

Three accepted continuations with equal lengths and state sum at most zero cannot have input sum $1/2\bmod 1$ in every coordinate. Indeed the floors sum to at least zero and caps to at most $3/2$, so the phase sum is exactly half. Each phase is below its floor plus half. All three updates are low, with state sum zero, preserving the input sum. The terminal sum is less than .36, a contradiction. Call this the signed obstruction.

Use endpoint, midpoint, endpoint order and defect $q_1+q_3-2q_2$. For a torus AP of current tails we exclude a first defect of $-1$.

* Ordinary with common floor $M$ has cap at most $M+3/4$. Subtracting the floor forces the midpoint above half and the endpoints to sum to less than half. With separate floors the smaller is $m(E)$. The cap of $F$ is at most $1/2+m(E)$, forcing the midpoint to be on sheet one. In either case the branches are low, high, low. The new state sum is twice the defect plus two, hence zero. The high offset gives the signed obstruction. Terminal and restricted direct intervals have width below half.
* In an enlarged row the endpoints must sum to twice the midpoint minus one. This excludes a low midpoint. A seam midpoint forces both endpoints below $2r-l\le.135<1/6$. A normal high midpoint forces both below $1/2+l$. A restricted midpoint forces both below $1/2+r$, and at most one in the seam since $2(1/2+l)>1/2+2h$. Two low endpoints with a high midpoint give the preceding obstruction.
* For a seam midpoint the direct endpoints $s_1+s_3=2t$ have negative updated states. Their next phases $v_i$ are direct low in $(A+gs_i,B+bs_i)$. The virtual high midpoint gives $v_1+v_3+\phi\equiv1/2$. Consequently $u\equiv c_t-1/2+v_1+v_3$ with right side strictly between $L$ and $1-d$. This forces the high fold and gives $v_1+v_3+c_t-u=1/2$ as an equality of real numbers. The second raw states sum to zero and $G\le Y$ makes the effective sum nonpositive.
* For a seam endpoint, the other endpoint $s$ and restricted midpoint $3/4+y$ satisfy $s+t=2y$, $s<r$. Their direct second phases are in the preceding ordinary and restricted intervals. Virtual low gives $\theta\equiv D'=1/2-v_s-v_y$, with
$$
 T+K/2-1/2=1/2-B-H+bt<D'<1/2-A-j+gt=T+L/2.
$$
Since $-.15<D'<.4$ and $0<T+u/2<.65$, the difference from $T+u/2$ is zero or minus half. Minus half would require sheet one with $u>K$. Thus $u<L$ on sheet zero and $X=2D'-1/3$. The raw sum vanishes and $F\le X$. In both mixed cases the virtual parent states also sum to zero, cancelling both memory terms. One high offset remains, giving the signed obstruction.
* At equal seam records $t$, angular defect $-1$ implies $u_1+u_3=2u_2-1<L$, $u_2>1/2$. Doubling the AP congruence in $\theta$ gives $-1+e_1+e_3-2e_2\equiv0\pmod2$, forcing opposite endpoint sheets. Their state sum with the midpoint is at most $a+a'+k(u_1+u_3)-a-a'-k(2u_2-1)=0$. The parent states sum to 2 and the raw child states to $2X(t,0)+Y(t,1/2)=-2\kappa$. Hence the shifts cancel by $\beta_{i+1}=\kappa\beta_i$. Again the high offset contradicts the signed obstruction.

At a tied seam parent postpone the update until the angular row has been read. Its linear part is common because the bend is determined by the same $t$. Equal records preserve the AP in the remaining tails. A hidden sheet leaves the raw map unchanged. At a tied next phase across separate floors the smaller cap forces both branches low. Common floors have common switches. The forced row then resets the states identically. Thus the branches synchronize through every tied prefix. Wraps change only affine constants. The possible sheet difference in $F,E$ affects admissibility and never enters a raw tail shift. Without the terminal restriction, $(.1,.6,.1)$ at $p=1$ already gives defect $-1$ in dimension one.

**Memory invariant.** With remaining raw inputs $x_i$ renumbered from one, the current inputs have the form $W_i=\alpha x_i+\eta+\beta_i m_*\pmod1$, initially $(\alpha,\eta,m_*)=(1,0,0)$. In both types of update the first two entries become $(\sigma\alpha,\sigma\eta+o)$. The memory becomes
$$
 \sigma\kappa m_*+Z\quad\text{after one coordinate},\qquad
 \sigma\kappa^2m_*+\kappa Z+R_0\quad\text{after a seam pair}.
$$
These identities follow by substituting $W_{i+1}$ or $W_{i+2}$ and factoring out $\beta_i$. The eight primary paths use first phases .4 and .56 with respective seam offsets −.02 and .02, angular records .1 and .55, both sheets and final phases .1. The independent replay adds eight paths with first phases .42 and .562, offsets −.015 and .015, and angular records .2 and .55. The identity above proves the invariant for arbitrary path length.

### Exact operator bound

A fixed-prefix tail update preserves Haar measure by surjective integer multiplication followed by translation. Each angular sheet contributes $du/2$. Let $A_i$ integrate over the branches returning to normal selection after $i$ coordinates. The ordinary part of the witness $P$ linearly interpolates the first 5,200 integers in `chart_ordinates.txt` divided by $10^{12}$. Use the sorted union of the $1/6000$ grid in $[-1/2,p_0]$, $J,p_0$, and all $(p_i-c)/b,(c-p_i)/(2b)$. The endpoint at $p_0$ is a left limit. Use the remaining 21 scaled integers as right-continuous steps beginning at $p_i$, including 1 in the last step. The primary program generates these ordinates by rounded integer iteration. Only the checked inequalities use them. They give $0<P\le1$, nondecreasing, with $P(1)=1$ and each affine slope in $[0,6/5]$.

Write $P_i$ for successive primitives from $-1/2$. On the strip between $1/2$ and $1/2+M$ both ordinary updates have value 1 under $P$, since both $c+2M,c-4M$ and $c$ are in $[p_{20},1]$ by the ordinary endpoint tests. The strip may be clipped to the row. Thus integrate with switch at half. Set
$$
 R(z)=\begin{cases}P_1(c+bz)/2&z<0,\\
 [3P_1(c)-P_1(\max(-1/3,c-2bz))]/4&z\ge0,\end{cases}
 \quad W(z)=P_1(2m(z)-1/3)/2.
$$
For ordinary states only $A_1P=R-W$ contributes, using the floor donor in $W$. For enlarged states direct substitution gives
$$
\begin{aligned}
 A_1P&=[P_1(c+2l)-P_1(2l-1/3)]/2+[P_1(c-4r)-P_1(-1/3-4l)]/4,\\
 A_2P&=\int_l^h\int_{j-2gy}^{H-2by}P(2v-1/3)\,dv\,dy
 +\tfrac12\int_l^r\int_L^U(1+\mathbf1_{u<K})P(G)\,du\,dt,\\
 A_3P&=\tfrac12\int_l^r\int_0^L(R(F)+R(E)-S)\,du\,dt .
\end{aligned}
$$
Here $S=W(F)+W(E)$ on separate floors and $2\max(W(F),W(E))$ otherwise. For $E\le D$, the maximum floor is $\max(gF,bE-1/2)/2$ by $F<E$. Above $D$ the vertex checks give $F\ge0$, so $E$ supplies it.

To replay the integrals, split polygons by the affine comparisons. For affine argument $z$ with nonzero $u$-slope integrate $f(z)$ by the counterclockwise boundary formula $-\oint f_1(z)\,dt/z_u$ from Green's theorem. The edge mean of $f_1$ is a divided difference of $f_2$, taking the derivative for repeated arguments. The second computation triangulates and integrates twice on the unit simplex, giving determinant times the second divided difference of $f_2$ at the vertex values. Ordinary primitives use affine substitution and matching constants through $P_3$.

Put $\lambda=.5810415,\ \nu=.5810417$. The checked inequalities are
$$
 \sum_i\lambda^{1-i}A_iP\ge\lambda P,\qquad \sum_i\nu^{1-i}A_iP\le\nu P.
$$
On ordinary cells the primitive arguments avoid interior jumps by the knot list and $2m-1/3<0$. The derivative of $R-W$ is continuous inside each cell and its piecewise second derivative has absolute bound $(6/5)(b^2+g^2)/2$ for negative cells and $(6/5)3b^2/2$ elsewhere. Comparing with a parabola costs at most that bound times squared cell length divided by eight. The minimum certified lower bound across the two slacks, multiplied by $10^{12}$, rounded down, is 3278 over 5,199 ordinary cells after that deduction and 97185 over 21 levels.

On bounded Borel triples with sup norm use $\mathcal T(f,g,h)=(A_1f+A_2g+A_3h,f,g)$. The positive vectors $(P,P/t,P/t^2)$ for the two rates give lower and upper comparisons. They are bounded away from zero, so positivity, iteration and the operator norm formula give $\lambda\le\rho(\mathcal T)\le\nu$. Write $V_n(p)$ for the acceptance measure with $n$ inputs starting unforced at $p$. Returning after at most three coordinates gives $V_n=\sum_{i=1}^3 A_i V_{n-i}$ for $n\ge4$. Depths one through three have volumes between $.04(.1)^{n-1}$ and one. Comparing there and inducting gives $\lambda^nP/5000\le V_n\le100\nu^nP$.

### Transfer and structural limits

Fix block length $s$. Split all affine branches and wraps into finitely many pieces and take compact subsets retaining measure $\mu\ge\lambda^s/10000$ by inner regularity. The triangular record rows have signed powers of two on the diagonal. Stratify torus AP triples by the three pieces and the integer defect vector in physical representatives. Each stratum is compact. If a tied prefix of length $i-1$ occurs, synchronization implies identical linear parts of row $i$ on the pieces, so its real defect $e$ is constant throughout the stratum. At that tie it is integral, greater than $-2$ and different from $-1$. Hence for $\psi(q)=(q+1/8)^2$ its defect
$$
 (q_1-q_3)^2/2+2e(q_2+1/8)+e^2/2
$$
is nonnegative and vanishes exactly at equality. All records lie in $(-1/8,3/4+.0135)$, an interval of length below one.

Weight rows by successive powers of a small positive $\epsilon<1$. At the first impossible prefix length $i$, the unweighted sum through $i$ has positive minimum by compactness. Its contribution times $\epsilon^{i-1}$ dominates the bounded remaining tail for sufficiently small $\epsilon$, uniformly over finitely many strata. If full equality is possible all defects $e$ vanish identically there, giving weighted defect at least $\epsilon^{s-1}/2$ times squared endpoint record distance.

Take $m$ blocks, $d=sm$, least odd $Q$ with $Q^d\ge N$. Send integers $0\le n<N$ to coordinates $b_i+n/Q^i\bmod1$ for $1\le i\le d$. Independent uniform shifts give some choice accepting at least $N\mu^m$. At the first index where $Q^i$ fails to divide a nonzero endpoint difference the earlier inputs agree. The signed power of two is invertible modulo odd $Q$, giving record distance at least $1/Q$. A nonconstant AP thus has total height defect at least $\gamma_s/Q^2$ for some fixed $\gamma_s>0$. Bins of width $\gamma_s/(3Q^2)$ cannot contain it. The bounded block height costs $O_s(mQ^2)$ bins.

With $n_0=\log_2 N,\ \alpha_s=\log_2(1/\mu)/s$, choose $d$ nearest $\sqrt{2n_0/\alpha_s}$ among positive multiples of $s$. Since $Q<N^{1/d}+2$, binary loss is at most $\alpha_s d+2n_0/d+O_s(\log n_0)$. Take limsup in $N$ first, then let $s$ grow. This proves $C_{4c}\le C(\lambda)=\sqrt{8\log_2(1/\lambda)}$. For $x>1$ sum $2z^i/i$ over odd $i\le39$, $z=(x-1)/(x+1)$, with tail bounded by $2z^{41}/(41(1-z^2))$. At $x=1/t,2$ this gives
$$
 2.50325689499<C(\lambda)<2.50325689500,\qquad
 2.50325610148<C(\nu)<2.50325610149.
$$
The latter bounds the performance of **this rate conversion** only.

There is also an exact obstruction to simply adding a third angular sheet. Fix the parent and suppose the angular row is $kw+v\bmod1$ for a nonzero integer $k$, with the virtual high phase $-2w+d'$ recoverable from that record on a complete fibre. Neighbouring representatives differ by $1/|k|$, so $2/|k|$ must be integral. Conversely $|k|=1,2$ make the phase single-valued. Even on a partial fibre a given high phase has at most two preimages. At degree three the pair $0,1/3$ violates recovery. Any escape using more sheets must change recovery, retain additional information or alter the high map. The partial-fibre version gives a quantitative obstruction.

### A strict rate loss for higher-degree scalar replacements

Keep all levels, nonseam rules and marks fixed. At **every** seam parent allow a measurable angular rule with record $kw+v\bmod1$, where $|k|\ge3$ and $k,v$ may depend on the parent but are fixed before reading $w$. Accept any measurable part of the circle on which the virtual high phase is determined by the record and parent. After the angular coordinate the rule may return immediately to any state in $I$, or select any state in $I$ and use one forced ordinary row with an allowed floor donor. In the latter case the ordinary row retains its specified update and reset to $Z$. These choices may depend on the accepted angular input but cannot inspect future inputs. Retain the Haar-preserving tail condition and the positive three-return recursion on the original state space. Even ignoring every AP constraint beyond recovery, **every operator in this class has spectral radius below .5810408**.

On each fibre the shift by $j/|k|$ preserves the virtual high phase exactly when $|k|\mid2j$. Thus there are at most $\gcd(2,|k|)$ accepted representatives. Integrating fibre counts gives accepted measure at most $\gcd(2,|k|)/|k|\le1/2$ even if the output may fill the whole circle. An immediate return gives $P\le1$. An ordinary row discounted at $\nu$ gives at most $R(D)/\nu<1.03$, since $R$ is nondecreasing and constant above $D$, and the floor contribution is nonnegative. This bound allows the choice of return to vary with the accepted representative.

For level $h$, let $a_h$ be the displayed enlarged $A_1P$ and $b_h$ the first, restricted integral in $A_2P$. The preceding bounds limit the new seam contribution in the upper witness to $.515(r-l)/\nu$. The exact finite tests in `prover_chart.py` give $R(D)<1.03\nu$ and, at all 21 levels,
$$
 \nu P(p_i)-a_h-\frac{b_h+.515(r-l)}{\nu}>\frac1{1250}.
$$
The minimum of the 21 displayed margins, multiplied by $10^{12}$ and rounded down, is 1061295733. These tests require only $P_1,P_2$. For example, the integral of $P_1(2z-4sy-1/3)/2$ from $l$ to $h$ is the difference of $P_2$ at the lower and upper arguments divided by $8s$.

For the altered operators define $K_t=\sum_{i=1}^3 t^{-i}\widetilde A_i$ and let $E_*=[p_0,1]$. We have $K_\nu P\le P-\delta\mathbf1_{E_*}$, $\delta=1/(1250\nu)$. Every unforced ordinary starting state has a two-row direct-low path to $E_*$. Use $.09<q_1<.17$ then $.35<q_2<.4$. The smallest first cap is .175, the first update lies between $2(.09)-1/3$ and $2(.17)-1/3<p_0$, and even its smallest cap exceeds .4. Both intervals are below the low switches and above the floors. The product of the two interval lengths is .004. The second update exceeds $p_0$. Thus $K_\nu^2\mathbf1_{E_*}\ge .004/\nu^2$ on the complement. Iterating the deficit and using $P\le1$ gives
$$
 K_\nu^3P\le(1-\xi)P,\qquad \xi=\delta\,.004/\nu^2<\delta.
$$
At $t=.5810408$, $K_t^3P\le(\nu/t)^9(1-\xi)P$ with the scalar strictly below one by integer comparison. This strict inequality persists at some $s<t$. Put $U=P+K_sP+K_s^2P$. Then $K_sU\le U$, so $(U,U/s,U/s^2)$ is a bounded positive upper witness bounded away from zero for the altered companion operator at rate $s$. This proves the claimed strict loss.

The proof permits incomplete fibres and arbitrary immediate resets. It leaves open hybrid levels, extra recorded information, changes in the virtual high rule and genuinely nonlinear records.

## B. An exact obstruction for the 15-gon

Use the R4 polygon of Problem 13a, which asks for the infimum area of a convex set admitting a translation and a proper rotation of **every** unit-length planar arc. All input data used below are reproduced here. This proof is independent of the universal coverage claim.

Let $P=\{x:100 n_i\cdot x\le h_i\}$ use the following integer arrays in cyclic order.
~~~
n = [(-10000,-846),(-5278,-10000),(-4617,-10000),(-3460,-10000),
     (-2488,-10000),(10000,3581),(10000,4800),(10000,5086),
     (10000,6228),(10000,7163),(10000,8976),(10000,9685),
     (8815,10000),(-10000,1278),(-10000,871)]
h = [348027,249064,232360,206728,188074,178037,151215,148241,
     147720,150656,216915,248566,297190,376895,358451]
~~~
The consecutive line intersections are distinct and satisfy all inequalities. With normals in one counterclockwise turn and successive gaps below a half turn, these are the vertices of the bounded polygon. The shoelace formula gives
$$
 A_P=\frac{400153406513840912839222123417480227919648560858813521}
 {1617896104418218582422709600751059989045751929900000000}.
$$
For the first arc let $a=1147832/10^7,\ t=-681096/10^6,\ w=((1-t^2)/(1+t^2),2t/(1+t^2))$. Our arc starts at zero and has displacements
$$
 aw,\quad(1-2a,0),\quad aw.
$$
It is simple since the first coordinate increases strictly. Its length is exactly one since $\|w\|=1$.

**Rotation elimination.** Let $V$ be its four vertices. For $u=(\cos\theta,\sin\theta)$, the support of the rotated arc on $n_i$ equals the maximum over $x\in V$ of
$u\cdot(n_i\cdot x,\det(x,n_i))$.
Convexity suffices for the three edges. Denote this maximum by $b_i$. Translation into $sP$ is feasible precisely when every nonnegative dependence $\sum c_i n_i=0$ satisfies $100\sum c_i b_i\le s\sum c_i h_i$, by the linear inequality alternative. Indeed multiplying the inequalities proves necessity, and separation of the allowable slack orthant from the translation image gives such a dependence whenever infeasible.

Normalize nonzero dependences by $\sum c_i h_i=1$. The resulting compact polytope has vertices supported on at most three indices, since four positive coordinates admit a two-sided perturbation preserving all three equalities. No pair is parallel. For each triple in cyclic order keep the three cyclic cross products of the other normals if all are positive. They give the needed dependence up to scale by determinant expansion. There are 96 triples. For each choose independent vertices $x_i\in V$ and form
$$
 z=\frac{100\sum c_i(n_i\cdot x_i,\det(x_i,n_i))}{\sum c_i h_i}.
$$
Maximizing over the $4^3$ choices gives the support sum because the weights are positive. Thus the least scale at orientation $u$ is the support in direction $u$ of the convex hull of these points.

`prover_worm.py` obtains 4,609 distinct points and a counterclockwise hull with 34 vertices. Each hull vertex is among the points. All 156,706 edge versus point inequalities hold. For consecutive hull vertices $p,q$ all $\det(p,q)>0$, so the origin is interior. The minimum support over the entire circle equals the greatest centered disk radius. Intersecting edge half-planes shows its square is
$$
 s_*^2=\min_{p,q}\frac{\det(p,q)^2}{\|q-p\|^2}
 =\frac{1125924671221565284435614197941865357553070505193205842980758785987216}
 {1125947905603158331455574168338736214197900662699845730762922628515625}.
$$
A minimizing edge normal realizes equality. In particular
$$
 .24732437892449<A_P s_*^2<.24732437892450.
$$
Hence scaling this polygon alone can save less than .000005104 in area. The same arc also rules out any set **contained** in a translated and properly rotated copy of $sP$ with $s<s_*$. This inclusion condition matters. Area alone does not imply it.

For a negative control, number vertices from zero by the pair of lines $(i-1,i)$. The greatest squared distance is attained by indices 5 and 13 and equals
$$
 D^2=4258163700900270558690881991281/4244750157658662585574722848000.
$$
The diameter is attained by vertices by convexity in each argument. Since $A_P/D^2<.24732$, scaling to area .24732 passes the straight segment test but fails our three-segment test. This refutes a diameter-only transfer. There is no conclusion here that .24732437892449 is necessary for arbitrary shapes, or that a scale above $s_*$ covers all worms.

### Nonuniform changes to the supports

The same obstruction gives a short necessary test for independently adjusted heights. Number the normals from zero. Assign each old hull vertex $z$ its lexicographically first generating triple $I(z)$. Only 14 distinct triples occur, as checked by the prover.
~~~
016 017 018 019 (0,1,10) (0,1,11) 046 (1,11,13) (2,11,13)
(3,11,13) (4,6,14) (4,11,13) (4,11,14) (4,12,14)
~~~
A three-digit entry lists three single-digit indices. Given new supports $h'_i$ defining a polygon with interior, let $r_z=(\sum_{I(z)}c_i h'_i)/(\sum_{I(z)}c_i h_i)$. Each ratio is translation-invariant and positive by translating an interior point to zero. The new cloud includes every $z/r_z$. For the worm to fit, **at least one** of the 34 consecutive old pairs $z,z'$ must satisfy
$$
 \det(z,z')^2\le \|r_z z'-r_{z'}z\|^2.
$$
Indeed radial rescaling preserves cyclic order with angular gaps less than a half turn. The triangles from the origin to consecutive rescaled pairs cover a disk of radius at least the smallest distance to the corresponding base lines, by considering each angular sector. If all displayed tests fail this radius exceeds one, precluding the required support direction. This is a necessary test only. In particular, if all 14 weighted support ratios are strictly below $s_*$, the new cloud hull contains a uniformly expanded copy of the old hull with factor greater than $1/s_*$ by convexity and inclusion of zero. Such a shape fails **even with an arbitrarily relaxed normal 5**, which appears in none of the 14 triples. No area bound is inferred for these nonuniform changes.

### A stronger worm and a minimal set of four sides

Keep the same formula for the displacements, now with
$$
 a=114773100689/10^{12},\qquad t=-681028609760/10^{12}.
$$
Again $0<2a<1$ and $|t|<1$ ensure a simple unit arc. For its optimal scale $s_{**}$ the exact result is
$$
 \boxed{.24732437929651657568<A_Ps_{**}^2<.24732437929651657569}.
$$
In particular the old arc does not give the strongest obstruction even among these symmetric three-segment arcs. The proof uses only two positive dependences to force the new lower bound.

Write $z(i,j,k;u,v,w)$ for the preceding point formula with the listed normal indices and vertex indices in path order starting at zero. Define
$$
 p=z(4,12,14;3,0,1),\quad q=z(4,6,14;3,2,1),\quad r=z(4,6,14;1,2,0).
$$
The cloud contains $-p,-q,-r$ by replacing each path index $i$ by $3-i$. The paired vertices sum to the end of the path and the normal dependence kills the constant translation. Put $e=q-p$ and
$$
 v=\frac{\det(p,q)^2}{e\cdot e}.
$$
This formula with the displayed rational inputs is the exact value of $s_{**}^2$. To check it directly, `prover_worm.py` performs the following tests for the new and old arcs separately.

1. List $p,q,r,-p,-q,-r$ in this order, cyclically. Every consecutive pair $y,z$ has $\det(y,z)>0$ and $\det(y,z)^2\ge v\|z-y\|^2$. Equality holds only for the first edge and its antipode.
2. For all $96\cdot4^3=6144$ generating tuples check $\det(e,z-p)\ge0$. Exactly the two displayed tuples for $p,q$ attain equality. The foot parameter $-p\cdot e/(e\cdot e)$ belongs to $(0,1)$.

The first three angular gaps each lie in $(0,\pi)$ and sum to $\pi$, since they end at the antipode with sum strictly below $3\pi$. The six triangles from zero therefore cover the disk of radius $\sqrt v$ by the base-line distances. The second test gives a supporting line at exactly that distance, proving equality. The 20-digit bracket follows by comparing $A_Pv$ to the two indicated fractions. This argument uses all orientations with no mesh or rounding step.

**Which deletions preserve the minimum scale?** Precisely those retaining indices $4,6,12,14$. Sufficiency follows from the six points and containment of the original polygon. For necessity, deleting any of the four removes at least one of the only two generators on the supporting line. The smaller cloud hull cannot contain the disk's point of tangency, which lies strictly between them. Its minimum support is then strictly smaller. For a subset with no positive dependence every translation system is feasible and the infimum scale is zero. The four sides therefore form the unique minimal subset. The areas of the enlarged polygons differ from $A_P$, so this is a scale statement.

**A two-ratio necessary test.** For the new arc use the support ratios already defined, with $r_p$ from $(4,12,14)$ and $r_q$ from $(4,6,14)$. If both ratios are at most $s_{**}$, at least one strictly smaller, the arc cannot fit, however the other eleven supports change. Indeed the altered cloud contains the six points scaled by $1/s_{**}$ in its convex hull, since the respective ratios for the three pairs are $r_p,r_q,r_q$ and zero belongs to the hull. Its support is at least one. Equality could occur only along the two outward normals of the original closest edges by the strict base-line distances and the interior foot. At both of those directions one endpoint has moved strictly outwards, making the support greater than one. Compactness gives strict failure. For the original 15-gon the same two-ratio formula yields the exact change in minimum squared scale under sufficiently small perturbations of all heights,
$$
 \frac{\det(p,q)^2}{\|r_p q-r_q p\|^2}.
$$
In fact all strict tests above persist by continuity over the finite list, and the scaled pair and its antipode continue to give the bounding lines.

**Why the old point is not even locally maximal.** Hold its $t$ fixed. The two points $p,q$ are affine in $a$, since the path vertices have derivatives $0,w,w-2(1,0),2w-2(1,0)$. The same strict tests persist in an open interval, so the optimal area there is $A_Pv(a)$. Writing primes for these derivatives, the exact check is
$$
 .0000017<
 2A_Pv\left(\frac{\det(p',q)+\det(p,q')}{\det(p,q)}
          -\frac{e\cdot(q'-p')}{e\cdot e}\right)
 <.0000018.
$$
Thus sufficiently small positive changes in $a$ alone improve that obstruction. A finite scan can miss this effect. No optimality assertion is made for the refined arc.

## C. The last nonzero difference at prime-power period

Consider the bare cyclic norm question at prime-power period. Let $p$ be prime, $a,e\ge1$, $q=p^a$, $\varphi=q-q/p$, $D=T-1$ for a shift $T$ on an abelian group, and $N_q=1+T+\cdots+T^{q-1}$. On elements $x$ with $N_q x=p^e x=0$, set $L=q-1+(e-1)\varphi$. Then
$$
 D^Lx=0,\qquad D^{L-1}x=(-p)^{e-1}D^{q-2}x.
$$
The first exponent is the smallest uniform one. For a period-dividing-$q$ function $f$ take $x=Df$ by telescoping. If $p^e Df=0$, then $D^{L+1}f=0$, sharply. A different sharp exponent governs the reverse implication below.

**Proof.** Work in the universal quotient
$$
 R=(\mathbb Z/p^e)[D]\big/\bigg(\sum_{i=1}^q {q\choose i}D^{i-1}\bigg).
$$
The polynomial is monic of degree $q-1$ and equals $N_q(1+D)$ in shift notation. It annihilates $x$. For $1\le i<q$,
$$
 v_p{q\choose i}=a-v_p(i)=r,
$$
since ${q-1\choose i-1}\equiv(-1)^{i-1}\pmod p$ by dividing $(1+z)^q\equiv1+z^q$ by $1+z$. Thus $q-i\le r\varphi$, with equality only at $i=q/p$. For $r=1$ use $i\ge q/p$, and for $r\ge2$ use $r\varphi\ge q$. Also ${q\choose q/p}/p\equiv1\pmod p$, including characteristic two.

Reduce a monomial of degree at least $q-1$ by substituting the negative lower terms for $D^{q-1}$. Each branch drops degree by $q-i$, paying valuation $r$. The reduction terminates. A nonzero leaf can spend at most $e-1$ and must end at degree at most $q-2$, so starting degree $L$ is impossible. From $L-1$ equality is necessary at every step. There is exactly one path, using $i=q/p$ for $e-1$ steps. Its coefficient modulo $p^e$ is $(-p)^{e-1}$, as claimed. Monicity gives a free basis through degree $q-2$, proving nonvanishing at $x=1$ in $R$. Also $T^q-1=D N_q=0$ there.

For sharpness on functions use the regular cyclic shift on $(\mathbb Z/p^e)^q$ and $f=\delta_0$. Multiplication by $T-1$ maps the norm quotient injectively to the regular module, sending 1 to $Df$. Indeed if $(T-1)g$ is divisible by $(T-1)N_q$, cancel the monic factor in the polynomial ring. The top class therefore survives. This also explains the independent representation used for the 45 finite cases in `prover_norm.py`, covering $q=2,3,4,5,8,9,16,25,27$ and $1\le e\le5$.

**Controls.** At $q=4,e=2$, $D^4=-2D^2\ne0$ in the quotient and $D^5=0$, versus the naive sharp index 6. The converse to the prime-style implication also fails here. Take the alternating function $(0,1,0,1)$ over $\mathbb Z/8$. Then $Df$ alternates signs with order eight, $D(Df)=-2Df$, so $D^6 f=0$ but $4Df\ne0$. Outside prime powers of the chosen characteristic, the period-two vector $(1,2)$ over $\mathbb F_3$ has norm zero and $Dx=x\ne0$.

### Sharp reverse implication

For every $n\ge1$, on $N_q x=D^n x=0$ the sharp universal annihilator is
$$
 p^{a+\lfloor(n-1)/(p-1)\rfloor}.
$$
To see this, use the universal ring $\mathbb Z[D]/(D^n,F)$ with $F=\sum_{i=1}^q{q\choose i}D^{i-1}$. The order of 1 is the least positive integer clearing the denominators of $1/F$ modulo $D^n$, since multiplication by $F$ is invertible over the truncated rationals. All denominators are powers of $p$. Write $F=q(1+U)$. A term of $U$ in degree $i-1$, $2\le i\le q$, has valuation $-v_p(i)$ by the earlier binomial formula, also valid at $i=q$. Its degree is at least $(p-1)v_p(i)$, with equality only at $i=p$, by $p^r-1\ge r(p-1)$ for $r=v_p(i)$. In the geometric expansion of $(1+U)^{-1}$ the coefficient of degree $k$ therefore has valuation at least $-\lfloor k/(p-1)\rfloor$. At every multiple of $p-1$ exactly one product attains that lower bound, namely the repeated term from $i=p$, including the empty product at zero. It cannot cancel. Multiplying by $1/q$ proves the formula and the universal example gives sharpness. This recovers both directions of the prime case at $n=e(p-1)$. The prover checks 288 truncated inverse denominators separately from the forward tests.

### Every period in the reverse direction

For arbitrary $q\ge2$ the sharp universal order bound on $N_qx=D^nx=0$ is
$$
 M(q,n)=q\prod_{p\mid q,\ p\ \mathrm{prime}}p^{\lfloor(n-1)/(p-1)\rfloor}.
$$
Indeed fix any prime $p\mid q$. The coefficient in degree $i-1$ of $F/q$ is ${q-1\choose i-1}/i$, of valuation at least $-v_p(i)$. Equality holds at $i=p$, since ${q-1\choose p-1}\equiv(-1)^{p-1}\pmod p$ by multiplying the $p-1$ factors. The degree argument above now works unchanged for this prime. No denominator prime outside $q$ can occur, since division in the truncated series uses the constant coefficient $q$. Taking the least common multiple of the coefficient denominators gives exactly $M(q,n)$, achieved by 1 in the integral universal quotient. This deduction is algebraic. The 288 numerical checks cover prime powers.

Sharpness also holds for differences of periodic functions with unrestricted abelian target. In that quotient take $x=1$, $T=1+D$, and put $f(k)=\sum_{j=0}^{k-1}T^jx$ for $k\ge0$. The norm relation and $T^q=1$ give a period-$q$ extension. Its first difference at $k$ is $T^kx$, killed after $n$ further differences, and its value as a first difference at zero has exact order $M(q,n)$.

## Reproducing the finite checks

Use Python 3.11 or later with the standard library. From this directory run each of the five scripts under all three flag combinations. For example, the independent integration replay runs as follows.

~~~sh
python3 -I -B verify_collab_cw.py
python3 -I -O -B verify_collab_cw.py
python3 -I -B -W error verify_collab_cw.py
~~~

The general verifier recorded 15,257 checks, including both worm intervals, the refined six-point certificate, the conversion of each rate and the cyclic examples. The data-only integration verifier recorded 97,449 checks. It reproduced both slack floors and the eight prescribed memory paths, then checked eight extra paths. The additional degree-replacement margins use the primary program and the same independently checked primitives. The explicit derivative comparison for the first arc is a primary check. The prover additionally reran those two calculations against the peer programs’ primitives and point map, recovering floors 1061295733 at scale $10^{12}$ and 17643 at scale $10^{10}$ respectively. These two supplemental calculations have no separate peer sign-off. The four-side minimality proof compares scales at the common tangent. It does not rely on the auxiliary three-side area scan. The report gives the general proofs. The scripts test the stated finite inequalities and examples. The manifest hashes each file in this directory.

## Scope of the three vectors

* A uses torus affine maps, phase order and a positive integration operator. C uses a finite-exponent module and a polynomial relation. Doubling on the circle is surjective in every iterate, unlike the nilpotent difference above. No Witt-vector identification, BSD rank statement or progression gain follows from C.
* B uses linear feasibility for each orientation and a planar support hull. The quantifier over rotations is discharged separately for each of the two specified arcs. A volume witness cannot discharge the quantifier over all arcs, and the large external coverage and exclusion trees have not been rerun.
* The papers and status labels are local context from the comparison baseline. None of the proofs assumes external world priority or that the comparison bounds have become unconditional.
