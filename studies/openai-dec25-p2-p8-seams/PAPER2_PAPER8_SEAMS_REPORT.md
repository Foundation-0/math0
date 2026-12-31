# Triangle Euler characteristics and integral sign gluing

**Scope.** This is a deduction from the supplied December 25 TeX versions. P2 and P8 denote their one-based source lines. The [source record](source_lines.txt) contains verbatim blocks with range headers, both file hashes and full-file search indexes. The argument takes the stated theorems of P2 as inputs, including its analytic hypotheses and interpolation machinery. It does not independently certify the eight-paper program.

| Question | Verdict | Result |
|---|---|---|
| Does P2 state the three-cycle value? | `GENUINE_OBSTRUCTION` for unary deletion alone | One free constant survives. P2:860–866 explicitly leaves it open. |
| What do the full P2 rules imply? | `THEOREM_PROVED` in this report, relative to P2 | The extra term over matching is minus a trilinear spectral trace. At positive fixed energy roots the normalized twist gap ranges over $(-4,0)$ for compact edges. |
| Is the literal slot defect the twist gap? | `THEOREM_PROVED` | They differ by a known mass and width term. The literal expression has no absolute bound in terms of the three energy roots. |
| What happens at two in P8? | `RESOLVED_IN_TEXT` on each branch and at horizontal primes | The integral generator result includes both vertical branch primes. |
| Do the actual generators glue? | `GENUINE_OBSTRUCTION` | In a common integral basis the residual ratio must equal one in $\mathbb F_2[[U]]$. P8 supplies no such identity. No violation by Kato classes is inferred. |
| What do the finite sign tests prove? | `RESOLVED_IN_TEXT` for the character-table Smith factors, `THEOREM_PROVED` for the syndrome and counts | A fixed sign word lifts exactly for an affine exponent. General integral words require all the higher divisibilities. |

## 1. The triangle theorem

Use ordered axes $12,13,23$ for $A,B,C$ respectively. Here $C$ denotes the third profile. Write $C_{\rm twist}$ and $C_{\rm slot}$ for the two candidate defects. Take **any three-axis frame with the length hypotheses of P2:8090–8126**. In particular $\lambda\ge 0$ and a zero length need not mean a zero object. The constructed arithmetic example has $\lambda=1$ by P2:35904–35928.

A thickness in P2 is a function. For $x=(t,g)\in Z=\mathbb R\times G$, put $R_x=e^t$, $dx=dt\,dg$ with label probability, $\mu A=\int A$, $\nu A=\int R_x A(x)\,dx$. Use a common finite, if necessary totally imaginary, level. Write $A_\xi$ for the packet of $\sqrt R A$ at $\xi=(\rho,\gamma)$, with Fourier convention $\rho(g)^{-1}e^{i\gamma t}$. All sums below count multiplicities. Set
$$
 a^2=\mathcal E(A)=\tfrac12\sum_\xi\|A_\xi\|_{\rm HS}^2,\quad
 b^2=\mathcal E(B),\quad c^2=\mathcal E(C)
$$
with **nonnegative roots**. P2:1893–1953,4802–4812,5623–5638,8072–8088 distinguish these quantities. If $a,b,c$ instead mean three amplitudes multiplying fixed positive profiles, every trilinear quantity below is multiplied by their product, with the baseline roots and masses still required.

For a divisor $D$ having these signed seams and adjusted widths $(x,y,z)$, define
$$
 m=xyz-a^2 z-b^2 y-c^2 x,\quad
 T(A,B,C)=\sum_\xi\operatorname{Re}\operatorname{tr}
             (C_\xi^* B_\xi A_\xi^*),\qquad
 L(A,B,C)=\mu A\,\mu C\,\nu B+\mu B\,\nu A\,\nu C .
$$
The packet sum converges absolutely by the Hilbert–Schmidt bound and $\ell^2\subset\ell^\infty$. It is real trilinear. Reversing an edge also reverses its matrix by adjunction. Cyclicity and taking real parts give invariance under relabeling with consistent orientations.

**Theorem 1.** For every such $D$, including smooth signed noncompact seams of the allowed decay,
$$
 \boxed{\chi(D)=\lambda(m-T),\qquad
 C_{\rm twist}:=\chi(D)-\lambda\det M_D=-\lambda(2abc+T).} \tag{1}
$$
For effective cuts $A,B,C$ on their respective pairs, at **any top twist** $D'$,
$$
 \boxed{S:=\chi(K_{A,B,C}R(D'))=\lambda(L-T).} \tag{2}
$$
Here $L,T$ use the cuts alone. Consequently, under the literal definition in the question,
$$
 C_{\rm slot}:=S-\lambda\det M_{D'}
       =\lambda(L-T-\det M_{D'}). \tag{3}
$$
When $D'=D=D_0+A+B+C$ with unary $D_0$, (3) equals $C_{\rm twist}+\lambda(L-m)$. If subtracting cuts from a rectangle instead, apply (1) to the signed profiles $-A,-B,-C$. This reverses $T$, leaves the roots unchanged and uses the new adjusted widths. Formula (2) keeps the orientation of the increases.

**Why the distinction affects the answer.** With all widths zero and an acyclic triple slot, (3) is $-2\lambda abc$, whereas (1) is $-\lambda(L+2abc)$. The latter is strictly smaller for nonzero effective edges and $\lambda>0$.

### 1.1 What was already in P2

The introduction P2:863–866 says

> For a simple cycle with fixed seams we show that the difference  
> between $\chi(D)$ and the sum over matchings is independent of  
> the poles. We do not know its value even for a triangle

P2:9477–9486 says “The recurrence does not compute that constant.” Its determinant uses positive roots. The two oriented cycles add $2abc$, giving $\det M_D=m+2abc$. By P2:9459–9480 every signed unary increment changes $\chi$ and $\lambda m$ equally, because deleting its vertex leaves a forest. Thus
$$
 F(A,B,C)=\chi(D)-\lambda m
$$
is well defined independently of the poles. It vanishes when any packet vanishes by P2:9188–9223. Adding any function of the three seams vanishing on forests would preserve these deletion tests. This proves underdetermination **of the tests only**. On the binary cube of poles, a function killed by all edge differences is constant by connectivity, giving rank seven.

I searched all 37,905 lines for cycle, triangle, determinant, guard, slot and Euler terminology, including cross-references and the later construction. P2:7930–8001 implements the incidence rule. P2:8825–8860 computes a two-axis double slot. P2:9488–9517 removes zero-width leaves or treats bipartite graphs. P2:16447–16484,16814–16823 concerns a two-axis rank region. P2:22997–23024 needs an even number of vertices, and P2:35955–36020 uses an extra leaf or a matching. I found no later evaluation or sharp general triangle estimate stated in the text. The next estimates use additional results of P2.

### 1.2 The eight corners

For three effective edges and a unary base the alternating sum from `ix:slot` and `int:rrslot` (P2:5698–5728,8242–8254) is
$$
 S=\sum_{J\subseteq\{A,B,C\}}(-1)^{3-|J|}\chi(D_0+\sum_{j\in J}j).
$$
Every proper corner is a forest. For indicators $i,j,k$, the width product at a corner is
$$
 (x_0+i\mu A+j\mu B)(y_0+i\nu A+k\mu C)(z_0+j\nu B+k\nu C).
$$
Only the two assignments using all indicators survive, yielding $L$. Each energy correction involves at most two edges. Hence, already before computing $F$,
$$
 S=\lambda L+F,\qquad C_{\rm twist}=S-\lambda(L+2abc). \tag{4}
$$
The mixed difference of $m$ is $L$ even at an arbitrary signed base, since each quadratic energy term still omits one of the three directions. For $T$ the mixed difference is $T$ of the increments by trilinearity. This proves (2) from (1) without any forest assumption on the base.

## 2. Proof of the missing term

The proof needs a **one-sided** estimate for three compact increments with separated relative times. The estimate must hold at every signed base. This last quantifier lets us use positive interpolation on two opposite sides of a rectangle of increments.

### 2.1 An estimate near a zero packet

Let $(u,v)$ be any allowance of $C$ on axes $2,3$ (P2:5653–5688). At widths $(0,u,v)$, lower inertia on $\{1\}$ and upper inertia on $\{2,3\}$ force degree one. At $(0,-u,-v)$, interchanging the tests forces degree two. Only internal seams of a tested subset enter its allowances (P2:5744–5768). Both width choices are possible by signed pins. The two Euler signs give
$$
             |F(A,B,C)|\le\lambda(a^2 v+b^2 u).                 \tag{5}
$$
The rotated bounds hold as well. In particular $\lambda=0$ gives the formula immediately.

Write $\Psi=F+\lambda T$. Suppose one packet is represented by balanced functions tending to zero in the norm $\|\cdot\|_{\eta,k}$ of P2:1919–1926,8674–8707, increasing $k$ to at least two, with $0<\eta<1/2$. The **first** conclusion of `int:rrpacket` supplies allowances tending to zero. Two integrations by parts and P2:1852–1859 bound the packet square norm by a constant times the squared test norm. Thus $\Psi$ tends to zero if the other two packet norms stay bounded. This conclusion does not assume continuity of the frame or that $F$ already factors through packets.

Hereafter an effective compact increment approximating a desired signed packet means the following. Apply `int:padding` (P2:2275–2311) to a balanced representative on a chosen half-line, with output decay $B_0>1/2$. Convert to a thickness and cut off smoothly at radius $N$, with derivatives uniformly bounded at each fixed order. The balanced discarded tail tends to zero in the indicated weaker norm. The resulting increments have bounded packet norms and the difference packet has a small representative. This is the cutoff argument of P2:2372–2397,8713–8730. No exact compact interpolation is being assumed.

### 2.2 Correlation on the remaining pair

Fix smooth compact effective increments $A,B,C$ and set
$$
        D_{AB}(y)=\int_Z R_x A(x) B(xy)\,dx,\qquad y\in Z.
$$
This is a smooth compact effective profile on $23$. With absolute labels as in Rule 4, $x=x_1x_2^{-1}$, $y=x_2x_3^{-1}$, hence $xy=x_1x_3^{-1}$. Changing variables $z=xy$ gives
$$
 \mu D_{AB}=\nu A\,\mu B,\qquad \nu D_{AB}=\mu A\,\nu B,\qquad
 (D_{AB})_\xi=B_\xi A_\xi^* .
$$
Indeed $\sqrt{R_y}D_{AB}(y)$ integrates the product of the two balanced functions at $x,xy$. Since $\rho(x^{-1}z)^{-1}=\rho(z)^{-1}\rho(x)$, the order matters. Thus $T=2Q(\sqrt R D_{AB},\sqrt R C)$ for the real polarization of P2:1904–1913. When the two profiles are disjoint, P2:2179–2190,2444–2474 gives
$$
 L-T=\sum_v I_v(D_{AB},C).                                    \tag{6}
$$
For positive time separation the right side is
$\int D_{AB}(y)V_C(y)\,dy$, with $V_C=\sum_v\beta_v V_v$ of P2:8485–8548. The correlation is used to evaluate an integral. It need not itself satisfy the guard inequality.

### 2.3 Domination by a pin

Use lower-case $r,s$ for pieces of $A,B$. Let $G$ on $23$ guard $r,s$ and be disjoint from $C$. Let a pin divisor $P$ on axis 3 guard $G,C$, of mass $p$. For any base $D_*$ we claim
$$
 \Delta_r\Delta_s\Delta_C\chi(D_*)\ \le\ \lambda\,\nu r\,\mu s\,p. \tag{7}
$$
Changing the base poles does not affect the left side by unary independence of $F$ and the mixed difference of $m$. Raise the poles so every corner used below is wide, including the ones involving auxiliary cuts. Only finitely many twists are involved and each seam has an allowance. Denote the top twist by $D'=D_*+r+s+C$ and the section object there by $V$. Write $V_E$ for the image from $D'-E$.

On wide corners the top cohomology of any slot is its degree-zero quotient, by the model in P2:5845–5866. Naturality and the guard definition P2:5774–5815 give
$$
 V_G\subset V_r+V_s,\qquad V_P\subset V_G+V_C
      \subset V_r+V_s+V_C.
$$
For example the map from $V(D'-G)$ to the double quotient factors through the double slot at $D'-G$, whose increase is zero on cohomology. The second inclusion uses $G,C$ exactly the same way. Hence $H^0 K_{r,s,P}$ surjects onto $H^0 K_{r,s,C}$ at $D'$.

The forest bound P2:6424–6451 makes $K_{r,s,P}$ concentrated in degree zero. If $P$ has several pin components it is still a single unary cut. At wide corners $K_{r,s}$ has only degree zero, since it is a forest and totalization has no positive degree. Thus $K_{r,s,C}$ has only degrees $-1,0$. Its Euler length is at most the length of its degree-zero quotient. Finally a pin increment at 3 changes $\chi$ by $\lambda p(w_1w_2-\mathcal E(p_{12}))$ by P2:9459–9476. Taking the $r,s$ differences gives $\lambda p\,\nu r\,\mu s$, proving (7). In particular this step requires no assertion of regularity for a three-cycle.

### 2.4 Localizing the pin estimate

Let $K$ be the set of time differences $t_B-t_A$ from the two compact time supports. Suppose $\operatorname{dist}(K,\operatorname{supp}_t C)>0$. Then
$$
       \Delta_A\Delta_B\Delta_C\chi(D_*) \le \lambda(L-T)        \tag{8}
$$
for every signed base. The zero increment cases are immediate. Here are the uniformity details.

1. For mesh $\delta>0$ split $A=\sum_i r_i$, $B=\sum_j s_j$ by positive smooth partitions of unity, separating labels and using intervals of diameter at most $\delta$. Divide each piece into further equal pieces to make its height at most $\delta$. Their numbers may depend on $\delta$. For $r=r_i,s=s_j$ all possible relative labels $y$ have one group coordinate and times in an interval of diameter at most $2\delta$.
2. Take a smooth cutoff equal to one on this closed interval and supported within its $\delta$-neighborhood, on this label only. Multiply by $2e^{\max\operatorname{supp}_t A}\delta$ to obtain $G$. In vertex 2 units the rule requires at most $e^{t_x}(r(x)+s(xy))$ when both are positive, so P2:5806–5815 applies. This $G$ is disjoint and uniformly time-separated from $C$ for small mesh.
3. For $G,C$ use the local cost P2:2491–2539 on ordered pair $23$. The argument at P2:8602–8640 gives a pin on 3 with
$$
 p_{ij}\le V_C(y)+o(1)
$$
uniformly for every $y$ in the possible difference set of that piece pair. To check the rescaling of the argument, $G$ has height and diameter $O(\delta)$ on a fixed compact time set. At infinity choose a point $\sqrt\delta$ from the active $G$ point toward the opposite coordinate. The gap is uniformly positive in chart coordinates. The $G$ integral is $O(\delta^{3/2})$ and the $C$ integral differs from $V_v$ by $O(\sqrt\delta)$. At finite places there is at most one $G$ point per orbit. Displacements to $C$ have $m\ne0$ and $|m|\log q$ bounded, hence finitely many possibilities. The cap on the $G$ term is $O(\delta)$ and the other capped terms are bounded by $V_v$. Equal-time ramification is absent here. Taking suprema and using uniform continuity on the fixed separated neighborhood gives the displayed estimate, also at labels with no active pairs. The number of places is bounded independently of the subdivision, and a width-zero pin is permitted.
4. Telescope the two increments over the rectangular grid of pieces. Each term is (7) at a translated base. Integrate the bound on $p_{ij}$ against $D_{r_i s_j}(y)\,dy$, whose mass is exactly $\nu r_i\,\mu s_j$. Summing gives
$$
 \Delta_A\Delta_B\Delta_C\chi(D_*)
 \le\lambda\int D_{AB}(y)V_C(y)\,dy+o(1)\lambda\nu A\,\mu B .
$$
The error is paid per unit of mass, independently of the number of pieces. Let $\delta$ decrease to zero and use (6).

In particular, since the third differences of $m$ and $T$ are $L$ and $T(A,B,C)$, respectively, (8) proves
$$
               \Delta_A\Delta_B\Delta_C\Psi\le0                 \tag{9}
$$
under the separation just stated. A bound on an auxiliary guard’s *total* mass without this localization would not give (9).

### 2.5 Three cancellations remove all separation conditions

Write $(p,q,r)$ for an **arbitrary signed base** on $12,13,23$. In this paragraph $\Delta_U^{ij}$ means increment only the indicated pair. This notation prevents confusing the two-dimensional rectangle below with two increments on the same seam.

**Third pair.** Fix compact effective $A,B$ on the first two pairs. Put
$H(r)=\Delta_A^{12}\Delta_B^{13}\Psi(p,q,r)$. Choose a half-line to the right of $K$ with a positive gap. By §2.1 there are compact effective $C_N$ on that half-line approximating the packet of $-r$. Equation (9) gives $H(r+C_N)\le H(r)$. At each of the four corners on the left the third packet has a small representative. Hence $H(r+C_N)\to0$ and
$$
                  \Delta_A^{12}\Delta_B^{13}\Psi(p,q,r)\ge0      \tag{10}
$$
for every base and all such $A,B$. No separation of $A$ from $B$ was needed.

**Lower bound.** Choose compact effective $U_N,V_N$ approximating the packets of $-p,-q$ on their respective pairs. Apply (10) at $(p,q,r)$. In
$$
 0\le \Psi(p+U_N,q+V_N,r)-\Psi(p+U_N,q,r)
       -\Psi(p,q+V_N,r)+\Psi(p,q,r)
$$
each of the first three terms tends to zero by (5) and §2.1. Thus $\Psi(p,q,r)\ge0$.

**Upper bound.** Now choose $U_N$ approximating **$+p$** and keep $V_N$ approximating $-q$. Apply (10) at $(p-U_N,q,r)$, which need not be effective. This gives
$$
 0\le \Psi(p,q+V_N,r)-\Psi(p,q,r)
       -\Psi(p-U_N,q+V_N,r)+\Psi(p-U_N,q,r).
$$
Only the negative occurrence of the desired value survives. Hence $\Psi(p,q,r)\le0$. In both applications the argument proving (10) takes its limit for a fixed pair of increments first. No uniform limit over growing auxiliary supports or exchange of limits is needed. This proves (1) and finishes Theorem 1.

## 3. What guards and contacts can determine

**Guard counts require a definition.** P2:5774–5777 lists the technical “contacts”. An incident pair on different seams of a triangle falls outside that list and is subject to Rule 4. Rule 4 is sufficient for being a guard. Its converse is not an axiom. The following distinctions cover the proposed counts 0, 1, 2, 3.

| Meaning of one active flag | Feasible counts or inference |
|---|---|
| The actual opposite edge passes the numerical Rule 4 test | For three nonzero compact effective edges, only 0 or 1. In either case (1)–(3) apply. |
| Some external Rule 4 majorant is available on that pair | Always 3. One can dominate the bounded sums on each compact difference set by a smooth plateau. |
| A certified guard $G$ for an incident pair also has $0$ guarding $G$ and the remaining edge | With 1, 2 or 3 supplied certificates the slot is acyclic. With 0 supplied certificates use (2). Failure to find a certificate proves no nonvanishing. |
| Any cohomological guards without a separation test | The count provides no such inference. Increasing by the opposite cut on its own cone is already null-homotopic. |

Indeed any two nonzero incident edges can be simultaneously active by independently choosing their relative labels through the common vertex. An actual third edge passing Rule 4 must then be positive. At that same triple of labels two of the three common-unit thicknesses cannot each dominate the sum of the other two. With no closing active triple, no actual edge passes. None of this asserts that every formal mask of certificates is realizable independently.

**Acyclicity.** Let $G$ guard $A,B$ and let $0$ guard $G,C$. The identity on $H^* K_{G,C}$ is zero. Increasing by $G$ on $K_C$ is a quasi-isomorphism at every twist and remains so after $K_A,K_B$ by P2:5706–5712,5853–5857. On the other hand the cone of the $C$ increase on $K_{A,B}$ has, in each degree, a two-step filtration by cokernel and kernel. A $G$ increase kills both graded pieces. Two consecutive increases kill the entire cohomology, and are also an isomorphism. Thus the triple slot vanishes. P2:6130–6160,6433–6441 also give derived vanishing of the guard after further cuts. A guard coinciding with $C$ does not give this argument.

**Local contact classification.** When $D_{AB}$ and $C$ are disjoint, (2) and (6) give $S=\lambda\sum_v I_v(D_{AB},C)\ge0$, including equal-time finite inertia terms. For $\lambda>0$ this is zero exactly when all the nonnegative contact integrals vanish. In the presence of positive contact it computes the length difference, including its size, from the weighted profiles. For overlapping profiles the off-diagonal integral in (6) need not even converge. Use the polarized spectral formula (2) in this case. Explicitly, $S$ has the sign of $L-T$ for $\lambda>0$. A zero Euler characteristic alone does not prove acyclicity.

**Homology at any twist.** Put $Y=K_{A,B}R$, $f_j:H^jY(D'-C)\to H^jY(D')$. P2:6433–6441 confines $Y$ to $[0,1]$. The cone gives
$$
 H^{-1}K=\ker f_0,\quad
 0\longrightarrow\operatorname{coker} f_0\longrightarrow H^0K
 \longrightarrow\ker f_1\longrightarrow0,\quad
 H^1K=\operatorname{coker} f_1.
$$
Thus $S=\ell\operatorname{coker} f_0-\ell\ker f_0+\ell\ker f_1-\ell\operatorname{coker} f_1$. When all corners are wide let $U,V,W$ be the three single-cut images inside the top section object $X$. Monicity and the two-edge forest bound identify the pair images with intersections (P2:5715–5728). Then the Mayer–Vietoris description is
$$
 H^0K=X/(U+V+W),\qquad
 H^{-1}K=\frac{W\cap(U+V)}{(W\cap U)+(W\cap V)} .
$$
Indeed $f_0$ is the map from $W/((W\cap U)+(W\cap V))$ to $X/(U+V)$. Three distinct lines in a plane give length one in degree $-1$ and zero in degree zero. This last finite diagram illustrates a possible algebraic error in dropping the kernel. It is not claimed to extend to a P2 frame.

### 3.1 All three signs of the slot actually occur

For $\lambda>0$, take label-independent smooth bumps $A=B$ positive on $(-h,h)$ and zero outside. Put $D_1=D_{AB}$, which is positive on $(-2h,2h)$. With $C=D_1$, (2) gives
$$
              S=2\lambda(\mu D_1\,\nu D_1-\mathcal E(D_1))<0
$$
for small $h$. In fact Cauchy–Schwarz bounds the product by $4h e^{4h}\|\sqrt R D_1\|_2^2$, whereas P2:2023–2032 gives a fixed positive lower constant for the energy on a fixed containing interval. With $C=D_2$ a nonzero nonnegative bump far to the right, (6) gives $S>0$ by the identity-label archimedean density. Thus $C=D_1+tD_2$ for $t>0$ gives all three signs, with the zero at $t=-S(D_1)/S(D_2)$ by linearity in that cut. All these profiles for $t>0$ have identical positive sets. Rescaling each edge to any prescribed positive root preserves the signs. There is no internal numerical guard in this family. The far component rules out $A,B$ as guards, and for $y$ near $2h$ the integral defining $D_1(y)$ is bounded by the supremum of the required common-unit sum times the vanishing length of the overlap in $x$. Hence no fixed multiple of $C$ covers that sum. The far component also gives a nonzero contact contribution. For the zero Euler example one may see non-acyclicity directly at wide twists. The quotient by the three images surjects onto the corresponding quotient for the subcut $tD_2\le C$ at the same top twist. The latter has positive Euler length and only degrees $-1,0$. Choose all the finitely many corners wide.

**One internal numerical guard.** If the opposite edge itself is a guard, the maps $f_j$ above vanish, so the four kernel and cokernel terms reduce to the lengths of the source and target groups. This still need not determine the answer from the count. In the bump example add a small positive multiple of a compact smooth plateau equal to one on $[-2h,2h]$ to $D_1$. The sign at $t=0$ stays negative by trilinearity. The slope in $t$ stays positive. Choose a closed positive interval of $t$ containing both signs and normalize $C$ to a fixed root. On the compact interval of parameters its minimum on $[-2h,2h]$ has a uniform positive lower bound. Taking that fixed root sufficiently large makes $C$ a Rule 4 guard for $A,B$ throughout. Now there is exactly one internal numerical guard, with all three signs of the slot still possible at the same three roots.

**Even both endpoint masses do not suffice.** Work over $\mathbb Q(i)$ with nontrivial character $\varepsilon$ of $C_2$. Take a real even nonnegative smooth compact bump $u$ positive on a symmetric interval and put $h=u*u$ on time. Use balanced functions
$$
 f_A=f_B=h(t)(1+\delta\varepsilon(g)),\qquad
 f_{C_\pm}=h(t)(1\pm\delta\varepsilon(g)),\qquad 0<\delta<1.
$$
All three active supports coincide, and the two choices for the last edge have identical masses and energies by character orthogonality. Still
$$
 T(A,B,C_+)-T(A,B,C_-)
       =2\delta^3\sum_{\gamma\in\mathcal Z_{\varepsilon}}\widehat h(\gamma)^3>0 .
$$
Indeed $\widehat h=|\widehat u|^2\ge0$ and compact packet injectivity applied to $h\varepsilon$ forces at least one nonzero entry. Thus actual smooth profiles at a fixed level, with the same local chart and orbit incidence, can be distinguished by the weighted trace. In the finite two-label analogue in the verifier, $(1,2),(1,2)$ against $(1,2)$ or $(2,1)$ gives $S=1/4$ or $-1/4$. The latter values use the toy spectrum only.

### 3.2 Sharp energy bound and the range

**Theorem 2.** For $\lambda abc>0$,
$$
 |T|\le 2abc,\qquad -4\le C_{\rm twist}/(\lambda abc)\le 0,\qquad
 |S-\lambda L|\le 2\lambda abc.                               \tag{11}
$$
Both endpoints of the first two ranges are sharp. In the compact nonzero case both inequalities for the twist are strict and every interior value occurs. At $\lambda abc=0$ the twist gap vanishes. These statements concern the positive-root determinant of P2, independent of the choice of unary poles.

**Proof.** A factor $\sqrt2$ would be lost by treating every complex coordinate as independent. In fact each individual matrix has operator norm at most its entire real packet's energy root. For $A$ there are three cases.

* If $(\rho,\gamma)$ and $(\bar\rho,-\gamma)$ differ, their equal squared norms both occur in $2a^2$.
* At a self-dual central coordinate of orthogonal type the global root number is $+1$ by the [Fröhlich–Queyrut theorem, stated here on page 3](https://www.math.iitb.ac.in/~anand/imrn08.pdf#page=3). The functional equation gives even order, so a nonzero contribution has multiplicity at least two.
* For symplectic type the central matrix commutes with a representation-preserving antiunitary $J$ satisfying $J^2=-1$, since the profile is real and the frequency is zero. So does its positive square $A_\xi^*A_\xi$. A top singular vector and its $J$-image are orthogonal and have the same singular value. Thus $\|A_\xi\|_{\rm HS}^2\ge2\|A_\xi\|_{\rm op}^2$.

The last two cases exhaust self-dual irreducibles. Indeed a unitary intertwiner with the conjugate gives an antiunitary commuting with the representation. Its square is scalar by irreducibility and real by commutation with the antiunitary, hence $+1$ or $-1$. This uses only the usual reality dichotomy in addition to the cited global sign theorem. Therefore
$$
 |T|\le\sup_\xi\|A_\xi\|_{\rm op}\sum_\xi\|B_\xi\|_{\rm HS}\|C_\xi\|_{\rm HS}
       \le 2abc .
$$
For compact nonzero $A$, equality of the supremum with $a$ would force all its packet energy onto a single conjugation orbit, since the summable squared norms attain their positive maximum. A compact balanced function with this finite frequency support in its packet must vanish. Apply a nonzero real polynomial in a nonzero time translation killing those finitely many phases. The result is compact with zero packet and vanishes by P2:2023–2032. Distinct translates of a nonzero compact function are linearly independent, by looking near an extreme support point. This proves strictness.

For sharpness choose a simple nonreal zeta zero on the critical line, which exists by [Bui, Conrey and Young, Theorem 1.1](https://arxiv.org/pdf/1002.4127#page=1). Use P2:8894–8951 at trivial type and P2:8960–8979 for a balanced time translation. The effective smooth seam has unit entries at a conjugate pair up to phase and energy one. Three such translates give $T=2\cos\theta$ for arbitrary relative phase. These realizations can be noncompact. Compact effective cutoffs converge in packet norm, and renormalizing the roots gives arbitrarily close approximations to both endpoints. For any interior target take two such triples on opposite sides, add arbitrarily small common smooth positive bumps on a common open interval strictly containing all supports, zero outside its closure, and renormalize. Interpolate componentwise by convex combinations, renormalizing continuously. Each component stays nonzero by compact packet injectivity. The intermediate value theorem gives the exact target. The profiles along the path have the same sets of active labels and times. The common interval may be taken symmetric, so pair differences extend strictly beyond the third interval and no internal numerical guard is possible. This also shows why a table of discrete contacts and roots cannot recover (1). A single real number $T$ suffices and is recovered from the answer when $\lambda>0$.

**Literal bound.** At fixed cut roots and variable unary widths (3) is unbounded in both directions for $\lambda>0$, by taking all widths to $+\infty$ or $-\infty$. Even fixing zero widths and using the cuts as the three seams, it is unbounded above. Add $N$ times a nonzero effective null seam to $A$, possible by P2:2283–2311 with zero target packet and a positive lower bump. Both masses grow, while the packet is unchanged. For each $N$ truncate far enough that the packet error and both mass errors are below $1/N$, then restore the original positive root by scaling. The resulting compact edges have $L\to\infty$ and bounded $T$. At fixed mass correction and determinant, (11) always gives the enclosing interval centered at $\lambda(L-\det M)$ with radius $2\lambda abc$. Joint attainability with arbitrary prescribed masses is not asserted.

### 3.3 The numbers $-2abc$ and $-2$

For $\lambda=1$ the full twist gap is $-2abc$ exactly when $T=0$. At unit roots this is $-2$, realized by the interior-value construction. More generally the full gap is $-2$ exactly when $\lambda(2abc+T)=2$. For an acyclic triple, $T=L$, so tune the overall amplitude product to $2/(\lambda(L_{\rm base}+2a_{\rm base}b_{\rm base}c_{\rm base}))$ if desired. For the **literal slot expression**, acyclicity gives $-\lambda\det M_{D'}$. At zero widths with the cut roots on $D'$ this is $-2\lambda abc$, including $-2$ when $\lambda abc=1$.

For a concrete separated example use a prior construction with $F=\mathbb Q(i,\sqrt2)$, labels in $V_4$, complex conjugation 1 and $r=1/64$. Use balanced even positive bumps of radius $r$ on label 0 at time zero for $A=B$ and label 2 at times $\pm8r$ for $C_0$, normalizing both masses to one on each edge. Set $C=qC_0$. A label-0 plateau of thickness $4\|A\|_\infty$ on $[-2r,2r]$ tapered to zero within $[-3r,3r]$ guards $A,B$ since $2e^r<4$. No archimedean chart has both labels. Gaps in $[4r,12r]$ exclude zero and every nonzero multiple of $\log p$ at finite places, so zero meets the costs (P2:2424–2436,2491–2539). With $e,f$ the roots of $A,C_0$, zero adjusted widths and $\lambda=1$ one obtains
$$
       S=0,\quad \chi(D)=-2q,\quad C_{\rm twist}=-2q(1+e^2 f).
$$
Thus $q=1$ gives Euler value $-2$ and $q=(1+e^2 f)^{-1}$ gives twist gap $-2$.

## 4. P8 and the prime above two

I searched all 18,051 lines for the prime, Kato, sign, phase, parity, gluing, equivariant congruences, character tables and Smith forms. The most relevant later comparison is in the multiquadratic point-lattice section. It has different hypotheses and a different integral lattice.

### 4.1 What P8 proves

P8:658–665 already distinguishes the statements. In `cyclotomic:main` P8:8754–8767 the first sentence begins

> At every height-one prime $\mathfrak p$ of $\Lambda$, excluding  
> those containing two, $\mathbf H^1(T)_{\mathfrak p}$ contains

The assertion is containment of $Z(f,T)_{\mathfrak p}$ with the length of the quotient equal to that of $\mathbf H^2(T)_{\mathfrak p}$. The second sentence states integral branch generation. P8:8769–8779 explicitly says

> for these newforms. At two the determinant assertion includes  
> the vertical prime on each parity quotient.

and

> has image the pairs congruent modulo two. We leave open the  
> corresponding gluing congruence for the generators in a common  
> integral trivialization.

| Part of the proof | What it controls |
|---|---|
| P8:8700–8748 | $\Lambda=\mathbb Z_p[[\mathbb Z_p^\times]]$, the cyclotomic cohomology, Kato's rational zeta submodule, and the determinant of the fiber of restriction at infinity. At two the sign is imposed by a quotient. |
| P8:8781–8821,8852–8895 | Kato's Euler-system inequality has a possible local correction. The primitive real boundary vector $y$ pairs with $x=(z-\delta cz)/2$. Its half-integrality is compatible with $y\wedge x=y\wedge z$. The section begins in rational cohomology. |
| P8:8897–8922,8960–9012,9094–9112,9144–9153 | Power tests and finite-character norms play different roles. Sign projections work after inverting $p$ even at two. The horizontal analysis includes $p=2$. |
| P8:9383–9447 | A norm valuation is computed for each parity. At two there is just one $\tau$ per parity. Applying the branch lemma proves both separate integral generator assertions. |
| P8:9449–9493 | Cancellation of real boundary and support terms is justified away from $(p)$ for all $p$ and also at $(p)$ for odd $p$. At two the last passage to the tower is after inverting two. |
| P8:9496–9522 | The ordinary Selmer comparison retains the horizontal result at two. Its sequence is exact up to factors of two. The supersingular signed statements here concern odd primes. |

Thus the length theorem includes the horizontal height-one primes at $p=2$. At odd coefficient primes, two is already a unit. P8:9478 specifically observes that the layers are totally imaginary from $\mathbb Q(\mu_4)$ on. There is a real failure of integral splitting, but no exhibited arithmetic counterexample to gluing. Nor is P8 claiming the excluded case as part of Kato's stated conjecture. P8:8700–8702,8769–8771 gives its scope.

Other occurrences of two include the trace and primary-group constructions P8:8515–8529,8613–8626,8682–8696 and a dyadic unit test over $\mathbb F_{32}$ at 14864–14896. They do not compare the two cyclotomic sections. P8:118–128,2792–2813,4251–4281 also separates the phase of a complex leading coefficient, its analytic recovery or special arithmetic cases, and the integral equivariant Tamagawa number conjecture. A sign choice in characteristic zero is invisible modulo two. Recovering complex phases alone would not solve the integral comparison.

### 4.2 The precise remaining congruence

Put $R=\mathbb Z_2[[U]]$, $A=R[c]/(c^2-1)$ and $B=R\times R$. Use the **same** integral trivialization when comparing branch coordinates. As $R$-modules there is an exact sequence
$$
 0\longrightarrow A\xrightarrow{\iota}B
 \xrightarrow{(x,y)\mapsto\bar x-\bar y} R/2R\longrightarrow0,
 \qquad \iota(a+bc)=(a+b,a-b).                                \tag{12}
$$
Indeed $2$ is regular and the unique inverse on the image is $a=(x+y)/2$, $b=(x-y)/2$. A compatible pair of units lifts to a unit, since their inverse pair is compatible too. For units the complete obstruction is
$$
        \omega(f_+,f_-)=\bar f_+\,\bar f_-^{-1}
                  \in \mathbb F_2[[U]]^\times,\qquad
        \text{gluing}\iff\omega=1.                             \tag{13}
$$
Every such residual unit occurs for some abstract pair. A common change of basis by an $A$-unit leaves (13) invariant. Independent changes by two branch units need not. Equivalently one needs the induced identification of the two reduced lines, followed by equality of the reduced sections. This is the minimal matching datum for free lines. No extra choice of lift is needed over $R$.

By the principal ideal theorem, the only height-one prime of $A$ over two is $\mathfrak q=(2,c-1)$, since $A/2A=\mathbb F_2[[U]][c]/(c-1)^2$ has that unique minimal prime and $2$ is regular. Localizing (12) gives cokernel $\mathbb F_2((U))$ of length one, and the split ring becomes $R_{(2)}\times R_{(2)}$. Thus even the local lattice remembers the residue. One residue-field coordinate here represents a whole series for integral branch units. A pair $(1,1+U^d)$, $d\ge1$, passes both unit tests and every coefficient comparison below degree $d$ but fails (13). A fixed finite jet cannot certify the general comparison.

There is a cohomological manifestation already in modules. The quotient $A\to R$ sending $c$ to $1$ has no $A$-linear section. An invariant lift of $1$ would be $a(1+c)$ with $2a=1$. In the sign module $R_-$ a cyclic 1-cocycle can take any value on $c$, and coboundaries take values $-2r$, so $H^1(C_2,R_-)=R/2R$. This calculation explains the algebraic obstruction to integral projectors. It does not compute an arithmetic Kato class. Even proving (13) for a common determinant line would still require justifying the lattice comparison, cancellations and length deduction at the nonsplit localization. In particular the split discrete-valuation argument at P8:9449–9482 cannot simply be repeated there.

### 4.3 Exactly what $32/64$ counts

For $R_{m,d}=(\mathbb Z/2^m)[U]/(U^d)$ with $m,d\ge1$, a unit has odd constant term. Each of the $d-1$ remaining coefficients supplies one independent parity comparison for an ordered pair of units. Solving $2b=x-y$, $a=x-b$ coefficientwise gives
$$
 \#\text{pairs}=2^{2md-2},\qquad
 \#\text{liftable}=2^{2md-d-1},\qquad
 \#\text{preimages per compatible pair}=2^d .
$$
The kernel consists of $(-b,b)$ with $2b=0$. The lifted elements are units because their augmentation is a unit and the reduced augmentation ideal is nilpotent. At $m=d=2$ the answer is **32 of 64**, with **four** preimages per compatible pair. The example $(1,1+U)$ fails, while $(1,1+2U)$ lifts. The count comes from a finite experiment. P8 states the integral image condition.

In general one nonzero binary linear equation on $n$ independent bits leaves $2^{n-1}$ of $2^n$ by rank-nullity. Here this applies for $d=2$. For larger $d$ the fraction is $2^{-(d-1)}$. A full additive syndrome for the unit test is the difference vector of the $d-1$ nonconstant residues. For a *unique preimage modulo $2^m$* one also needs $d$ bits selecting the kernel fiber, for example the top bit of each coefficient of $b$. One extra bit of precision in each coefficient of $x-y$ also suffices. This is a different requirement from testing existence.

## 5. Integral Walsh gluing

Let $V=\mathbb F_2^k$, $N=2^k$ and $H_{x,s}=(-1)^{x\cdot s}$. Fix the character labels. These extra channels model the elementary abelian group ring. P8's cyclotomic torsion at two has only one involution.

### 5.1 General integral entries

**Theorem 3.** For a coefficient ring $R$ with $2$ regular, the following are equivalent for $y\in R^V$.

1. There exists an integral $a$ with $Ha=y$.
2. Every entry of $Hy$ belongs to $NR$.
3. Index vertices by subsets and write $d_S(y)=\sum_{J\subseteq S}(-1)^{|S|-|J|}y_J$. Then $d_S(y)\in 2^{|S|}R$ for every $S$.

The lift is uniquely $Hy/N$. Orthogonality $H^2=NI$ follows by flipping one bit where two characters differ. For the last test expand each column on the Boolean cube as $\prod_{i\in s}(1-2x_i)$. Its squarefree monomial coefficients are $(-2)^{|S|}\mathbf1_{S\subseteq s}$. The map to monomial coefficients is the unimodular subset difference matrix, and the matrix $\mathbf1_{S\subseteq s}$ is unitriangular in size order. Hence the cokernel is exactly
$$
          \bigoplus_{\varnothing\ne S\subseteq[k]} R/2^{|S|}R.  \tag{14}
$$
The same diagonalization gives the image test (3) even with 2-torsion, when (2) alone may lose information. Over $\mathbb Z/2^m$, each coordinate contributes $\min(m,|S|)$ bits of kernel ambiguity and the same number of obstruction bits.

P8 itself contains this Smith form. See P8:14283–14323,14390–14410, especially

> This two-by-two matrix has Smith form $\operatorname{diag}(1,2)$.  
> Tensoring the unimodular row and column operations gives  
> $2^j$ once for each choice of $j$ of the $m$ factors.

The point-lattice membership test P8:14458–14498 is exactly $H(a_\chi u_\chi)\equiv0\bmod N$ under its hypotheses. Neither the local freeness there nor a comparison of dyadic point coordinates supplies the missing common Kato trivialization.

**Minimality.** Pairwise lifts for all pairs, or along any connected spanning graph, mean all $y_x$ agree modulo two. In monomial coordinates this makes every nonconstant $d_S$ even. The remaining obstruction over $\mathbb Z$ is
$$
            \bigoplus_{|S|\ge2}\mathbb Z/2^{|S|-1},\quad
            [y]\mapsto (d_S(y)/2\bmod 2^{|S|-1})_S .
$$
All residues vary independently by the same unimodular changes. A complete additive syndrome after the pair tests therefore needs exactly $k2^{k-1}-(N-1)$ bits for $k\ge1$. It first has one bit at $N=4$, namely $(y_{11}-y_{10}-y_{01}+y_{00})/2\bmod2$. At eight channels the entries all one except a single five satisfy every two-dimensional check modulo four, yet the last difference is $\pm4$ modulo eight. The residual group is generally not an $\mathbb F_2$-vector space. These bit minima distinguish all cosets, as any homomorphic test with the correct kernel must. A yes/no verdict alone can always be stored in one bit.

### 5.2 Sign-only inputs and the exact binary obstruction

**Theorem 4.** Let $y_x=(-1)^{f(x)}$ with $f:V\to\mathbb F_2$. Every pair lifts over the integers. Global integral gluing is equivalent to each of the following conditions.

* $y$ is a signed column of $H$, so the unique lift is a signed coordinate vector.
* $f(x)=b+\ell(x)$ with $\ell$ linear over $\mathbb F_2$.
* Every coordinate square has XOR zero.
* The normalized 2-cochain
$$
          \sigma_f(x,y)=f(0)+f(x)+f(y)+f(x+y)
$$
vanishes identically.

For the first equivalence, $Na^\top a=y^\top y=N$ forces exactly one nonzero entry $\pm1$ over $\mathbb Z$. For a sign word over $\mathbb Z_2$ the same conclusion holds, since the rational candidates have denominators dividing $2^k$ and 2-integrality makes them integers. A signed column is exactly an affine exponent. The square condition makes each first coordinate difference independent of every other bit, hence constant. Integrating along any path from zero gives the affine formula. The last condition states additivity of $f+f(0)$ directly.

**Which cohomology space?** For the trivial action, normalized group cochains give $\sigma_f=\delta(f+f(0))$. In particular
$$
 \sigma_f(x,y)+\sigma_f(x+y,z)=\sigma_f(y,z)+\sigma_f(x,y+z).
$$
Its class in $H^2(V,\mathbb F_2)$ is **always zero**. The obstruction is the actual coboundary in $B^2$, with zero required as a cochain. Equivalently there is an isomorphism
$$
 \mathbb F_2^V/\mathrm{RM}(1,k)
   \ \xrightarrow{\ \sim\ }\ B^2_{\rm norm}(V,\mathbb F_2),\qquad
 [f]\longmapsto\sigma_f .
$$
Here $\mathrm{RM}(1,k)$ denotes evaluations of all affine functions. Surjectivity is the definition of normalized coboundaries, and the kernel was just computed. Ordinary topological cohomology of the filled cube would also miss this distinction.

**Sharp extra information.** The cost to label a whole syndrome is $N-k-1$ bits. An independent choice is
$$
 r_x=f(x)+f(0)+\sum_{i:x_i=1}(f(e_i)+f(0)),\qquad |x|\ge2.
$$
All these residues are freely specifiable after fixing the origin and the $k$ singleton values. This proves the lower bound and gives a decoder. A valid word is reconstructed from those $k+1$ information bits alone. With these bits held fixed, flipping exactly the coordinates indicated by $r$ is the unique repair preserving them. Without a choice of fixed coordinates no canonical repair follows. An invalid supplied word has no integral lift. With all branch values given and compatible, no additional bits are needed for uniqueness over a torsion-free ring.

| Channels $N$ | Signs lifting / all | Binary syndrome bits | Extra bits for general integers after pairs |
|---:|---:|---:|---:|
| 2 | 4 / 4 | 0 | 0 |
| 4 | 8 / 16 | 1 | 1 |
| 8 | 16 / 256 | 4 | 5 |
| 16 | 32 / 65,536 | 11 | 17 |

At four channels $(1,1,1,-1)$ passes every pair but fails the square. The one missing invariant is the four-sign product, equivalently the XOR. At eight channels the exponent $x_1x_2$ gives two minus signs and even global parity but still fails a face. In general exactly $2N$ of $2^N$ sign words lift.

**Why P8 also says “automatic for $n\le4$.”** In `cor:normal-point` P8:14530–14568 the generators have been re-signed so $u_\chi\equiv1\bmod4$. The four-channel bit is already fixed. At $N=8$ write $u_\chi=1+4d_\chi$. The only remaining congruence is $\sum d_\chi=0\bmod2$, equivalently $\prod u_\chi=1\bmod8$. P8:14601–14636 discusses compatible choices through towers. The normalization there would change a fixed sign input and is unavailable as a way of matching arbitrary cyclotomic series modulo two.

### 5.3 Law 5 and quantized data

The exact transfer is the unscaled integer butterfly $(u,v)\mapsto(u+v,u-v)$ and its domain of exact inverse lifting. Prior implementations of this transfer appear in a three-stage form and in a normalized block-transform form. Undo any known scaling or signed permutation in the correct order before interpreting integrality. For common-scale integer code words $y$ the verifier computes $Hy$ and requires divisibility by $N$ before dividing. For fixed signs it additionally compares the affine, square and syndrome tests. This is the bare linear operation.

A separate codebase computes a normalized **pointwise** product. Restricted to nonzero signs the product adds sign exponents and hence the syndromes. A sign multiplier preserves all gluable sign words exactly if its own exponent is affine, by linearity and testing the constant word. The pointwise operation alone supplies no Walsh mixing. The verifier checks this restricted sign law. There is no claimed equivalence of the rest of that codebase, any trained model, floating-point behavior or arithmetic generators.

A concrete quantization check uses $v_i=(i^2+bi+3)\bmod15-7$ with $(N,b)=(64,2),(256,1)$. Set $s=\sqrt N$, $y=s\,\mathrm{round}_{\rm even}(Hv/s)$ using rational arithmetic. The first entries of $Hy$ are respectively $-288,-1088$, failing divisibility by $64,256$. With $N=256$ and $v_i=i\bmod15-7$ rounding changes the word but preserves integral membership. Thus a passed inverse test does not certify recovery of the pre-quantized input.

## 6. Verification boundary and reproducibility

The [integer and rational verifier](verify_p2_p8_seams.py) exhausts the finite sets stated below. It uses the standard library, checks its syntax for bare assertions, ordinary division and nonintegral numeric literals, and uses explicit exceptions. Its three isolated runs produced byte-identical [receipts](receipt.json) with empty stderr, 959,306 checks and 37 rejected mutations or invalid candidates. The source verifier additionally compares both T0 files by digest and reproduces the extracts byte for byte.

| Check | Domain and independent comparison |
|---|---|
| Euler algebra | 61,440 weighted corner models, permutation determinants versus matching and two orientations, 64 fractional mass choices, signed-background differences |
| Guards and cohomology | 512 nonzero-edge assignments on two relative labels with heights 0,1,2, their finite contact kernels and eight abstract flag masks. All $16^3$ ordered subspace triples in $\mathbb F_2^3$, full differential ranks versus the Mayer–Vietoris quotient |
| Spectral algebra | $81^3$ real matrix triples for a paired coordinate, rational phases, and 361 pairs of profiles on a finite time grid and $S_3$ with exact weights. Reversing the matrix order changes 193 results. |
| Sign gluing | All pairs of units for $1\le m,d\le3$, full finite Walsh images and kernels at seven sizes, every sign word through 16 channels and all triples in the cocycle identity through 8 channels |
| Operator transfer | All $3^8$ ternary inputs versus the dense matrix, 64- and 256-channel rounding examples, all pairs of four-bit pointwise products |

The [Lean file](Paper2Paper8Seams.lean) imports only `Init`. Its 24 declarations include the generic commutative-ring corner identity, pin formula, ordered-ring squeeze and cancellation implications, the integral two- and four-channel tests, binary cocycle and kernel, and arbitrary-depth Walsh inversion, uniqueness, common parity and affine sign classification. The [fresh replay](lean_replay.txt) lists dependencies and the successful kernel check. The Lean cancellation results take the indicated small-error inequalities as hypotheses. The geometric pin estimate, interpolation, spectral analysis, external classical theorems and arithmetic comparisons are mathematical arguments or inputs, outside that replay. Finite diagrams and packet models are tests of these algebraic consequences, not constructions of full arithmetic frames. Reproduction commands and the seal are in [README](README.md).
