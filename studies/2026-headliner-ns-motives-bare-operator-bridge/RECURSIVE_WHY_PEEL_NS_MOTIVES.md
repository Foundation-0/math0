# Why can a finite certificate say anything about an infinite problem?

## A recursive test for false bedrock

Use the same four tests at each descent. **T1** names a prototype, its domain and a control. **T2** changes representation and derives the identity that must survive. **T3** keeps the advertised observation fixed and breaks a proposed inference, or removes one named premise. **T4** records the last justified implication and the additional evidence needed to continue. This convention follows `refs/trophy7_motives_monograph/RECURSIVE_WHY_PEEL_MATH_MONOGRAPH.md:5` and `refs/headliner_a_buckmaster/RECURSIVE_WHY_PEEL_BUCKMASTER_NS.md:3`.

An `EXACT_ISOMORPHISM` must have an inverse preserving the stated structure. A `QUOTIENT_TRANSFER` must specify what the map forgets. A `NO_FORCED_LINK_OBSTRUCTION` must exhibit incompatible requirements or two admissible inputs indistinguishable by the proposed tests. The questions below descend from observations to their kernels, then from kernels to the hypotheses that make a positive test meaningful.

## 1. Why can different realisations use one object?

**T1.** Fix a rational state space $V$, linear readings $r_i$ and a family of linear updates. Include the empty word among all finite words. As a control, take $V=\mathbb Q^2$ with reading $x$ and identity update. Then $y$ is wholly unobservable. Interpretations over other fields first require specified comparison maps or restriction of scalars.

**T2.** Why look at all words? Let $U_w$ be the composite for a word $w$ and $N=\bigcap_{i,w}\ker(r_i U_w)$. Prepending one letter proves invariance of $N$. Every invariant subspace invisible to the readings lies in $N$ by induction. Thus $V/N$ identifies with the image of the entire history map, by sending a class to its readings. The inverse takes any representative of a history to its class. If another linear surjection $q$ carries the same updates and readings, $\ker q\subseteq N$, so $qv\mapsto[v]$ is the unique compatible surjection. In finite dimension intersect the kernels for words of length at most $j$, starting at $j=0$. The first unchanged space is invariant, since the next step intersects the original reading kernels with single-letter preimages of the current space. Each preceding change loses at least one dimension.

**T3.** Replace the identity by a coordinate swap. Equal readings today can differ tomorrow. The new quotient has dimension two. Even a single reading on an infinite sequence space, followed by repeated left shifts, can expose every coordinate. A finite list of outputs alone supplies no finite rank bound.

**T4.** The `EXACT_ISOMORPHISM` is between the observable quotient and attainable histories. Its finite rank is the dimension of the span of the scalar history rows when that span is finite. With no linear structure the corresponding `QUOTIENT_TRANSFER` uses equality of histories as an equivalence relation. For partially defined transitions include enablement in the readings. Compare the one-letter descent and separate recovery hypotheses in `refs/keystone_reference/KeystoneMasterTheorem.lean:152-177`. Neither construction supplies the tensor products, cycle correspondences or comparison theorems of a category of motives.

## 2. Why is an unfinished comparison different from a refuted one?

**T1.** A proposed translation $C$ between identified outputs requires $s=Cr$. A comparison with an enclosure instead requires $s(v)\in I(r(v))$. For $r(x,y)=x$ and $s(x,y)=x$, the identity suffices. A wider interval may still be sound.

**T2.** Why test fibres? A translation exists on the image exactly when $r(v)=r(w)$ implies $s(v)=s(w)$. For linear readings this is $\ker r\subseteq\ker s$. For a specified linear translation the defect is $D=s-Cr$. A subsequent linear readout $B$ sees $BD$. Thus an error can disappear downstream. Conversely a nonzero $BDv$ is an exact witness against that composite. For intervals use containment, since distinct widths do not contradict soundness.

**T3.** Keeping the first reading unchanged, replace $s$ by $x+y$. The inputs $(0,0)$ and $(0,1)$ now disprove descent. Keeping a finite table of successful tests unchanged, alter a function at an untested argument. This second experiment disproves extrapolation only. An interval $[-1,1]$ fails to prove strict positivity both when the actual value is $1/2$ and when it is $-1/2$.

**T4.** The archive distinguishes three types of evidence.

* The product assumption P4 has checks for 108 units on the recorded computation. A universal guarantee for other executions is absent. See `refs/buckmaster_audit/LIMITS.md:64` and `refs/buckmaster_audit/ASSUMPTIONS.md:26`. The linear comparison above does not turn rounded arithmetic into a linear operation.
* The report for version 2.44 gives a **finite** hyperbolic sine error tabulated as $1.94\cdot10^{19}$ units in the last place. The wrong infinity sign concerns exponentiation elsewhere. The recorded certificate used version 2.39. See `refs/headliner_a_buckmaster/BUCKMASTER_NS_CERTIFICATE_DEEP_TOMOGRAPHY.md:73-83` and `refs/buckmaster_audit/ASSUMPTIONS.md:12,29`. A regression can defeat a small error contract for the identified call. Transferring it requires the same operation, implementation, argument, rounding and use.
* The second implementation reports zero of 64 conditions proved at Stage 13. The trial met 29 of 30 structural conditions. Some sample bounds were inconclusive and elimination ran only on constructed data. The catalogue divides the 64 into 30, 33 and 1. See `refs/buckmaster_julia/STATUS.md:243-259` and `refs/buckmaster_julia/status/stages.toml:159-175`. Missing proof leaves both truth values possible on that evidence.

This `NO_FORCED_LINK_OBSTRUCTION` prevents treating all three as failed equalities.

## 3. Why do finitely many spectral cuts permit an exact comparison?

**T1.** Take polynomial classes modulo $z^2$ over $\mathbb Q$. The basis $(1,z)$ is also the first two Chebyshev polynomials. Give the basis successive pairs of heights $(0,0),(1,0),(0,1),(0,0)$ on the positive intervals cut by $1,2,4$, including each right endpoint. Height at least $i$ specifies the $i$th descending space. A constant zero height profile is the control.

**T2.** Why are the jumps intrinsic? For two flags $P,Q$ let $d_{ij}=\dim(P^i\cap Q^j)$. The multiplicity of heights $(i,j)$ is
$$
d_{ij}-d_{i+1,j}-d_{i,j+1}+d_{i+1,j+1}.
$$
This is the dimension after quotienting the intersection by the sum of its two successors. Lifting bases downwards spans each intersection, and telescoping the dimensions proves independence. Hence the displacement $j-i$ with these multiplicities survives a simultaneous basis change. For $1<t<2$ the oriented pair at $(\mu/t,\mu)$ crosses a given cut $a$ exactly when $\mu\in(a,ta]$. Outside those intervals the flags agree. At the middle cut the displacements are $-1,1$. The sum vanishes while the sum of their squares is $2$.

**T3.** Keeping the degree sum zero, use the same line on both sides of the middle cut. Now every displacement there is zero. Also, truncating coefficients in one basis need not be the quotient by high powers of $z$. The polynomial $2z^2-1$ vanishes under deletion of Chebyshev terms of degree at least two and represents $-1$ modulo $z^2$. On representatives of degree below two both coordinate descriptions work exactly.

**T4.** This `QUOTIENT_TRANSFER` requires chosen flags and a common identification of the finite spaces. The same proof applies to the range of a finite rank projector supplied with those flags. Induced dynamics through a projector $P$ need $PU(I-P)=0$, obtained by comparing $v$ and $Pv$. A return operator commuting with its spectral projector meets this condition. Its rank supplies no preferred filtration. The certificate has polynomial transforms and coefficient error tests at `refs/buckmaster_ns/certificate/nsorbit/bounds/cell_polynomials.py:196,268-284,360`. The flag rule is at `refs/shtuka_bedrock_spectral/SHTUKA_BEDROCK_INTEGRAL_SPECTRAL_THEORY.md:9-36` and its split rank calculation at `refs/trophy4_lean4_wave5/IntegralSpectralGestalten.lean:17-40`. These data provide no identification of the cell grid with a spectral curve.

## 4. Why does a dilation symmetry fail to reverse viscous time?

**T1.** In space, scaling velocity by $\lambda>0$ at $(\lambda x,\lambda^2 t)$ and pressure by $\lambda^2$ multiplies each momentum term by $\lambda^3$. The inverse scaling uses $1/\lambda$. The time evolution at fixed viscosity is a different map. On the unit torus take the mean-zero shear
$$
u_j(x,t)=e^{-4\pi^2\nu j^2t}(\sin(2\pi j x_2),0,0),\qquad j\ge1.
$$
Advection and divergence vanish, the pressure can be zero, and the Laplacian gives the multiplier $-4\pi^2j^2$. Compare `refs/buckmaster_ns/lean/Challenge.lean:23-45`.

**T2.** Why is the obstruction sharp? For smooth unforced fields with periodic velocity and periodic pressure, testing momentum against velocity and integrating by parts removes pressure and transport by incompressibility. Thus $\frac{d}{dt}\|u\|_2^2=-2\nu\|\nabla u\|_2^2$. A strictly decreasing step cannot preserve this positive energy under an energy-preserving conjugacy. A non-expanding left inverse would give $E(v)\le E(Uv)<E(v)$. On the closed shear span at any fixed $t>0$ and $\nu>0$, the normalised modes have images tending to zero. A bounded linear left inverse is impossible. The image even misses the vector with normalised Fourier coefficients $1/j$, whose only possible preimage has coefficients $e^{4\pi^2\nu j^2t}/j$.

**T3.** Restrict to the first mode. Strict decay persists and the inverse exists, with norm greater than one. The scalar step $1/2$ also admits the dual step $2$ preserving evaluation. In finite dimension evaluation invariance requires $S^tU=I$ for the dual and primal matrices. A singular $U$ cannot satisfy it, while an invertible $U$ determines $S=U^{-t}$. An isospectral invariant constant along the orbit could ignore the decaying mode entirely.

**T4.** The `NO_FORCED_LINK_OBSTRUCTION` excludes a bounded reversible evolution on that full shear space, a positive energy preserving account of that decay, and dual actions constrained to be non-expanding on both sides in paired dual norms. It leaves abstract duality for invertible finite blocks untouched. A Lax description preserving spectral data would contradict decay if those data determined the energy. General non-integrability does not follow. See the distinction between formal shifts and a hierarchy in `refs/shtuka_kdv_motives/RELATIONAL_SMK_SPEC.md:59`.

## 5. Why is positivity a statement about a particular lift?

**T1.** In a finite rational graded pairing with $h^2=t$, $he=0$, $e^2=-t$ and top integral one, take the negative of the intersection form in the middle. In coordinates $(h,e)$ it is $-f^2+p^2$. Modulo the $h$ line, the primitive representative $pe$ has square $p^2$. The same scalar form describes a free negative coordinate and a prescribed positive coordinate.

**T2.** Why can one change representatives? One cannot do so arbitrarily. For a symmetric form $B$, the rule $[v]\mapsto B(v,v)$ is well defined modulo $F$ precisely if $B(V,F)=0$, by expanding at $v+f$ and $v-f$. Instead fix a lifting rule. For the block form
$$
Q(f,p)=f^t A f+2f^t C p+p^t D p,\qquad A=A^t<0,\quad D=D^t,
$$
the unique $Q$-orthogonal lift has $f_*=-A^{-1}Cp$. With $S=D-C^t A^{-1}C$,
$$
Q(Tp,p)=p^t\big(S-(T+A^{-1}C)^t(-A)(T+A^{-1}C)\big)p.
$$
Expansion proves the identity. The orthogonal lift maximises $Q$ in each fibre. The second term measures exactly the loss on a prescribed graph. For a requested margin apply the calculation to the shifted form $Q-\gamma G$, where $G$ is the positive reference metric. Keep the graph fixed if it was prescribed independently.

**T3.** Return to $-f^2+p^2$. The graphs $f=cp$ all have the right codimension. The residual coefficient is $1-c^2$, positive at $1/2$, zero at $1$ and negative at $2$. Removing no coordinate leaves the negative axis. More generally, if a form is nonpositive on a $b$-plane, fewer than $b$ scalar rows have a nonzero common kernel there. Strict positivity is then impossible. For non-strict positivity the same dimension argument needs a strictly negative plane.

**T4.** The `EXACT_ISOMORPHISM` identifies the quotient equipped with its selected lift form and the graph with the restricted form by $[f,p]\mapsto(Tp,p)$. It applies to the primitive example and finite elimination on the specified graph. In higher degrees a Lefschetz trace space may have mixed signs. Nondegeneracy suffices for orthogonal splitting, while maximisation requires the negative sign. The signed primitive test and string decomposition are described at `refs/grothendieck_hodge_razor/GROTHENDIECK_HODGE_MOTIVES_RAZOR.md:116-139,156`.

## 6. Why does the count alone fail to prove coercivity?

**T1.** In $F\oplus P$ suppose $\dim F=b$, $Q|_F\le0$, and $Q$ is strictly positive on nonzero vectors of $\ker Y$ for a linear map $Y$ with at most $b$ scalar rows. One sufficient certificate is $Q+Y^tY>0$, identifying $Q$ with its symmetric matrix.

**T2.** Why is a graph forced here? The kernel intersects $F$ trivially, so $Y|_F$ is injective. Its target must have exactly $b$ dimensions, hence it is invertible. The graph is $T=-(Y|_F)^{-1}Y|_P$. This proof works even when $Q|_F$ is singular. To certify strict positivity of the restricted rational matrix, clear a common positive denominator and take leading determinants. Each ratio of successive positive determinants is a positive diagonal pivot after symmetric elimination, giving a positive sum of squares. Conversely a positive form has positive pivots by restriction and completion of each positive square. A zero leading determinant rules out strict positivity. It need not indicate a negative vector.

**T3.** Keep one row and strict positivity on its kernel, but take $Q(f,p)=f^2-p^2$ with $Y(f,p)=2p$. Even $Q+Y^tY$ is positive and the kernel projects to zero in $P$. The missing free sign was essential. Alternatively append one invisible coordinate of either sign. Identical cell restrictions then allow opposite full-space positivity outcomes.

**T4.** The actual count check is $n_-=b=b_{\rm independent}\ge k$ at `refs/buckmaster_ns/certificate/nsorbit/final.py:256-257`. The `QUOTIENT_TRANSFER` through the graph still requires justified rows, lower bounds, unresolved labels, exterior estimates and a multiplier argument. See `refs/buckmaster_audit/RESULTS.md:67-72` and `refs/headliner_a_buckmaster/RECURSIVE_WHY_PEEL_BUCKMASTER_NS.md:78-100`. The free variable count, the parameter count and the dimension of an outer spectral projection are distinct data. The rational examples here do not establish the numerical premises of Stage 13.

## 7. Why does primitive positivity fail to certify every cycle claim?

**T1.** Fix a graded image $A$ in a realised space $H$ and complementary pairing $B$. If $G(a,a)=B(a,Sa)>0$ for $a\ne0$ and $Sa$ belongs to the allowed complementary image, every nonzero class in $A$ is detected.

**T2.** Why specify the image? For a cycle map $c$ onto $A$, the map $[z]\mapsto cz$ identifies the numerical kernel modulo the homological kernel in degree $r$ with $A^r\cap(A^{n-r})^{\perp_B}$. Surjectivity follows from the definition of image and injectivity from quotienting by $\ker c$. For a finite dimensional realised algebra closed under positive adjoints, the trace test also separates. In orthogonal coordinates with positive weights $g_i$, $\operatorname{tr}(XX^\dagger)=\sum(g_i/g_j)X_{ij}^2$. A radical element would give a nilpotent product with its adjoint and hence trace zero.

**T3.** In $\mathbb Q[h,e]/(e^2+h^2,h^2e)$ with top integral of $h^3$ equal to one, $A=\mathbb Q[h]+\mathbb Q he$ omits $e$. The nonzero class $he$ pairs to zero against $h$, yet pairs to $-1$ against $e$. Restoring $e$ changes no ambient pairings. Separately, upper triangular two by two matrices preserve a line and have a nonzero square-zero ideal of strictly upper triangular matrices. The positive ambient metric alone does not ensure adjoint closure.

**T4.** The `NO_FORCED_LINK_OBSTRUCTION` concerns the supply of complementary tests and adjoints. Even perfect testing on $\mathbb Q[h]$ in the surface of Question 5 misses $e$ as an image class. See `refs/grothendieck_hodge_razor/GROTHENDIECK_HODGE_MOTIVES_RAZOR.md:141-163,169-179`. Finite positivity neither constructs missing algebraic cycles nor proves semisimplicity for arbitrary correspondences.

## 8. Why can fewer products require a larger error allowance?

**T1.** Fix a bilinear map and a decomposition $\sum c_i\ell_i(x)m_i(y)$. The number of products is an upper bound on rank. A rational discretisation of transport first separates the advecting coefficients from the differentiated coefficients, then sets the two input fields equal. The multiplication tensor is a calibration of bilinear evaluation. The specific discretisation must supply its own factor maps.

**T2.** Why does cost fail to control error? Allow exact linear operations and independent product errors with relative magnitude at most $u$. For one scalar output the sharp absolute allowance at fixed inputs is $u\sum|c_i\ell_i(x)m_i(y)|$, since the error signs may align. On the unit coordinate cube the coefficient norm bound uses $\sum|c_i|\|\ell_i\|_1\|m_i\|_1$. For the first entry of a two by two product, direct evaluation $ae+bg$ has sharp coefficient two. The seven-product scheme uses
$$
(a+d)(e+h)+d(g-e)-(a+b)h+(b-d)(g+h).
$$
Expansion gives the same entry. The coefficient norm bound is $4+2+2+4=12$. The sharp cube coefficient is **eight**. The absolute sum is convex separately in each coordinate, hence maximised at signs. If both terms of size four occur, $a=d$, $e=h$, $b=-d$ and $g=h$, killing the middle terms. Otherwise the sum is at most $4+2+2$. Taking $a=d=e=g=h=1$ and $b=-1$ attains eight with exact output zero.

**T3.** Even with rank fixed at one for the target $xy$, two products $Nxy+(1-N)xy$ cost the same for every integer $N>1$ and have amplification $2N-1$. Exact integer slices remove product rounding if all digit terms are reconstructed. Working modulo $2H$, the residues of $H$ and $-H$ coincide. A strict absolute bound below $H$ restores a unique signed lift. A bound for each small dot need not bound their weighted sum.

**T4.** Equality of tensors gives an `EXACT_ISOMORPHISM` of the evaluated bilinear maps via the identity on the fixed input and output spaces. It gives no equivalence of their arithmetic errors. Exact reconstruction still needs correct operands, complete cross terms, capacity and a separate input approximation budget. See `refs/trophy7_motives_monograph/ARITHMETIC_MOTIVES_TENSOR_OBSTRUCTION_MONOGRAPH.md:240-257,273-275` and `refs/headliner_a_buckmaster/BUCKMASTER_NS_CERTIFICATE_DEEP_TOMOGRAPHY.md:185-197`. This error experiment does not identify a dispatched algorithm.

## 9. Why can finite evidence force a local continuum solution?

**T1.** In Banach spaces assume $F$ is continuously differentiable on a neighbourhood of a closed ball about $x_0$. Let $A=F'(x_0)^{-1}$ be a two-sided bounded inverse with norm at most $K>0$, the derivative Lipschitz constant at most $L>0$ there and $\|F(x_0)\|\le\varepsilon$. Require the whole ball of the radius used below.

**T2.** Why a quadratic threshold? Integrating the derivative on line segments shows $T(x)=x-AF(x)$ maps a radius $r$ ball into radius $K\varepsilon+KLr^2/2$ and has Lipschitz constant at most $KLr$. For $2K^2L\varepsilon<1$ the smaller root of $K\varepsilon+KLr^2/2=r$ is below $1/(KL)$. Iteration stays in the closed ball and the increments decay geometrically, giving a Cauchy sequence. Completeness and continuity yield a fixed point. The strict factor forces uniqueness in this ball and injectivity of $A$ makes it a zero.

**T3.** Take $F(x)=x^2/2-x+\varepsilon$ at zero. With $K=L=1$, $\varepsilon=3/8$ gives roots $1/2,3/2$, so uniqueness is local. At $\varepsilon=1/2$ the double root remains but the strict estimate is lost. At $\varepsilon=5/8$ no real zero exists. Even a perfect finite residual fails without control of lost coordinates. Projecting $(x,y)\mapsto(x,y)$ and $(x,y)\mapsto(x,1)$ onto the first entry gives identical readings, and only the first map has a zero.

**T4.** This is a conditional existence test. The actual numerical inequalities include a separate strict bound $2K_N L_{1,w}r_\infty<1$ and further terms at `refs/buckmaster_ns/certificate/nsorbit/final.py:576-601`. See also `refs/buckmaster_audit/RESULTS.md:51-72`. The scalar polynomial proves sharpness of the stated sufficient test against uniform extension above threshold. It does not replace the analytic hypotheses of the source theorem.

## 10. Why does a resolution threshold require a specified question?

**T1.** Observe $x$ and $y\bmod 2^r$ for $(x,y)$ modulo $2^m$, $0\le r\le m$. A known shear changes $x$ to $x+Sy$. In a separate rational comparison, observe $Rv$ and ask for $Dv$.

**T2.** Why is the endpoint threshold exact? The hidden changes of $y$ are multiples of $2^r$. They translate the published $x$ by multiples of $S2^r$, all zero exactly for $r\ge R^*=m-\min(m,\nu_2(S))$, using $\nu_2(0)=\infty$. Negating $S$ gives the same test for the inverse. For a path take the maximum threshold over all prefix sums. For the rational question, the identical fibre criterion is $\ker R\subseteq\ker D$. To recover the whole state require injectivity. With a left inverse $J$ a reading error of norm $\eta$ gives reconstruction error at most $\|J\|\eta$. Full rank alone gives no uniform bound, as multiplication by $1/n$ shows.

**T3.** With $m=1$ and two successive unit shears the endpoint costs zero bits but the path costs one. With $D$ reading a missing coordinate no number of repetitions of $R$ resolves it. Even on a known full-rank finite image a period enclosure of positive width around zero can contain both zero and nonzero candidate values. An a priori discrete separation or an exact identity is required for exact vanishing by this route.

**T4.** The `QUOTIENT_TRANSFER` is fibre constancy. See `refs/keystone_reference/THE_2026_KEYSTONE_MAGNUM_REFERENCE.md:222-228`. The arithmetic threshold, availability of cycle representatives and strict contraction on a complete space require different additional hypotheses. The first measures distinguishability, the second is an image question, the third an analytic estimate.

## 11. Why must the underlying equation be checked before transferring a result?

**T1.** The December archive index `sparse_repo/CONTENTS.md:9642,10056,10117` lists family 388 as unforced flow, 390 as vacuum cosmic censorship and 391 as Newtonian explosions. Forced computation appears separately at line 9068. The other spatial and periodic targets at `refs/buckmaster_ns/lean/Challenge.lean:26-45` have zero external force. These are source statements, without an independent verification of the claimed results.

**T2.** Why does a force matter? Testing against a smooth mean-zero periodic divergence-free field kills gradients of periodic potentials by integration by parts and constant gradients by zero mean. A force with a nonzero such pairing survives any change by a periodic or affine pressure potential.

**T3.** Given $d$ linear spatial velocity measurements on smooth periodic fields, choose a nonzero combination $v$ of the first $d+1$ shear modes of Question 4 at time zero in their common kernel. The zero field with zero force and $u(t)=tv$ with force $v-\nu t\Delta v$ give identical readings for all times, with the same zero initial field. Advection vanishes and the latter force pairs with $v$ to give $\|v\|_2^2+\nu t\|\nabla v\|_2^2>0$. This tests underdetermination by those readings, without a singular endpoint.

**T4.** The last `NO_FORCED_LINK_OBSTRUCTION` is exact. A property determined by observations must agree throughout each fibre. The pair violates this for absence of solenoidal forcing. To go further one must supply an equation-preserving map and quantitative control of what its readings discard. This returns to Question 1 with the missing observable identified.
