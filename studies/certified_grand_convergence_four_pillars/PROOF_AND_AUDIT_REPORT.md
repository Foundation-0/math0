# Executive Verdict: Four-Pillar Grand Convergence Audit

| Original Claim | Audit Verdict | Defect/Subtlety Found | Exact Repaired Statement & Proof Status |
|---|---|---|---|
| C01 faithful 4 by 4 realization | Falsified | Only column zero tested | Column two has residual $b_3+\eta b_2$. Full matrix counterexample in `1.2`. |
| Review note 2 by 2 repair realizes absolute $R_{\mathrm{abs}}$ | Repaired for five relations only | $VF\ne pI$ is allowed. A Witt coefficient equation is impossible. | Characteristic two is exact for the five equations. The zero cube further requires $\eta^2=0$. Minimal free rank two for nonzero square. No extension even to the full coefficient relations. Proof in `1.1-1.3`. |
| Unique non-nilpotent Hopf differential | Falsified | Confuses square with cube and prime with representation | Only prime 2 allows nonzero $2$-torsion deformation. $d^3=0$ under the scalar square-zero hypothesis. Distinct modules exist. |
| Nilpotent $V$ causes collapse | Certified and strengthened | No finiteness needed. Scalar compatibility matters. | For locally nilpotent $V$, $d=-\eta$ iff $F\eta V=0$ under $FdV=d+\eta$. Exact obstruction and countermodels in `1.4`. |
| C01/T02 exact orders follow from a commutator and unequal ghosts | Repaired | Operator, coefficient and evaluated class are distinct. Original odd-prime commutators vanish. | $p^i[d,V^iF^i]=0$ formally. Exponent sharp in the presented algebra by an explicit witness, representation-dependent after specialization. See `1.5-1.6`. |
| C04/C05 all Hankel products | Certified | Finite tests omit the proof | All $d,m\ge0$ by monic norms and an evaluated Selberg ratio. Proof in `2.1-2.3`. |
| Doubling, support and sign tests | Certified with boundary | Inverse shift is ambiguous. Zero classified as negative in T04. | Doubling for $m\ge1$, unshifted $B$ determinant $2^d$. Exact first sign changes in `2.4`. |
| Study B Ising equality | Certified with narrower interpretation | C07 inserts the binomial on the Ising side | All $n\ge1$ from the finite-volume trace. Higher $d$ gives a shifted determinant of the zero-temperature sequence. Proof in `2.5`. |
| Review note all-depth Hessian transfer | Certified for the specified chain | Terminal diagonal and choice of gauge matter | Signed reversal, both determinants, full spectrum and inverse proved in `3.1-3.2`. |
| Endpoint determinant alone gives spectrum and cotangent condition number | Falsified | One sign cannot locate every root. The condition number fails at $L=1$. | $\kappa_2=\cos^2\theta/\sin^2(\theta/2)$, $\theta=\pi/(2L+1)$. Leading asymptotic survives. |
| Sharp stability iff $0<\alpha\le1/2$ | Repaired quantifiers | Strict descent, boundedness and uniform rates differ | Exactly that interval for strict descent at every finite depth. Fixed-depth and half-line results in `3.3`. |
| Review note projector circle | Repaired | Zero projector, metric, strictness and characteristic | Nonzero orthogonal projection gives the closed disk for nonexpansion and its boundary for unitarity. Proof and exceptions in `3.4`. |
| C06/T06 universal $z_4$ | Repaired domain | Representation, trace form, indexing, deframing and symplectic sign matter | All defining $\mathfrak{sl}_N$ weights vanish after deframing. Orthogonal and symplectic polynomials proved in `4.1-4.3`. |
| C07 universal $S^2$ trace laws | Certified on stated domain below | Formal rational functions differ from actual modules. Singular channels require care. | Direct Lie proof and independent rational identity for $k=1,2,3$ in `4.4-4.6`. |
| T08 first distinction at four | Certified for normalized adjoint-square power traces | Parameters and spectra already differ. Defining chord weights can split earlier. | $34227/125$ versus $8793/32$ at four. Actual spectra derived in `4.7-4.9`. |
| C08/T07 four-way classification and termination | Repaired as finite arithmetic | Nonintegral values called poles. A zero shortcut suppresses later values. | Finite screen reproduced. $E_8$ has continued $Y_4(\beta)=-3875$. Negativity alone cannot exclude simplicity. See `4.10`. |

**Decision.** Release only the restricted mathematical statements below. The proposed matrices cannot represent Zhang's absolute Raynaud algebra. This is an algebraic impossibility for these matrices. The four families of calculations do not establish a common underlying theory. This report supplies mathematical proofs and independently executable exact checks. It makes no claim of a proof-assistant certificate or of a new proof of a derived equivalence.

## 0. Source control and extent of review

All paths below are relative to the audited workspace. One requested companion
directory was absent; the unique local companion study containing the requested
formula was used instead. Its map, full verifier, results and fetch receipt
were read. Its raw Ising HTML has SHA-256 prefix `a463993d4da8`, matching the
receipt.

| Source read in full | SHA-256 |
|---|---|
| Study A discovery map | `3d6acd50b61cd7c2d7c3a8af752104546ef2e3bdb69e53d2c33bdd9222f19738` |
| Study A verifier, called VA below | `d6ffe529b2d306efb6d7a87af6ec5ef3c8a68736d2152cbbe6fb5f9d320af504` |
| Review note, called K below | `2225248892128e453d7f41a578c369e3b665618e8194d4be0640c0c7636d67b9` |
| Study B discovery map | `0e71a8a1d071dd44c745f20a3a7c3a193af38407766715bd41b8c949293d7cc4` |
| Study B verifier, called VB below | `621d358ceff96e8eeaf7e5db1ca6a87380bc43e71a5eaf9c789fe6423dd71d27` |

The numbering here follows the request. VA calls the chord and Vogel work its
third pillar. The predictive-coding work comes from K and Study C. VA
reproduced `8/8 PASS`, `8/8 FIRED`, payload prefix `600e041e4e55`. That prefix
hashes canonical JSON before inserting the hash field (lines 1217-1275). It
authenticates neither the source nor the logical implications in the titles.

## 1. What the Hopf-Witt matrices represent

### 1.1. Two different presentations

Operators act on columns, with rightmost factor first. Write $h$ for the operator denoted by $\eta$, and $p$ for $pI$. The five equations tested or proposed in C01 and K are
$$
 FV=p,\qquad FdV=d+h,\qquad dF=pFd,\qquad Vd=pdV,\qquad d^2=hd. \tag{1}
$$
For the scalar model also impose central $h$, $2h=0$, $h^2=0$. This defines the **operator presentation** used here. It makes sense in a unital associative ring. The word Hopf refers to the Hopf class. No coproduct or antipode is specified.

The actual target named in VA is [Zhang, *Absolute Ekedahl equivalence*, Theorem C](https://arxiv.org/html/2612.50916v1#lettered3). It describes a completed homotopy ring. In addition to (1) it requires a unital action of the coefficient ring $\mathrm{TR}_*(\mathbf Z_p)$ and, writing its operators with subscripts,
$$
 Fx=F_c(x)F,\quad xV=VF_c(x),\quad VxF=V_c(x),\quad
 dx=d_c(x)+(-1)^{\mathrm{wt}(x)}xd. \tag{2}
$$
In particular $\mathrm{TR}_0=W(\mathbf Z_p)$ is **$p$-typical**. Taking $x=1$ gives $VF=V_c(1)$, which need not equal $p$. An extra axiom $VF=p$ changes the problem. The three operators have homotopy degree zero and weights $0,0,1$. A $\mathrm{TR}_{2j-1}$ class has regraded degree $j-1$ and weight $j$. In particular $h$ has degree zero and weight one. [Corollary 14](https://arxiv.org/html/2612.50916v1#statement14c) on the square-zero positive homotopy ideal does **not** imply $h^2=0$ by membership. The coefficient vanishing $\mathrm{TR}_2(\mathbf Z_p)=0$ stated there does imply it. [Definition 3](https://arxiv.org/html/2612.50916v1#statement3k) also imposes a derived completeness condition on complete modules. An ordinary matrix test of (1) supplies neither that condition nor higher algebra structure. No separate set of shtuka axioms appears in the audited study.

Associativity already gives
$$
 pd=d(FV)=(dF)V=pFdV=p(d+h).
$$
Hence $ph=0$, and $2h=0$ gives $h=0$ for odd primes by $1=p-2((p-1)/2)$. Only $FV=p,dF=pFd,FdV=d+h$ were used for $ph=0$. Also $d^3=(hd)d=h^2d=0$ if $h^2=0$. Thus "non-nilpotent" in the map and VA 193-196, 267 and 344 is false. The intended distinction is a nonzero square. T01 at 1064-1074 tests one residue, while this argument covers every odd prime.

### 1.2. The failed matrix and the repair

VA 272-334 implements the dual numbers correctly. On its four generators $F$ only acts on $b_3$, sending it to $b_1+h b_0$, and $V$ only sends $b_0$ to $b_2$. The two $d$ chains start at $b_0,b_2$, go to $b_1,b_3$, then multiply by $h$. Directly $FV=dF=Vd=0$, $VF(b_3)=h b_2$, $d^2=hd\ne0$, $d^3=0$. But the columns of $FdV$ are $(b_1+h b_0,0,0,0)$, those of $d+hI$ are $(b_1+h b_0,0,b_3+h b_2,0)$. Lines 322-333 compare only the first. The basis label "1" at 269 cannot literally mean a coefficient unit with $d_c(1)=0$.

For K line 17 let $A$ be a nonzero unital commutative ring and $h\in A$. More generally the same matrix multiplications work over any associative unital base with the required central scalar. Before reduction,
$$
 F=\begin{pmatrix}1&0\\h&0\end{pmatrix},\quad
 V=\begin{pmatrix}0&0\\0&1\end{pmatrix},\quad
 d=\begin{pmatrix}h&1\\0&0\end{pmatrix}.
$$
Writing $E_{ij}$ for matrix units gives the entire multiplication check
$$
\begin{aligned}
 F^2&=F,\quad V^2=V,\quad FV=0,\quad VF=hE_{21},\\
 dF&=2hE_{11},\quad Fd=\begin{pmatrix}h&1\\h^2&h\end{pmatrix},
 \quad Vd=0,\quad dV=E_{12},\\
 FdV&=E_{12}+hE_{22},\quad d+hI=2hE_{11}+E_{12}+hE_{22},\\
 d^2&=h^2 E_{11}+hE_{12}=hd,\qquad d^3=h^3E_{11}+h^2E_{12}.
\end{aligned}
$$
For $p=2$, the five equations (1) alone hold iff $2=0$ in $A$. The additional cube-zero condition is then equivalent to $h^2=0$, and the square is nonzero iff $h\ne0$. In particular (1) alone does not force a square-zero parameter in this ansatz. Take $A=\mathbf F_2$, $h=1$ to get $d^2=d^3=d$. Conversely $\mathbf Z/4[\epsilon]/(\epsilon^2)$ with $h=2\epsilon$ has $2h=h^2=0$ but fails $FV=2I$. The repair is a characteristic-two model, including by reduction of scalars from $\mathbf Z_2$. It is not a free integral lift. If one additionally demands $VF=2I$, it forces $h=0$ here.

At $A=\mathbf F_2[h]/(h^2)$ assign weights one and zero to the two basis vectors, respectively, and weight one to $h$. This realizes the stated generator weights. A scalar rank-one endomorphism over a commutative base commutes with $F,V$, so $FdV=dFV=0$ would give $d=h$ and $d^2=0$. This proves minimal free rank in that category. Even as $\mathbf F_2$-linear maps the resulting dimension four is minimal with central square-zero $h$ and nonzero $d^2$. In dimension at most three a nonzero square with $d^3=0$ needs a single length-three chain. Every endomorphism commuting with $d$ is then a polynomial in $d$ of degree at most two, by its value on a cyclic vector. A square-zero such polynomial is a multiple of $d^2$, so $hd=0$.

There is no uniqueness of the representation, even allowing only the same prime. Direct sums give different dimensions. The model kills $V^2-V$, which is nonzero in the operator presentation even after characteristic-two reduction. For example the direct sum of this model with a block $h=F=d=0$, $V=E_{12}$ still has nonzero $d^2$ and has $V^2\ne V$. Faithfulness over the original integral algebra also fails from $2I=0$ here and the integral model in `1.5`.

### 1.3. Decisive obstruction from a Witt coefficient

In $W(\mathbf Z_2)$ put $x=\sum_{j\ge0}V_c^j(1)$. This is a well-defined coefficient because every finite Witt truncation sees only finitely many summands and $V_c$ is additive. Hence $V_c(x)-V_c^2(x)=V_c(1)$. Under any extension of the matrices to (2), with $X$ the image of $x$, this becomes
$$
 VXF-V^2XF^2=VF.
$$
The left side vanishes by idempotence. The right side is $hE_{21}\ne0$. This proof uses an identity **inside** the coefficient ring. It needs no continuity of the putative action, and no passage of an infinite sum through a representation. It rules out an extension even before checking the other coefficient relations or completion. In a completion admitting $\sum V^j$, invertibility of $1-V$ is a second obstruction. No full absolute realization is certified.

**Stronger finite-dimensional restriction.** Suppose the full Witt coefficient action exists on a finite-dimensional characteristic-two vector space by linear operators, with (1) and central square-zero $h$. Then $d^2=0$ even without assuming nilpotent $V$. To see this let $S$ be the linear span of all Witt coefficient images and $T(X)=VXF$ on $S$. For any coefficient $y$, the coefficient $x=\sum_{j\ge0}V_c^j(y)$ satisfies $x-V_c(x)=y$. Hence $1-T$ is surjective on $S$, therefore invertible. Its consequence for the characteristic polynomial $q_T$ of $T$ is $q_T(1)\ne0$.

Take $b$ in the stable image of $V$. For each $n\ge1$ write $b=V^n c$. From $FhV=0$ and $FdV=d+h$ one gets $F^n d V^n=d+h$. Thus
$$
 T^n(I)db=V^n F^n dV^n c=V^n(d+h)c=hb
$$
since $Vd=0$. Apply $q_T(T)$ to $T(I)$ and evaluate on $db$. Cayley-Hamilton gives $0=q_T(1)hb$, so $hb=0$, implying $d^2 b=hdb=dhb=0$. On the generalized zero part, (3) below gives $d=-h$ and hence $d^2=0$. The direct sum argument below finishes the proof. This strengthens the obstruction under the explicit scalar assumptions. It does not impose finite dimensionality on the genuine coefficient object.

### 1.4. Exact nilpotence result

Let $M$ be any module, $F,V,d,h$ additive endomorphisms, and assume just $FdV=d+h$. Write $E=d+h$ and $T(X)=FXV$. Then
$$
 E=T(E)-FhV,\qquad
 E=F^nEV^n-\sum_{j=1}^n F^j h V^j. \tag{3}
$$
The second identity follows by substitution. On $K=\bigcup_n\ker V^n$, the sum is pointwise finite. Thus $E$ vanishes on $K$ **iff** $FhV$ vanishes on $K$. Necessity follows from the first identity and $V(K)\subset K$. In particular for locally nilpotent $V$, the exact condition for $d=-h$ is $FhV=0$. This follows from centrality and $FV=p$, $ph=0$, or simply from $FV=0$ and commutation of $h$ with either $F$ or $V$. The equations for $dF,Vd,d^2$ and any chain conditions are dispensable in (3). For scalar $h$ with $h^2=0$, $d=-h$ forces $d^2=0$. With $2h=0$ this is $d=h$. It need not kill $h$ or $d$ itself, as $F=V=0,d=hI$ over the dual numbers shows. Under (1) in characteristic two the collapsed case additionally has $hF=Vh=0$.

For further precision, with locally nilpotent $V$ and $d^2=hd$, $h^2=0$, the necessary and sufficient condition for the **square** to vanish is that $h\sum_{j\ge1}F^j h V^j=0$ pointwise, directly by (3). Under scalar compatibility it is automatic. Without local nilpotence but with $FhV=0$, the exact obstruction for the equation $FdV=d+h$ alone is a fixed point of $T$. All solutions are $d=-h+E$ with $E=FEV$. Such $E$ kills $K$ and has image in $\bigcap_n F^n M$. In particular $\bigcap_n F^n M=0$ is another sufficient condition. No nilpotence condition is necessary for an individual collapsed solution, for example $V=I,F=h=d=0$ in characteristic two.

For module-linear operators on a finite-length module both kernel and image chains stabilize. For large $r$, $M=\ker V^r\oplus V^r M$ since $V^rM=V^{2r}M$ gives the sum and $\ker V^{2r}=\ker V^r$ gives zero intersection. On the second summand $V$ is invertible. Likewise for $F$. The residual fixed points are precisely maps $U:V^rM\to F^rM$ intertwining $V^{-1}$ with $F$, extended by zero on $\ker V^r$. This classifies the obstruction for the single equation, with other axioms imposing further constraints. The argument applies to finite-dimensional spaces. On a merely Artinian module the ascending kernel chain can fail to stabilize. For example $\mathbf Z[1/p]/\mathbf Z$ is Artinian since any proper subgroup has bounded exponent and is contained in a finite cyclic subgroup (unbounded orders would include all the nested cyclic subgroups). Multiplication by $p$ is surjective and locally nilpotent with strictly increasing kernels. Equation (3) remains valid.

**Sharp limits.**

* No infinite-dimensional or non-Artinian object escapes (3) with the stated pointwise nilpotence. Topological convergence $V^n v\to0$ alone is different. On a product of countably many copies of the repaired module in product topology use $F=F_0\otimes L$, $V=V_0\otimes S$, $d=d_0\otimes I$, with $S$ right shift inserting zero and $L$ left shift. Here this notation means apply the fixed matrices componentwise and then shift. As $LS=I$, (1) holds, $d^2\ne0$, and $V^n v\to0$ for all $v$. A vector with a nonzero second coordinate need never be killed. This example concerns (1) only.
* If $h$ is allowed to be a genuinely noncentral operator, even the square conclusion can fail. Over $\mathbf F_2$ take basis $X_0,X_1,X_2,Y_0,Y_1,Z_0,Z_1,W$. Put $VX_i=Y_i$, $dY_i=Z_i$, $FZ_i=X_{i+1}$ for $i=0,1$, $dX_0=W$, $dW=X_2$, with unlisted images zero. For $A=FdV$ set $h=A+d$. Then $V^2=FV=dF=Vd=dA=Ad=0$ and $A^2=d^2$ sends $X_0$ to $X_2$. Thus $h^2=0$, $hd=d^2\ne0$ and $FhV=A\ne0$. All five equations hold. The scalar hypothesis in K excludes this example.

### 1.5. Annihilation, exact exponent and specialization

For every integer $i\ge0$ define $C_i=[d,V^iF^i]$ with $[a,b]=ab-ba$. Assume only $dF=pFd$ and $Vd=pdV$ with $p$ central. Moving a single $p$ across each outer letter gives
$$
 pC_i=V C_{i-1} F\quad(i\ge1),\qquad
 p^r C_i=V^r C_{i-r}F^r\quad(0\le r\le i).
$$
Indeed $pdV^iF^i=VdV^{i-1}F^{i-1}F$ and $pV^iF^id=VV^{i-1}F^{i-1}dF$. Since $C_0=0$, $p^i C_i=0$. Equivalently both terms scaled by $p^i$ equal $V^i d F^i$. No division, prime hypothesis, commutation of $F,V$, or $FV=p$ is used. This also works for a fixed index with those relations in a big-Witt formalism. It does not certify a multi-index big-Witt module or any mixed-index relations.

**Sharpness as an algebra identity.** For a prime $p$ use the abelian group
$$
 M=\bigoplus_{j\ge0}\mathbf Z e_j\ \oplus\
 \bigoplus_{j\ge1}(\mathbf Z/p^j) f_j,\qquad f_0=0.
$$
Set $h=0$ and
$$
 Ve_j=e_{j+1},\quad Fe_0=e_0,\quad Fe_{j+1}=p e_j,\quad
 de_j=f_j,\quad Vf_j=p f_{j+1},\quad Ff_{j+1}=f_j,\quad df_j=0.
$$
The prescriptions respect the orders because $p^{j+1}f_{j+1}=0$. In particular $Vf_0=pf_1=0$. On $e_j$, $FV=p$, $FdV(e_j)=f_j$, $Vd(e_j)=pf_{j+1}=pdV(e_j)$, and $dF$ and $pFd$ both give $pf_{j-1}$ for $j>0$ and zero at $j=0$. On $f_j$, $FV=p$ and all words containing $d$ vanish. Also $d^2=0$. Thus even (1) holds. Now $C_i e_0=f_i$ for $i\ge1$. This proves exact additive order $p^i$ for the element in the **universal operator presentation**, by the upper bound and this image. It proves the same sharp bound for the two-relation presentation. The proof does not assume the example is a module over (2).

**Counterexample to exact order after specialization.** The matrices of VA 231-258 are
$$
 F=\operatorname{diag}(p,1),\quad V=\operatorname{diag}(1,p),\quad d=E_{21},\quad h=0.
$$
They work over $\mathbf Z$ for any $p$. Both composites are $pI$, $FdV=d$, $dF=Vd=pd$, $Fd=dV=d$, $d^2=0$. Thus $C_i=0$ for every $i$. The comment about a non-diagonal four-dimensional model at 246-247 describes no code there. Lines 264-265 compare powers of primes to a literal list. They never determine the order of an element.

In fact, if (1) holds with $h=0$ on an Artinian module with module-linear operators, then **all $C_i$ vanish**. Put $K_0=\ker d$. Since $d=FdV$, $V^{-1}K_0\subseteq K_0$, where inverse images are meant. The chain $V^{-r}K_0$ stabilizes at $N$ with $V^{-1}N=N$. The induced $V$ on $M/N$ is injective and therefore surjective by stabilization of its images and cancellation. For large $r$, the inverse image under its $r$-th power of $K_0/N$ is zero, so $K_0=N$. Thus $V$ induces an automorphism $U$ on $M/K_0$ and $F$ induces $pU^{-1}$ there, since $dF=pFd$ and $FV=p$. If $D:M/K_0\to M$ is induced by $d$, then $FD=DU^{-1}$ and $VD=pDU$. Applying these identities shows $dV^iF^i=V^iF^id=p^id$. This explains the need for a different witness.

### 1.6. Coefficients and ghosts

For $p$-typical Witt coordinates,
$$
 w_k(a)=\sum_{j=0}^k p^j a_j^{p^{k-j}},\quad
 w(V_c a)=(0,pw_0,pw_1,\ldots),\quad w_k(F_c a)=w_{k+1}(a).
$$
The shift for $V_c$ follows by substitution, that for $F_c$ is the Frobenius ghost identity. Over a $p$-torsion-free base the triangular formula proves injectivity by induction. Thus $F_cV_c=p$ with lengths $W_s\to W_{s+1}\to W_s$. VA 212-221 drops the last input coordinate, then compares three ghosts. It proves no length-preserving four-coordinate Frobenius statement. The inverse routine at 170-182 assumes integral ghost data with the required divisibility. General $p$-adic arithmetic lies outside its domain. For integer ghosts the image is exactly $w_k\equiv w_{k-1}\pmod{p^k}$, by $a^{p^s}\equiv a^{p^{s-1}}\pmod{p^s}$ (Fermat followed by binomial induction) and triangular inversion. The congruences persist under sums and products, explaining the successful examples.

The first $i$ ghosts of $V_c^i(1)$ are zero and the rest are $p^i$, whereas $p^i1$ has all ghosts $p^i$. Hence they differ over $\mathbf Z_p$. Equality $V_c(1)=p$ holds over **any** $\mathbf F_p$-algebra, by naturality from $\mathbf F_p$ (for instance $\mathbf F_p[t]$ refutes "only over $\mathbf F_p$" at 1078). For a direct proof compare the integral Witt vector $p1$ to $V_c(1)$. Their coordinates at zero agree modulo $p$. If their earlier coordinates agree modulo $p$, the differences of their $p^{k-j}$ powers at $j<k$ are divisible by $p^{k-j+1}$ by binomial induction. Equality of the two $k$-th ghosts for $k\ge1$ now forces the $k$-th coordinates to agree modulo $p$. Reduce all coordinates into the base ring. This argument never uses ghost injectivity in characteristic $p$. A difference of elements does not imply nonzero derivative. One can take the Witt additive module itself, its usual $F_c,V_c$, and $d=h=0$ in (1).

By (2), repeated $VxF=V_c(x)$ identifies the multiplication operator for $V_c^i(1)$ with $V^iF^i$, and the weight-zero Leibniz rule identifies the commutator with multiplication by $d_cV_c^i(1)$. Alternatively $C_i u=dV^i u$ whenever $Fu=u$ and $du=0$. These hypotheses must be supplied. [Example 4](https://arxiv.org/html/2612.50916v1#statement4j) gives the product of cyclic groups as extra information about the specific unit object. In that description the $i$-th coordinate detects the lower bound. The product decomposition itself is an external input. Neither the commutations nor the ghost example nor the universal witness proves it. No such topological decomposition is claimed as an independent result here.

## 2. Hankel determinants and the Ising specialization

### 2.1. Conventions, measures and continued fractions

Let $H_d(s)=(s_{i+j})_{0\le i,j\le d}$ have size $N=d+1$. Set $B_k=\binom{2k}{k}$, $C_k=B_k/(k+1)$, $(\mathcal R s)_k=4s_k-s_{k+1}$. Write $D_m(N)=\det H_{N-1}(\mathcal R^m C)$. On $0<x<4$ take
$$
 d\mu_B=\frac{dx}{\pi\sqrt{x(4-x)}},\qquad
 d\mu_C=\frac{4-x}{2}d\mu_B.
$$
The first is the image under $x=4u$ of the Jeffreys beta law with parameters $1/2,1/2$. Substitution $x=2+2\cos\theta$ gives $d\theta/\pi$ for $0<\theta<\pi$ after reversing limits. Its $k$-th moment is the constant coefficient of $(2+z+z^{-1})^k=z^{-k}(1+z)^{2k}$ by evenness and full-circle integration. Hence it is $B_k$. Since $B_{k+1}/B_k=2(2k+1)/(k+1)$, the other moments are $C_k$. Thus $\mathcal RB=2C$ termwise. The shift means multiplication of the measure by $4-x$, positive almost everywhere for each finite iterate. The resulting Gram matrices are positive definite since a nonzero polynomial cannot vanish on the whole interval. The name Rosati here denotes just this shift.

In the same angle variable $d\mu_C=(1-\cos\theta)d\theta/\pi$. Define
$$
 P_j(2+2\cos\theta)=\frac{\sin((j+1/2)\theta)}{\sin(\theta/2)}.
$$
The sine addition formula gives $P_0=1$, $P_1=x-1$ and $P_{j+1}=(x-2)P_j-P_{j-1}$ for $j\ge1$, so these are monic polynomials. The inner product becomes $2/\pi$ times the integral of two half-integer sines. Product-to-sum gives $\delta_{ij}$, including index zero. Taking the limit at zero angle gives $P_j(4)=2j+1$. At $x=0$ one gets $(-1)^j$. Monic change of basis has determinant one, so $D_0(N)=1$. For $\mu_B$ the monic basis is $1$ and $2\cos(j\theta)$ for $j\ge1$ by the same recurrence starting with $x-2$ and $(x-2)^2-2$. Cosine orthogonality gives squared norms $1,2,2,\ldots$, hence $\det H_d(B)=2^d$.

For clarity the associated Jacobi fraction can be derived formally. Multiplication by $x$ in the $P$ basis is the infinite symmetric tridiagonal $J$ with diagonal $1,2,2,\ldots$ and neighbors $1$. Thus $C_k=(J^k)_{11}$ by orthogonality. Each coefficient depends on only a finite truncation. A block inverse of $I-zJ$ expresses the formal generating function $C(z)$ in terms of the constant-tail resolvent $U$.
$$
 C(z)=\frac1{1-z-z^2U},\qquad U=\frac1{1-2z-z^2U}.
$$
The series $A$ with constant term one and $A=1+zA^2$ is unique by coefficient recursion. Since $(1-zA)^2=1-2z-z^2 A^2$, $U=A^2$ and $C(z)=A=1/(1-zA)$. This gives the Stieltjes fraction with every numerator $z$ and each denominator starting with one. It fixes the exceptional first diagonal. For $B$, in the orthonormal cosine basis the first neighbor is $\sqrt2$ and all others one, the diagonal is two throughout, giving $B(z)=1/(1-2z-2z^2U)$.

For any positive measure admitting a monic orthogonal basis $p_j$ of norms squared $h_j$, changing basis gives Gram determinant $\prod_{j<N} h_j$. In the orthonormal basis a factor $s-x$ therefore multiplies that determinant by $\det(sI-J_N)$, with $J_N$ the compression of multiplication by $x$. To identify the latter determinant with $p_N(s)$, observe that orthogonality kills multiplication entries more than one step from the diagonal. In the expansion of $xp_j$ the coefficient multiplying $p_{j-1}$ is $h_j/h_{j-1}$ by symmetry. Expanding the last row of the tridiagonal determinant gives exactly this recurrence with the same two initial values. In particular $\det H_d(\mathcal RC)=P_N(4)=2d+3$ with **positive** sign.

### 2.2. An evaluated Selberg integral at Vandermonde exponent two

Here is a proof avoiding any general integral evaluation as a black box. Let $(c)_j=\prod_{i=0}^{j-1}(c+i)$, with empty product one. Put $w(u)=u^{a-1}(1-u)^{b-1}$, $a,b>0$, and write $\mathrm B(a,b)=\int_0^1w(u)\,du$. Define the monic shifted Jacobi polynomial
$$
 q_j(u)=\frac{(-1)^j}{(a+b+j-1)_j\,w(u)}
 \frac{d^j}{du^j}\left[u^{a+j-1}(1-u)^{b+j-1}\right].
$$
Leibniz expansion after division by $w$ has terms proportional to $u^{j-r}(1-u)^r$. Its top coefficient before normalization is $(-1)^j$ times the falling factorial of $a+b+2j-2$ of length $j$, by differentiating $u^{a+j-1}u^{b+j-1}$ and comparing coefficients. This is $(-1)^j(a+b+j-1)_j$. Every boundary term in $j$ integrations by parts vanishes, since derivatives through $j-1$ leave positive endpoint exponents. Against degrees below $j$ the integral vanishes. Against $q_j$ its $j$-th derivative is $j!$, giving
$$
 h_j(a,b)=\frac{j!\,\mathrm B(a+j,b+j)}{(a+b+j-1)_j}.
$$
Expanding two Vandermonde determinants, integrating termwise and relabeling one permutation yields
$$
 \frac1{N!}\int_{[0,1]^N}\prod_{i<j}(u_i-u_j)^2\prod_i w(u_i)\,du_i
 =\det[\mathrm B(a+i+j,b)]_{0\le i,j<N}
 =\prod_{j=0}^{N-1}h_j(a,b). \tag{4}
$$
This is exactly the needed Selberg instance. There is no untracked $N!$.

For $a=1/2$, $b=m+3/2$, $x=4u$, the transformed measure is $4^{m+1}w(u)\,du/(2\pi)$. Monic polynomials scale to $4^j q_j(x/4)$. Consequently
$$
 D_m(N)=\left(\frac{4^{m+1}}{2\pi}\right)^N 4^{N(N-1)}
 \prod_{j=0}^{N-1} h_j(1/2,m+3/2). \tag{5}
$$
For an increment from $m-1$ to $m\ge1$ set $b=m+1/2$ in the old norms. Integration by parts or $\mathrm B(a,b+1)=b\mathrm B(a,b)/(a+b)$ gives, with $s=a+b=m+1$,
$$
 \frac{h_j(a,b+1)}{h_j(a,b)}
 =\frac{b+j}{s+2j}\,\frac{s+j-1}{s+2j-1}.
$$
Multiplying cancels the first $N$ consecutive factors of $(s-1)_{2N}$ against $(s-1)_N$. Hence
$$
 \frac{D_m(N)}{D_{m-1}(N)}
 =4^N\frac{(m+1/2)_N}{(m+N)_N}
 =\frac{(m-1)!(2m+2N-1)!}{(2m-1)!(m+2N-1)!}. \tag{6}
$$
For the last equality split $(2m+2N)!/(2m)!$ into its even and odd factors. This also derives the Christoffel endpoint value of the monic degree-$N$ polynomial for the preceding modified measure.

### 2.3. Products and boundaries

Starting at $D_0=1$ yields exactly
$$
 \boxed{\det H_d(\mathcal R^m C)=
 \prod_{j=1}^m\frac{(j-1)!(2d+2j+1)!}{(2j-1)!(2d+j+1)!}}\qquad(d,m\ge0).
$$
At $m=1$ the answer is $2d+3$. At $m=2$ multiply by $(2d+5)(2d+4)/6$ to get $\binom{2d+5}{3}$. At $N=1$ the ratio is $2(2m+1)/(m+1)$, giving $\binom{2m+1}{m}$ by induction. The determinant is integral since its entries are integral, even when an individual ratio is fractional.

The factor two in $\mathcal RB=2C$ appears once per row, so
$$
 \boxed{\det H_d(\mathcal R^m B)=
 \begin{cases}2^d&m=0,\\2^{d+1}D_{m-1}(d+1)&m\ge1.\end{cases}}
$$
This gives $2^{d+1}$ and $2^{d+1}(2d+3)$ at $m=1,2$. At $d=0$ the first three values are $1,2,6$. An unrestricted $\mathcal R^{-1}C$ is not defined uniquely. The sequences $B/2+c(4^k)_{k\ge0}$ have the same image $C$ but different first terms. Even positive measures allow $c>0$ by adding a mass at four. Extending by replacing the negative shift with zero would predict $2$ instead of $1$ at $(d,m)=(0,0)$.

VA 504-530 assumes adequate sequence length and nonnegative iterate count, silently acting as the identity for negative `m`. Lines 542-569 form polynomials through index 14, check orthogonality only through 12 and endpoint values through 13. Lines 571-592 check sizes 1 to 13. Lines 607-672 verify the proposed products on 54 pairs for each sequence and correctly branch at $m=0$. None of these loops is an induction. Equations (4)-(6) supply the missing proof.

### 2.4. Adversarial tests T04 and T05

An atom of mass $1/1000$ at 5 adds a positive semidefinite matrix to each original Gram matrix, preserving strict positivity at every size. After the shift it **subtracts** $vv^\top/1000$ with $v_i=5^i$. Explicit shifted determinants for increasing $d$ through the first negative are

| Base | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| $C$ | $2999/1000$ | $2471/500$ | $2997/500$ | $-557/200$ | $-5237/50$ |
| $B$ | $1999/1000$ | $1983/500$ | $931/125$ | $1021/125$ | $-1902/25$ |

For reproducibility, divide each entry by the unperturbed determinant to obtain $1-\sum_{k=0}^d p_k(5)^2/(1000 h_k)$ in the shifted monic basis. This follows by diagonalizing the Gram matrix and expanding the rank-one determinant. For $B$ shifted, $p_k=P_k$, $h_k=2$. For $C$ shifted, use $p_k=(P_{k+1}-r_kP_k)/(x-4)$, $r_k=(2k+3)/(2k+1)$, $h_k=r_k$. Divisibility at four, orthogonality and the norm follow by multiplying by $4-x$ and integrating against monic degree $k$. These rules give the table and keep the determinant negative subsequently. Lines 1123-1126 of VA group zero with negative and do not check earlier signs. For T05 the determinant with edge three is $P_{d+1}(3)$, giving $2,1,-1$. Both sign claims are true.

### 2.5. The Ising quantity without substituting the answer

Use the [finite-volume trace and moment transform, equations (84), (97), (101)-(103)](https://arxiv.org/html/2612.31314v1) of Li, Li, Qi and Sun. On a periodic cubic graph of side $L\ge3$ with $v=L^3$ vertices, put
$$
 Q_v(t,y)=\sum_{A\subseteq \mathrm{vertices}}t^{\#A}y^{\#\partial A/2}.
$$
The exponent is integral by degree six. The polynomial is monic and reciprocal by complementation. Let $Z$ be multiplication by $t$ modulo $Q_v$, invertible by constant term one. The finite value is
$$
 \mathrm{Pal}_{v,n}(y)=\frac1{2v}\operatorname{Tr}
 \left(\frac{Z^{-1}(1+Z)^2}{1-y}\right)^n
$$
where the power is inside the trace. For $n\ge1$ the paper uses the stable value for $L>2n$. To see the transform, over a splitting field let the roots with multiplicity be $r_j$. Reciprocation permutes them and the logarithmic derivative gives
$$
 G_m(y)=-\frac1v[t^m]\frac{tQ'_v}{Q_v}=\frac1v\sum_j r_j^{-m}
$$
in the stable range. Expanding $Z^{-n}(1+Z)^{2n}$ and pairing powers gives
$$
 (1-y)^n\mathrm{Pal}_n(y)=\tfrac12 B_n+
 \sum_{m=1}^n\binom{2n}{n+m}G_m(y).
$$
For the claimed specialization no theorem about stabilization at general $y$ or divisibility at $y=1$ is needed. Connectivity gives $Q_v(t,0)=1+t^v$. In the power basis $Z^v=-I$ and $Z^j$ has trace zero if $v\nmid j$, as it permutes the basis up to sign with no fixed point. For $1\le n<v$ only the constant power contributes. This proves stabilization at zero directly, under the weaker size condition there. At $n=v$ both extreme terms contribute and the answer drops by one. Thus
$$
 \boxed{\mathrm{Pal}_n(0)=\tfrac12\binom{2n}{n}=\binom{2n-1}{n-1}
 =D_{n-1}(1)}\quad(n\ge1).
$$
At $n=0$ a trace extension gives $1/2$ and the claimed nonnegative iterate is absent. The identity is a genuine consequence of the trace definition, already anticipated by the paper's Appendix C.2. It is shared by any connected graph with the same two zero-energy configurations and this transform. It carries no specific three-dimensional critical information.

For all $d$ there is a precise extension. Since $\mu_B$ is invariant under $x\mapsto4-x$,
$$
 (\mathcal R^{n-1} C)_{i+j}
 =\tfrac12\int(4-x)^{i+j}x^n\,d\mu_B(x).
$$
Replacing $(4-x)^i$ by $x^i$ is triangular with diagonal $(-1)^i$. The squared change of determinant is one, so
$$
 \det H_d(\mathcal R^{n-1} C)
 =\det[\mathrm{Pal}_{n+i+j}(0)]_{i,j=0}^d.
$$
For example at $n=1,d=1$ this gives $1\cdot10-3^2=1$, whereas the next scalar is $3$. A common finite volume suffices if $v>n+2d$ at zero.

VB 252-309 uses the four open boxes with weights $10,-15,3,3$. Enumerating selected vertices gives exponent $3\#A-e(A)$ with $e(A)$ the number of internal selected edges. Writing $q_j=[t^j]Q$ on each box, the coefficients of $tQ'/Q$ are $q_1,2q_2-q_1^2,3q_3-3q_1q_2+q_1^3$. Their negative weighted sums are $-y^3,-6y^5+7y^6,-45y^7+108y^8-64y^9$. Multiplication by $(1-y)^n$ checks the respective quotient rows $(1,1,1)$, $(3,6,9,8,7)$, $(10,30,60,85,105,84,64)$ in ascending order. The second row refutes a palindromic interpretation of the name. The reduction of the first weight by one changes the $n=2$ numerator at $y=1$ by $4-1=3$, as in T02. VB 841-850 sets `pal0_seq` to the target binomial, so the six-point check tests the Catalan side and binomial algebra only. The cited volume $(2n+1)^3$ is cubic, while exhaustive spin enumeration has $2^{(2n+1)^3}$ terms.

## 3. Predictive coding, endpoint stability and projection gates

### 3.1. Which Hessian?

An independent predictive-coding verifier at commit a352390 agrees with the Study C predictive-coding verifier at lines 369-404 and 694-730.
$$
 (Dx)_i=x_i-x_{i-1},\quad x_0=0,\qquad H=D^\top D.
$$
This is the Hessian of $\|Dx-b\|^2/2$ for fixed $b$. For raw gain two the diagonal similarity of the difference operator with $\sigma_i=2^{i-1}$ replaces subdiagonal $-2$ by $-2\sigma_{i-1}/\sigma_i=-1$. The theorem concerns this scalar equilibrated chain. Changing gain without rescaling gives, at $L=2$, diagonal $(5,1)$ and off-diagonal $-2$, already a different spectrum. Adding an output penalty $\beta x_L^2/2$ changes the last diagonal by $\beta$.

Let $J_L$ be the leading block of the Catalan $J$ in `2.1`, $Re_i=e_{L+1-i}$ and $S_{ii}=(-1)^{i-1}$. The Gram of column $i<L$ of $D$ with itself is two, that of column $L$ is one, neighbors pair to $-1$, and disjoint columns pair to zero. Reversal moves the first diagonal one of $J_L$ to the last. Multiplication on the two sides by $S$ changes every neighbor sign and preserves the diagonal. Hence
$$
 \boxed{H=SRJ_LRS=(SR)J_L(SR)^\top}.
$$
Both $S,R$ are orthogonal involutions, with no need for them to commute. At $L=1$ both matrices are $[1]$. At $L=2$ they are $H=\left(\begin{smallmatrix}2&-1\\-1&1\end{smallmatrix}\right)$ and $J_2=\left(\begin{smallmatrix}1&1\\1&2\end{smallmatrix}\right)$.

### 3.2. Determinants, spectrum and conditioning

Expanding the last row of $xI-J_L$ gives precisely the $P_L$ recurrence with initial determinants $1,x-1$. Therefore
$$
 \det(xI-H)=P_L(x),\quad \det H=1,\qquad
 \det(4I-H)=2L+1=\det H_{L-1}(\mathcal RC).
$$
The middle identity also follows from the unit lower triangular $D$. For $L=2$ the polynomial is $x^2-3x+1$. The sine quotient in `2.1` gives exactly $L$ distinct zeros, one for each angle $2j\pi/(2L+1)$ with $1\le j\le L$. Equivalently, as a polynomial identity,
$$
 q^L P_L(2+q+q^{-1})=\sum_{k=0}^{2L}q^k
$$
by the recurrence. Thus the eigenvalues in descending order are
$$
 \lambda_j=2+2\cos\frac{2j\pi}{2L+1}
 =4\cos^2\frac{j\pi}{2L+1},\quad 1\le j\le L.
$$
The version with $k\pi/(2L+1)$ requires even $k=2,\ldots,2L$. Starting at $k=1$ predicts 3 instead of 1 at depth one. Positivity of **one** determinant at four cannot prove this spectrum or the upper bound. For $\operatorname{diag}(5,6)$ the determinant there is two. The upper bound alone follows over the integers from positivity of all the leading principal minors of $4I-J_L$, namely $2j+1$.

Since $D^{-1}_{ij}=\mathbf1_{j\le i}$ by summation,
$$
 (H^{-1})_{ij}=\min(i,j),\qquad
 \operatorname{tr}(H^{-1})=L(L+1)/2=-P'_L(0)/P_L(0).
$$
The last equality follows by logarithmic differentiation of the characteristic product. With $\theta=\pi/(2L+1)$ the extreme eigenvalues are $4\cos^2\theta$ and $4\sin^2(\theta/2)$. Therefore
$$
 \kappa_2(H)=\frac{\cos^2\theta}{\sin^2(\theta/2)}
 \sim \frac{16}{\pi^2}L^2 .
$$
K line 25 replaces $\cos^2\theta$ by $\cos^2(\theta/2)$. Its $\cot^2(\theta/2)$ is three at $L=1$ while the condition number is one.

### 3.3. Three distinct stability questions

Write $e^+=(I-\alpha H)e$ with real step, $E(e)=e^\top He/2$. In an orthonormal eigenbasis the multipliers are $1-\alpha\lambda_j$. Consequently
$$
 E(e)-E(e^+)=\frac{\alpha}{2}\sum_j\lambda_j^2(2-\alpha\lambda_j)e_j^2 .
$$
At fixed $L$ strict decrease for every nonzero error, convergence to zero for every initial error, and Euclidean operator norm strictly below one are equivalent to
$$
 0<\alpha<\frac{2}{\lambda_{\max}}=\frac1{2\cos^2\theta}.
$$
For nonincrease or Lyapunov stability in the bounded-iterates sense, include both endpoints. At zero every state is fixed. At the upper endpoint the top mode alternates. At $L=1$ the strict range is $(0,2)$ and at $L=2$ it is $(0,4/(3+\sqrt5))$. For example $3/5$ works at depth two but fails at depth five, as $P_5(10/3)<0$.

The upper endpoints decrease strictly to $1/2$ from above. Thus **simultaneous strict descent at every finite depth** holds precisely for $0<\alpha\le1/2$. For mere Lyapunov stability the intersection is $[0,1/2]$. At $\alpha=1$, $P_2(2)=-1$ puts an eigenvalue above two. The leading two-dimensional subspace of $J_L$ has the same Rayleigh quotients as $J_2$, so the largest eigenvalue exceeds two for every $L\ge2$. The top eigenvector grows in norm while a bottom eigenvector decays. The Study C finite run follows by iterating the displayed update. The floors of $E_0/E_{10}$ for the equilibrated chain and $E_{10}/E_0$ for gain two are respectively 6715 and 39955982, obtained by iteration with $5I-2H$ and restoring $5^{-20}$ in the energy.

There is no contraction factor below one uniform in $L$ for any fixed step because $\lambda_{\min}\to0$. At $1/2$ the top multiplier also tends to $-1$. A limit operator requires a specified boundary. For the anchored half-line on $\ell^2(\mathbf N)$ let $U$ be the unilateral right shift and $H_\infty=(I-U)^*(I-U)=2I-U-U^*$. Its norm is four by the triangle inequality and long alternating test vectors, and long constant blocks have Rayleigh quotients tending to zero. Neither endpoint is an eigenvalue since the two endpoint forms are $\|(I\mp U)x\|^2$, with trivial kernels. For the reversed boundary $J_\infty=(I-U)(I-U)^*$, the zero form is $\|(I-U^*)x\|^2$ and $4I-J_\infty=4I-H_\infty+e_1e_1^*$, again with trivial kernels. Blocks supported away from the first coordinate give the same extrema.

For either operator $A$, $0<\alpha\le1/2$ gives $T=I-\alpha A$ a self-adjoint contraction of norm one. Here is an elementary strong convergence argument. $I-T^2=\alpha A(2I-\alpha A)$ is positive with trivial kernel, so its range is dense by self-adjointness. For any $x$, $\|(I-T^2)T^j x\|^2\le\|T^j x\|^2-\|T^{j+1}x\|^2$ since $0\le I-T^2\le I$. The differences telescope, so $T^j$ tends to zero on this dense range and hence strongly by contractivity. Its powers still have norm one, as near-constant blocks approximate eigenvalue one of $T$. A limiting scalar mode at four would be neutral at $1/2$ if present. These distinctions prevent an endpoint claim about uniform exponential decay.

### 3.4. Projector circle, K lines 26-29

On a complex Hilbert space let $P=P^*=P^2$ and $T_g=I-gP$. Orthogonal decomposition gives $T_g=I$ on $\ker P$ and $T_g=(1-g)I$ on $\operatorname{im}P$. Equivalently
$$
 T_g^*T_g=I-(2\operatorname{Re}g-|g|^2)P.
$$
For $P\ne0$, nonexpansion is equivalent to $|1-g|\le1$, unitarity to equality, and singularity to $g=1$ with kernel $\operatorname{im}P$. Strict operator contraction additionally requires $P=I$ and $|1-g|<1$ on a nonzero space. For $P=0$ every gate is the identity, disproving all unrestricted "iff" versions. For $P=\operatorname{diag}(1,0)$ even $g=1$ has norm one. These are algebraic operator statements.

* Study D 345-397 uses the real unit vector $(2,2,1)/3$. Complex vectors require $vv^*$ and unit norm, or division by $v^*v$. For example $v=(i,0)$ has $vv^\top=\operatorname{diag}(-1,0)$, which is not a projector. At fixed $P$ the image multiplier for $g=-7/20$ over 24 steps is $(27/20)^{24}$ between $13427/10$ and $13428/10$. A product of unitary choices $g=1-e^{i\phi}$ preserves norm even for changing projectors. The result concerns this linear gate only.
* Study E 281-304, 747-751 uses the self-adjoint swap $\tau$ on $\mathbf C^3\otimes\mathbf C^3$. With $P=(I-\tau)/2$, $g=2a$ is unitary exactly when $|a|^2=\operatorname{Re}a$. The real $a=3/10$ fails. Study F 928-936 needs two invertible for these idempotents. In characteristic two the ordinary two-coordinate swap has $I-\tau\ne0$ and $(I-\tau)^2=0$. The direct-sum action of an existing idempotent remains valid in any characteristic.
* Study G 175-217 and VA 417-471 use a **signature** Hermitian form. For nonisotropic $r$, $P_r v=\langle v,r\rangle r/\langle r,r\rangle$ is self-adjoint for that form. Its complement is orthogonal for the same form, so $|1-g|=1$ gives an isometry. For $g=-\omega$ with $\omega^2+\omega+1=0$, $1+\omega=-\omega^2$ has order six. For $g=2$ the order is two. The norm-one and norm-two roots make the corresponding maps integral over the Eisenstein integers. Positivity cannot be used for the disk criterion here. In signature $(-,+,+)$, $r=(1,1,1)$ gives $P_r e_1=-r$ and $(I+\omega P_r)e_1=e_1-\omega r$ of Euclidean squared norm five. The single test orbit in VA does not establish a general isometry by itself.
* VB 837-871 mentions norm preservation alongside idempotence. Its own XSA example sends a unit vector to zero. Orthogonal complement projection preserves norm only on the retained subspace.

## 4. A chord class and an adjoint Casimir calculation

### 4.1. Fix the chord conventions before evaluating

Work in characteristic zero, over $\mathbf C$ for Lie algebras and rational scalars for diagrams. Here $\mathcal A_4$ means the degree-four oriented circle chord space modulo 4T and 1T, unrelated to the Dynkin symbol $A_4$. VA 680-708 orders the rotation-minimal sorted pair lists lexicographically, starting at **zero**. There are 105 pairings before rotation and 18 representatives. One can recover the entries below by pairing the first unused point with each of the remaining ones recursively, and keeping a list iff it is at most all eight rotations after sorting. Equal letters encode one chord.

| Index | Pairs on $0,\ldots,7$ | Word |
|---|---|---|
| 11 | 02, 13, 46, 57 | ABABCDCD |
| 12 | 02, 14, 36, 57 | ABACBDCD |
| 15 | 03, 15, 26, 47 | ABCADBCD |

Set $z_4=D_{11}-D_{12}+\tfrac12D_{15}$. Use defining trace form $\operatorname{tr}_W(XY)$ on matrices and normalized circle trace $\operatorname{tr}_W/\dim W$. The tensor on entries $(a,b),(c,d)$ of the paired matrices is the inverse form. Write
$$
 P=\delta_{ad}\delta_{cb},\quad I=\delta_{ab}\delta_{cd},\quad
 T=\delta_{ac}\delta_{bd},\quad U=J_{ac}J_{bd}
$$
with $J$ the block skew form with blocks $\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$. The three raw tensors and single-chord scalars are

| Defining space | Raw tensor $t$ | Single chord $c_1$ |
|---|---|---|
| $\mathfrak{sl}_N$ | $P-I/N$ | $N-1/N$ |
| $\mathfrak{so}_M$ | $(P-T)/2$ | $(M-1)/2$ |
| $\mathfrak{sp}_{N}$, $N=2r$ | $(P-U)/2$ | $(N+1)/2$ |

Indeed on all matrices the trace dual of $E_{ab}$ is $E_{ba}$. Project the first factor orthogonally to traceless matrices by subtracting $\operatorname{tr}(X)I/N$, to skew matrices by $(X-X^\top)/2$, or to symplectic matrices by $(X-J^{-1}X^\top J)/2$. Each is a trace-self-adjoint idempotent onto the indicated subspace. This gives the table, with the last sign fixed by $J^{-1}=-J$. Multiplying the two factors and summing the inner index gives $c_1$ times identity.

Deframing at each chord replaces $t$ by $t-c_1 I$. Expanding the product is exactly the deletion formula of VA 782-797 with empty evaluation one. The new tensor gives zero on an adjacent single chord. Invariance of the trace pairing gives $[X\otimes1+1\otimes X,t]=0$ by cancellation on dual bases. Contracting against the remaining factor gives $[t_{12},t_{13}+t_{23}]=0$, the difference of the four local 4T terms. Scalar subtractions commute and preserve this relation. Thus these evaluations descend to the specified unframed quotient. The argument also covers the elementary low-dimensional tensor evaluations where simplicity is absent.

### 4.2. A finite symbolic contraction proof

For $\mathfrak{sl}$ the corrected tensor is $P-NI$. For $\mathfrak{so}$ it is $(P-T+(1-M)I)/2$. At site $j$ give row and column the labels $2j,2j+1$. First link each column to the following row cyclically. A local tensor $P,T,I$ then pairs its four legs respectively as $(ad,cb),(ac,bd),(ab,cd)$. Every closed component has one free index. If there are $\ell$ components, the normalized trace contributes $X^{\ell-1}$. In the following rows column $h$ contains the sum of $(-1)^{\#T}X^{\ell-1}$ for exactly $h$ choices of $I$, omitting scalar factors. Type $\mathfrak{sl}$ forbids $T$.

| Series and diagram | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| sl 11 | $1$ | $4X$ | $2+4X^2$ | $4X$ | $1$ |
| sl 12 | $1$ | $4X$ | $3+3X^2$ | $4X$ | $1$ |
| sl 15 | $X^2$ | $4X$ | $5+X^2$ | $4X$ | $1$ |
| so 11 | $(X-1)^2$ | $4(X-1)^2$ | $4X^2-6X+2$ | $4(X-1)$ | $1$ |
| so 12 | $X-1$ | $2X^2-2X$ | $3X^2-3X$ | $4(X-1)$ | $1$ |
| so 15 | $2X^2-5X+3$ | $-2X^2+10X-8$ | $X^2+3X-4$ | $4(X-1)$ | $1$ |

For an explicit way to reproduce every integer in this small enumeration, let $c$ be the permutation swapping the circle-linked pairs and $b$ the permutation swapping the local pairs. Each alternating component splits into two cycles of $cb$, including two fixed points for a doubled edge. The following pseudocode thus counts all $2^4$ or $3^4$ states exactly once.

```text
for each of the three pair lists
    for each four-letter word in the allowed tensor alphabet
        initialize b with the eight local swaps specified by that word
        mark all 16 labels unused and set cycles = 0
        while some label is unused
            start at its smallest unused label and increment cycles
            while the current label j is unused
                mark j used
                set j = c(b(j)) where c(k) = k+1 for odd k, k-1 otherwise, modulo 16
        add (-1)^(number of T) to column (number of I), exponent cycles/2 - 1
```

Multiplying columns by $(-N)^h$ for sl, or $(1-M)^h/16$ for so, and summing gives

| Diagram | $W_{\mathfrak{sl}_N}$ | $16W_{\mathfrak{so}_M}$ |
|---|---|---|
| $D_{11}$ | $(N^2-1)^2$ | $(M-1)^2(M-2)^2$ |
| $D_{12}$ | $-(N^2-1)$ | $(M-1)(M-2)^2$ |
| $D_{15}$ | $-2N^2(N^2-1)$ | $-(M-1)(M-2)(2M^2-9M+6)$ |

It follows by expansion that
$$
 W_{\mathfrak{sl}_N}(z_4)=(N^2-1)(N^2-1+1-N^2)=0,\qquad
 W_{\mathfrak{so}_M}(z_4)=\frac{(M-1)(M-2)(M+2)}{32}.
$$
This calculation proves the identities in a polynomial ring. In particular the nonzero orthogonal value at five proves $z_4\ne0$ in the quotient. One can also justify the original interpolation after supplying a degree bound. Contract erased chords first. Each remaining chord changes the number of circle components by at most one, so $\ell\le1+4-h$. The erased factors have degree at most $h$. For sl the cancellation to $P-NI$ is essential to remove negative powers. VA 819-855 samples six and nine dimensions and line 832 inserts a zero coefficient array by hand. The samples alone do not establish the bound. Using $(-1/N)^h$ instead for sl at $N=2$ gives raw values $(9,-3,21)/16$, hence $45/32$, verifying T06.

### 4.3. Negative dimension and representation dependence

Here is a sign check valid at every chord count $k>0$. For symplectic dimension $N=2r$, rotate each row index on both its local factor and its trace link by $J$. Orthogonality $J^\top J=I$ preserves contraction. A link becomes $J_{\mathrm{row,previous\ column}}$, and $P,U,I$ become $J_{ad}J_{cb},J_{ac}J_{bd},J_{ab}J_{cd}$ respectively. For two oriented matchings $\sigma,\tau$ on $2q$ legs, let their signs be the signs of the permutations listing their ordered pairs. The contraction of the corresponding $J$ entries equals
$$
 \operatorname{sgn}(\sigma)\operatorname{sgn}(\tau)(-1)^{q-\ell}N^\ell .
$$
Reversing an edge changes both sides by a minus, and relabeling leaves the sign product invariant. On a consistently directed cycle of length $2s$ the trace is $\operatorname{tr}J^{2s}=(-1)^sN$ and the sign product is $-1$ from a cyclic shift. Multiplication over cycles proves the formula.

Here $q=2k$. Relative to row-column pair order the trace matching has sign $(-1)^{q-1}$ by a column cycle, while each $P$ or $U$ reverses local parity. The extra sign before scalar coefficients is $(-1)^{\#P+\#U+\ell-1}$. The symplectic erase coefficient $-(N+1)$ inside the tensor divided by two is the negative of the orthogonal one at $M=-N$. With the normalized trace, $\ell-1$ supplies the sign from evaluating the dimension power at $-N$. Thus
$$
 W_{\mathfrak{sp}_{N}}(D)=(-1)^k W_{\mathfrak{so}_{-N}}(D)
$$
as polynomial substitution for deframed diagrams. The same sign holds for raw tensors omitting erasures. At odd degree the raw single chord is already a counterexample to signless substitution.

Use $N\ge2$ for actual simple $\mathfrak{sl}_N$, $M\ge3$ except $4$ for simple orthogonal algebras, and even $N\ge2$ for symplectic. The tensor formulas still work at ordinary positive dimensions outside simplicity. Negative dimensions and $M=0$ refer only to polynomial continuation. At zero, trace normalization by $M$ has no meaning. The roots $1,2,-2$ encode the zero orthogonal algebra, the abelian case and the symplectic plane. The study writes $\mathfrak{sp}_r$ by rank, while here $\mathfrak{sp}_{2r}$ uses defining dimension.

| Pair | First defining $z_4$ value | Second defining $z_4$ value |
|---|---:|---:|
| $\mathfrak{so}_5,\mathfrak{sp}_4$ | $21/8$ | $-15/8$ |
| $\mathfrak{so}_6,\mathfrak{sl}_4$ | $5$ | $0$ |
| $\mathfrak{so}_7,\mathfrak{sp}_6$ | $135/16$ | $-7$ |

Changing invariant form to $\lambda\operatorname{tr}_W$ scales degree $k$ by $\lambda^{-k}$, since both inverse tensor and single-chord scalar scale by $\lambda^{-1}$. For long roots of squared length two one uses $\operatorname{tr}_W/2$ on the displayed orthogonal examples and $\operatorname{tr}_W$ for sl and sp. Indeed the paired Cartan eigenvalues $\pm h_i$ give trace form $2\sum h_i^2$, with long roots $e_i\pm e_j$ in B,D and $2e_i$ in C. Thus the orthogonal fourth-degree values scale by 16 in that convention. The first two pairs involve isomorphic Lie algebras with different representations. In particular the six-dimensional $\Lambda^2\mathbf C^4$ of $\mathfrak{sl}_4$ preserves the symmetric wedge pairing into a fixed volume line. The action is nonzero and hence injective by simplicity, and dimensions $15=15$ identify its image with $\mathfrak{so}_6$. This refutes the extension to all representations of a special linear algebra. The five-dimensional example similarly comes from the primitive alternating square of the symplectic four-space, removing the invariant form line from the six-dimensional wedge pairing. The induced nonzero action identifies the two ten-dimensional algebras. At group level the compact $\mathrm{Sp}(2)$ has central $\pm I$ whereas $\mathrm{SO}(5)$ has trivial center. The group equality suggested at VA 999 is too strong.

Finally the two-chord crossing ABAB has orthogonal deframed weight $-(M-1)(M-2)/4$ by the same two-site tensor expansion (the raw terms $PP,PT,TP,TT$ before signs give $1,1,1,M$, hence $(M-1)/4$). Subtract $c_1^2$. Thus the B3 and C3 defining tests already differ at degree two, $-15/2$ and $-14$. The coincidence of two degree-four tests is not a common first distinguishing degree.

### 4.4. Casimir conventions and the actual first three traces

Let $\mathfrak g$ be a finite-dimensional complex simple Lie algebra, $d=\dim\mathfrak g$. Here $d$ no longer denotes the Hankel index. Let $C$ be the **quadratic** Casimir acting by the diagonal action on $S^2\mathfrak g$, normalized so it acts on the adjoint by $2t$. Define
$$
 T_k=\frac{\operatorname{Tr}_{S^2\mathfrak g} C^k}{d(2t)^k}\quad(k\ge1).
$$
These are powers of the same Casimir. The trace of the identity is $d(d+1)/2$, unnormalized. There is no defining representation in this calculation.

An elementary proof avoids any assumption on the Vogel decomposition. In a Killing-orthonormal complex basis $e_i$, let $A_i=\operatorname{ad}e_i$ and $f_{ijk}=([e_i,e_j],e_k)$. Invariance gives alternating $f$ and $A_i^\top=-A_i$. By definition $\operatorname{tr}A_i A_j=\delta_{ij}$, hence $\sum_{jk}f_{ijk}f_{ljk}=-\delta_{il}$ and $\sum A_i^2=I$ by taking entries. Put $\Omega=\sum A_i\otimes A_i$. Expanding the diagonal action shows that $C/(2t)=2(I+\Omega)$ with this Killing normalization. On the full tensor square,
$$
 \operatorname{Tr}\Omega=0,\quad \operatorname{Tr}\Omega^2=d,\quad
 \operatorname{Tr}\Omega^3=-d/4.
$$
Indeed skew transpose and cyclicity give $\operatorname{tr}A_i A_j A_k=\tfrac12\operatorname{tr}[A_i,A_j]A_k=f_{ijk}/2$. Squaring and summing uses the bilinear contraction, with no complex conjugation.

For the bracket $b(x\otimes y)=[x,y]$ and flip $\tau$, we have $bb^\top=-I$ by the same contraction and $\Omega(I-\tau)=b^\top b$. Pairing the latter with $u\otimes v$ gives
$$
 ([x,u],[y,v])-([y,u],[x,v])=([x,y],[u,v])
$$
by invariance and Jacobi. Thus on the alternating square $\Omega$ acts by $-1/2$ on $\operatorname{im}b^\top$ of dimension $d$ and by zero on the complementary kernel of $b$ of dimension $d(d-3)/2$. Subtracting its power traces gives on the symmetric square
$$
 \operatorname{Tr}\Omega=d/2,\quad\operatorname{Tr}\Omega^2=3d/4,\quad
 \operatorname{Tr}\Omega^3=-d/8.
$$
Binomial expansion of $2^k(I+\Omega)^k$ proves
$$
 \boxed{T_1=d+2,\qquad T_2=2d+9,\qquad T_3=4d+33.}
$$
This proof applies without low-rank exceptions or a division by a difference of Vogel parameters. Using $t$ in the denominator in place of $2t$ multiplies the answers by $2^k$.

### 4.5. The rational plane calculation

For conventions compare [Isaev and Krivonos, *Split Casimir Operator and Universal Formulation of the Simple Lie Algebras*](https://www.mdpi.com/2073-8994/13/6/1046). The following derivation uses the expressions in VA 880-925 directly. Put $(a,b,c)=(\alpha,\beta,\gamma)$,
$$
 t=a+b+c,\quad s=ab+ac+bc,\quad q=abc,\quad f(X)=X^3-tX^2+sX-q,
 \qquad d=-f(2t)/q=1-\frac{2t(2t^2+s)}q .
$$
Initially require $qt d\ne0$ and distinct roots. For $x$ one of $a,b,c$ with others $y,z$, the $j=2$ recurrence gives the formal dimension and Casimir eigenvalue
$$
 Y_x=-\frac{dt(2t-3x)(t+y)(t+z)}{x(2t-x)f'(x)},\qquad E_x=4t-2x.
$$
There is also a singlet of eigenvalue zero. These are homogeneous in the sense that parameter scaling leaves dimensions and normalized traces invariant. Set
$$
 B(X)=3X^2-8tX+10t^2+3s+(d-1)(X^2-tX+s).
$$
Since $q/x=x^2-tx+s$, expansion gives $Y_x=dt B(x)/((2t-x)f'(x))$. Lagrange interpolation
$$
 B(X)=\sum_{f(x)=0} \frac{B(x) f(X)}{(X-x)f'(x)}
$$
at $X=2t$ gives $\sum Y_x=dt B(2t)/f(2t)=(d+2)(d-1)/2$, using $B(2t)=(d+2)(2t^2+s)$. Adding one gives the full symmetric dimension. Also
$$
 \frac{\prod_x(2t-x)(t+x)}{q^2}
 =-d\,\frac{2t^3+ts+q}{q}=d(d-3)/2,
$$
agreeing with the alternating complement.

Let $M_j=\sum_x x^j B(x)/f'(x)$. It is the $X^2$ coefficient of the remainder of $X^jB(X)$ modulo $f$, by the same interpolation. Replacing $X^3$ by $tX^2-sX+q$ gives
$$
 M_0=d+2,\quad M_1=-5t,\quad M_2=5t^2,\quad
 M_3=tM_2-sM_1+qM_0=t^3+3ts+3q.
$$
For example multiplication of a remainder $uX^2+vX+w$ by $X$ changes its coefficients to $(tu+v,w-su,qu)$. Cancelling one factor $2t-x$ now gives
$$
 \frac{\sum Y_x E_x^k}{d(2t)^k}
 =\sum_{j=0}^{k-1}\binom{k-1}j 2^{k-1-j}(-1/t)^j M_j.
$$
This proves the same first three laws identically, and
$$
 \boxed{T_4=8d+105-\frac{3s}{t^2}-\frac{3q}{t^3}.} \tag{7}
$$
This proof is independent of the 21 sampled points. VA 880-903 uses `/` safely on its actual `Fraction` inputs, but calling the helpers directly with integers would allow floating division. The independent verifier converts the parameters first.

### 4.6. Domains, collisions and normalizations

At a non-Lie triple the preceding computation is a rational identity. For example $(-2,7,11)$ gives $d=1275/11$. There is no vector space of that dimension. At $(0,1,2)$ the dimension formula has a zero denominator, at $(-3,1,2)$ the normalization $t$ vanishes, and at $(-2,1,2)$ the dimension vanishes. Simplified rational limits at such points need not define the original normalized trace. When roots coincide, aggregate formulas above extend wherever their remaining denominators permit. Separate rational multiplicities can have poles or path-dependent assignments. For example $(1,1,3)$ cannot be inserted in the displayed $Y_1$ denominator. For the actual $A_1$ and $D_4$ the repeated channels are merged below.

For long-root length squared two the table is as follows. It is up to permutation and the usual common projective rescaling. Here $M$ is orthogonal vector dimension and $N$ is special-linear vector dimension.

| Type | Parameters | $t$ | $d$ |
|---|---|---:|---:|
| $A_{N-1}$, $N\ge2$ | $(-2,2,N)$ | $N$ | $N^2-1$ |
| $B_r$, $M=2r+1$, $r\ge2$ | $(-2,4,M-4)$ | $M-2$ | $M(M-1)/2$ |
| $C_r$, $r\ge2$ | $(-2,1,r+2)$ | $r+1$ | $r(2r+1)$ |
| $D_r$, $M=2r$, $r\ge4$ | $(-2,4,M-4)$ | $M-2$ | $M(M-1)/2$ |
| $G_2$ | $(-2,10/3,8/3)$ | 4 | 14 |
| $F_4$ | $(-2,5,6)$ | 9 | 52 |
| $E_6$ | $(-2,6,8)$ | 12 | 78 |
| $E_7$ | $(-2,8,12)$ | 18 | 133 |
| $E_8$ | $(-2,12,20)$ | 30 | 248 |

$D_3$ is $A_3$, $B_2$ is $C_2$, $D_2$ is not simple, and rank-one B and C are treated as $A_1$. The point $(-2,8/3,4/3)$ is another valid parametrization of the $A_1$ spectrum, distinct from $(-2,2,2)$. The common spectrum is $0$ once and $12$ five times. At $D_4$ the two equal parameters four give combined multiplicity 105 at eigenvalue 16. The other nontrivial value is 28 with multiplicity 300. In particular a limit splitting the 105 as $105+0$ is a channel convention. The combined eigenspace can be reducible.

### 4.7. Independent verification of the classical spectra for every rank

The following tensor computation supplies the link between formal parameters and actual spectra, including the quartic law. If $t_{\mathrm{split}}$ denotes the inverse form tensor, expanding the squared sum of generators on a tensor power gives the sum of single-factor Casimirs plus twice each pair tensor. This follows by distributing the two factors and using symmetry of the inverse form. Casimir commutes with the action by the same invariance identity used for 4T.

**Type A.** For $W=\mathbf C^N$,
$$
 S^2\operatorname{End}W =
 (S^2W\otimes S^2W^*)\oplus(\Lambda^2 W\otimes\Lambda^2 W^*).
$$
Indeed simultaneous row and column flips must have product $+1$. Denote their common sign by $\sigma$. In either part contract a row with a column. The insertion of a matrix $A$ with entries
$$
 \delta^i_k A^j_l+\sigma\delta^j_k A^i_l+
 \sigma\delta^i_l A^j_k+\delta^j_l A^i_k
$$
contracts over $i=k$ to $(N+2\sigma)A+\operatorname{tr}(A)I$. This is invertible on scalar and traceless parts for $N\ge3$, proving surjectivity. The kernel has every contraction zero by symmetry. The $\mathfrak{gl}_N$ trace tensor is the swap on like factors and minus the trace insertion-contraction on unlike factors, by matrix units and the negative transpose dual action. Each single-factor Casimir is $N$. On the kernel the total is $4N+4\sigma$. The central generator acts trivially here and on all of $S^2\operatorname{End}W$. On each quotient $\operatorname{End}W$ the eigenvalues are zero on scalars and $2N$ on traceless matrices by the same pair calculation.

Since $\operatorname{End}W=\mathbf1\oplus\mathfrak{sl}_N$, remove one copy of $\mathbf1\oplus\mathfrak{sl}_N$ from the symmetric square calculation. There remain one singlet, one adjoint and the two kernels of dimensions $[N(N+\sigma)/2]^2-N^2$. These are exactly $Y_c,Y_a,Y_b$ for the three nonsinglet slots in that order (adjoint, plus, minus), by substitution in `4.5`. At $N=3$ the minus kernel is zero. At $N=2$ the minus sector consists of the singlet alone, and the plus kernel has dimension five, yielding the rank-one spectrum given above.

**Types B, C, D.** On an $M$-space let $B^\top=\epsilon B$ with $\epsilon=1$ for orthogonal and $-1$ for symplectic. Use a standard metric or skew form. The adjoint identifies with pairs of symmetry $-\epsilon$ by lowering an index. Write $\mathcal T=S^2\mathfrak g$ inside $W^{\otimes4}$ using this identification. Pair swaps obey $P_{12}=P_{34}=-\epsilon I$, $P_{13}P_{24}=I$ on this subspace. The projection $A$ to $\Lambda^4W$ for the orthogonal case or $S^4W$ for the symplectic case restricts to
$$
 A=(I-\epsilon(P_{13}+P_{14}))/3,\qquad \sum_{i<j}P_{ij}=-6\epsilon A.
$$
Indeed the full permutation average has three cosets of the stabilizer of the pairing, with representatives $1,(13),(14)$ and the indicated symmetry signs. The second formula uses $P_{13}=P_{24}$ and $P_{14}=P_{23}$ on $\mathcal T$.

Contract slots 1 and 3 with $B^{ik}=(B^{-1})_{ik}$. The output has symmetry $\epsilon$ by exchange of the two pairs. For an output tensor $S$ insert
$$
 B_{ik}S_{jl}-\epsilon B_{jk}S_{il}-\epsilon B_{il}S_{jk}+B_{jl}S_{ik}.
$$
Contraction gives $(\epsilon M-2)S+B\sum B^{ik}S_{ik}$, invertible on traceless and scalar parts (the latter factor is $2\epsilon M-2$). The map is therefore onto. Its kernel is fully traceless, since within-pair traces vanish by symmetry and other cross traces are equivalent. The image of $A$ is fully traceless as well.

From the raw tensors in `4.1` the trace-form Casimir on $k$ factors is $k(M-\epsilon)I/2+\sum_{i<j}(P_{ij}-K_{ij})$, where each $K$ factors through contraction. The long-root normalization multiplies by $b=2$ in the orthogonal and $b=1$ in the symplectic case. On the adjoint the result is $b(M-2\epsilon)=2t$. On $\mathcal T$ this gives the following complete list, using invariant subspaces and quotients, which is sufficient for traces.

| Space | Eigenvalue | Multiplicity |
|---|---:|---:|
| Scalar line | 0 | 1 |
| Traceless output pair | $bM$ | $M(M+\epsilon)/2-1$ |
| Image of $A$ | $b(2M-8\epsilon)$ | $a_4=\binom M4$ for orthogonal, $\binom{M+3}4$ for symplectic |
| Fully traceless part killed by $A$ | $2b(M-\epsilon)$ | $d(d+1)/2-M(M+\epsilon)/2-a_4$ |

The pair row follows from the two-factor formula with swap $\epsilon$, and the last two from the four-factor swap sum. For orthogonal types the three nonscalar rows correspond to $c,b_{\mathrm{Vogel}},a$ and for symplectic types to $c,a,b_{\mathrm{Vogel}}$. Substitution of the triples in `4.5` gives respectively the pair dimension minus one and the displayed fourth-power dimension, leaving the last by the total. At $M=8$ the first two nonscalar rows give $35+70=105$. Thus no singular individual projector is needed.

### 4.8. Exceptional types by finite root arithmetic

For completeness here is a reproducible finite proof of the exceptional spectra, using weight-space traces and no assumption that the Vogel summands exist. We specify the root systems by their usual simple-root diagrams, so the inputs are just the root data defining the five types. Use the adjoint root-space description (one weight per root and $r$ zero weights for rank $r$), with the invariant form giving long roots squared length two. The following precise instructions also give a small independent way of checking the table.

Number nodes from zero. For $E_r$ take the chain $0,\ldots,r-2$ with node $r-1$ attached to 2. For $F_4,G_2$ use chains. Give nodes integer lengths $h_i$ equal to all ones in E, $(2,2,1,1)$ in F and $(1,3)$ in G. Put $H=\max h_i$. The Gram matrix in simple roots has diagonal $2h_i/H$ and edge entries $-\max(h_i,h_j)/H$, zero otherwise. The Cartan matrix $A$ is obtained by multiplying row $i$ by $H/h_i$. Starting with the coordinate unit vectors, close the set under $w\mapsto w-(Aw)_i e_i$. To see that the enumeration is exhaustive, observe that a positive nonsimple root has positive inner product with some simple root by its positive squared length, and reflection there decreases height while leaving a positive root (another positive coordinate remains). Negatives follow by reflection of a simple root and symmetry. Take the nonnegative roots $\Phi^+$ and $2\rho=\sum_{\alpha>0}\alpha$. Reflection in a simple root permutes the other positives, so $(\rho,\alpha_i)=h_i/H$. The highest root $\theta$ gives the adjoint scalar $(\theta,\theta+2\rho)=2t$ by the calculation below.

Let $m_0(\mu)$ count unordered pairs, with repetition of basis vectors allowed, from the list of roots together with $r$ individually labeled zeros, summing to $\mu$. This is the weight multiplicity on $S^2\mathfrak g$. Put $m_j(\mu)=\operatorname{Tr}(C^j\mid (S^2\mathfrak g)_\mu)$. With dual root vectors $e_\alpha,f_\alpha$ normalized by the form, their bracket acts on weight $\nu$ as $(\nu,\alpha)$ by invariance. The Cartan contribution is $(\mu,\mu)$, and each pair $e_\alpha f_\alpha+f_\alpha e_\alpha$ gives $(\mu,\alpha)+2f_\alpha e_\alpha$. This proves the highest-weight scalar formula and yields
$$
 m_{j+1}(\mu)=(\mu,\mu+2\rho)m_j(\mu)
 +2\sum_{\alpha\in\Phi^+}\sum_{k\ge1}(\mu+k\alpha,\alpha)m_j(\mu+k\alpha). \tag{8}
$$
Indeed move $e_\alpha$ past the trace to the next weight space using $\operatorname{Tr}(AB)=\operatorname{Tr}(BA)$ even for rectangular maps. Commute $C^j$ through the generators, then write $e_\alpha f_\alpha=f_\alpha e_\alpha+[e_\alpha,f_\alpha]$ there. Iteration ends above the finite weight set. Missing weights contribute zero.

Here are the finite arithmetic results. In the spectrum column, $x^{[n]}$ denotes value $x$ with multiplicity $n$, in addition to a single zero in every row. The column $R$ is the trace of $C^2(C-u)^2(C-v)^2$ for the two displayed values $u,v$.

| Type | Positive roots | $2t$ | $\sum m_0$ | $\sum m_1$ | $\sum m_2$ | $R$ | Nonscalar spectrum |
|---|---:|---:|---:|---:|---:|---:|---|
| $G_2$ | 6 | 8 | 105 | 1792 | 33152 | 0 | $20^{[77]},(28/3)^{[27]}$ |
| $F_4$ | 24 | 18 | 1378 | 50544 | 1903824 | 0 | $40^{[1053]},26^{[324]}$ |
| $E_6$ | 36 | 24 | 3081 | 149760 | 7413120 | 0 | $52^{[2430]},36^{[650]}$ |
| $E_7$ | 63 | 36 | 8911 | 646380 | 47401200 | 0 | $76^{[7371]},56^{[1539]}$ |
| $E_8$ | 120 | 60 | 30876 | 3720000 | 450864000 | 0 | $124^{[27000]},96^{[3875]}$ |

To reproduce $R$ by (8) without interpolation, let $s_j=\sum_\mu m_j(\mu)$. The remaining four columns are

| Type | $s_3$ | $s_4$ | $s_5$ | $s_6$ |
|---|---:|---:|---:|---:|
| $G_2$ | 637952 | $37574656/3$ | $2234810368/9$ | $133537890304/27$ |
| $F_4$ | 73086624 | 2843740224 | 111676765824 | 4413176711424 |
| $E_6$ | 372003840 | 18858977280 | 963198812160 | 49457490001920 |
| $E_7$ | 3505965120 | 261047888640 | 19536933749760 | 1467855440916480 |
| $E_8$ | 54907200000 | 6712498944000 | 823134458880000 | 101183993524224000 |

The entire arithmetic loop after root enumeration is given below. It avoids even rational operations by using $G=H$ times the Gram matrix and $M_j=H^j m_j$.

```text
W = roots followed by r distinct copies of zero
M = counts of W[i]+W[j] for all 0 <= i <= j < length(W)
repeat for j = 1,...,6
    N[w] = (w^T G w + 2 sum_i w_i h_i) M[w] for every key w of M
    for each positive root a
        group keys w by w - floor(w_i/a_i) a using the first i with a_i > 0
        for each group, in descending order of w_i, starting with accumulator zero
            add accumulator to N[w]
            increase accumulator by 2 (w^T G a) M[w]
    M = N
    s[j] = sum of M divided by H^j
```

Then $R=s_6-2(u+v)s_5+((u+v)^2+2uv)s_4-2uv(u+v)s_3+u^2v^2s_2$. To prove reality of the eigenvalues, take a vector of maximal weight in any nonzero invariant subquotient. All positive root operators kill it. The Casimir acts on it by the real weight expression above, and by the same scalar on the submodule it generates. Iterating on the quotient gives a finite filtration. Thus $R=0$ forces every eigenvalue into $\{0,u,v\}$ since every squared contribution is nonnegative. The first three trace columns determine the multiplicities by the invertible Vandermonde matrix of these distinct numbers. This proves the spectral table for trace purposes. Computing $Y_a,Y_b,Y_c$ at the five triples gives exactly its two nonzero channels and $Y_c=0$. The independent script additionally reconstructs all spectra by Weyl alternation and compares them to the recurrence for the exceptional rows. No assertion about higher tensor powers is needed.

### 4.9. What separates $B_3$ and $C_3$

Both have dimension 21 and symmetric-square dimension 231. They do **not** have identical Vogel triples up to scale and permutation. With the unique negative coordinate normalized to $-2$, their positive pairs differ. Their actual spectra, from `4.7`, are

| Algebra | Triple | Adjoint scalar | Raw symmetric-square values with multiplicities |
|---|---|---:|---|
| $\mathfrak{so}_7$ | $(-2,4,3)$ | 10 | $0^{[1]},24^{[168]},12^{[35]},14^{[27]}$ |
| $\mathfrak{sp}_6$ | $(-2,1,5)$ | 8 | $0^{[1]},20^{[126]},14^{[90]},6^{[14]}$ |

Even the first raw traces are $4830$ and $3864$. Substituting into $T_k$ gives $(23,51,117)$ for each through $k=3$, followed by
$$
 \frac{168\cdot24^4+35\cdot12^4+27\cdot14^4}{21\cdot10^4}
 =\frac{34227}{125},\qquad
 \frac{126\cdot20^4+90\cdot14^4+14\cdot6^4}{21\cdot8^4}
 =\frac{8793}{32}.
$$
These are unequal, also by (7). This pair disproves any fourth-power law depending only on dimension for every simple algebra. It establishes precisely the first failure within this normalized sequence. It is neither an equality of spectra through any order nor a theorem of equivalence with $z_4$.

### 4.10. The 14-point Deligne calculation and the zero shortcut

On $(-2,u,2u-4)$, $t=3(u-2)$ and $d=30u-122+120/u$ by cancellation. The latter rational expression is invariant under $u\mapsto4/u$, which need not preserve the finite divisor set. The two nontrivial formal dimensions are $Y_a=d(d+1)/2-1-Y_b$ and
$$
 Y_b=\frac{90(u-2)^2(3u-5)(3u-8)}{u^2(u+2)},\qquad Y_c=0.
$$
These follow by substitution before evaluating at $u=4$, where the last two eigenvalues coincide. This is the Deligne-line limit. A classical orthogonal approach instead separates $70$ and $35$ before merging. At $u=4$ VA 1012 gets `None` for $Y_3(\beta)$ and 1015 skips that test. The apparent escape is removable on this line.

For a fully specified audit of the higher-$k$ numbers, define $Y_1(x)=d$ and take the rational recurrence in VA 885-903, with $(x,y,z)$ a permutation of the triple,
$$
 \frac{Y_j(x)}{Y_{j-1}(x)}
 =\frac{(2t-(2j-1)x)(2t-(j-2)x)(t+y-(j-2)x)(t+z-(j-2)x)}
 {-jx(2t-(2j-3)x)(y-(j-1)x)(z-(j-1)x)}.
$$
At specializations one must specify a convention. As a rational function on the line take $x=u,y=-2,z=2u-4$. For $k\ge3$ telescope the consecutive $2t-(2j-1)u$ factors. The initial denominator $2t-3u$ cancels against $t-2-u$ with ratio $2/3$. Thus
$$
 Y_k(\beta)=Y_b(2t-(2k-1)u)
 \prod_{j=3}^k
 \frac{(2t-(j-2)u)(t+z-(j-2)u)h_j}
 {-ju(-2-(j-1)u)(z-(j-1)u)}
$$
where $h_3=2/3$ and $h_j=t-2-(j-2)u$ for $j>3$. These denominators never vanish for $u\ge3$ and $j\ge3$. Direct substitution, retaining fractions throughout, gives the entire finite screen.

| $u$ | Arithmetic outcome |
|---|---|
| $3,4,5,6,8,12$ | Recognized triples $A_2,D_4,F_4,E_6,E_7,E_8$ from the table, with permutation at 3 |
| $10$ | $d=190=133+56+1$, $Y_{1..5}(\beta)=(190,2640,1520,-1045,-57)$ |
| $20$ | $d=484$, $Y_a=107892$, $Y_b=9477$, $Y_3(a)=14912073$, $Y_3(\beta)=-30888$ |
| $40$ | $d=1081$, $Y_a=559911$, $Y_b=24909$, $Y_3(\beta)=-13658435/41$ |
| $15,24,30,60,120$ | Reduced denominators of **both** $Y_a,Y_b$ are respectively $17,13,2,31,61$ |

The list is exhaustive by factoring $120=2^3\cdot3\cdot5$ and deleting divisors one and two. Among the displayed standard Lie triples the classical A case requires a positive coordinate two, the orthogonal case four and C a one. For integral $u\ge3$ this gives only $u=3,4$ on the classical lines. The exceptional table supplies the other four. This identification uses the Lie table, independently of any screen. The five fractional cases are finite, so calling them poles is false. For instance $Y_b(15)=100048/17$.

At $u=4$ the continued $Y_{2..5}(\beta)$ are $(105,56,2,0)$. At six, adjoining $Y_0=1$ gives $(1,78,650,650,78,1)$ through degree five. At eight the first five are $(133,1539,1463,0,0)$, with the factor $h_4=0$ ensuring subsequent zeros. At twelve they are **$(248,3875,0,-3875,-248,-1,0)$** through degree seven. In the last case $2t-5u=0$ at degree three cancels from the degree-four rational product. Returning zero whenever the previous value vanishes (889-890) suppresses this cancellation. The reported $E_8$ termination therefore holds only by the imposed stopping rule. Even a simple Lie point can have a negative continued value. The negative value at $u=10$ rules out interpreting that channel as an ordinary dimension. It cannot decide simplicity by itself. Truncating rational numbers with `int` at 1018-1024 would also be inadequate evidence of integrality. The dimension equalities at 1042-1046 check permutations only.

## 5. Remaining source checks and limits of the verdict

The following cross-check covers the supporting material in VA so that editorial claims in the map cannot be confused with the four theorems.

| Source lines | What they actually establish |
|---|---|
| VA 1-151 | Integer combinatorics for nonnegative indices, rational pivot elimination for square matrices, square matrix products and nonnegative powers. Tests supply those domains. Negative factorials and negative matrix powers silently return the empty product if called. For example `fact_int(-1)` returns one. The primitive-root search presupposes an odd prime. |
| 158-345, 1064-1090 | The Witt tests have the length and torsion restrictions in Section 1. The 4 by 4 success flag is a false positive. |
| 348-402, 1093-1105 | The arithmetic of the Adams condition and the quoted bounds is correct. No spectral sequence is constructed by this code. |
| 405-497 | One orbit per reflection, three arithmetic differences and a prime list. The geometric attributions require independent input. |
| 504-672, 1108-1149 | Finite Gram, endpoint, determinant and perturbed-support tests. Section 2 supplies all-size proofs and strict signs. |
| 680-876, 1152-1165 | Correct rotation and deletion conventions, raw counterexample and finite evaluations. Section 4 proves polynomiality and the symplectic continuation. |
| 880-987, 1192-1210 | Casimir power traces use the diagonal adjoint action, $2t$ normalization, and a designated limit at $D_4$. The helper assumes the user supplies the correct line flag and $u$. |
| 990-1057, 1168-1189 | Finite screen with the continuation failure in Section 4.10. T07 computes some specific rational dimensions correctly. |
| 1217-1275 | Boolean aggregation, deterministic serialization, optional JSON and process status. The labels of tested predicates can still overstate their meaning. |

For the auxiliary arithmetic of C02, given an element $\ell$ of order $p-1$ modulo an odd prime $p$, $\ell^k=1\bmod p$ iff $(p-1)\mid k$, equivalent to $2k+1\equiv1\bmod 2(p-1)$. Conditional on the Adams relation and even-length vanishing in [workshop Proposition 3 and Corollary 4](https://arxiv.org/html/2612.50916v1#statement3h), a unit factor kills the differential. For $p=5,\ell=2$ the first odd length at least three not excluded is nine. This does not force a nonzero differential there. The quoted bound is $2\sum_{j=1}^{2p-1}p^j-2p-1$, respectively $23,719,4882799,226074357599$ at $p=2,3,5,7$. The bound guarantees a range and leaves the next stem undecided. The [BP existence statement](https://arxiv.org/html/2612.50916v1#statement2i) and quoted upper bound give the interval $[\max(5,2p-3),2p+2]$, of width five for $p\ge5$. This is an interval bounding a maximum. Evaluating its endpoints does not resolve the maximum.

For C03, $\equiv-1\bmod120$ implies $\equiv2\bmod3$ by divisibility. The first four primes are $239,359,479,599$ by trial division, since $119=7\cdot17$. VA line 415 skips 479, while 485 and the map are correct. The residue condition alone is no construction of cubic fourfolds or categorical equivalences. The [workshop article on exceptional moving blocks, item 8](https://arxiv.org/html/2612.50916v1#A2.SSx1a) describes the Gauss degrees as **predicted**. The arithmetic $190-133-1=56$, $133-7=126$, $248-8=240$ is exact. The last two are root counts by Section 4.8. Distinctness and exhaustion of the geometric points are additional claims. The verifier cannot promote that expectation to a theorem.

The discovery map's general survey of 13 workshop articles and K's unrelated operational findings are context. No global verdict on the workshop, a three-dimensional critical temperature, a learning system, or the other Study B projects is implied by this certificate.

## 6. Reproduction certificate

The independent file is `verify_grand_convergence_certified.py`, packaged alongside this report. It reads no original verifier, study package data or prior result. All checks raise on failure even under optimization. Inspection of its syntax tree found zero `assert` nodes, zero floating or complex literals and zero `float` calls. Imports are `fractions`, `math` (integer `comb` and `factorial`), `collections` and `itertools`. True divisions use rational operands. Determinants use integer elimination with remainder checks.

* The binary block lift represents $a+b\eta$ on constant and linear components over $\mathbf F_2$. It checks all columns, including the failing column, tests the Witt obstruction on an endomorphism basis, enumerates the 64 nilpotent $V$ among 256 dual-number matrices and tests all compatible $F$. It also checks the noncentral example and the unbounded-order witness by acting on basis indices without truncating at an artificial right boundary.
* Hankel determinants are compared both to the product and to independently scaled Jacobi norms for 195 pairs per sequence, including $m=0$. Ising polynomials are reconstructed by subsets of the four boxes. Zero-temperature traces and their minors use the signed cyclic shift. No all-index statement rests on the size of a test grid.
* At depths 1 through 24 the verifier compares the characteristic polynomial with actual matrix determinants at $L+1$ distinct integers and tests the entire transformed polynomial in $q$. It tests endpoint energy by all leading principal minors, the two gain examples, and exact rational and Eisenstein projection identities.
* Chord coefficients are compared symbolically, with additional direct symplectic index sums at dimensions two and four. The Lie comparison reconstructs 33 spectra from diagrams, covering $A_1$ through $A_8$, $B_2,C_2$ through rank eight, $D_3$ through $D_8$ and the five exceptional types. The Weyl check folds $\rho+\mu$ into the dominant chamber with reflection sign, dropping singular weights. This is the coefficient rule from multiplying the weight character by the alternating sum of $e^\rho$ and using Weyl invariance. It uses the Weyl dimension product for surviving highest weights. The proof in Section 4.8 uses the separate trace recursion, also executed through power six. The 14 divisor cases are evaluated after cancellation.

Run in the directory containing the script. Python 3.14.8 produced the following results on the final source. SHA-256 covers the literal file bytes and, separately, the complete stdout stream including its last newline.

**Source SHA-256** (36,949 bytes)

`177fa18816e21f7644d5a1731c350bc79922ee07c1d307a2f77aae0b029982cd`

| Command | Exit | Stderr bytes | Stdout bytes | Stdout SHA-256 |
|---|---:|---:|---:|---|
| `python3 -I -B verify_grand_convergence_certified.py` | 0 | 0 | 615 | `3b7f95cd978fbce234965c0e43983408610c21ada130fdc1db09410091a43f96` |
| `python3 -I -O -B verify_grand_convergence_certified.py` | 0 | 0 | 615 | `3b7f95cd978fbce234965c0e43983408610c21ada130fdc1db09410091a43f96` |
| `python3 -I -B -W error verify_grand_convergence_certified.py` | 0 | 0 | 615 | `3b7f95cd978fbce234965c0e43983408610c21ada130fdc1db09410091a43f96` |

Both direct byte comparisons against the ordinary run succeeded. The eight named check groups passed. The executable is a regression certificate for these statements and counterexamples. The proofs above establish their quantified scope.
