# Exact bilinear rank by diagonal operators and substitution

**N0.** These are lower bounds over **every field**. The proof concerns actual decompositions and does not pass to border rank. In particular the diagonal-operator argument alone gives the numerical [Bläser bound](https://www.sciencedirect.com/science/article/pii/S0885064X02000079) of 19 for the three-by-three product. A second argument rules out length 19 as well. The results here make no priority claim. Stronger results are reported elsewhere, for example [Ivanov's 21](https://github.com/AIV5/mmrank21) and [Wierenga's complex 40 for size four](https://github.com/NicholasWierenga/matmul-rank-4x4-lower-40).

The checker replays the integer dimension arguments, verifies every entry of six unimodular identities and nine tensor decompositions, and runs eight mutations. The universal linear algebra below is a written proof. No program samples an unknown decomposition or treats an exact-rank bound in one finite characteristic as an exact-rank bound in characteristic zero.

## 1. Substitution and two elementary facts

Write a matrix multiplication algorithm as a decomposition of the trace of three successive matrices. The trace is cyclic, and transposing reverses the cycle, so all six permutations of the physical dimensions preserve rank. Working in any field extension preserves a proposed decomposition by the identity on matrix units. We may take the field infinite. Generic choices below satisfy finitely many polynomial nonvanishings. Each is separately possible and their product is a nonzero polynomial.

For dimensions \((x,y,z)\), the \(z\) coordinates in one row of the output are independent bilinear maps. Choose \(z\) terms whose output vectors restrict to a basis on that row. Set the corresponding row of the first input to zero and project the output along those vectors onto the other rows. This deletes the terms and leaves the smaller product. Thus
\[
 R(x,y,z)\ge z+R(x-1,y,z).
\]
For \(x=1\), the \(yz\) entries of the second input have independent coefficient slices, and schoolbook attains \(yz\).

Two facts about bilinear maps will be useful.

* For subspaces \(X,Y\) of a coordinate algebra with pointwise multiplication, assume nonzero factors always have nonzero product. When both spaces are nonzero, \(\dim XY\ge\dim X+\dim Y-1\), with \(XY\) denoting the span. Indeed, successively impose a zero in a coordinate where some product is nonzero. Cutting \(X\) loses one dimension and cuts its product span by at least one, until a line is left.
* For any bilinear map from spaces of dimensions \(u,v>0\) to one of dimension \(w\), if no nonzero pair multiplies to zero **even after field extension**, then \(w\ge u+v-1\). To see this, grade \(A=K[X_iY_j]\subseteq K[X,Y]\) by giving each product degree one. Modulo the \(w\) output forms all generators are nilpotent. Otherwise invert a surviving generator and pass to the residue field of a maximal ideal. The generator values form a nonzero matrix with vanishing two-by-two minors, hence factor as a nonzero pair violating the hypothesis. Thus the quotient has finite dimension. Above some degree, each homogeneous piece of \(A\) is generated from the preceding one by the output forms. If \(w>0\), its degree-\(t\) dimension is then bounded by a constant times \(\binom{t+w-1}{w-1}\), by counting monomials in the forms. But the actual dimension is \(\binom{t+u-1}{u-1}\binom{t+v-1}{v-1}\). Comparing polynomial degrees proves the assertion. The case \(w=0\) is impossible. In particular a linear space of maps from dimension \(u\) to \(w\), injective off zero over all extensions, has dimension at most \(w-u+1\). Transpose for surjections.

## 2. Commuting diagonal matrices

This develops the [Shitov and Yang method](https://arxiv.org/pdf/2609.14393) with the [multiple-row extension](https://interplane.io/drakestapleton/paper68-matmul-universal-lb). Take \(2\le a\le n\le m\le6\) and write the shortest algorithm for \(A_{n\times a}B_{a\times m}\) as
\[
 AB=W D(A)\beta(B)
\]
where \(W\) combines output vectors, \(D(A)\) is diagonal of size \(r\) with diagonal the first-input forms, and \(\beta\) lists the second-input forms. All first forms are nonzero. Output matrix units occur as products, so \(W\) is onto. The second evaluation map is injective since only the zero matrix multiplies to zero against every first input.

Choose a generic row \(p\) of length \(a\). For every \(B\ne0\), the map \(x\mapsto D(xp)\beta(B)\) on \(K^n\) is injective. Indeed, on the support of \(\beta(B)\) the forms \(x\mapsto D(xp')_{ii}\) span the dual whenever \(p' B\ne0\), by applying \(W\). For each possible support choose one such nonzero minor polynomial in \(p'\). Only finitely many supports occur. This remains true across extensions, since realization of a given support involves linear equations and finitely many linear nonvanishings over the infinite base. Change bases to put \(p\) first and take a generic first output direction. By rescaling terms obtain \(D(E_{00})=I\).

Set \(d=n-1,\ t=a-1,\ b=tm\). Write \(U\) for matrices \(B\) with first row zero and \(J=\beta(U)\subseteq\ker W\). Thus \(Q=\ker W/J\) has dimension \(q=r-(n+t)m\). Put
\[
 P_i=D(E_{i0}),\quad F_i(u)=[P_i\beta(u)]\in Q,\quad
 g_j(u)=D(E_{0j})\beta(u)-\beta(E_{0j}^{a\times a}u)\in\ker W
\]
for \(1\le i\le d,1\le j\le t\). Let \(L(u_1,\dots,u_d)=\sum_i F_i(u_i)\) have rank \(l\). For alternating zero-diagonal arrays \(c\) with entries in \(U\), define \(H(c)_i=\sum_k F_k(c_{ik})\) and let \(h=\operatorname{rank}H\).

**Dimension inequality.** Map \((u_i)_i\) and \(t\) arrays \(c^j\) to
\[
 \left(L(u),\ (H(c^j)_i-[g_j(u_i)])_{i,j}\right).
\]
In its kernel, fix \(j\), put \(D_j=D(E_{0j})\) and use representatives modulo \(J\). Then
\[
 D_j\sum_i P_i\beta(u_i)-\sum_i P_i g_j(u_i)
  =\sum_i P_i\beta(E_{0j}^{a\times a}u_i)
  \in D_jJ+\sum_i P_iJ.
\]
Indeed the array terms cancel by diagonality and alternation, also in characteristic two. Applying \(W\), the subspace on the right has only row zero, whereas the displayed sum places row \(j\) of \(u_i\) in row \(i>0\). Thus every \(u_i=0\), and the remaining kernel is \((\ker H)^t\). Consequently
\[
 dtm+t h\le l+dt q. \tag{1}
\]

**Further restrictions.** Write \(\rho=\max\operatorname{rank}\sum_i\lambda_i F_i\). Then
\[
 d\le\rho\le\min(b,l),\quad l\le\min(q,d\rho),\qquad
 2h\ge d\rho+(d-2)l. \tag{2}
\]
For the first bound, select \(d\) independent coordinates of \(J\), possible since \(b\ge d\). Some nonzero combination of \(I,P_i\) vanishes there. It acts injectively on \(J\) by normalization, so its image plus \(J\) has dimension at least \(b+d\). Pass to the quotient. The other bounds on \(l,\rho\) follow from dimensions.

For the bound on \(h\), the case \(d=1\) gives zero on both sides. Otherwise choose the first map to have rank \(\rho\) by changing basis among the \(F_i\). This preserves \(h\) by the corresponding congruence on alternating arrays and a basis change on output blocks. Pairs \((1,i)\) alone contribute at least \((d-1)\rho\) by projection off the first block. Quotient the remaining blocks by \(\operatorname{im} F_1\), dropping block one. In this projection the previous pairs vanish. The other \(j=d-1\) maps have total image of dimension \(l-\rho\). Their alternating construction has rank at least \((j-1)(l-\rho)/2\). Indeed the map
\[
 (C,C')\longmapsto (C_{i,k}+C'_{i+1,k})_{1\le i<j,1\le k\le j}
\]
on two alternating arrays is onto. For \(j=1\) the target is zero. Larger needed values are certified by the integral inverses of \(\mu_j\) in the JSON, tensored with the identity on \(U\). Applying the sum map row by row therefore covers \(j-1\) independent copies of the total image from two alternating images. Adding the contributions gives (2).

For \(d\ge2\), equality \(l=d\rho\) forces \(\rho=b\). Indeed, all maps have rank \(\rho\) and independent images. Their sum thus has kernel the common kernel \(N\), of dimension \(b-\rho\), so all kernels equal \(N\). If \(u\in N\), write \(P_i\beta(u)=\beta(v_i)\) with \(v_i\in U\). Commutativity gives \(F_j(v_i)=F_i(v_j)\) for distinct indices, hence \(v_i\in N\). Thus \(\beta(N)\) is invariant under each \(P_i\). A nonzero invariant space of a diagonal operator contains an eigenvector by polynomial projection onto a diagonal value. This contradicts normalization for \(I,P_1\).

When \(d=2\), \(h\) is the rank of the two stacked maps, so \(h\le\min(b,2l)\). For their common kernel \(N\) of dimension \(b-h\), again define \(v_i\) for \(u\in N\). The map \(u\mapsto(v_2,-v_1)\) lands in \(\ker L\). Requiring both entries in \(N\) costs at most \(\dim\ker L-2\dim N=2h-l\) constraints. If the resulting subspace is nonzero, its evaluation times \(\operatorname{span}(I,P_1,P_2)\) lies in \(\beta(N)\), giving a dimension gain of at least two by §1. In either case
\[
 2h-l\ge\min(2,b-h). \tag{3}
\]
The verifier minimizes the resulting lower bound, using only the ceiling from (2) for \(h\) when \(d\ne2\). The schoolbook algorithm supplies the finite cap on \(q\).

For \(n=a=2\), (1) gives \(m\le l+q\le2q\), so \(R\ge\lceil7m/2\rceil\). For \(n=a=m=3\), a length at most 18 forces \(q\le3\), \(l\le3\) and \(h\ge2\). Then (1) would require \(16\le15\). This proves **at least 19** independently of the following refinement.

## 3. Two conductors in the three-row case

We use the coordinate products of [Peng and Wu](https://github.com/zxcipo753/all-field-matmul-lower-bounds/blob/main/all-field-matmul-lower-bounds.tex), with a direct pivot argument below. Reset notation. For \((3,q,s)\), \(3\le q\le s\), use row-vector spaces \(P,Q,S\) of dimensions \(3,q,s\). Let \(A:Q\to P, B:S\to Q, C:P\to S\). A shortest decomposition of \(\operatorname{tr}(CBA)\) has three evaluations
\[
 \alpha_i(A)=\operatorname{tr}(U_i A),\quad
 \beta_i(B)=\operatorname{tr}(V_i B),\quad
 \gamma_i(C)=\operatorname{tr}(W_i C)
\]
with coefficient sizes \(3\times q,q\times s,s\times3\). By nondegeneracy of the trace pairing, \(BA=\sum\alpha_i\beta_i W_i\), \(CB=\sum\beta_i\gamma_i U_i\) and \(AC=\sum\gamma_i\alpha_i V_i\). All three evaluations are injective.

Choose a generic column \(\eta\in Q^*\), let \(F=\ker\eta\), \(f=q-1\). Normalize \(m_i(u)=uU_i\eta\) to have \(m(u_0)=\mathbf1\) as in §2. Then multiplication by \(m(u)\) for \(u\ne0\) is injective on \(\operatorname{im}\beta\). Put
\[
 M=m(P),\quad N=\operatorname{im}\gamma,\quad B_0=\beta(\operatorname{Hom}(S,F)),\quad
 D=\{y:My\subset N\},\quad Z=\{t:Mt\subset B_0\},\quad E=MD.
\]
Write \(d,z,e\) for the dimensions of \(D,Z,E\). Since \(1\in M\), \(D\subset E\subset N\) and \(Z\subset B_0\). In particular \(d=0\iff e=0\), and \(z>0\) gives \(z+2\le fs\) by product growth. Products with the first input \(\eta u\) give \(MB_0\perp N\).

Write \(M=\langle1,x_1,x_2\rangle\). The quotients \(N^\perp/B_0\) and \(B_0^\perp/N\) pair perfectly and have dimension \(c=r-3s-fs\). Stack multiplication by \(x_1,x_2\) on \(B_0,N\) with values modulo the respective subspaces. Their images have dimensions \(fs-z,3s-d\) and are orthogonal for the perfect pairing \(\langle v_1,w_2\rangle-\langle v_2,w_1\rangle\) by commutativity. Hence
\[
 d+z\ge3(3+f)s-2r. \tag{4}
\]

Define \(C_y(v),B_t(v)\) by \(\gamma(C_y(v))=m(v)y\), \(\beta(B_t(v))=m(v)t\), for \(y\in D,t\in Z\). The trace identities give
\[
 u C_y(v)=v C_y(u),\qquad C_y(u)B_t(v)=C_y(v)B_t(u).
\]
For the first identity use \(A=\eta u\) and cancel the fixed nonzero column \(\eta\). Thus every \(C\in T=\gamma^{-1}(E)\) satisfies \(C(u)B_t(v)=C(v)B_t(u)\), by applying the second identity to the generators.

The coordinate forms of \(P\otimes\operatorname{Hom}(S,F)\to MB_0\) span a space of dimension \(\dim MB_0\). Weighting them by \(y_i\alpha_i(\theta w)\) gives, at \(v\), the restriction of \(\theta w C_y(v)=\theta v C_y(w)\) to \(F\), by the formula for \(AC\). As \(\theta\in Q^*, w\in P, y\in D\) vary, these span \(F^*\otimes T\). Consequently
\[
 fe\le\dim MB_0\le r-3s. \tag{5}
\]

Let \(L\subseteq\operatorname{Hom}(P,S^*)\) be spanned by \(v\mapsto B_t(v)\theta\), and let \(J\subset S^*\) consist of columns \(b\) with \(P^*\otimes b\subset L\). The map \(c'\mapsto [u\mapsto\sum_i m_i(u)c'_i W_i]\) kills \(B_0\). Its image includes \(u\mapsto b u\) for arbitrary \(b=B\eta\) using \(c'=\beta(B)\). It also includes \(u\mapsto B_t(u)\theta w\) using \(c'_i=t_i\alpha_i(\theta w)\). The intersection of these two spans corresponds exactly to \(J\), by examining the three output columns. Thus \(r\ge qs+3\dim L-\dim J\).

If \(z>f(s-1)\), evaluation \(L\to S^*\) at each nonzero \(u\) is onto, since \(t\mapsto B_t(u)\) is injective. Write \(j=\dim J\). When \(j<s\), passing to \(L/(P^*\otimes J)\) and \(S^*/J\) gives a three-space of surjections off zero. Hence \(\dim L-3j\ge s-j+2\) by §1. When \(j=s\), \(\dim L=3s\). In either case
\[
 z>f(s-1)\quad\Rightarrow\quad r\ge qs+3(s+2). \tag{6}
\]

## 4. Supported tests and an invariant-subspace argument

For an index set \(G\) whose \(U_i\) have columns in a fixed \(k\)-space, \(k=1,2\), let \(\delta\) be the dimension of tests \(C\) with \(\gamma(C)\) supported on \(G\). Write \(b'\) for the dimension of the sum of their row spaces. The identity for \(CB\), with arbitrary \(B\), puts all their columns in that same \(k\)-space, so \(\delta\le k b'\). Moreover
\[
 \delta+ f b'\le |G|\le r-ks-R(3-k,q,s)+\delta. \tag{7}
\]
Indeed the identity for \(AC\) shows that the \(V_i\) on \(G\) span at least \(qb'\) dimensions. On the \(\delta\)-space of supported evaluations the linear combination of these \(V_i\) is \(\eta u_0 C\), of image dimension at most \(b'\). This gives the lower bound. For the upper bound choose bases with the fixed space first. Restrict \(A\) to have its first \(k\) columns zero. The terms on \(G\) vanish. Tests with columns in the fixed space can now be added freely to the other tests without changing the trace. Their evaluations outside \(G\) have rank \(ks-\delta\). Solve for these additions to kill that many independent pivot coordinates. The remaining terms compute the smaller product.

When \(\delta\ge3\) one also has \(|G|\ge3q+\delta-3\). Kill \(\delta-3\) pivot coordinates on the supported tests, leaving three independent tests. If their column or row span has dimension at least three, \(CB\) or \(AC\) requires at least \(3q\) surviving terms. Otherwise the tests form a hyperplane of two-by-two matrices. Independent basis changes put the normal into rank-one or rank-two canonical form.

* For a rank-one normal the outputs are \(x\cdot u,x\cdot v,y\cdot u\) on vectors of length \(q\). Use the last output to select \(q\) first forms independent on \(y\) and choose \(y\) linearly in \(x\) to kill them. The first two outputs still have \(2q\) independent slices on \((u,v)\).
* For an invertible normal the slices are \(D_0=\operatorname{diag}(1,-1), X=E_{12},Y=E_{21}\), tensored with \(I_q\). The block matrix with upper blocks \(D_0,X,Y\), corresponding negatives below and zero diagonal is unimodular (witness `hyperplane`). Thus its rank after replication is \(6q\). A single tensor term contributes at most two, as a three-by-three alternating scalar matrix tensored with a rank-one matrix.

To apply (7), take \(0\ne y\in D\), \(G=\operatorname{supp}y\), and \(k=\dim My\). We claim that the columns of all \(U_i\) on \(G\) lie in a \(k\)-space. Let \(I\) be the space of columns \(a\) for which every \(a w\), \(w\in Q\), belongs to \(\operatorname{span}(U_i:i\in G)\). It contains all columns of \(C_y(v)\) by \(CB\), and lies in \(\operatorname{span}(U_i\eta:i\in G)\) by evaluation at \(\eta\). This latter dimension is \(k\). The annihilator of the columns of all \(C_y(v)\) is exactly the kernel of \(u\mapsto C_y(u)\) by symmetry. Hence those columns already span \(k\) dimensions. Finally, for each possible \(G\), \(I\) is independent of the choice of \(\eta\) and of individual nonzero rescalings. If any column of \(U_i\) lay outside \(I\), a generic \(\eta\) would give \(U_i\eta\notin I\). Exclude these finitely many proper subspaces when normalizing. This proves the claim.

Suppose \(r-s-R(2,q,s)<q-1\). Then (7) forbids \(k=1\) for any such \(y\). If \(d>0\), \(e=d\) is impossible. Indeed \(D=E\) would be invariant under \(M\), and one may project to a joint eigenspace by interpolation in a generic diagonal separating the finitely many distinct evaluation classes. This yields a nonzero vector with \(k=1\).

If \(e=d+1\), take \(e\) coordinate pivots identifying \(E\) with \(K^e\). Then \(D\) is the hyperplane of a covector \(h\), with every entry nonzero. Otherwise a pivot unit vector in \(D\) generates a line under \(M\). Each coordinate on \(E\) is some covector \(\lambda\) on this pivot space. For every \(m\in M\) the entries
\[
 \big(\lambda_j(m_j-m_{\lambda})\big)_{j=1}^e
\]
are proportional to \(h\), by multiplying vectors in \(D\). Here \(m_{\lambda}\) is the multiplier at that original coordinate. If these vectors were always zero, \(M\) would preserve \(E\), and each pivot unit vector \(v\in E\) would satisfy \(Mv\subset E\subset N\), forcing \(E\subset D\). Thus some \(\lambda\) has all entries nonzero and the restrictions of \(M\) to the pivots lie in the span of \(\mathbf1\) and \((h_j/\lambda_j)_j\). Choose \(y\in D\) nonzero at every active coordinate of \(D\). Now \(\dim My\le2\), so its support is a plane case, and it supports all of \(E=MD\). In (7) we have \(\delta\ge e\). Therefore
\[
 r-2s-qs\ge f\lceil e/2\rceil,\qquad
 e\ge3\ \Longrightarrow\ r-2s-qs\ge3q-3. \tag{8}
\]

## 5. Symmetry exclusions

Suppose \(d,z>0\). For \(C\in T\) of rank \(0<k<3\), the maps \(B_t(v)\) for \(v\in\ker C\) annihilate \(\operatorname{im} C\) by symmetry. Their span has dimension at least \(z+2-k\) by coordinate product growth. Therefore
\[
 z+2-k\le(s-k)f. \tag{9}
\]
If \(z>f(s-2)\), rank two is impossible. The tests of rank at most one then form a subspace. If also \(z+1>f(s-1)\), every nonzero test is injective and \(e\le s-2\) by §1. Also \(e\ge3\) since \(C_y(v)\) vanishes on the kernel of \(u\mapsto C_y(u)\) for any \(0\ne y\in D\), so this kernel must be zero.

Keep \(z>f(s-2)\), and now allow rank one. If \(e>s-1\), §1 first produces a singular test over some extension. It has rank one. Applying §1 again to a complement of its line produces a second independent rank-one test, possibly after further extension. The dimensions and identities used here persist by scalar extension. Two independent rank-one tests must share one of their two factors, as otherwise their sum has rank two. A common linear form on \(P\) would force the \(B_t(v)\) on its kernel to annihilate two independent directions, forcing \(z+1\le f(s-2)\), a contradiction. A common image direction must belong to
\[
 S_0=\bigcap_{t,v}\ker B_t(v),
\]
since evaluation against that direction must factor through each of two independent linear forms. By growth \(z+2\le f(s-\dim S_0)\). Thus when \(z+2>f(s-1)\), there cannot be two independent rank-one tests over any extension and \(e\le s-1\). In the remaining case, if \(S_0\ne0\) it has dimension one. Projecting \(T\) to maps into \(S/S_0\) preserves (9) with \(s\) decreased by one. Every nonzero projected map is injective. Thus \(e\le3+(s-3)=s\), including the possible three-dimensional projection kernel. If \(S_0=0\) the preceding bound \(e\le s-1\) already applies.

**Final 344 case.** Let \(q=s=4,z=6,e\ge6\). If \(S_0\ne0\), growth forces a common line, and (9) on the quotient excludes ranks one and two. Thus \(e\le3+1\), impossible. For any \(u\ne0\) the space \(L(u)\) has dimension at least two by injection of the six-space of \(t\)'s. If it had dimension at least three, at least two independent tests would vanish at \(u\) and take values in \(L(u)^\perp\) by symmetry. Their common image line must lie in \(S_0\), impossible. Hence \(\dim L(u)=2\), and \(\{B_t(u):t\in Z\}\) consists of all maps whose three component forms lie in \(L(u)\).

Fix a term \(i\). For nonzero \(u\in\ker m_i\), a two-plane of choices, the pairing of \(V_i\) with these maps vanishes. So \(V_i(F)\subset L(u)^\perp\). Rank two on \(F\) would force \(L(u)\) to be constant on this plane off zero. The maps \(t\mapsto B_t(u)\) would then give a two-space of isomorphisms off zero between fixed six-spaces, impossible by §1. Genericity makes the restricted rank \(\min(3,\operatorname{rank}V_i)\) by choosing \(F\) transverse to the kernel. Hence every \(V_i\) has rank at most one.

Flatten the coefficient array indexed by \(U_{ab}V_{cd}W_{kg}\) with rows \((c,k,g)\) and columns \((a,b,d)\). The target is the permutation matrix \(\delta_{ag}\delta_{bc}\delta_{dk}\) of order 48. A term costs at most \(\operatorname{rank}V_i\) by splitting this middle factor. Thus \(r\ge48\) in this branch. The checker verifies the corresponding matrix and inverse as `split344`.

For **333 at length 19**, (4) gives \(d+z\ge7\), (5) gives \(e\le5\), and growth gives \(z\le4\). Thus \(d\ge3\). The bound \(R(2,3,3)\ge15\) from §2 rules out lines, and (8) excludes \(e=d+1\) because \(19-6-9=4<6\). Hence \(e\ge d+2\), forcing \((d,e,z)=(3,5,4)\). Equation (9) excludes both singular ranks, impossible in a five-space. This proves **\(R(3,3,3)\ge20\)**.

## 6. Replay and integrality

The table in `certificates/strong.json` is indexed by sorted triples. For each triple the verifier takes the larger of §2 and all one-step substitutions. For \(3,q,s\) it excludes successive candidate lengths by enumerating \((z,d,e)\) up to the inclusive ceilings \(fs\) and \(\lfloor(r-3s)/f\rfloor\) for \(d,e\) with \(d\le e\). The first surviving dimension profile only stops this argument. It supplies no decomposition. All generic steps above hold over arbitrary extensions of the chosen infinite field with the same frame. Their conditions use exact linear identities, including in characteristic two.

* `verify_strong_exact.py:34` implements (1)–(3), `:63` implements (4)–(9) and the 344 case, `:111` runs the substitution recursion, `:137` constructs the auxiliary matrices, `:205` checks their determinants and inverse products, and `:219` checks each integral tensor equality. In the JSON each matrix and its inverse are sparse triples with zero-based coordinates. The six determinants are +1 over the integers, at orders 2, 6, 12, 20 for the two-array maps, 6 for the hyperplane, and 48 for the split coefficient matrix.
* Each upper term is three flattened row-major coefficient arrays for the cyclic trace tensor. The 22m algorithms pair columns for Strassen and use four products for an odd remaining column. The 233, 234 and 235 coefficients are integral basis changes of Hopcroft–Kerr data in Sedoglavic's [233](https://fmm.univ-lille.fr/2x3x3.html), [234](https://fmm.univ-lille.fr/2x3x4.html) and [235](https://fmm.univ-lille.fr/2x3x5.html) tensor files. For 235 the parameter rows are \((1,-1),(0,1),(-1,1)\). Add row two to row one of the first factor and subtract column one from column two of the third. The 236 algorithm uses two disjoint 233 column blocks. All nine sums are checked entry by entry over the integers without external files or network access.
