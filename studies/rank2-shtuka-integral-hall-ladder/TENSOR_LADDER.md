# Four ports, four-dimensional equality and a forced four-space

## Three claims and their scope

* For **one exact ladder** of adequate budget with a singleton output port, both relevant cut bounds are sharp simultaneously. For a unital product in dimension \(d\), CP rank attains the cut value \(d\) exactly for the split coordinate algebra. The Hamilton table and \(\Delta_4\) have identical ladder costs and **exact** rational and real CP ranks 8 and 4. The Fano and diagonal tables in dimension seven give a gap of at least eight products.
* For the complexified octonion multiplication tensor, **every** nondegenerate four-space of left directions needs at least 13 products. If it needs exactly 13, in every such decomposition **between four and nine** projected first forms are nonisotropic. The two other slots obey additional rank constraints below.
* In a putative length-17 decomposition of the full tensor there **must** be a nondegenerate four-subset of first forms. This closes the loophole in which all elimination paths jump from three to five. Every such four-subset leaves a constrained 13-term problem. The argument gives necessary conditions, with no exclusion of all remaining cases. Neither the full split rank nor the Fano rank is determined here.

The source convention is [Ladders/Defs.lean, lines 10–73](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CostComplexityMeasures/Ladders/Defs.lean#L10-L73). The lower-bound ingredients through the projector trace and upper limit nine are from earlier studies. I give the proofs here. The cross-projector restriction, the spin-block rank inequalities, exclusion up to three and the four-subset argument are deductions here. This is ordinary tensor rank throughout.

## 1. Exact price and equality

An integral table \(T:A\times B\to A'\) of sizes \(u,v,w\) is read bilinearly, with \(B'\) of dimension one. Suppose the output and second-input flattenings have ranks \(w,v\) over \(\mathbb Q\). In the source, \(T=OU\) passes through \(p\times q\) intermediate coordinates. \(U=\sum_{i=1}^s F_i\otimes G_i\) and \(O=\sum_{j=1}^{s'} H_j\otimes J_j\) have integer factors of entry bound \(b\), with \(pqss'\le b\). The ordinary matrix rank gives \(pq\ge w\). The \(ss'\) products \(H_j F_i\otimes J_j G_i\) give rank at most \(ss'\) after grouping Alice's indices against Bob's, hence \(ss'\ge v\). With \(b\ge\max(wv,\|T\|_\infty,1)\) equality is achieved by
\[
 (p,q,s,s')=(w,1,v,1),\qquad
 U=\sum_{j=1}^v T(-,e_j)\otimes e_j^t,\qquad O=I.
\]
Thus the minimum with weights \(1,\rho,\rho\), \(\rho\ge0\), is \(\log w+\rho\log v\). For \(k\) tensor copies and spare identities of dimension \(m\) on *each* side, the pair of minima is \((w^km^2,v^k)\). Tensor the witnesses with the identities. Each identity multiplies matrix rank by \(m\) and contributes party rank one. This proves the claim at budget \(\max((wv)^k m^2,\|T\|_\infty^k,1)\).

Classical CP rank is the minimum number of terms \(a_i(x)b_i(y)c_i\). Equivalently, in the displayed single-stage form with \(O=I\), minimize \(s\) over field coefficients and require every Alice factor to have rank one, since it then factors as \(c_i a_i^t\). Without that restriction any optimal list of \(v\) Alice matrices spans the right-slice space and is a basis of it, by equality in the party cut.

**Rigidity at equality.** In dimension \(d\) with a two-sided unit \(e\), each flattening has rank \(d\) by testing a unit. If CP rank is \(d\), all three lists are bases. Writing \(z_i\) for coordinates in the output basis, \(z_i(x)=a_i(x)b_i(e)=a_i(e)b_i(x)\), so \(z_i(e)\ne0\). Then \(z_i(xy)=z_i(x)z_i(y)/z_i(e)\). The coordinates \(z_i/z_i(e)\) are an algebra isomorphism to coordinatewise multiplication. The reverse follows by transporting the diagonal algorithm. This proof does not assume associativity. Noncommutativity already obstructs equality for Hamilton's associative quaternions. In fact every nonzero right slice there has rank four over the reals.

### Integer witnesses and sharp quaternion count

Use \(i^2=j^2=k^2=ijk=-1\) in the ordered quaternion basis \(1,i,j,k\). The left slices after identity are
\[
 B=\begin{pmatrix}0&-1&0&0\\1&0&0&0\\0&0&0&-1\\0&0&1&0\end{pmatrix},\
 C=\begin{pmatrix}0&0&-1&0\\0&0&0&1\\1&0&0&0\\0&-1&0&0\end{pmatrix},\
 D=BC=\begin{pmatrix}0&0&0&-1\\0&0&-1&0\\0&1&0&0\\1&0&0&0\end{pmatrix}.
\]
With \(W\) the four-by-four Walsh matrix whose rows are \(++++,+-+-,++--,+--+\), and \(\odot\) coordinatewise product, the eight-product witness is
\[
 xy=\tfrac14\operatorname{diag}(-1,1,1,1)W((Wx)\odot(Wy))
       +2(x_0 y_0,-x_3 y_2,-x_1 y_3,-x_2 y_1)^t.
\]
These are the coefficients of the H8 Walsh matrix, including its denominator. The verifier checks all 64 coefficients.

Double the quaternion algebra by \((a,b)(c,d)=(ac+t\bar d b,da+b\bar c)\) in basis \(1,i,j,k,l,il,jl,-kl\), with \(t=-1,+1\) for compact and split. On compact imaginary coordinates take the imaginary part of the product. Its signed cyclic triples are \(123,145,167,246,275,374,365\). This gives all seven skew matrices by the rule \(e_i e_j=e_k\) on a positive cyclic triple, reversing sign on reversal and vanishing on the diagonal. For both doubles and for the projected cross product,
\[
 (e_1e_2)e_4=-e_7,\qquad e_1(e_2e_4)=e_7 .
\]
Over characteristic zero this rules out any injective linear multiplication-preserving map to an associative endomorphism algebra. In particular \(x\mapsto L_x\) fails multiplicativity, though the slices give legitimate ladder factors. The cross product has no unit. Its rank bound below uses kernels.

For a real quaternion or compact octonion left slice, \(L_x^tL_x=(x^tx)I\). For the cross product \(L_x\) is skew, \(L_xx=0,\ L_x^2=xx^t-(x^tx)I\). These quadratic identities follow directly on basis vectors and their pair sums, a determining set by polarization. In dimension \(d=4,8,7\), respectively, kill \(d-2\) independent first forms of any real algorithm. They exist since the left-slice map is injective. Take an orthonormal basis \(x,y\) of the remaining plane. Discard identically zero terms there. The remaining \(m\) give \(U\operatorname{diag}(a_i(z))V^t\) with both outer factors of rank \(d\), since the two slices have no common left or right kernel. At \(z=x+\mathrm i y\) each diagonal entry survives by reality. The rank is at least \(2d-m\) by the dimension of the middle kernel. It is at most \(d/2\) for the two normed algebras because \(L_z^tL_z=0\), and at most four for the cross product because \(L_z^2=zz^t\) has rank one. Adding the discarded terms gives **8, 18, 15**. The same bounds hold over \(\mathbb Q\) by extension. With H8 this proves the exact first value. At the same cut pair \((7,7)\), \(\Delta_7\) needs exactly seven. No minimality of the known 20-product Fano list is inferred.

### The different SWAP price

For an exact Boolean SWAP the two cuts are both permutation matrices of rank four, attained with \(U=\sum_{i,j=0}^1 E_{ji}\otimes E_{ij}\), \(O=I\). The source's asymptotic assertion concerns a family, possible spares, and bounded annihilator tests. It allows one growth exponent \(C'\), every probe exponent \(C\), every positive slack and eventually all tensor powers. Its lower bound asks for some \(c>0\) and arbitrarily small positive \(\rho\) at which excess \(x\) above \(2\log 2\) satisfies \(x\ge c\rho^2\) for every such construction. Exact single-member cut bounds cannot be applied to an arbitrary family member as if it computed the target.

In [the source argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CostComplexityMeasures/SupportingFunctionalsPrice/Main.lean#L68-L115) the conditional denominator is 72. The sharp \(63/2\) refers to a prior projected pseudometric estimate. Specifically write \(\ell=\log 2,\ t=x/\ell,\ T=n^2t,\ \gamma>0,\ \rho=6/(\gamma n)\). With those row, triangle and cell-comparison hypotheses the bound \(8\gamma\le7T\) gives
\[
 x\ge \frac{2}{63}\gamma^3\ell\rho^2,\qquad
 \frac{63}2=6^2\left[\frac12+2\int_0^1\min(u,1/4,1-u)\,du\right].
\]
The integral of the ramp is \(3/16\). The witness for the finite \(n=2,\gamma=1\) grid has same-row distances \(|i-j|/4\) and cross matrix \(\frac1{20}\left(\begin{smallmatrix}10&15&20\\15&16&15\\20&15&10\end{smallmatrix}\right)\). All four differences \(d_{i,j+1}+d_{i+1,j}-d_{ij}-d_{i+1,j+1}\) divided by the lesser diagonal entry are \(2/5\). The script tests this witness and the exact coefficient conversion. A prior argument establishes uniform optimality of the projected constant. No supporting functional on all arrays is constructed here.

### Proof of the projected constant, including a direct sharpness family

The exact assumptions used above are as follows. On two rows \(A_0,\ldots,A_n\) and \(B_0,\ldots,B_n\) take a pseudometric with cross distances \(d_{ij}\), endpoint conditions \(d_{0n}+d_{n0}\ge1+\gamma,\ d_{00}+d_{nn}\le1\), and consecutive same-row distances at most \(1/n\). The sum of the lengths of the two broken paths from 0 to \(n\), one through \(i\) on A, one through \(j\) on B, is at most one for every \(i,j\). Assume \(M_{ij}\le tH_{ij}\), with \(M\) the mixed difference displayed above and \(H_{ij}=\min(d_{ij},d_{i+1,j+1})\). Here \(n\ge1,\gamma>0\). Summing gives \(\sum M\ge\gamma\), so \(t>0\). Averaging under row exchange and simultaneous reversal preserves all inequalities by using the two separate denominators. Write \(D\) for the averaged cross distances and \(a=D_{00}=D_{nn}\). Routing through both verticals gives \(2D_{ij}\le2a+1\le2\).

The strip estimate can be proved as follows. Put \(E_i=D_{i0}+D_{in}-2a\). Triangles and the broken-path bound imply \(E_i=E_{n-i}\le1/2\). For \(i\le n/2\) the mixed sum over rows \([i,n-i)\) and all columns is \(2(D_{in}-D_{i0})\le n(n-2i)t\). Since \(D_{i0}\le a+i/n\), this gives \(E_i\le T/2+(2-T)i/n\). Therefore
\[
 n^{-1}\sum_{i<n}(E_i+E_{i+1})\le 3/4+3T/8.
\]
For \(T\ge2/3\) use the cap. Otherwise, with \(k=(2-T)/n\) and \(p_i=((1-T)/2-ki)_+\), the two reflected ramps have disjoint positive supports and \(1/2-E_i\ge p_i+p_{n-i}\). Sum \(p_i^2-p_{i+1}^2\le k(p_i+p_{i+1})\) on each ramp. The mean deficit from one is at least \((1-T)^2/[2(2-T)]=1/4-3T/8+T^2/[8(2-T)]\).

Summing the mixed differences on rectangles \([0,i)\times[j,n)\) and \([i,n)\times[0,j)\) gives
\[
 2D_{ij}\le 1-\gamma+E_i+E_j+t[n(i+j)-2ij].
\]
For successive diagonal corners the two bracketed areas add to \(n^2-1-(n-2i-1)(n-2j-1)\), with the product summing to zero. Sum \(2M_{ij}\le t(D_{ij}+D_{i+1,j+1})\), use the mean estimate and drop the negative area correction. The result is
\[
 \gamma\le (T/4)(2-2\gamma+T+2(3/4+3T/8))
 \iff (1+T/2)(\gamma-7T/8)\le0.
\]

For completeness we adapt a prior finite construction. A direct same-row metric and a slightly smaller ramp amplitude avoid solving the fixed-margin optimization problem. For \(0<\gamma<1/2\) put \(f_i=\min(i/n,1/4,1-i/n)\), \(D^0_{ij}=1/2+f_i+f_j\). Give the cells \((r,s)\) a probability distribution proportional to \(H^0_{rs}=\min(D^0_{rs},D^0_{r+1,s+1})\), writing \(Z=\sum H^0\). Define
\[
 D_{ij}=\tfrac12+(1-2\gamma)(f_i+f_j)
   +\tfrac\gamma2\Pr([r<i]\ne[s<j]),\qquad
 A(i,j)=B(i,j)=(1-2\gamma)|f_i-f_j|+\gamma |i-j|/n.
\]
Each marginal atom has mass at most \(2/n\), so changes in one cross index are controlled by the same-row metric. Two cross distances sum to at least one, which bounds any same-row distance above. Each broken path has length at most \((1-2\gamma)/2+\gamma=1/2\). The steps and endpoints satisfy the required bounds, the latter with equality. Each cell contributes \(M_{ij}=\gamma H^0_{ij}/Z\) by the mixed difference of the exclusive-or indicators. Since \(H_{ij}\ge(1-2\gamma)H^0_{ij}\), the price \(t=\gamma/((1-2\gamma)Z)\) works. Now \(Z/n^2\to1/2+2(3/16)=7/8\) by the Riemann sum, with diagonal-minimum error at most \(2/n\). Letting \(n\to\infty\) and then \(\gamma\downarrow0\) proves sharpness. This argument uses only the projected inequalities.

## 2. What equality on three directions forces

Work over \(\mathbb C\). In either double set \(q(x)=\sum_{i<4}x_i^2-t\sum_{i\ge4}x_i^2\), \(L_x^\#=L_{\bar x}\). Polarization of \(L_x^\# L_x=L_x L_x^\#=q(x)I\) gives both mixed identities with right side \(2\langle x,y\rangle I\). We identify forms and normals by this bilinear pairing, without complex conjugating. Restriction to a nondegenerate subspace means orthogonally projecting each first form.

On a nondegenerate triple with orthonormal frame \(x_0,x_1,x_2\), put \(A=L_{x_0}\), \(B=A^{-1}L_{x_1}\), \(C=A^{-1}L_{x_2}\). Then \(L_{x_i}^\#A=I,-B,-C\) in order. Polarization gives \(B^2=C^2=-I\), \(BC=-CB\). The letters now denote eight-by-eight matrices. Let
\[
 S(a)=\begin{pmatrix}0&a_2&-a_1\\-a_2&0&a_0\\a_1&-a_0&0\end{pmatrix},\
 K=\begin{pmatrix}0&C&-B\\-C&0&I\\B&-I&0\end{pmatrix},\
 R=\begin{pmatrix}BC&C&-B\\-C&BC&-I\\B&I&BC\end{pmatrix}.
\]
Block multiplication gives \(RK=KR=2I\). The four quaternion matrices above distinguish \(1,B,C,BC\), so verification there checks the universal reduced words. Each term \(a_i(x)c_i b_i^t\) gives \(K_i=S(a_i)\otimes A^{-1}c_i b_i^t\) of rank at most two. Hence 24 rows force at least 12 products.

At 12 the images of \(K^{-1}K_i\) sum directly to the whole space by dimension. These operators sum to identity, so are the component projections. Define \(f_{ij}(x)=b_i^t L_x^\# c_j\), and write \(f_{ij}\) also for its vector on the triple. Block contraction of \(R\) gives
\[
 M_{ij}=\lambda_{ij} I-S(f_{ij}),\qquad
 \lambda_{ij}=b_i^t BC A^{-1}c_j,\qquad
 S(a_i)M_{ij} S(a_j)=2\, [i=j]\, S(a_i).
\]
Indeed \(K_i R K_j=2[i=j] K_i\) and the remaining outer product is nonzero. Since \(S(a)S(f)=fa^t-(a^tf)I\), the diagonal equation separates into symmetric and skew parts, yielding \(\lambda_{ii}=0,\ f_{ii}(a_i)=2\). Here \(S(a)^2\ne0\) even on a nonzero null vector.

**Cross restriction.** For \(i\ne j\) with \(\operatorname{span}(a_i,a_j)\) a nondegenerate plane, its common normal \(v\) has \(v^tv\ne0\). The cross equation gives \(v^t M_{ij}v=0\) since the skew images are \(a_i^\perp\) and \(a_j^\perp\). Thus \(\lambda_{ij}=0\). Then \(S(a_i)S(f_{ij})S(a_j)=0\). Comparing ranks one and two in the multiplication formula first forces \(a_i^t f_{ij}=0\), then \(f_{ij}=0\) since \(a_i^t S(a_j)\ne0\).

**No null first form at equality.** If \(a_i\) were null, every \(a_j\) pairing nontrivially with it would span such a plane, of Gram determinant \(-\langle a_i,a_j\rangle^2\). Consequently \(b_i^t L_y^\# L_{a_i}=\sum_j a_j(a_i) f_{ij}(y)b_j^t=0\) for every \(y\) in the triple. Take a nonisotropic \(y\perp a_i\), possible since the orthogonal plane has rank one. Polarization gives \(b_i^t L_{a_i}^\# L_y=0\). Invertibility of \(L_y\) contradicts \(f_{ii}(a_i)=2\).

## 3. The nondegenerate four-space

Call it \(E\). If 12 terms sufficed, every orthogonal triple with nonisotropic normal would have equality, so in particular **all** first forms in \(E\) would have to be isotropic (otherwise one can kill one). More generally for every term put \(a=a_i,\ f=f_{ii},\ H=(af^t+fa^t)/2\). Restricting to a triple with normal \(u\) gives
\[
 \operatorname{tr} H-\frac{u^t H u}{u^tu}=2.
\]
The four coordinate normals give equal diagonal entries \(2/3\), then the six pair sums give zero off-diagonals. This contradicts rank at most two. Thus at least 13 are needed.

Suppose there are exactly 13, and let \(J\) index the \(N\) nonisotropic normals. For \(j\in J\), deleting \(j\) by projection gives equality on the orthogonal triple. By §2 **every other projected normal is nonisotropic**, equivalently each pair involving \(j\) has nonsingular Gram. The quadrics
\[
 h_i(u)=(\operatorname{tr}H_i-2)u^tu-u^tH_i u
\]
vanish at \(a_j\) for \(i\ne j,\ j\in J\), while \(h_j(a_j)=-2q(a_j)\ne0\). This bounds \(N\) by ten. At ten the evaluations on quadrics are a basis, so any remaining \(h_i\) vanishes identically, contradicting the same rank test. Thus \(N\le9\).

### A balanced pair of matrix actions

Extend the orthonormal frame by \(x_3\) and put \(D=A^{-1}L_{x_3}\), \(\Gamma=BCD\). The three normalized imaginary slices anticommute and square to \(-I\). Consequently \(\Gamma^2=I\), and \(\Gamma\) commutes with the three. A fifth orthonormal direction in the ambient eight-space yields an invertible operator anticommuting with \(\Gamma\), so both eigenspaces have dimension four. Up to a sign \(\Gamma\) depends only on the oriented four-space. Indeed
\[
 \Gamma=-L_{x_0}^\# L_{x_1}L_{x_2}^\# L_{x_3}.
\]
On orthonormal frames the right side agrees with its alternating average by the two polarization identities. The average transforms by determinant.

On either eigenspace \(B,C\) act as \(\operatorname{diag}(\mathrm i,-\mathrm i)\) and \(\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\) with multiplicity two, by taking a basis of the \(+\mathrm i\) eigenspace of \(B\) and its images by \(-C\). Also \(D=-BC\Gamma\). Thus the normalized tensor has the form
\[
 X\longmapsto (X\otimes I_2)\oplus(X^t\otimes I_2),\quad
 X=x_0 I+x_1 B+x_2 C-x_3 BC .
\]
Here the \(x_i\) are coordinates, \(B,C\) the two-by-two factors. On the negative block conjugate the transpose by \(B\) to see the match. Direct expansion gives \(\det X=q(x)\), so the matrix of a first form in these coordinates has rank two exactly for \(j\in J\). Indeed the dual determinant form is a nonzero multiple of the same determinant polynomial. Write \(b_i^\pm,c_i^\pm\) for the two sectors of the input forms and normalized outputs.

For \(j\in J\) choose the fourth unit direction proportional to \(a_j\). On the surviving triple the diagonal \(\lambda_{ii}=0\) means \(b_i^t\Gamma L_{a_j}^\#c_i=0\) for every \(i\ne j\), since \(\Gamma(-D)=BC\). This holds also for \(i=j\). To see it, sum these scalars against \(a_i(x)\). The result is \(\operatorname{tr}(\Gamma L_{a_j}^\# L_x)=0\) on \(E\), since in that frame the four test matrices are proportional to \(\Gamma, BC, B,C\) and all are traceless. Hence \(b_i^t\Gamma L_y^\#c_i=0\) for every \(y\) in the span of \(J\). If \(N\ge2\), for each \(i\in J\) project \(a_i\) perpendicular to another \(a_j,\ j\in J\), getting \(y\) in that span. Then \(f_{ii}(y)=2\). The two sectors contribute equally, hence both contribute one. In particular **all four sector vectors are nonzero for each such \(i\)**.

### Two more flattenings and exclusion up to three

Write \(r_b^\pm=\dim\langle b_i^\pm:i\in J\rangle\) and similarly for \(c\). The following inequalities hold separately for the two signs:
\[
 \boxed{13+N\ \ge\ 14+r_b^\pm+r_c^\pm .} \tag{1}
\]
To see this, split the first matrix index into row and column. Group row with second input and column with output. The \(X\)-sector is a permutation of eight coordinates, while the \(X^t\)-sector is the outer square of the vectorized two-dimensional identity tensored with \(I_2\), of rank two. Reversing row and column interchanges the sectors. In either case the total rank is ten.

Expand each first matrix with as many rank-one dyads as its rank, for a total of \(13+N\). Denote the corresponding two collections of flat factors by \(U,V\). The span of \(U\) contains the full eight-dimensional sector by the target column space. Its projection to the other sector contains \(\mathbb C^2\otimes\langle b_i^\pm:i\in J\rangle\) of dimension \(2r_b^\pm\), since each invertible first matrix supplies both directions. All \(b_i^\pm\) together span four dimensions by the invertible identity slice. Modulo the indicated subspace, at least \(4-r_b^\pm\) further independent dyads remain, seen by choosing independent projected second factors. Thus \(\operatorname{rank} U\ge12+r_b^\pm\). The other side gives \(12+r_c^\pm\). Applying the kernel bound to \(UV^t\) proves (1).

It follows that \(N=0\) is impossible. At \(N=1\) both sums of ranks must vanish, impossible for a nonzero term. At \(N=2\) each sum is at least two by the sector calculation, again impossible.

For \(N=3\) each of the four sector ranks must be one. Thus the three dyads \(P_i=c_i b_i^t\), \(i\in J\), live in a two-by-two matrix space. They are independent since any dependence removes a term by recombining first forms, contradicting the lower bound 13. In particular both underlying spans have dimension two. Their projective plane meets the determinant quadric in a conic through the three coordinate points. We show that one can rebase the three dyads so as to reduce \(N\).

For a covector \(l=(l_1,l_2,l_3)\) on that plane's vector space, write \(Q(l)=q(\sum_i l_i a_i)\). Its matrix \(G\) has all three principal two-minors nonzero by the pair condition above. We need \(Q(l)=0\) with the line \(\ker l\) meeting the determinant conic in two independent points.

* If the determinant section is smooth, its matrix \(M\) is invertible with zero diagonal. Bad lines are exactly the dual conic \(l^t M^{-1}l=0\), by the tangent equation. If \(Q\) has rank two its zero set contains a line, which cannot lie in a smooth conic. At rank three containment would force \(G\) proportional to \(M^{-1}\). For instance parameterize a smooth conic in suitable coordinates by \([s^2:st:t^2]\). The quadrics vanishing on it form a one-dimensional space by comparing coefficients. But then \(G^{-1}\) has zero diagonal, contradicting its principal cofactors.
* Otherwise the determinant section consists of two distinct lines. It cannot be a double line as the three coordinate points span the plane, or the entire plane since a totally isotropic subspace of a nondegenerate four-dimensional determinant form has dimension at most two. Lines avoiding the intersection point meet the two components separately. The single linear condition of passing through that point cannot contain the null set of \(Q\), of rank at least two.

Choose two such rank-one dyads spanning \(\ker l\), then a third rank-one dyad outside it from the old basis. Re-expansion uses as the third first form a nonzero scalar multiple of \(\sum l_i a_i\). A zero form would shorten the decomposition, also impossible. Thus the number of nonisotropic forms falls to at most two. This contradiction proves **\(4\le N\le9\)**.

## 4. No escape by jumping to five

Call a subset of first forms good when its Gram matrix is nonsingular. The first forms span the ambient eight-space because evaluation against the right unit detects every left input. In a basis among them pivot on a nonzero diagonal of the Gram matrix or, if all diagonals vanish, a two-index off-diagonal block with nonzero determinant. Continue on the nonsingular Schur complement. The block determinant formula shows that every accumulated set is good. Stop on first reaching size at least four. Restricting to its orthogonal complement proves the lower bound \(\min(4+13,5+12)=17\).

Now suppose a length-17 decomposition exists and **no** four-subset is good. There is a good five-subset by the preceding argument. For every good five-subset the complementary triple is saturated, so §2 implies **every** one-term extension to six is good. We use two elementary facts to derive a contradiction.

1. **Every five-subset is good.** In a good six-subset, put \(H\) equal to the inverse Gram matrix. Every principal two-minor of \(H\) is zero by the complementary minor formula, since all complementary four-subsets are singular. This formula follows by block elimination when the complementary block is invertible and by polynomial continuation after clearing denominators otherwise. No diagonal of \(H\) vanishes, since \(H_{ij}^2=H_{ii}H_{jj}\) would then force a zero row. Thus every deletion to five is good by the cofactor formula. Starting with a good five-subset we can exchange any one element for any outside element. These exchanges connect all five-subsets.

2. **There is a five-subset whose inverse Gram has connected off-diagonal support.** Choose a good six-subset. Scale its six vectors over \(\mathbb C\) so that the inverse Gram \(H\) has diagonal one and all entries \(\pm1\), and change signs to make the last column all ones. Deleting a vertex \(t\) gives inverse Gram
\[
 g^{(t)}_{ij}=H_{ij}-H_{it}H_{tj}\qquad(i,j\ne t)
\]
by the Schur formula. For \(t=6\) its support graph has no isolated vertex since the matrix is invertible with zero diagonal. If disconnected it has components of sizes three and two. The three-block must be a triangle by invertibility. Delete a vertex \(t\) of the triangle instead. Vertex six is adjacent to both surviving triangle vertices. Each of them is adjacent to both vertices of the pair by the displayed formula. This proves connectivity. The verifier also exhausts all \(2^{10}\) normalized matrices, of which 268 are nonsingular.

Fix this five-subset with inverse Gram \(g\). The support graph contains an odd cycle, since a bipartite symmetric zero-diagonal matrix of odd size has unequal part sizes and is singular. Write any remaining first form as the sum of a vector with coefficients \(\lambda\) in the chosen five and an orthogonal residual \(v\). By the six-extension property rescale to \(q(v)=1\). The inverse Gram of the extension is
\[
 H=\begin{pmatrix}g+\lambda\lambda^t&-\lambda\\-\lambda^t&1\end{pmatrix}.
\]
Since \(g\) has zero diagonal, the vanishing principal two-minors give
\[
 \lambda_i\lambda_j=-g_{ij}/2\quad\text{on every edge}.
\]
Thus any two such coefficient vectors agree up to overall sign. Indeed their coordinate ratios are reciprocal on every edge, hence \(\pm1\) on an odd cycle, then constant by connectivity. All twelve remaining first forms lie in the sum of a fixed line and the three-dimensional orthogonal complement. Any five of those are dependent, contradicting fact 1.

Therefore a good four-subset is forced. For **each** good four-subset precisely 13 terms remain upon restriction, and **four to nine** of the 13 possible one-term extensions to five are good. Every such good five-subset extends to every available sixth term. This isolates the remaining equality problem without assuming that a particular pivot path stops at four.

## 5. Verification boundary

The independent integer and rational routine `tensor_run()` forms the signed double directly by quaternion basis products and compares all 343 Fano coefficients to the oriented triples. It checks the cuts, H8, the associators, all quadratic norm coefficients by polarization, both block inverse products, the cross contraction and the ten-equation scalar obstruction. It verifies the two rank-ten regroupings, their component ranks, the three-coordinate adjugate formula, the Gram census and the normalized SWAP arithmetic. It rejects seven targeted mutations of cut dimensions, Walsh denominator, signed correction, split multiplication, exterior inverse and projected price. The general arguments over the stated fields, including the quantifiers over decompositions and the conic rebase, are mathematical proofs above. The finite checks do not by themselves quantify over such objects.

**Accounting.** The inherited tables, quaternion cost, pencil bounds, associator, ladder cuts, projected price, triple and four-space lower bounds, and upper limit nine are inherited results. The combined equality restrictions and exclusion of a universal jump to five are new deductions in this local comparison. No literature-priority claim or new global rank endpoint is made.
