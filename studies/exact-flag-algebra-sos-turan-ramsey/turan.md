# Bounds for ordinary Turán numbers at orders 56 and 37

For simple graphs forbidding a non-induced copy, the bounds obtained here are

\[
  \boxed{304\ \le\ \operatorname{ex}(56,K_{2,3})\ \le\ 305.}
\]

The lower bound is a checked adjacency matrix. The upper bound below is a mathematical argument, separate from the machine checks on witnesses. It improves the general numerical upper bound 308 in [Sam Mattheus, *Finite Geometry and Graph Theory intertwine: Turán Numbers*, §3.4.4, p. 63](https://sammattheus.wordpress.com/wp-content/uploads/2017/04/masterthesis-sam-mattheus1.pdf#page=70). That table's “≤ 307” limits the output of a polarity construction. It does not establish 307 edges. See [source notes](prior_art/turan.md) for attribution and scope of comparisons.

## Lower bound and a matrix obstruction

The search matches points of Hall's biplane with lines so that its incidence matrix \(M\) becomes symmetric with eight diagonal ones. The seed uses [Essert and Marangunić, p. 9, B20](https://hrcak.srce.hr/file/936). Every row has weight 11 and distinct rows meet twice. Deleting the diagonal gives \((56\cdot 11-8)/2=304\) edges with all codegrees at most two. The verifier checks the resulting [matrix](witnesses/turan_K23_56.json) directly.

We will use the fact that **no** symmetric binary matrix of order 56 with row sums 11 and \(M^2=9I+2J\) has at most four diagonal ones. Here \(J\) is the all-ones matrix. On the all-ones vector the eigenvalue is 11, and on its orthogonal complement the eigenvalues are \(\pm3\). The trace is therefore 2 modulo 6. If the trace were two, let \(a,b\) be the diagonal positions with ones. Modulo two, \(M^3=M\), and its diagonal equals \(M\operatorname{diag}(M)\) by symmetry and pairwise cancellation. Outside \(a,b\) the two columns therefore agree. They would have at least nine common ones, which is impossible.

## Reduction to nonnegative deficiencies

Suppose a graph on 56 vertices without a copy of \(K_{2,3}\) has at least 306 edges. Delete edges down to 306. Throughout, any two distinct vertices have at most two common neighbors. Write \(A\) for the adjacency matrix, \(\mathbf1\) for the all-ones column, and put

\[
 x=11\mathbf1-A\mathbf1,\qquad y=Ax,\qquad B=9I+2J-A^2.
\]

Here \(\sum x_i=4\), \(B_{ii}=x_i\), and off the diagonal \(B_{ij}\in\{0,1,2\}\). Direct multiplication gives \(B\mathbf1=11x+y\). Thus the off-diagonal row sums are \(10x_i+y_i\).

Let \(P=\sum_{x_i<0}(-x_i)\). For each negative entry \(-t\), we have \(y_i\ge10t\). Use

\[
  \|y\|^2+x^TBx=9\|x\|^2+32.
\]

The negative off-diagonal terms on the left from this index total at least \(-22t(y_i-10t)\), counting both orientations, since all positive entries of \(x\) are at most 11. Completing the square gives \(y_i^2-22t(y_i-10t)\ge99t^2\). Including the diagonal and rearranging yields

\[
 89P\le\sum_{x_i=-t<0}(90-t)t^2
 \le 32+\sum_{x_i>0}(9-x_i)x_i^2
 \le 32+20(4+P).
\]

The first inequality uses \(1\le t\le44\), the last uses integrality. Hence \(P\le1\), whereas a negative entry would need adjacent positive mass at least ten. So \(x\ge0\).

## Constraints on the deficient vertices

Let \(D=\{i:x_i>0\}\) and \(U=V\setminus D\). For \(i\in D\), put

* \(m_i=|N(i)\cap D|\), \(s_i=\sum_{j\in D\setminus\{i\}}B_{ij}\),
* \(X_i=N(i)\cap U\), and \(Y_i=(B_{iu})_{u\in U}\), viewed as a multiset on \(U\).

Then \(|X_i|=11-x_i-m_i\) and \(|Y_i|=10x_i+y_i-s_i\). Summing rows on each side of the partition gives

\[
 0\le\sum_{u,v\in U} B_{uv}
 =\sum_{i\in D}(s_i+x_i-x_i^2-2x_i m_i). \tag{1}
\]

Multiplication gives

\[
 AB-BA=2(\mathbf1 x^T-x\mathbf1^T),\qquad
 ABA=9B-B^2+2(y\mathbf1^T+\mathbf1 y^T+xx^T).
\]

As \((ABA)_{ii}\ge y_i\) by summing just the diagonal entries on \(N(i)\), we can bound the number \(b_i\) of off-diagonal twos in row \(i\). Substituting \((B^2)_{ii}=x_i^2+10x_i+y_i+2b_i\) yields
\[
 b_i\le\binom{x_i}{2}+y_i. \tag{2}
\]
Also \((AB)_{ii}=2\deg(i)-(A^3)_{ii}\) is even, since triangles through \(i\) contribute twice.

By (1), \((4)\) and \((3,1)\) are impossible. For \((2,2)\), (1) forces two nonadjacent deficient vertices with \(B_{12}=2\), hence disjoint neighborhoods and zero \(B[U,U]\). By (2) all entries of \(Y_1,Y_2\) are binary. Any vertex of \(X_1\) has row sum two in \(B\), hence a one at each deficient vertex. Its diagonal entry in \(AB\) is one, impossible.

## Unit deficiencies

For \(i\in D\) with \(x_i=1\), let \(T_i\subseteq X_i\) consist of vertices whose only neighbor in \(D\) is \(i\). The codegrees give

\[
 |T_i|\ge 10-m_i-2(|D|-1)+s_i. \tag{3}
\]

For either remaining partition this is positive. For \(u\in T_i\), row \(u\) of \(B\) has a unique one, at some vertex \(z\). For every \(v\in U\), the commutator gives
\[
 B_{iv}\le (AB)_{uv}=(BA)_{uv}=A_{zv}.
\]
Thus \(Y_i\) is a set contained in \(N(z)\cap U\). It has at least four elements since \(s_i\le6\), so \(z\) is unique by the codegree bound and is the same for every \(u\in T_i\). If \(z\in U\), then \(|T_i|\le y_z\) and \(|Y_i|\le 11-y_z\) when all deficiencies are one. This contradicts (3), which gives \(|T_i|+|Y_i|\ge14\). In the partition \((1,1,2)\), \(|T_i|\ge 6-m_i+s_i\) and \(y_z\le4\). Here \(m_i\le1\), since two edges among the three deficient vertices would require all three off-diagonal pairs to have \(B_{ij}=2\) by (1), even though two vertices would have a common neighbor. Thus \(z\in D\) in every case.

For \(u\in T_i\) we have \((AB)_{uu}=A_{uz}\), which is even. Thus \(A_{uz}=0\), so \(z\ne i\). This rules out fixed points, including in the three-vertex deficient set.

Write \(f(i)=z\), \(L_i=X_{f(i)}\setminus Y_i\), and \(t_i=|L_i|\). For unit deficiencies \(i,j\), each \(u\in T_i\) satisfies

\[
 |N(u)\cap L_j|=
 B_{ij}-[f(i)=f(j)]-A_{i,f(j)}-A_{f(i),j}=:E_{ij}. \tag{4}
\]

Indeed \((AB)_{uj}=2+A_{f(i),j}=B_{ij}+|N(u)\cap Y_j|\), while \(|N(u)\cap X_{f(j)}|=2-[f(i)=f(j)]-A_{i,f(j)}\). In particular \(A_{i,f(i)}=0\). If \(f(i)\) is a unit deficiency and \(|T_i|\ge3\), then \(T_i\subseteq Y_{f(i)}\subseteq X_{f(f(i))}\) forces \(f(f(i))=i\).

### Four unit deficiencies

Here \(t_i=s_i-m_i-m_{f(i)}\), so (3) gives \(|T_i|\ge4+t_i\) and \(f\) is an involution. By (2), \(s_i\le3+m_i\), hence \(t_i\le3\). Summing (4) down column \(j\) gives \(1+s_j-1-m_{f(j)}-m_j=t_j\), since \(f\) permutes the four indices. If some \(t_i\) is positive, take a maximum such \(t_i\) and choose \(j\) with \(E_{ij}>0\), using symmetry. Every vertex of \(T_i\) meets \(L_j\), but each member of \(L_j\) has at most two neighbors in \(T_i\subseteq N(i)\). This gives \(4+t_i\le2t_j\le2t_i\), impossible.

Let \(P\) be the permutation matrix of \(f\) on \(D\), extended by zeros. Then \(B=AP+PA+P^2\) on \(D\times D\) by (4) and on the cross blocks by \(Y_i=X_{f(i)}\). On \(U\times U\) both sides vanish by (1). Thus \(A+P\) has row sums 11, has at most four diagonal ones, and squares to \(9I+2J\). It is binary because \(A_{i,f(i)}=0\), contradicting the matrix obstruction.

### Two unit deficiencies and one double deficiency

Call the unit indices \(i,j\) and the double index \(k\). We have \(|T_i|,|T_j|\ge5\). Either \(f\) exchanges \(i,j\), or both map to \(k\). In either case \(t_i,t_j\le2\), as follows. For an exchange, \(t_i=s_i-y_i-m_j\), and \(s_i\le2+y_i\) by (2). When both map to \(k\), there are no edges from \(k\) to \(i,j\) by (4), and \(t_i=s_i-y_i-1\). Thus (4) forces \(E_{ij}=0\) since five vertices cannot each meet a set of size two while respecting the codegree bound.

For an exchange, \(B_{ij}=0\) by (4). At most \(t_i+t_j\le4\) units of \(Y_k\) lie outside \(X_k\), since an ordinary row \(u\) has sum \(A_{ui}+A_{uj}+2A_{uk}\) in \(B\), with the first two contributions already used except for the omissions \(L_i,L_j\). Inside \(X_k\) there are at most \(9-m_k+1+y_k=10\) units by (2). But \(|Y_k|\ge16\).

Finally suppose both map to \(k\). Write \(h=A_{ij}\). Then \(B_{ij}=1\) and \(t_i=B_{ik}-h\le1\) by (2), and likewise for \(j\). Parity gives

\[
  (AB)_{ii}=h+|X_i\cap Y_i|
  =2-t_i-|X_i\cap L_i|\equiv0\pmod2.
\]

If \(t_i=1\), the omitted vertex therefore lies in \(X_i\), forcing \(h=0\) since \(|X_i\cap X_k|=2-h-t_i\). Consider the signed vector \(W=\mathbf1_{X_i}+\mathbf1_{X_j}-Y_k\) on \(U\). Its sum is \(t_i+t_j\). At every vertex, \(Y_k\) is bounded above by \(\mathbf1_{X_i}+\mathbf1_{X_j}+\mathbf1_{L_i}+\mathbf1_{L_j}\) by the ordinary row sums. Any negative entry of \(W\) must therefore occur at an omission, where at least one of the two indicators of \(X_i,X_j\) is one. By (2), \(Y_k\) contains at most one double. So \(W\) has positive mass at most three.

For \(u\in T_i\), the commutator gives \(|N(u)\cap Y_k|=4-B_{ik}\) counting multiplicity. Meanwhile \(|N(u)\cap X_i|+|N(u)\cap X_j|=4-h\). Thus \(\sum_{v\sim u}W_v=t_i\), extending by zero outside \(U\). If \(t_i=1\), then \(|T_i|\ge 6-h+s_i=8\), but the positive mass can cover at most six such incidences. Both omission counts vanish by symmetry.

Now \(W\) has no negative entries and sum zero, so \(W=0\), and (1) gives \(B[U,U]=0\). Taking \(P\) to be the adjacency matrix of the two edges \(ik,jk\), we have \(B=AP+PA+P^2\) by direct substitution. In the deficient block \(P^2\) supplies diagonal \((1,1,2)\) and the ones at \(ij,ji\), while \(AP+PA\) supplies the entries \(h\) between \(k\) and the other two indices. Again \(A+P\) contradicts the matrix obstruction. This completes the proof.

## A second application at order 37

The same method gives
\[
 162\le \operatorname{ex}(37,K_{2,3})\le164 .
\]
The [lower endpoint](witnesses/turan_K23_37.json) matches Mattheus, p. 63, where the upper entry is 166.

Suppose there are at least 165 edges and delete down to 165. Use the definitions above with \(x=9\mathbf1-A\mathbf1\) and \(B=7I+2J-A^2\). Then \(\sum_i x_i=3\), \(B\mathbf1=9x+y\), and the off-diagonal sums are \(8x_i+y_i\). For \(x_i=-t<0\) we have \(y_i\ge8t\) and
\[
 y_i^2-18t(y_i-8t)\ge63t^2.
\]
Since \(\|y\|^2+x^TBx=7\|x\|^2+18\), the same accounting of negative terms gives
\[
 55P\le \sum_{x_i=-t<0}(56-t)t^2
 \le18+\sum_{x_i>0}(7-x_i)x_i^2\le18+12(3+P).
\]
Indeed \(1\le t\le27\), and \(a(7-a)\le12\) for positive integers. Hence \(P\le1\), too small to allow any \(y_i\ge8\). Thus all deficiencies are nonnegative.

Equations (1) and (2) are unchanged. In their derivation, \(|X_i|=9-x_i-m_i\), \(|Y_i|=8x_i+y_i-s_i\), and the identity for \(ABA\) has \(7B\) in place of \(9B\). The commutator and parity are unchanged. Equation (1) excludes a single deficiency of three.

For deficiencies one and two, call the vertices \(i,k\) respectively. Equation (1) forces \(A_{ik}=0\) and \(B_{ik}\ge1\). Equation (2) at \(i\) forces \(B_{ik}=1\), so (1) now gives \(B[U,U]=0\). There are six vertices in \(X_k\setminus X_i\), since \(|X_k|=7\) and the pair has one common neighbor. For each such \(u\), the row sum in \(B\) is two and \((AB)_{uu}=B_{ku}\) is even. As \(B_{iu}\le1\), this forces \(B_{ku}=2\) six times, contradicting the bound of one double at \(k\) from (2).

For three unit deficiencies, \(|T_i|\ge4-m_i+s_i\ge2\) and \(|Y_i|=8+m_i-s_i\ge4\). For each \(u\in T_i\), the unique one in its row of \(B\) occurs at a vertex \(z\) satisfying \(Y_i\subseteq N(z)\cap U\) by the same commutator argument. Again \(z\) is independent of \(u\) since \(|Y_i|>2\). If \(z\in U\), then \(|T_i|+|Y_i|\le y_z+9-y_z=9\), whereas the two bounds give at least 12. Hence \(f(i)=z\in D\), and parity at \(u\) excludes \(f(i)=i\). Since \(T_i\subseteq Y_{f(i)}\subseteq X_{f(f(i))}\), any member of \(T_i\) has its unique deficient neighbor at \(f(f(i))=i\). A fixed-point-free involution on three indices is impossible.
