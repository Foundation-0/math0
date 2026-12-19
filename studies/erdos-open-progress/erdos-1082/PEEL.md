# A bound by successive deletion of radial extrema

**Claim.** For \(n\ge4\) planar points with no three collinear, their number \(k\) of distinct positive distances satisfies \(234k>79n\).

## 1. Budget and normalization

Suppose \(234k\le79n\). By [elementary rounding](UPSTREAM.md), \(d=3k-n\ge1\), so \(n\ge78d\). Put \(Q_0=(d+1)/n,\ b_0=(d(n+2)+3)/n^2\). For each point \(p\) let \(m_{pi}\) count neighbors at global distance \(i\), including empty cells. Use the **original** row quantities
\[
 e_p=\sum_i(m_{pi}-3)_+,\quad C_p=\sum_i\binom{(m_{pi}-3)_+}{2},\quad c_p=e_p+C_p.
\]
Let \(D\) sum \(2-b_{xy}\) over all unordered bases, where \(b_{xy}\) counts equidistant apices. No three collinear gives \(b_{xy}\le2\). Count the same triangles by apex. The identity
\[
 \binom m2-2m+3=(m-3)_++\binom{(m-3)_+}2+\binom{(3-m)_+}2
\]
gives \(D+\sum c_p+\sum_{pi}\binom{(3-m_{pi})_+}2=n(d+1)\). At least \(n-2k-1\) diameter cells are empty by [the hull bound](UPSTREAM.md), and cost three each. Thus
\[
 D+\sum c_p\le n^2 b_0. \tag{8}
\]

Start with \(G=P\). At each step remove a point farthest from the **current** centroid, breaking ties arbitrarily. At any step set \(g=|G|,\ F=g/n,\ t=1-F,\ T=t/F\). We only need \(T\le2/15\), so \(g\ge2\). Recenter all points at the centroid of \(G\) and scale the maximum radius in \(G\) to \(1/2\). Then \(z_x=|x|^2\le1/4\) on \(G\) and all its internal distances are at most 1. For every previously removed point
\[
 z_p\ge (1-2t)^2/4. \tag{9}
\]
At its removal the enclosing radius was \(R\) about the then centroid. Since the vector sum then vanished, the centroid of the current \(G\) differs from that old one by at most \(TR\), by summing the at most \(nt\) subsequently missing vectors (including \(p\)). The current radius before rescaling is at most \((1+T)R\), and \(p\)'s distance at least \((1-T)R\). Their ratio in the latter order is at least \(1-2t\).

## 2. Separate radial errors

All averages over \(G\) use denominator \(g\). Let \(A=\operatorname{avg}z_x,\ V=\operatorname{avg}(z_x-A)^2\). For the rescaled **global** distances \(\ell_i\), put
\[
 q=(3k-g+1)/g,\quad \lambda_0=3\sum_i\min(1,\ell_i^2)/g-A-q,\quad
 \lambda=\min(\lambda_0,(1-2t)^2/4),\quad
 s_x=z_x-\lambda,\quad h=A-\lambda,\quad \eta=\sum_{x\in G}e_x/g^2.
\]
Then \(Fq=Q_0+t\). Since \(\sum_{y\in G}|x-y|^2=g(z_x+A)\), allowing three targets per class plus \(e_x\) excess targets gives \(z_x-\lambda_0\le q+e_x/g\). Applying the same count to \(1-|x-y|^2\) with one extra diagonal bounds the deficit sum by \(1+3\sum_i(1-\ell_i^2)_++e_x\), so \(z_x-\lambda_0\ge-e_x/g\). These two bounds hold for \(s_x\) as well, since \((1-2t)^2/4+q\ge1/4\).

Let \(J=\operatorname{avg}(-s_x)_+\), so \(h+J=\operatorname{avg}(s_x)_+\). Negative parts and excesses above \(q\) occur on disjoint sets, so \(J+\operatorname{avg}(s_x-q)_+\le\eta\). Thus
\[
 0\le J\le\eta,\quad h\le q+\eta-2J,\quad
 V\le qh-h^2+(q+\lambda)J+(1/4-\lambda)(\eta-J). \tag{10}
\]
For the last assertion average \(s_x(s_x-q)\). On the negative part \(-s_x\le\lambda\), while for \(s_x>q\) the multiplier of \(s_x-q\) is at most \(1/4-\lambda\).

## 3. Weighted count

Assume \(\lambda>0\). Define
\[
 K_p=pp^\top/\max(z_p,\lambda),\quad H_p=I-K_p,\quad
 U=g^{-1}\sum_{p\in P}K_p,\quad M=g^{-1}\sum_{x\in G}xx^\top,\quad r=\operatorname{tr}(UM).
\]
Count squared base lengths of isosceles triangles with base in \(G\) and apex in \(P\). Their sum is at least \(2g^2 A-D\), by the centroid identity and the unit bound on base lengths. On each base \(2p\cdot(x-y)=z_x-z_y\), so the \(K_p\) part contributes at most \(g^2 V/(2\lambda)\) by the two-apex bound and \(\sum_{x<y}(z_x-z_y)^2=g^2 V\). For the \(H_p\) part, expansion bounds the sum in a class of \(m\) retained targets by \(m\sum_x x^\top H_p x\), since it subtracts the nonnegative quadratic form of their sum. As \(x^\top H_p x\le 1/4\), the cost of replacing \(m\) by 3 is at most
\[
 m(m-3)_+/4=(m-3)_++\tfrac12\binom{(m-3)_+}{2}.
\]
Sum over all classes, add nonnegative diagonal terms and use (8). The first term totals \(3gnA-3g^2r\) and the cost is at most \(\sum c_p\). For any \(b\ge b_0\) this gives
\[
 3r\le (1+3T)A+b/F^2+V/(2\lambda). \tag{11}
\]
By (9) and the cap, \(\lambda\operatorname{tr}U=(1+T)\lambda-J\). The matrix \(R=M-\lambda U\) is a difference of two positive semidefinite matrices, from \(G\) and its complement, of traces \(h+J\) and \(\lambda T\). The traceless part of a positive semidefinite two-by-two matrix has Frobenius norm at most its trace divided by \(\sqrt2\), by its two eigenvalues. Thus with primes denoting traceless parts,
\[
 \lambda r=\tfrac12 A\lambda\operatorname{tr}U+\|M'-R'/2\|^2-\|R'\|^2/4
 \ge \tfrac12 A((1+T)\lambda-J)-(h+J+\lambda T)^2/8. \tag{12}
\]

Use scaled variables
\[
 l=F\lambda,\quad j=FJ,\quad w=F(h+J),\quad p=Fq,\quad E=b/F,\quad Y=F\eta,\quad C(T)=1-3T-3T^2/4.
\]
Here \(j,w\) are nonnegative and \(FA=l+w-j\). Multiply (11) by \(2\lambda F^2\), substitute (10),(12) and expand. The necessary inequality becomes
\[
\begin{split}
 0\ge {}& C(T)l^2-[2E+(5-3T)j]l+4j^2-(F/4-l)(Y-j)\\
 &+\big[(1-9T/2)l-5j-p\big]w+w^2/4. \tag{13}
\end{split}
\]

## 4. One test

Suppose \(t\le\rho,\ Q_0\le Q,\ b_0\le b,\ F^2\eta\le H\). Write
\[
 f=1-\rho,\quad S=\rho/f,\quad c=C(S),\quad y=H/f,\quad e=b/f.
\]
Use a table value \(L\) satisfying
\[
\begin{gathered}
 0\le\rho<1,\quad 0\le S\le2/15,\qquad 0<L\le f(1-2\rho)^2/4,\\
 (5-3S)(L-y/2)\ge1/4+8y,\qquad
 (2c-3S)(L-y/2)\ge 2e+5y,\\
 cL^2+4y^2>[2e+(5-3S)y]L+D_*^2,\qquad
 D_*=\big[Q+\rho+5y-(1-9S/2)L\big]_+. \tag{14}
\end{gathered}
\]
Put \(x=y-j\ge0,\ B=L-x/2\). We claim \(l<B\). Suppose otherwise. Then \(l\ge B\ge L-y/2>y\), so (13) applies. For fixed \(l,j\) the first two terms can only decrease when replacing \(E,T\) by \(e,S\), since \(l>j\). Also \(p\le Q+\rho\) and \(Y\le y\). The last line of (13) is at least \(-D_*^2\) by completing the square, since
\[
 p+5j-(1-9T/2)l\le Q+\rho+5y-(1-9S/2)L
\]
by \(5x\ge(1-9S/2)x/2\).
Consequently
\[
 0\ge c B^2-[2e+(5-3S)j]B+4j^2-(1/4-B)x-D_*^2.
\]
Indeed \(F/4-l\ge0\), and the quadratic in \(l\) decreases weakly on replacing \(l\) by \(B\) since \(2cB\ge2e+5y\). Subtract the corresponding expression with \(B,j,x\) replaced by \(L,y,0\). The difference is
\[
 x\big[-c(B+x/4)+(2e+(5-3S)y)/2+(5-3S)B-8y+4x-1/4+B\big]\ge0
\]
by \(c\le1\) and (14). This contradicts the strict test. In particular \(l<L\le F(1-2t)^2/4\), so \(\lambda=\lambda_0\) even if \(\lambda\le0\).

## 5. Cost of the next removal

Take a point \(v\in G\) of norm \(1/2\). Write \(m_i\) for its multiplicities within \(G\) and \(r_i=\min(1,\ell_i^2)\). Define
\[
 U_0=F/4-l-p=\sum_i(m_i-3)r_i/n,\qquad
 \Omega=\sum_i m_i r_i/n=F/4+FA\le F/2-U_0+Y-2j.
\]
Here we used \(\lambda=\lambda_0\), the centroid identity and (10). The new ingredient is to price large multiplicities using the full cost in (8). For
\[
 (\alpha,\beta)\in\{(1,0),(7/3,1/3),(4,1),(6,2)\}
\]
we have \(c_v/n\ge\alpha U_0-\beta\Omega\). Indeed the row cost dominates the sum of \(\binom{(m_i-3)_++1}2\). For \(m\ge3\), subtracting \(\alpha(m-3)-\beta m\) from the corresponding quadratic gives \((m-a)(m-a-1)/2\) for \(a=3,4,5,6\), respectively. For \(m<3\) the linear expression is nonpositive. Multiplication by \(r_i\in[0,1]\) on the linear side therefore preserves the bound.

Put \(u=f/4-L-Q-\rho\). Then
\(U_0>u+(F-f)/4+(\rho-t)+x/2\) and \(2j-Y\ge y-2x\). Substituting in
\((\alpha+\beta)U_0-\beta F/2+\beta(2j-Y)\)
leaves nonnegative coefficients on \(F-f,\rho-t,x\) since \(\alpha\ge3\beta\). Thus
\[
 \boxed{\ c_v/n>\max\{u,(8u-f/2+y)/3,5u-f/2+y,8u-f+2y\}.\ } \tag{15}
\]

## 6. Six rows suffice

Use [tails.tsv](tails.tsv). In each row read every pair as \(L,a\) in units \(1/100000\). Let \(D,N,M\) denote the first three columns of that row (here \(D\) names a row, unrelated to the unused bisector count). Set
\[
 Q=(D+1)/N,\qquad b=(D(N+2)+3)/N^2,\qquad H=b.
\]
Index entries by \(i=0,1,\ldots\). Set \(\rho=(i+\mathbf1_{D=6})/M\). Check \(H\ge0\), (14), and \(0<a\le\) the maximum in (15). Check that the \(a\)'s are nonincreasing. Subtract \(a/M\) from \(H\) and continue. The final test after \(m\) entries is
\[
 HN^2 < B_D(N,m),\qquad
 B_D(N,m)=(h_*-1)_+(3-D)_++\mathbf1_{h_*>0}(2-D)_+,\quad
 h_*=N-2(N+D)/3-1-m. \tag{16}
\]
For \(D\ge3\) take \(B_D=0\) even for nonintegral hull expressions. This is precisely the [remaining-row bound](SECOND.md) for \(D=1,2\).

| \(D\) | orders | \(N\) | \(M\) | \(m\) | \(\lfloor10^9(B_D/N^2-H)\rfloor\) |
|---:|---|---:|---:|---:|---:|
|1| \(d=1\) |80|80|3|218500|
|2| \(d=2\) |157|157|12|119954|
|3| \(d=3\) |234|234|21|591|
|4| \(d=4\) |314|314|23|44389|
|5| \(d=5\) |390|390|29|114145|
|6| \(d\ge6\) |468|800|72|26276|

**Fixed \(d=D\le5\).** Since \(n\ge78d\) and \(3\mid n+d\), we have \(n\ge N\) (we allow a weaker \(N\) at 5). Hence \(Q_0\le Q,\ b_0\le b\). At step \(i\), suppose the preceding removals each cost \(c_v/n\) at least their tabulated \(a\), summing those tabulated values to \(S_i\). Then \(t=i/n\le i/N\). By (8)
\[
 0\le F^2\eta\le \sum_{v\in G}c_v/n^2\le
 \frac{d-S_i+(2d+3)/n}{n}
 \le\frac{d-S_i+(2d+3)/N}{N}=H.
\]
The comparison uses nonnegativity of the actual numerator. Thus (14)–(15) prove the next charge. At the end the remaining original cost is at least \(B_d(n,m)\). So \(NH\ge B_d(n,m)/n\ge B_d(N,m)/N\). The last inequality for \(d=1,2\) follows by writing the positive \(h_*=n/3-2d/3-1-m\) in (16), and for larger \(d\) both terms vanish. This contradicts (16).

**All \(d\ge6\).** Now \(n\ge78d\ge468\) implies \(Q_0\le1/78+1/468=Q\) and \(b_0\le1/78+2/(78\cdot468)+3/468^2=b\). Place each removal cost \(c_v/n\) on the interval \([t,t+1/n)\) starting at its actual deletion fraction \(t\), in order. Its area is \(c_v/n^2\). Inductively each block \([i/M,(i+1)/M)\) has height at least its \(a_i\). For a removal starting inside that block the preceding blocks have already been paid in full, giving \(F^2\eta\le H\) by (8). Since \(t\le(i+1)/M\), the test proves the claim for this removal. Any interval extending into the block from the left was already charged at least as much, since the table heights decrease. No monotonicity of the actual costs is assumed. This also handles a grid finer than \(1/n\). Finally the area exceeds \(b\) by (16), contradicting (8).

This proves \(k>79n/234\). Every geometric step here uses only elementary arguments including the linked hull, rounding and second-largest-distance proofs.
