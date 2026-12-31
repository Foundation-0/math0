# Exact bounds for distance-two qubit codes and binary codes of distance six

A distance-two qubit code of length $19,21,23,25$ has dimension at most $121735,490504,1973810,7934893$, respectively. These bounds apply to arbitrary subspaces, including impure and nonadditive codes. For binary classical codes, $A(17,6)\le340$ and $A(18,6)\le680$. The letter $D$ below is a norm constant.

## 1. Detection and shadow equations

Let $n$ be odd, $N=n-1$, $P$ an orthogonal projector of rank $K>0$, and $PFP=w_F P$ for every Pauli word $F$ of weight at most one. Put $h=2^{n-2}/K$, $W=4hP$, $\tau=2^{-n}\operatorname{Tr}$, and $\|A\|_2^2=\tau(A^\dagger A)$. The Pauli words here are tensor products of $I,X,Y,Z$ with no phase.

These words are an orthonormal basis for the normalized Hilbert–Schmidt product. Write $w_F=\tau(WF)$, $W_j=\sum_{|F|=j}w_F F$, and $a_j=\|W_j\|_2^2$, so $W_0=I$ and $a_0=1$. Tracing the detection equation gives this same $w_F$. The proof uses the range $1\le h\le6/5$, checked at each rank at which a certificate is evaluated.

The spin flip on $m$ qubits is $\widetilde A=Y^{\otimes m}\overline A\,Y^{\otimes m}$, with entrywise conjugation in the computational basis. It preserves products, adjoints and positivity, and acts on Hermitian Pauli words by $(-1)^{|F|}$. Let $V=\widetilde W$ and $S=\tau(WV)\ge0$, with positivity following by inserting a square root of either factor under the trace.

For fixed word weight $i$, conjugation by all words of weight $j$ has sum of signs

$$
M_{ji}^{(m)}=[z^j](1+3z)^{m-i}(1-z)^i .
$$

At a selected identity site all three conjugations have sign $+1$. At a selected nonidentity site their signs sum to $-1$. Thus $\sum_{|F|=j}\tau(WFWF)=\sum_i M_{ji}^{(n)}a_i$. For $j=0,1$, $PFP=w_F P$ makes the left side $4h a_j$.

In particular, using $M_{0i}=1$ and $M_{1i}=3n-4i$,

$$
\sum_i a_i=4h,\qquad \sum_i i a_i=3nh-h a_1,\qquad
S=\sum_i(-1)^i a_i .
\tag{1}
$$

The involution $(M^{(m)})^2=4^m I$ follows by applying the homogeneous substitution $(x,y)\mapsto(x+3y,x-y)$ twice to the enumerator. For any positive $Z$ on $m$ qubits the same conjugation count gives

$$
\sum_i(-1)^iM_{ji}^{(m)}\|Z_i\|_2^2
=\sum_{|F|=j}\tau_m(ZF\widetilde Z F)\ge0.
\tag{2}
$$

Each summand is a trace of a product of positive operators. Here $\tau_m=2^{-m}\operatorname{Tr}$ and the components and norms are taken on $m$ qubits.

## 2. The bound on Pauli weights

Fix a site and use local Pauli axes diagonalizing its detected one-qubit state. Such rotations preserve the Pauli weight spaces and their squared norms, as well as detection for all one-qubit operators. Let $r_*\in[0,1]$ be the Bloch length and set $\lambda_\pm=(1\pm r_*)/2$.

Write the code isometry as $U=|+\rangle U_++|-\rangle U_-$. Applying detection to the four matrix units gives $U_a^\dagger U_b=\delta_{ab}\lambda_a I_K$. When $\lambda_a>0$, $U_a/\sqrt{\lambda_a}$ is an isometry with range projector $\Pi_a$. For a zero $\lambda_a$ set $\Pi_a=0$. The two ranges are orthogonal.

Expand $W=I\otimes X_*+Z_{\rm site}\otimes Y_*+$ the two transverse terms. The first two coefficients are

$$
X_*=h[(1+r_*)\Pi_++(1-r_*)\Pi_-],\qquad
Y_*=h[(1+r_*)\Pi_+-(1-r_*)\Pi_-].
$$

In particular $X_* U_a=(1+a r_*)h U_a$ for $a=\pm1$. As an operator on all sites this says $X_*P=h(I+r_* Z_{\rm site})P$. Also

$$
Z_*=h(1-r_*^2)I-X_*+r_*Y_*
=h(1-r_*^2)(I-\Pi_+-\Pi_-)\succeq0.
$$

Each projector with nonzero $\lambda_a$ has normalized trace $K/2^N=1/(2h)$. Consequently $X_{*,0}=I$, $Y_{*,0}=r_* I$, and

$$
\sum_{i>0}\|X_{*,i}\|_2^2=h(1+r_*^2)-1,\quad
\sum_{i>0}\|Y_{*,i}\|_2^2=h+(h-1)r_*^2,\quad
\sum_{i>0}\|Z_{*,i}\|_2^2=(h-1)(1-r_*^2)^2.
\tag{3}
$$

The first two equalities follow by squaring $X_*,Y_*$ and subtracting their scalar terms. For the third, $X_*-r_*Y_*=h(1-r_*^2)(\Pi_++\Pi_-)$, so its total squared norm is $h(1-r_*^2)^2$. At $r_*=1$ this expression and the third equality both vanish.

Apply (2) to $Z_*$ at weight one. Write $\lambda_i=(-1)^i(3N-4i)$ and $f_i=\lambda_i+N$. Separating the scalar term $Z_{*,0}=(h-1)(1-r_*^2)I$ and using (3) gives

$$
0\le [\lambda_0(h-1)^2-N(h-1)](1-r_*^2)^2
       +\sum_{i=1}^N f_i\|X_{*,i}-r_*Y_{*,i}\|_2^2 .
\tag{4}
$$

For shell prices $\pi_i$, parameters $B,E>0$, and $E\ge f_i$ for even $i>0$, impose

$$
Q_i=
\begin{cases}
\begin{pmatrix}B&f_i\\f_i&\pi_i\end{pmatrix}, & i\text{ even},\\
\begin{pmatrix}\pi_i&f_i\\f_i&E-f_i\end{pmatrix}, & i\text{ odd}
\end{cases}
\succeq0 .
\tag{5}
$$

For an odd shell, apply the quadratic form to the word coefficients of $(X_{*,i},r_*Y_{*,i})$. This bounds the correction to $f_i\|X_{*,i}\|_2^2$ in (4) by $\pi_i\|X_{*,i}\|_2^2+E r_*^2\|Y_{*,i}\|_2^2$. For even $i>0$ apply it to $(r_*X_{*,i},Y_{*,i})$, giving the bound $\pi_i\|Y_{*,i}\|_2^2+B r_*^2\|X_{*,i}\|_2^2+E r_*^2\|Y_{*,i}\|_2^2$.

To restore $\lambda_i$ in the $X_*$ term, add $N\sum_{i>0}\|X_{*,i}\|_2^2$ to the scalar part of (4). With $q_*=r_*^2$, this scalar part becomes

$$
\lambda_0(h-1)^2+
  [N(3h-2)-2\lambda_0(h-1)^2]q_*
 + (h-1)[\lambda_0(h-1)-N]q_*^2.
$$

The last term is nonpositive since $h\le6/5$ and $\lambda_0=3N$. Dropping it and the nonpositive part of the linear term costs at most $N(3h-2)q_*$ beyond the constant. The $B,E$ costs multiplied by $q_*$ total at most $(B+E)(2h-1)q_*$ by (3).

Sum over the sites. The $q_*$ sum is $a_1$. The $X_{*,i}$ squared norms sum to $(n-i)a_i$, because a word of weight $i$ has $n-i$ identity sites. The $Y_{*,i}$ squared norms sum to at most $(i+1)a_{i+1}$, because they use just the longitudinal direction at the marked nonidentity site. The prices in (5) are nonnegative, so these counts give upper bounds on the sums of the costs.

Put $\beta=4-3N$, $g=2(N-1)$, $\alpha=-n\beta-g$ and

$$
\Phi_i=\alpha+\beta i-g(-1)^i-(n-i)\lambda_i ,
$$

with the last term set to zero at $i=n$. These coefficients vanish at $2,N,n$. For positive even $i$ they equal $4(i-2)(N-i)$, and for odd $i$ they equal $2(3N-2-2i)(n-i)$, by substitution. Using (1), the summed uncorrected shadow expression is

$$
n\lambda_0(h-1)^2+\sum_{i=1}^{N}(n-i)\lambda_i a_i
=b-gS-\beta h a_1-\sum_{i=1}^n\Phi_i a_i ,
$$

where

$$
b=4h\alpha+3nh\beta-\Phi_0+n\lambda_0((h-1)^2-1)
 =3Nnh^2-(3N^2+15N-4)h+8N .
$$

Thus the necessary inequality is $gS+\sum_{i>0}\psi_i a_i\le b$, with

$$
\begin{aligned}
\psi_1&=\Phi_1-\{N(3h-2)+N\pi_1+(B+E)(2h-1)-\beta h\},\\
\psi_i&=\Phi_i && (i>0\text{ even}),\\
\psi_i&=\Phi_i-(n-i)\pi_i-i\pi_{i-1} && (i\ge3\text{ odd}),
\end{aligned}
\tag{6}
$$

using $\pi_n=0$. We require nonnegative $\psi_i$. In particular $\psi_2=0$ and $\psi_4=8(N-4)$.

## 3. The operator equation and the moment estimates

Let $c=N-2$, $t=(N-1)h-N$, and $d_i=n-i-\mathbf1_{i\text{ even}}-h\mathbf1_{i=1}$. Let $R_e,R_o$ denote the sum of $d_iW_i$ over positive even $i\ne2$ and over odd $i$, respectively. The sum of the embedded $X_*$ operators is $\sum_i(n-i)W_i$, since a word is retained for each identity site. Its action on the code is $h(nI+W_1)P$ by Section 2.

Subtract $hW_1$, the even projection $(W+V)/2$, and the remaining constant $NI$. Since $WP=4hP$, this gives

$$
(cW_2+R_e+R_o)P=(tI-V/2)P .
\tag{7}
$$

Write $\omega(A)=\tau(WA)$. Pair (7) with $W$ under the normalized trace, or apply $\omega$ to both sides after removing the common right $P$. Orthogonality gives

$$
c a_2+\sum_{i>0,\ i\ne2}d_i a_i=t-S/2 .
\tag{8}
$$

Let $B_e=\sum_{i>0\ {\rm even},\,i\ne2}\psi_i a_i$ and $B_o=\sum_{i\ {\rm odd}}\psi_i a_i$. Require $b,t,c>0$, $0\le8d_i\le\psi_i$ off weights $0,2$, $2g\ge8$, $d_i^2\le\rho\psi_i$ on the even residual weights and $d_i^2\le\sigma\psi_i$ on the odd weights. From (6) and (8) it follows that

$$
B_e+B_o+gS\le b,\qquad
A=\frac{t-b/8}{c}\le a_2\le\frac{t-\psi_4 a_4/8}{c},\qquad
\|R_e\|_2^2\le\rho B_e,\quad\|R_o\|_2^2\le\sigma B_o .
\tag{9}
$$

The upper estimate uses $\psi_4=8d_4>0$. Take $0<u$ with $u^2\le A$ and set $x=\sqrt{a_2}$, $H=W_2/x$, and $y=\omega(H^2)$. Thus $\|H\|_2=1$, $x\ge u$, and $y\ge0$.

### Locality of the unit weight-two operator

For edge $ij$, let $C_{ij}$ be the real $3\times3$ matrix of Pauli coefficients of $H$ on its two sites, oriented so $C_{ji}=C_{ij}^{\mathsf T}$. Write $b_{ij}=\|C_{ij}\|_{\rm F}$, $m_{ij}=b_{ij}^2$, $d_i^*=\sum_{j\ne i}m_{ij}$, $s_2=\sum_i(d_i^*)^2$, and $z=\sum_{i<j}m_{ij}^2$. Then $\sum_{i<j}m_{ij}=1$, $s_2\ge4/n$ by Cauchy–Schwarz, and $s_2\ge2z$ by expansion.

For paths of length two, apply Cauchy–Schwarz at fixed endpoints:

$$
\sum_{i\ne j}\left(\sum_{k\ne i,j} b_{ik}b_{kj}\right)^2
 \le \sum_{i\ne j}(d_i^*-m_{ij})(d_j^*-m_{ij})
 =4-3s_2+2z .
\tag{10}
$$

The equality uses $\sum_i d_i^*=2$, $\sum_{i\ne j}d_i^*m_{ij}=s_2$ and $\sum_{i\ne j}m_{ij}^2=2z$.

In $\tau(H^3)$ only triangles and a single edge repeated three times contribute, since a site occupied once contributes a traceless factor. Let $s_{ij}$ be the largest singular value of $C_{ij}$, $e_{ij}^2=m_{ij}-s_{ij}^2$, and $\Delta=\sum_{i<j}e_{ij}^2$.

A triangle contracts its three matrices in a cycle, whose trace has absolute value at most $s_{ij}b_{jk}b_{ki}$ by the operator and Frobenius norm inequalities. There are six orders per triangle, accounted for by the directed endpoint sum $\sum_{i\ne j}s_{ij}\sum_{k\ne i,j}b_{ik}b_{kj}$. Applying (10) bounds the triangle contribution by $\sqrt{2(1-\Delta)(4-3s_2+2z)}$.

The local identity $\tau_1(\sigma_a\sigma_b\sigma_c)=\mathrm i\epsilon_{abc}$ for the three Pauli axes makes the repeated-edge term $-6\det C_{ij}$. The two smaller singular values have product at most $e_{ij}^2/2$. Since $2s_{ij} e_{ij}\le m_{ij}$, the absolute contribution is at most $(3/2)m_{ij} e_{ij}$. Summing and using Cauchy–Schwarz gives $(3/2)\sqrt{z\Delta}$.

Combining the two contributions by Cauchy–Schwarz with $(\sqrt{1-\Delta},\sqrt\Delta)$ yields

$$
|\tau(H^3)|^2\le 8-6s_2+\tfrac{25}{4}z\le C_3^2=8-\tfrac{23}{2n}.
\tag{11}
$$

For the second inequality, add the nonnegative expression $(23/8)(s_2-4/n)+(25/8)(s_2-2z)$ to the middle bound.

Only pairs of disjoint edges contribute to $(H^2)_4$. On any four sites there are three pairings with an order factor of two. The squared norm of the sum is at most three times the sum of the squared norms, so $\|(H^2)_4\|_2^2\le12\sum_{\{e,f\}\ {\rm disjoint}}m_e m_f$. This unordered sum is $(1-s_2+z)/2$, by expanding the square of total mass and subtracting all incident pairs. Therefore

$$
\|(H^2)_4\|_2^2\le6(1-s_2+z)\le C_4^2=6-12/n .
\tag{12}
$$

The last step adds $3(s_2-4/n)+3(s_2-2z)$ to the middle bound.

At weight two, the paths at endpoints $i,j$ have coefficient $2\sum_k C_{ik}C_{kj}$. The shared Pauli axes must agree to give an identity at the internal site, and the two edge orders give the factor of two. By (10) the path squared norm is at most $2(4-3s_2+2z)\le8(1-z)$.

The repeated-edge weight-two coefficient is $-2\operatorname{cof}C_{ij}$: the two factors of $\mathrm i\epsilon_{abc}$ give the sign and the alternating two-by-two minors give the cofactor. Its squared Frobenius norm divided by four is the sum of the pairwise products of the three squared singular values, bounded by $m_{ij}^2/3$ using the squared differences of those values.

The repeated-edge squared norm is therefore at most $4z/3$, and its cross term with the paths is at most $2\sqrt{(1-z)(32z/3)}\le(1-z)+32z/3$. The constant coefficient of $H^2$ is $1$. Odd components vanish because spin flip fixes $H$ and its square. With (12) and $s_2\ge2z$ this proves

$$
\|H^2\|_2^2\le1+8(1-z)+4z/3+(1-z)+32z/3+6(1-z)
=16-3z\le 16.
\tag{13}
$$

Thus $D=4$ is valid in $\|H^2\|_2\le D$, as is $D=5$ for the earlier certificates. For the unnormalized $W_2$, the bound on $\|W_2^2\|_2^2$ is $D^2 a_2^2$.

### Pairing and eliminating the moments

As $H^2$ has weights $0,2,4$, one has $y=1+x\tau(H^3)+\tau(W_4H^2)$. By (9), (11), (12) and Cauchy–Schwarz, with $B_4=\psi_4 a_4$,

$$
y\ge 1-\sqrt{C_3^2(t-B_4/8)/c}-\sqrt{C_4^2 B_4/\psi_4}.
$$

For $v,w>0$ use the square $(\sqrt z-v)^2/(2v)\ge0$ and its counterpart with $w$. The resulting affine bound is

$$
y\ge I-s B_4\ge I-s B_e,\quad
I=1-\frac{C_3^2t/c+v^2}{2v}-\frac w2,\quad
s=\frac{C_4^2}{2w\psi_4}-\frac{C_3^2}{16cv}.
\tag{14}
$$

Require $s\ge0$ and $c(I-sb)>t$. Since $B_e\le b$, this gives $cy>t$.

Let $J=(WH+HW)/2$, with even and odd Pauli projections $J_e,J_o$. The projections of $J_e$ onto $I,H$ are $xI,yH$, since $\tau(J)=x$ and $\tau(JH)=y$. Put $U_e=\|J_e-xI-yH\|_2^2$, $U_o=\|J_o\|_2^2$. For Hermitian $F$, the symmetrization $(FH+HF)/2$ has norm at most $\|FH\|_2$ by the triangle inequality and invariance under adjoint. With $W^2=4hW$,

$$
U_e+U_o\le4hy-x^2-y^2 .
\tag{15}
$$

The spin flip preserves products and fixes $H$, so $J_e$ is the symmetrization with $(W+V)/2$ in place of $W$. Its squared norm is bounded by $\tau((W+V)^2H^2)/4$. Since $W^2=4hW$, $V^2=4hV$, and $\tau(VH^2)=\tau(WH^2)$, the two square terms give $2hy$. Cyclicity gives $\|WV\|_2^2=\tau(W^2 V^2)=16h^2 S$. By (13) the two cross terms total at most $2hD\sqrt S$.

Subtracting the orthogonal $I,H$ terms gives

$$
U_e\le2hy+2hD\sqrt S-x^2-y^2 .
\tag{16}
$$

Now take the real part of $\omega(H(cW_2+R_e+R_o))$ using (7) and $PW=W$. The residual terms pair $R_e$ with $J_e-xI-yH$ and $R_o$ with $J_o$ by orthogonality. Weighted Cauchy–Schwarz for the positive functional $\omega$ gives $|\omega(HV)|/2\le\sqrt{hyS}$, since $\omega(V^2)=4hS$. This yields

$$
x(cy-t)\le\sqrt{\rho B_e U_e}+\sqrt{\sigma B_o U_o}+\sqrt{hyS}.
\tag{17}
$$

For $p\ge r>0$ and $\ell>0$, apply Young's inequality with weights $p,r,\ell g$ to twice the right side. Bound $pU_e+rU_o=r(U_e+U_o)+(p-r)U_e$ by (15) and (16). The result is

$$
2x(cy-t)\le
 2(p+r)hy-p(x^2+y^2)+2(p-r)hD\sqrt S
 +\rho B_e/p+\sigma B_o/r+\ell gS+hy/(\ell g).
\tag{18}
$$

Replace $x$ on the left by $u$, using $cy>t$, and $x^2$ on the right by $A$. The tangent $y^2\ge2Ly-L^2$ then leaves coefficient $M=2cu+2pL-2(p+r)h-h/(\ell g)$ on $y$ after moving terms. Require $M>0$ and substitute (14). This gives

$$
MI-2tu+p(A-L^2)\le(\rho/p+Ms)B_e+(\sigma/r)B_o
       +\ell gS+2(p-r)hD\sqrt S .
$$

For $\mu\ge\max(\rho/p+Ms,\sigma/r)$ and $\mu>\ell$, complete the square in $\sqrt S$:

$$
2(p-r)hD\sqrt S\le(\mu-\ell)gS+
 \frac{D^2((p-r)h)^2}{(\mu-\ell)g}.
$$

Using (9) on the total budget now proves the necessary inequality

$$
G=MI-2tu+p(A-L^2)-\mu b-
 \frac{D^2((p-r)h)^2}{(\mu-\ell)g}\le0.
\tag{19}
$$

The certificate contradiction is $G>0$.

## 4. Exact quantum exclusions

In each original certificate the first $N$ Gram matrices are (5). The remaining seven are the three Young squares for (18), the two radical tangents in (14), $p(y-L)^2$, and the square in $\sqrt S$. The verifiers reconstruct and check these matrices at the original rank and at the certified refined rank.

The refined calculation uses $D=4$, $u=\lfloor10^{12}\sqrt A\rfloor/10^{12}$, $\sigma=\max(\sigma_{\rm orig},d_1^2/\psi_1)$, and $\mu=\max(\rho/p+Ms,\sigma/r)$. The independent tangent $L$ is read from the refinement. All sign and rate conditions, including those at the other weights, are checked anew.

| $n$ | Excluded rank | Ceiling | $\lfloor10^9G\rfloor$ at excluded rank | Same tangent at ceiling |
|---:|---:|---:|---:|---:|
| 19 | 121736 | 121735 | 10468718 | -17959373 |
| 21 | 490505 | 490504 | 1849697 | -6990064 |
| 23 | 1973811 | 1973810 | 611144 | -2095868 |
| 25 | 7934894 | 7934893 | 42876 | -774492 |

At length 25 the fixed original tangent $115453/200000$ gives floor $714923$ at rank $7934895$ and $-102429$ at rank $7934894$. Choosing $L=29/50$ gives $u=105304574739/10^{12}$, $\sigma=2/9$ and $\mu=500000/172467$ at rank $7934894$, with all 31 Gram matrices positive semidefinite and

$$
G=\frac{13354913380953092023467813806769964610484775475984051}
{311470917225958092380070027373458202845000000000000000000}>0 .
$$

At each endpoint the verifiers require the tangent conditions to hold and check the exact sign $G\le0$ before taking the floor. A failed tangent condition leaves the gap unavailable. The negative floors concern the specified multiplier choices. Optimizing the method over other choices remains open here.

For a subspace with projector $Q\le P$, $QP=PQ=Q$, so $QFQ=Q(PFP)Q=w_FQ$. Every code of greater dimension therefore contains a code of the excluded rank. The proof uses the dimension $K$ directly and applies to every integer $K$ at or above that rank.

The projector identities also have finite regression tests. The primary uses rational triangular similarities and the oracle uses indexed rational Givens rotations.

## 5. Binary orbit normalization and the classical duals

Let $\mathcal C\subseteq\{0,1\}^n$ have $m>0$ words and minimum distance at least six. A triple with first word $x$ has distances $i=d(x,y)$, $j=d(x,z)$ and $r=d(y,z)=i+j-2t$, where $t$ is the size of the overlap of the supports of $y-x$ and $z-x$. The number of pairs of those supports at fixed $x$ is

$$
\gamma_{i,j}^{t}=\binom ni\binom it\binom{n-i}{j-t}.
$$

Here and below a binomial coefficient with an out-of-range lower index is zero.

Let $x_{i,j}^{t}$ be the number of ordered triples of that type in $\mathcal C^3$ divided by $m\gamma_{i,j}^{t}$, for nonzero $\gamma_{i,j}^{t}$. Coordinate permutations and translations give a single orbit for each type.

Permuting the three words preserves counts and the normalization, because $\gamma_{i,j}^{t}$ is the multinomial coefficient on cell sizes $t,i-t,j-t,n-i-j+t$ and these cell sizes are permuted. Thus the stored orbit key is the sorted distance triple, with a trailing zero for the binary coordinate type.

The pair variable $x_i=x_{0,i}^{0}$ equals the ordered distance-$i$ pair count divided by $m\binom ni$. Repeated triples reduce to these pair variables. The constraints include $x_0=1$, nonnegative variables and zeros for every triple containing a distance $1,\ldots,5$. The objective is $\sum_i\binom ni x_i=m$.

For a word set $D$, denote its indicator column by $v_D$, and let $\mathcal H$ be the group of translations and coordinate permutations of the cube. Define

$$
P_{\mathcal C}=\frac1{m n!}\sum_{g:\ 0\in g\mathcal C}v_{g\mathcal C}v_{g\mathcal C}^{\mathsf T},
\qquad
N_{\mathcal C}=\frac1{m n!}\sum_{g:\ 0\notin g\mathcal C}v_{g\mathcal C}v_{g\mathcal C}^{\mathsf T}.
$$

Both matrices are positive semidefinite. At indices $u,v$ of weights $i,j$ and overlap $t$, the first entry is $x_{i,j}^t$. Given an ordered triple of the specified type, $n!/\gamma_{i,j}^t$ group elements map it to $0,u,v$. For the sum over all $g$, an ordered pair at distance $r$ maps to $u,v$ under $n!/\binom nr$ elements. Thus the complementary entry is $x_r-x_{i,j}^t$.

For the signed blocks, fix $k$ disjoint coordinate pairs. Take the alternating difference of the two one-bit choices in each pair, and on the $n-2k$ free coordinates sum over all subsets of size $i-k$. The resulting vectors $f_i$ are indexed by $k\le i\le n-k$. The entries of each block are the compressions of $P_{\mathcal C},N_{\mathcal C}$ to these vectors, divided by $2^k$.

This division removes the factor of two per paired coordinate in the bilinear sum.

In one coordinate pair the two choices agree in two cases, each of positive sign and overlap one, and disagree in two cases, each of negative sign and overlap zero. After the division the factor is $z-1$. The free coordinates give $1+X+Y+XYz$ per coordinate. Hence the coefficient of the entry of type $i,j,t$ in the compressed matrices is

$$
\beta_{ij}^t=[X^{i-k}Y^{j-k}z^t](z-1)^k(1+X+Y+XYz)^{n-2k}.
\tag{20}
$$

This defines the normalization of the two blocks named $P.0.k,N.0.k$. Their positivity follows directly from the compression. These are the binary signed-pair blocks used in [Schrijver's Terwilliger program](https://homepages.cwi.nl/~lex/files/codes.pdf).

For binary Krawtchouk coefficients $K_i(k)=[z^i](1+z)^{n-k}(1-z)^k$, put $L_k=\sum_i K_i(k)x_i$. For each $k$-subset $s$ the character sum $\sum_{x\in\mathcal C}(-1)^{s\cdot x}$ is an integer. The sum of its squares over the $k$-subsets equals $m\binom nk L_k$: pairs at distance $i$ contribute $K_k(i)$, and $\binom ni K_k(i)=\binom nk K_i(k)$ by counting the common overlap. Hence $L_k\ge0$.

For odd $m$, each square is at least one, giving $mL_k\ge1$. The cuts $O.k$ use this at $m=341$.

The singleton and triple cuts use the following upper cap. On coordinate groups of lengths $s_j$ that fix $r_j$ ones per word, a code of size $M$ has coordinate counts whose group totals are $Mr_j$. The ordered pair distance in group $j$ is $\sum_\ell 2c_\ell(M-c_\ell)$. For its upper bound take the counts as equal as possible.

Moving one unit from a larger count to a smaller one increases this concave sum whenever they differ by at least two.

Writing $Mr_j=s_j q_j+b_j$ with $0\le b_j<s_j$, the upper sum is

$$
2\sum_j\big((s_j-b_j)q_j(M-q_j)+b_j(q_j+1)(M-q_j-1)\big).
$$

Only $M$ with this sum at least $6M(M-1)$ are feasible. Begin with the population cap $\prod_j\binom{s_j}{r_j}$. One can also bound the cap using the real-valued equal-count estimate, by Cauchy–Schwarz. Fiber recursion tightens it: summing the sizes of the coordinate-one fibers in group $j$ gives $Mr_j$. Every such fiber has cap for $(s_j-1,r_j-1)$ with the other groups fixed.

The zero fibers similarly give $M(s_j-r_j)$ and use $(s_j-1,r_j)$. Drop trivial empty groups, skip zero multiplicities, and round down. The cap is finite and the recursion decreases length.

A singleton cut $S.i$ uses the cap on length $n$ with weight $i$, applied to neighbors at that distance of each codeword. Thus $\binom ni x_i\le\mathrm{cap}$. A triple cut with anchored distance $i$ uses a fixed pair at distance $i$, then its third words of type $j,t$ have groups $(i,t),(n-i,j-t)$. Summing over the ordered pairs gives $\binom it\binom{n-i}{j-t}x_{i,j}^t\le \mathrm{cap}\,x_i$.

At base level the population cap alone is used for triples. The integer triple rows divide both coefficients by their greatest common divisor.

The dual uses nonnegative weights on the spectral rows and cuts, plus trace pairings with positive semidefinite block multipliers. For denominator $\mathrm{den}>0$, call the resulting undivided orbit coefficients $F_o$. The contracted form is nonnegative, including $F_0$ on $x_0=1$.

The slack at a free orbit is $-F_o/(\mathrm{den}\,b_o)-\mathbf1_{o\ {\rm pair}}$, where $b_o=\binom ni$ for a pair at distance $i$ and $1$ elsewhere. Nonnegative slacks imply $m\le 1+F_0/\mathrm{den}$.

The spectral LP data certify the optimum with $x_i\ge0$, $x_0=1$, $x_1=\cdots=x_5=0$ and $L_k\ge0$. Its feasible primal and dual objectives agree exactly.

| Certificate | Blocks | Orbit slacks | Spectral LP optimum | Contracted dual |
|---|---:|---:|---:|---:|
| $n=17$, odd | 18 | 101 | $32768/77$ | $1135625667094032221994708/3333333330793616206433$ |
| $n=18$, base | 20 | 127 | $2048/3$ | $2048/3$ |

The length-17 contracted value is below $341$ by $1040998706590904398945/3333333330793616206433$. This excludes a code of size $341$, and taking subcodes excludes larger sizes. Splitting a length-18 code by the first coordinate and deleting that coordinate in each fiber leaves two length-17 codes of the same minimum distance. Each has size at most $340$, proving $A(18,6)\le680$.

The direct length-18 dual gives $A(18,6)\le682$.

## 6. Verification and scope

The primary uses explicit binomial Krawtchouk sums, full orbit rows, and exact elimination for PSD. The oracle uses the generating-function recurrence, direct coefficient elimination of the projector inequalities, a determinant test for quantum Gram blocks, and Newton identities for the characteristic coefficients of classical matrices.

It builds the signed-pair polynomial by coordinate expansion and contracts the resulting coefficients on an independently enumerated orbit inventory. Each verifier binds the classical filename to its theorem, level, block list and witness policy.

The mutation suite changes certificate data. Its 60 registered changes comprise 37 mathematical inputs, 16 recorded consistency values and seven theorem bindings. Each route rejects every change. Six additional malformed-certificate probes per route cover witness, block, cut and filename binding. Five injected exception types per route exercise the crash classifier.

These tests measure rejection of the listed changes. The operator arguments above supply the proof of necessity, and the executables check the finite certificate conditions.

## 7. Prior work

| Length | Constructed dimension | Xiang's general cubic ceiling | Earlier bundle ceiling | Bound here |
|---:|---:|---:|---:|---:|
| 19 | 106762 | 121815 | 121737 | 121735 |
| 21 | 431911 | 490771 | 490511 | 490504 |
| 23 | 1744436 | 1974718 | 1973833 | 1973810 |
| 25 | 7036531 | 7938031 | 7934974 | 7934893 |

Xiang's general cubic and its interpolation coefficients are given in [aiXiv:2612.03867v2](https://aixiv.online/abs/2612.03867). Compared with that cubic, the bounds here lower the ceilings at lengths 21, 23 and 25 by $267,908,3138$.

At length 19, a stronger public preprint bound of $120669$ is stated by [Zirun Nie, version 2.0](https://raw.githubusercontent.com/GhoulRabbit/odd-distance-two-variance/d1613a8854/README.md). Priority comparisons are provisional.

The construction of [Smolin, Smith and Wehner](https://arxiv.org/abs/quant-ph/0701065), also given by [Rigby, Olivier and Jarvis, equation (40)](https://arxiv.org/pdf/1907.04537), gives $106762,431910,1744436,7036530$.

At lengths 21 and 25, [Yu, Chen and Oh, Figure 1(c) and equation (6)](https://arxiv.org/pdf/0709.1780) add one dimension by their graphical construction for lengths congruent to one modulo four. All four intervals remain open. [Grassl's tables](https://www.codetables.de/main.html) list stabilizer code parameters.

[Brouwer's table](https://aeb.win.tue.nl/codes/binary-1.html) gives $512\le A(18,6)\le673$, with the upper value from [four-point semidefinite programming](https://arxiv.org/abs/1005.4959). The classical length-17 result reproduces the published [odd-cardinality reduction to 340](https://aeb.win.tue.nl/codes/lpdetail.html).

At quantum distance four the [general Singleton bound](https://arxiv.org/pdf/2010.07902) already gives $K\le 2^{n-6}$.
