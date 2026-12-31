# Dimension bounds for single-qubit error detection

**Research report and certificate guide · 30 December 2026**

## Verdict

The certificates prove general-code integer upper bounds at all nine odd lengths from 9 through 25 for distance two. After an external prior-art audit they lower the strongest located general bound only at **lengths 21, 23 and 25**; at lengths 9 to 19 earlier public claims are equal (length 9) or stronger (lengths 11 to 19). In particular, **no rank-109 projector on nine qubits detects every single-qubit error**.

The new interval is $100\le K_{\max}(9,2)_2\le108$. Purity is unnecessary. At length 25 the reduction is 3,057 dimensions.

The tally is **3 N2 candidates (lengths 21, 23, 25), 0 N1, 11 N0**, counting distinct parameter rows. An external audit located two earlier public, unrefereed general-code claims: 108 at length 9 (Physics Commons issue 4203, 20 December 2026) and 108, 444, 1815, 7379, 29879, 120669 at lengths 9 to 19 (Z. Nie, version 2.0, 27 December 2026).

The rows at lengths 9 to 19 are therefore N0; the certificates remain valid independent proofs of weaker or equal bounds. No finite bound at lengths 21 to 25 was located in either source. N2 here means a strict improvement over the strongest located bound for the same scope. Priority remains provisional. The general upper bounds use two ingredients.

First, a one-site complement with the two conditional eigenvalues removed controls impurity without assuming that the one-site states are maximally mixed. Second, a low-weight projector identity forces a large second moment unless the remaining Pauli weights consume more than their shadow inequality permits. The resulting dual uses small Gram matrices. It does not require a full Terwilliger decomposition.

The arithmetic is reproducible offline. The mathematical reduction below is part of the proof and is subject to human review. The checker certifies the finite rational inequalities and tests the underlying identities. The operator proof has not been formalized in a proof assistant. The [literature ledger](PRIOR_ART.md) distinguishes preprints, numerical evidence and older tables.

## Theorems

Here $K$ is Hilbert-space dimension. Each general-code row concerns **all subspaces**, including impure and nonadditive ones, with distance at least $d$. $K_0$ is the excluded rank. Every higher rank contains a rank-$K_0$ subspace satisfying the same detection equations. Thus $U=K_0-1$ is the exact integer consequence of a fixed-rank contradiction. No continuous optimum is claimed.

For AME rows $L=U=0$ denotes nonexistence of the specified state, and the last column before the tag gives the attainable uniformity. Each JSON `gap` is an exact positive rational $G$ witnessing $0\le -G$. Full fractions are in [verification.txt](verification.txt).

| Certificate | $n$ | $q$ | $d$ | Scope | $K_0$ | $L$ | Strongest prior $U$ | $U$ here | Delta vs prior or maximum uniformity | Tag |
|---|---:|---:|---:|---|---:|---:|---:|---:|---:|---|
| [detect09](certificates/detect09.json) | 9 | 2 | 2 | general | 109 | 100 | 108† | 108 | 0 | N0 |
| [detect11](certificates/detect11.json) | 11 | 2 | 2 | general | 450 | 416 | 444‡ | 449 | -5 | N0 |
| [detect13](certificates/detect13.json) | 13 | 2 | 2 | general | 1,836 | 1,587 | 1,815‡ | 1,835 | -20 | N0 |
| [detect15](certificates/detect15.json) | 15 | 2 | 2 | general | 7,454 | 6,476 | 7,379‡ | 7,453 | -74 | N0 |
| [detect17](certificates/detect17.json) | 17 | 2 | 2 | general | 30,160 | 26,334 | 29,879‡ | 30,159 | -280 | N0 |
| [detect19](certificates/detect19.json) | 19 | 2 | 2 | general | 121,738 | 106,762 | 120,669‡ | 121,737 | -1,068 | N0 |
| [detect21](certificates/detect21.json) | 21 | 2 | 2 | general | 490,512 | 431,911 | 490,771 | **490,511** | 260 | N2 (provisional) |
| [detect23](certificates/detect23.json) | 23 | 2 | 2 | general | 1,973,834 | 1,744,436 | 1,974,718 | **1,973,833** | 885 | N2 (provisional) |
| [detect25](certificates/detect25.json) | 25 | 2 | 2 | general | 7,934,975 | 7,036,531 | 7,938,031 | **7,934,974** | 3,057 | N2 (provisional) |
| [code05](certificates/code05.json) | 5 | 2 | 2 | general | 7 | 6 | 6 | 6 | 0 | N0 |
| [code10](certificates/code10.json) | 10 | 2 | 3 | general | 25 | 24 | 24 | 24 | 0 | N0 |
| [ame04](certificates/ame04.json) | 4 | 2 | 3 | AME | 1 | 0 | 0 | 0 | $k=1$ | N0 |
| [ame08](certificates/ame08.json) | 8 | 3 | 5 | AME | 1 | 0 | 0 | 0 | $k=3$ | N0 |
| [ame12](certificates/ame12.json) | 12 | 4 | 7 | AME | 1 | 0 | 0 | 0 | $k=5$ | N0 |

† [Physics Commons issue 4203](https://github.com/OpenRSI-Foundation/physics-commons/issues/4203), 20 December 2026, claims general $K_{\max}(9,2)_2\le108$, impure and nonadditive codes included, by a signed partial-trace complement. Unrefereed.

‡ [Z. Nie, Dimension bounds for odd-length binary quantum codes of distance two, v2.0](https://github.com/GhoulRabbit/odd-distance-two-variance/tree/v2.0), 27 December 2026, claims general bounds 108, 444, 1815, 7379, 29879 and 120669 at $n=9$ through $19$, allowing arbitrary one-qubit marginals and nonadditive codes, with no finite bound stated at $n\ge21$. Unrefereed.

[Physics Commons issue 12435](https://github.com/OpenRSI-Foundation/physics-commons/issues/12435), 29 December 2026, bounds pure or low-bias nine-qubit codes at $K\le107$ and states that the unrestricted bound remains 108, so it does not alter the general scope.

At lengths 21, 23 and 25 the strongest located prior general bounds come from [Xiang, Theorem 2 and Table 2](https://aixiv.online/pdf/2612.03867): 490,771, 1,974,718 and 7,938,031. That paper's stronger **pure-only** bounds at 9 and 11 are 108 and 446. The present result matches the former for general codes and leaves the latter intact.

The lower bounds use [Rigby, Olivier and Jarvis](https://arxiv.org/abs/1907.04537), [Smolin, Smith and Wehner](https://arxiv.org/abs/quant-ph/0701065) and [Yu, Chen and Oh](https://arxiv.org/abs/0709.1780). The controls reproduce [Rains](https://arxiv.org/abs/quant-ph/9704043), Yu, Chen and Oh, and [Huber et al.](https://arxiv.org/abs/1708.06298).

The attainable uniformities follow from GHZ and the additive constructions linked in the ledger. There is no claim of a new stabilizer bound.

All nine general bounds (108, 449, 1835, 7453, 30159, 121737, 490511, 1973833, 7934974) and the five controls (code05 $\le6$, code10 $\le24$, AME(4,2), AME(8,3), AME(12,4)) are proven here through the biased-complement positive operator $R=(1-r^2)I-T+rV=(1-r^2)(I-Q_+-Q_-)\succeq0$ together with the low-weight projector moment reduction of Sections 2 and 3.

The witnesses are 14 exact-rational certificates with 212 PSD blocks, an independent zero-shared-code recheck at 14/14, 62 boundary tests with no uncontrolled rejection, and 2,640 explicit $n=3,5$ matrix checks with 0 failures. The N2 tags at $n=21,23,25$ are provisional: Nie's method might extend to larger $n$, though no such bound is stated.

## 1. Normalization and the five controls

Write $\tau=2^{-n}\operatorname{Tr}$ for normalized trace, $P$ for an orthogonal rank-$K$ projector and $W=2^nP/K$. For each phase-free Hermitian Pauli word $F$ set $w_F=\tau(WF)$, $W_i=\sum_{|F|=i}w_F F$ and $a_i=\tau(W_i^2)$. Thus $W=\sum_iW_i$, $a_0=1$, $a_i\ge0$. These equations do not impose integrality on the $a_i$.

For local dimension $q$ the unscaled MacWilliams matrix is

$$
$$
$$

$$
$$

 M_{ji}=[z^j]\,(1+(q^2-1)z)^{n-i}(1-z)^i.

$$

$$
$$

Indeed conjugation by a complete local Weyl basis sums to the depolarizing map, so the nonidentity conjugations sum to $q^2-1$ on the identity and $-1$ on any traceless basis word. Multiplication over sites proves the formula. Substituting twice in the corresponding homogeneous polynomial gives $M^2=q^{2n}I$.

For the qubit controls define

$$

$$
$$
$$

 B_j=\sum_{|E|=j}\operatorname{Tr}(PEPE).

$$
$$

Pauli orthogonality gives $B_j=K^2 2^{-n}\sum_i M_{ji}a_i$. Detection $PEP=w_EP$ gives $B_j=K a_j$ for $j<d$. Hence $D_{ji}=K M_{ji}-2^n\delta_{ji}$ has $D_ja=0$ in this range.

The spin flip $\widetilde X=Y^{\otimes n}X^T Y^{\otimes n}$ preserves positivity and multiplies a weight-$i$ word by $(-1)^i$. Therefore $S_{ji}=(-1)^iM_{ji}$ satisfies $S_ja\ge0$ by summing the nonnegative overlaps $\operatorname{Tr}(P E\widetilde P E)$, with a common positive normalization. This also holds for any positive operator using its squared Pauli coefficients.
$$

$$

The checker uses

$$

$$
$$
$$

 v=\eta S_{d-2}-\sum_{j<d}\nu_j D_j.

$$
$$
$$

For code05 the coefficients $(\nu_0,\nu_1,\eta)=(3,1,14)/16$. For code10 they are $(9,1,1,50)/384$. In both cases $v_0=-1$ and the diagonal Gram $\operatorname{diag}(-v_1,\ldots,-v_n)$ is positive semidefinite. Adding its nonnegative contraction with the shell masses to $va\ge0$ gives $0\le-1$.

For a pure state, distance $k+1$ means every nonidentity Pauli expectation of weight at most $k$ vanishes, equivalently every reduction on at most $k$ sites is maximally mixed. The scalar compression condition alone would be vacuous for rank one. For AME the Schmidt decomposition gives $\operatorname{Tr}\rho_T^2=q^{-\min(|T|,n-|T|)}$. On two copies let $F_i$ swap site $i$.

$$
$$

$$

The product of $(I-F_i)$ is positive because its local blocks on distinct unordered basis pairs are $\left(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\right)$ and equal-label blocks vanish. Expansion and the swap trick give

$$
$$

$$

$$
$$
 0\le \sum_{w=0}^n (-1)^w {n\choose w}q^{-\min(w,n-w)}.
$$

The values are $-1/2,-32/81,-81/1024$ respectively.

For a specified subset of $j$ minus signs with plus signs elsewhere, the coefficient is $[z^w]\,(1-z)^j(1+z)^{n-j}$. These are the generalized shadows used in [comparisons.txt](comparisons.txt).

## 2. A shadow inequality that retains the one-site biases

Let $n=N+1$ be odd, $N\ge8$, $d=2$, $h=2^{n-2}/K$. In the certificates $1\le h\le6/5$. Write $s=a_1$ and $e=\tau(W\widetilde W)$. The first two MacWilliams equations and the spin shadow give

$$
$$
$$

$$
$$

 \sum a_i=4h,\qquad \sum i a_i=3nh-hs,\qquad
 e=\sum(-1)^i a_i\ge0. \tag{1}

$$

$$
$$

Choose the axes at each site so its one-body expectation vector is $(0,0,r_j)$ with $0\le r_j\le1$.

Local unitaries preserve each shell norm and the detection equations. In these axes $s=\sum_j r_j^2$ and $W_1=\sum_j r_j Z_j$.

### Eliminating the bias before taking a shadow

At site $j$ write a code isometry as $|0\rangle U_++|1\rangle U_-$. Detection of the matrix units gives $U_\pm^\dagger U_\pm=(1\pm r_j)I_K/2$ and $U_+^\dagger U_-=0$. Their ranges have orthogonal projections $Q_+,Q_-$, using zero for a vanishing branch. Suppress $j$ and write $r=r_j$.
$$

$$
$$

$$
$$

Then

$$

$$
$$
$$

 T=2\operatorname{Tr}_jP=(1+r)Q_++(1-r)Q_-,\quad
 V=2\operatorname{Tr}_j(Z_jP)=(1+r)Q_+-(1-r)Q_- .

$$
$$

Unlike the shifted complement $(1+r)I-T$ in Xiang, Lemma 1, we use

$$

$$
$$
$$

 R=(1-r^2)I-T+rV=(1-r^2)(I-Q_+-Q_-)\succeq0. \tag{2}

$$
$$
$$

This also works at $r=1$. It trades a linear penalty in $r$ for correlations between adjacent weights. For words $F$ off site $j$ write $t_F=w_F$ and $u_F=w_{Z_jF}$.

The coefficients of $hT,hV$ are respectively $t_F,u_F$. With the normalized trace on $N$ sites, orthogonality of the two ranges gives

$$
$$

$$

$$
$$
 \sum_F t_F^2=\sum_F u_F^2=h(1+r^2),\qquad
 \sum_F t_F u_F=2hr,\qquad (t_I,u_I)=(1,r). \tag{3}
$$

For instance $2^{-N}h^2 K[(1+r)^2+(1-r)^2]=h(1+r^2)$. No division by a branch probability is needed.

Let $\lambda_i=(-1)^i(3N-4i)$ and $f_i=\lambda_i+N$. The weight-one shadow on $hR$ reads

$$
$$
$$

$$
$$

 0\le3N(h-1)^2(1-r^2)^2+
 \sum_{F\ne I}\lambda_{|F|}(t_F-r u_F)^2.

$$

$$
$$

Bound the constant by $3N(h-1)^2$. For the other terms retain $\lambda_i t_F^2$ and write the correction using $f_i$ and $-N$. By (3) the $-N$ contribution is exactly

$$

$$
$$
$$

 N(3h-2)r^2-N(h-1)r^4\le N(3h-2)r^2.

$$
$$

The remaining correction per word is $f_i(-2rt_Fu_F+r^2u_F^2)$.

### The rational shell blocks

Define $\alpha=3N^2-3N-2$, $\beta=4-3N$, $\gamma=2(N-1)$ and

$$

$$
$$
$$

 \Phi_i=\alpha+\beta i-\gamma(-1)^i-(n-i)\lambda_i ,

$$
$$
$$

where the last term vanishes at $n$. These are the interpolating coefficients from Xiang, equation (10). The verifier solves for them from the zeros $2,N,n$. For even $i\ge2$, $\Phi_i=4(i-2)(N-i)$, and for odd $i\ge3$, $\Phi_i=4(3N/2-1-i)(n-i)$. In particular $\Phi_4=8(N-4)$.

$$
$$

$$

Set $C=6N$ and $B=7N$. We use different Gram matrices on even and odd weights so that the unscaled square terms always belong to odd shells. This leaves the even coefficients available for (6). Write

$$
$$

$$

$$
$$
 P_i=\begin{cases}
 f_i^2/(C-f_i)& i\ \text{odd},\\
 f_i^2/B&i\ \text{even}
 \end{cases}
 \qquad(1\le i\le N).
$$

In particular $P_N=0$.

For odd $i$, the Gram block
$\left(\begin{smallmatrix}P_i& f_i\\ f_i&C-f_i\end{smallmatrix}\right)$
applied to $(t_F,r u_F)$ bounds the correction above by $P_i t_F^2+C r^2 u_F^2$. For even $i>0$, the block
$\left(\begin{smallmatrix}B&f_i\\f_i&P_i\end{smallmatrix}\right)$
on $(r t_F,u_F)$ and $C\ge f_i$ bound the correction above by $B r^2t_F^2+P_i u_F^2+C r^2u_F^2$.

Both blocks have determinant zero and nonnegative diagonals. Signs of the off-diagonal entries follow from subtracting the correction. The verifier checks the proposed prices `price1` through `priceN` by rebuilding these blocks and doing rational elimination.

By (3), the nonidentity sums of either type of square are at most $2h-1$. Thus the bias-scaled costs over all sites sum to at most $(B+C)(2h-1)s$. For odd $i$, $\sum_j\sum_{|F|=i} t_F^2=(n-i)a_i$. For even $i>0$, $\sum_j\sum_{|F|=i}u_F^2\le(i+1)a_{i+1}$ since a word of weight $i+1$ has at most $i+1$ choices of the marked $Z$. These last two sums are **both** charged against the corresponding odd shell.

Before corrections, the summed shadow upper bound has base term

$$
$$
$$

$$
$$

 n\lambda_0(h-1)^2+\sum_{i=1}^{N}(n-i)\lambda_i a_i
 = b-\gamma e-\beta h s-\sum_{i=1}^n\Phi_i a_i ,

$$

$$
$$

where (1) gives

$$

$$
$$
$$

 b=4h\alpha+3nh\beta-\Phi_0+n\lambda_0((h-1)^2-1)
   =3Nn h^2-(3N^2+15N-4)h+8N.

$$
$$

Subtracting the costs gives the necessary inequality

$$

$$
$$
$$

 \boxed{\gamma e+\sum_{i=1}^n\psi_i a_i\le b},\qquad
 \begin{aligned}
 \psi_1&=\Phi_1+\beta h-N(3h-2)-NP_1-(B+C)(2h-1),\\
 \psi_i&=\Phi_i && (i>0\ \text{even}),\\
 \psi_i&=\Phi_i-(n-i)P_i-iP_{i-1} && (i\ge3\ \text{odd}),
 \end{aligned} \tag{4}

$$
$$
$$

using $P_n=0$. The checker adds all costs back to each residual independently and requires the original $\Phi_i$.

A uniform sign check follows. For odd $i<n$, $|f_i|\le2N$ gives $P_i\le N$. Since $\Phi_1=6N^2-8N$, $h\le6/5$ gives $\psi_1\ge5N^2-157N/5+24/5>0$. For odd $i\ge3$ let $k=n-i$. Then $\Phi_i=2(N-4+2k)k$, $f_{i-1}=4k$ and $iP_{i-1}\le16k^2/7$ for $i<n$. At $i=n$ the cost is zero. Hence $\psi_i\ge(N-8)k+12k^2/7\ge0$. Thus (4) extends the earlier pure-code quadratic $b\ge0$ to all codes in this density range.

For $n=11,K=450$ it gives $0\le-848/3375$. The other eight exclusions require more information.

$$
$$

$$

**General corollary.** At every odd $n\ge9$ the real upper bound $K\le2^{n-2}/h_*$ holds, where $h_*$ is the first root of $b(h)$ above one. Indeed $b(1)=-4(N-1)$ and $b(6/5)=2(9N^2-71N+60)/25>0$. The subspace argument suffices for the nine finite exclusions. For the general corollary, $h\ge1$ follows also from (1), since $nh+hs=\sum(n-i)a_i\ge n+Ns$ contradicts $h<1$.

Larger $h$ beyond $6/5$ already gives a smaller dimension.

## 3. Recovering a second moment from the projector

Let $H=W_2$, $a=a_2$, $c=N-2$, $t=(N-1)h-N$, and $\omega(X)=\tau(WX)$. Define

$$
$$

$$

$$
$$
 c_i=n-i-\mathbf1_{i\ {\rm even}}-h\mathbf1_{i=1}\quad (i>0),
 \qquad Y_*=\sum_{i>0}c_i W_i=cH+R_e+R_o .
$$

Here $R_e$ and $R_o$ collect the remaining even and odd terms. The embedded $T_j$ satisfies $T_j P=(I+r_j Z_j)P$ by the isometry above. Since $h\sum_jT_j=\sum_i(n-i)W_i$ and $W_{\rm ev}=(W+\widetilde W)/2$, subtraction of $hW_1$ and $W_{\rm ev}$ gives

$$
$$
$$

$$
$$

 Y_*P=(tI-\widetilde W/2)P,\qquad
 c a+\sum_{i\ne2,\ i>0}c_i a_i=t-e/2. \tag{5}

$$

$$
$$

The scalar equation uses $\omega(W_i)=a_i$.

Write $x=\sum_{i>0,\ i\ {\rm even},\ i\ne2}\psi_i a_i$ and $y=\sum_{i\ {\rm odd}}\psi_i a_i$. The checker tests $8c_i\le\psi_i$, $c_i\ge0$ away from weight two, $2\gamma\ge8$, and $c_i^2\le \rho\psi_i$ or $\sigma\psi_i$ according to parity. Thus

$$

$$
$$
$$

 x+y+\gamma e\le b,\quad
 A=(t-b/8)/c\le a\le (t-\psi_4a_4/8)/c,\quad
 \tau(R_e^2)\le\rho x,\quad\tau(R_o^2)\le\sigma y. \tag{6}

$$
$$

The upper estimate uses $\psi_4=8c_4$.

We require a rational $u>0$ with $u^2\le A$. In particular $a>0$.

### A two-body estimate

Use the Hilbert-Schmidt norm normalized by $\tau$. We need

$$

$$
$$
$$

 |\tau(H^3)|\le C_3 a^{3/2},\quad
 \|(H^2)_4\|_2\le C_4 a,\quad \|H^2\|_2\le D a,\quad
 C_3^2=8-\frac{23}{2n},\quad C_4^2=6(1-2/n),\quad D=5 . \tag{7}

$$
$$
$$

Scale temporarily to $a=1$. A weight-two operator is a sum over edges $ij$ of real $3\times3$ coefficient matrices $B_{ij}$ in the three Pauli axes, using $B_{ji}=B_{ij}^T$. Write $b_{ij}=\|B_{ij}\|_{\rm F}$, $s_{ij}=\|B_{ij}\|_{\rm op}$ and $d_{ij}^2=b_{ij}^2-s_{ij}^2$. Put $b_{ii}=0$,

$$
$$

$$

$$
$$
 z=\sum_{i<j} b_{ij}^4,\quad m_i=\sum_j b_{ij}^2,\quad S=\sum_i m_i^2,\quad \Delta=\sum_{i<j}d_{ij}^2.
$$

We have $\sum_{i<j}b_{ij}^2=1$, $S\ge4/n$ by Cauchy-Schwarz and $S\ge2z$ by expansion.

Only triangles and three repeated copies of the same edge can contribute to $\tau(H^3)$, since a site occurring once has zero trace. In an ordered triangle the contribution contracts three coefficient matrices around the cycle, bounded by $s_{ij} b_{ik} b_{kj}$ by the operator and Frobenius norm inequalities. There are six orders per triangle.

Furthermore,

$$
$$
$$

$$
$$

 \sum_{i\ne j}\left(\sum_{k\ne i,j} b_{ik}b_{kj}\right)^2
 \le\sum_{i\ne j}(m_i-b_{ij}^2)(m_j-b_{ij}^2)=4-3S+2z.

$$

$$
$$

Thus the triangle contribution has magnitude at most $\sqrt{2(1-\Delta)(4-3S+2z)}$. For a repeated edge the local triple trace is $\mathrm i\epsilon_{\alpha\beta\gamma}$, giving $-6\det B_{ij}$. The two smaller singular values have product at most $d_{ij}^2/2$.

Consequently $6|\det B_{ij}|\le3s_{ij}d_{ij}^2\le(3/2)b_{ij}^2 d_{ij}$. Their sum is bounded by $(3/2)\sqrt{z\Delta}$. One more Cauchy-Schwarz inequality bounds the squared cubic by $2(4-3S+2z)+9z/4$. With $S\ge\max(4/n,2z)$ the maximum of this piecewise affine upper bound is at $z=2/n$. This proves the first estimate.
$$

$$

Only disjoint edges contribute at weight four in $H^2$. On four sites there are three pairings, each with a factor two from order. Bounding the squared norm of the sum by three times the sum of squared norms gives at most 12 times the sum of $b_{ij}^2b_{kl}^2$ over unordered disjoint pairs. The latter sum is $(1-S+z)/2$, giving $C_4^2$ by the same maximization.
$$

$$
$$

At weight two, paths through one common vertex have coefficient $2\sum_k B_{ik}B_{kj}$ for endpoints $i,j$. Their total squared norm is at most $2(4-3S+2z)\le8$. Repeated edges give $-2\operatorname{cof}B_{ij}$ by the local Pauli multiplication rule. The squared Frobenius norm of a cofactor matrix is the sum of the three pairwise products of squared singular values, at most $b_{ij}^4/3$.
$$

$$

Thus the norm at weight two is at most $\sqrt8+2/\sqrt3<4$. Odd components vanish under spin flip. Including the identity coefficient gives $\|H^2\|_2^2\le1+16+C_4^2<25$. Rescaling proves (7).

### Dual elimination of the unknown moments

Set $L=\omega(H^2)/a$ and $x_4=\psi_4 a_4$. Orthogonality and (7) give

$$

$$
$$
$$

 L=1+(\tau(H^3)+\tau(W_4H^2))/a
 \ge1-\sqrt{C_3^2(t-x_4/8)/c}-\sqrt{C_4^2 x_4/\psi_4}.

$$
$$

For rational $v,w>0$ use $\sqrt z\le(z+v^2)/(2v)$ and its analogue with $w$.

Consequently

$$

$$
$$
$$

 L\ge I_0-I_1 x_4\ge I_0-I_1 x,\qquad
 I_0=1-\frac{C_3^2t/c+v^2}{2v}-\frac w2,\qquad
 I_1=\frac{C_4^2}{2w\psi_4}-\frac{C_3^2}{16cv}. \tag{8}

$$
$$
$$

The last step requires $I_1\ge0$. The checker also requires $c(I_0-I_1 b)>t>0$.

Let $J=(WH+HW)/2$ and write $J_e,J_o$ for its even and odd parts. Its orthogonal components along the identity and $H$ are $aI$ and $LH$. Define

$$
$$

$$

$$
$$
 X=\|J_e-aI-LH\|_2^2/a,\qquad Y=\|J_o\|_2^2/a .
$$

For Hermitian $B,H$, the norm of $(BH+HB)/2$ is at most $\|BH\|_2$. Using $W^2=4hW$, this gives

$$
$$
$$

$$
$$

 X+Y\le4hL-A-L^2,\qquad
 X\le2hL+2hD\sqrt e-A-L^2 . \tag{9}

$$

$$
$$

For the second estimate use $B=W_{\rm ev}$.

The two square terms in $\tau(B^2 H^2)$ give $2haL$ because $H^2$ is even. The cross terms are bounded using $\|W\widetilde W\|_2^2=16h^2 e$ and (7). Orthogonal subtraction accounts for $a+L^2\ge A+L^2$ after division by $a$.

$$

$$
$$
Take the real part of $\omega(HY_*)$ using (5). The residual terms pair $R_e,R_o$ with the indicated projections of $J$. The mixed term is bounded by
$|\omega(H\widetilde W)|/2\le\sqrt{haLe}$ by weighted Cauchy-Schwarz. Dividing by $\sqrt a$ and using $cL-t>0$ gives

$$

$$
$$
$$

 (cL-t)u\le\sqrt{\rho x X}+\sqrt{\sigma y Y}+\sqrt{heL}. \tag{10}

$$
$$

This estimate is the point where the low-weight part of the operator equation adds information beyond (4).

Choose $p\ge r>0$ and $\ell>0$. Twice the right side is bounded by
$pX+rY+\rho x/p+\sigma y/r+\ell\gamma e+hL/(\ell\gamma)$.
Use (9) on $r(X+Y)+(p-r)X$, move the terms in $L$ to the left and use $L^2\ge2L_0 L-L_0^2$. Define

$$

$$
$$
$$

 M=2cu+2pL_0-2(p+r)h-h/(\ell\gamma)>0.

$$
$$
$$

By (8),

$$
$$

$$

$$
$$
 M I_0-2tu+p(A-L_0^2)
 \le (\rho/p+M I_1)x+(\sigma/r)y+\ell\gamma e+2(p-r)hD\sqrt e .
$$

Take $\mu\ge\max(\rho/p+MI_1,\sigma/r)$ with $\mu>\ell$. Completing a square in $\sqrt e$ and using (6) yields the final contradiction

$$
$$
$$

$$
$$

 0\ge G:=M I_0-2tu+p(A-L_0^2)-\mu b
     -\frac{((p-r)hD)^2}{(\mu-\ell)\gamma}>0 . \tag{11}

$$

$$
$$

All radicals have disappeared. The three Young blocks use $\left(\begin{smallmatrix}z&-1\\-1&1/z\end{smallmatrix}\right)$ at $z=p,r,\ell\gamma$. The two radical tangents, the square $p(L-L_0)^2$ and the last completion give four further rank-one Gram blocks. In the files, `root,cubic,quartic` mean $u,v,w$, `even,odd` mean $\rho,\sigma$, and `lambda,tangent,budget` mean $\ell,L_0,\mu$.

The first $N$ blocks correspond to (4). Entries are reduced numerator-denominator pairs.

## 4. Construction checks and comparison method

The independent [comparison script](audit_comparisons.py) uses graph states. Label a graph-basis word by $Z^w|G\rangle$. The graph stabilizers imply that at site $i$ the three errors shift $w$ by the singleton, its adjacency row or their XOR. Products add shifts. If no nonidentity error of weight below $d$ takes a selected label to any selected label, every such compression vanishes.

This proves purity and the dimension is the number of distinct labels. The script tests all 15, 435, 27 and 33 errors for the four explicit witnesses at lengths 5, 10, 9 and 11. Their sources and encoding conventions are in the ledger.

For $n=2m+1$ take a center adjacent to every leaf. Among words without the center take all even leaf weights below $m$ and odd weights above $m$. Their size is $(2^{2m}-\binom{2m}{m})/2$ by complement pairing and parity. The allowed weights exclude neighbors and their complements. This handles every shift without a center bit.

For even $m$, group the leaves into disjoint four-vertex paths as in Yu, Chen and Oh, Fig. 1(c). Add the word containing the center and the two inner vertices of every path. Center-changing shifts take its leaf part to weight $m$ or $m-1$, both forbidden. Thus the improvement by one applies at lengths 13, 17, 21 and 25 here. No optimality is claimed for these lower bounds.

For the upper comparison, [audit_comparisons.py](audit_comparisons.py) clears the denominators of the prior cubic, finds the last allowed integer by bisection, and checks endpoint signs, concavity and the derivative. It uses no numerical root estimates. The prior proof of necessity is cited in the ledger. None of this comparative information is used to accept an upper-bound certificate.


## 5. Search, exclusions and limitations

* The literature review displaced several initially attractive targets. In particular the numerical SDP exclusions in arXiv:2408.10323 have exact successors in [arXiv:2603.19901](https://arxiv.org/abs/2603.19901). The 2026 general AME$(15,3)$ exclusion also has an [exact three-copy proof](https://arxiv.org/abs/2612.37243). No N1 is claimed.
$$

$$

* Search was CPU-only. HiGHS via SciPy located LP supports. For (11), exploratory numerical minimization with Nelder-Mead and SLSQP selected Young weights and tangent locations. `generate_quantum_codes.py` contains the resulting integer seeds, scaled by a million. It builds the radicals' tangent scales with integer square roots and recomputes $\mu$ as the larger of the two required rational lower bounds.

The generator reuses the checker's algebra. The checker reads only the proposed witnesses and does not import the generator. No solver, primal feasibility estimate or stored transformation matrix enters the proof.

* A proof review found that a first version deducted a shell coefficient to bound a cross term but also retained it for the moment bound. The earlier witnesses were discarded. The parity-dependent blocks in (4) charge both costs to odd shells. The revised checker verifies exact coefficient balance before using any residual. Reoptimization with those residuals improved the ranks at 17 to 25.

All included logs were regenerated after the correction.

* At length 25 a numerical threshold search was sensitive to initialization. A separate near-boundary scan reached rank 7,934,975. Its exact positive margin exceeds $6/10000$. In the ten-qubit control the first transcription used the wrong shadow row and failed the exact PSD check. The recovered support uses $S_1$, as verified directly.

No floating-point claim of strict exclusion that failed rational replay is counted. No further solver-only improvement was established.

* The final nine lines of [comparisons.txt](comparisons.txt) rerun the seed rule one rank below each exclusion. At 9 the lower bound $A$ becomes nonpositive. At 11 the shell bound has the wrong sign, and at 13 to 25 the recalculated dual margins are negative. In particular, the nine-qubit question remains open for dimensions 101 to 108.

These failed tests do not establish feasibility of the relaxation or existence of a code.
$$

$$
$$

* The main search did not close the seven-qubit dimension-25 case, the nine-qubit distance-three gap or the AME$(8,4)$ and AME$(11,3)$ cases. The nonbinary work here is a two-copy shadow scan and two exact impossibility controls. The state-polynomial argument is specific to qubits. The literature search is targeted, with no guarantee of global priority.

## 6. Verification record

[verify_quantum_codes.py](verify_quantum_codes.py) binds the expected theorem headers and rebuilds the Krawtchouk rows, site shadows, interpolation coefficients, matrix entries, moment constants and final contradictions. Exact symmetric elimination permits a zero pivot only when the remaining pivot row vanishes.

The parser checks canonical reduced rationals, strict JSON integer types, exact key sets, unique keys, ordered block indices, target binding, $U$ and $G$. A positive semidefinite block must also match its derivation.

The AST audit found **zero floating literals, zero true divisions and zero assertions**.

Self-tests cover the MacWilliams involution at the portfolio parameters, direct character sums through four sites, local Pauli multiplication and reversal, every ordered pair of two-body Pauli words on four sites, direct swap subset sums through five sites, the split-site identities at sample rational biases and singular PSD cases. These finite tests complement the proofs above.

[crosscheck_balance.py](crosscheck_balance.py) independently accumulates the Pauli shell costs, eliminates the two free weights in (4), and, for the moment rows, adds the nonnegative inequalities in formal coordinates $1,L,L^2,X,Y,x,y,e,\sqrt e$. It requires exact cancellation of all nonconstant terms and an exact constant $-G$. It shares no verifier or generator functions.

The [balance log](balance.txt) records the results. This is a second arithmetic check, with the same operator lemmas as its premises.

[mutate_quantum_codes.py](mutate_quantum_codes.py) explicitly rejects **3,645 of 3,645 mutations** across all 14 certificates, with **zero survivors**.

Tests include negative substitutions for all 261 dual fields, malformed rationals, duplicate and unknown keys at multiple levels, every header parameter, bound tightening, boolean indices, asymmetric and indefinite blocks, zero pivots with coupling and unrelated positive definite substitutions on all 212 blocks.

Only the checker's explicit rejection exception counts as a kill. The rate refers to this specified suite.
$$

$$

[independent_quantum_codes_recheck.py](independent_quantum_codes_recheck.py) re-derives every certificate with zero shared code: its own MacWilliams rows, its own dual solve and a second route to each gap. It reports 14/14 PASS with all 212 blocks matching ([independent recheck log](independent_recheck.txt)).

[check_boundaries.py](check_boundaries.py) runs 62 adversarial inputs. Every malformed certificate is rejected through the checker's own exception, with 0 uncontrolled crashes ([boundary log](boundary_audit.txt)).

[stress_operator_proof.py](stress_operator_proof.py) evaluates every operator step on explicit $2^n\times2^n$ matrices at $n=3$ and $n=5$: 2,640 checks, 0 failures, including a negative control that is correctly rejected. A full run takes about 10 minutes; `--quick` gives a fast sanity pass.

[parity.txt](parity.txt) records exit status, stderr length and stdout SHA-256 per run. The three modes `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error` gave identical output within each of the six audited scripts and empty stderr. The [verifier log](verification.txt), [mutation log](mutation_audit.txt), [comparison log](comparisons.txt) and all certificates are covered by [SHA256SUMS](SHA256SUMS).

The replay also regenerates each certificate in a temporary directory and compares the bytes.

Run from this directory with Python 3.10 or later. The recorded interpreter was CPython 3.14.8. The parity log includes the interpreter version, so checking the original manifest before generating new logs is advisable.

```bash
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS
python3 -I -B verify_quantum_codes.py
python3 -I -B mutate_quantum_codes.py
python3 -I -B audit_comparisons.py
python3 -I -B crosscheck_balance.py
python3 -I -B independent_quantum_codes_recheck.py
python3 -I -B check_boundaries.py
python3 -I -B reproduce.py
python3 -I -B stress_operator_proof.py --quick
```

