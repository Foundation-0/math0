# Finite Weil positivity, rational Li sums and Jensen obstructions

## Scope and results

The symbol $\rho$ needs a coordinate. The raw polynomial zero $T=1/\alpha$ gives a **false** positivity statement, even for an elliptic curve. Theorem 1 gives that counterexample and proves an equivalence for an explicit rational coordinate adapted to the Frobenius involution. It detects *every* departure from the circle. Its first negative index depends on the whole spectrum.

An example below changes that index from 7 to 10 by adding a pair on the circle.

Theorem 2 gives a finite multiplier criterion, a strict separation at degree four and the exact closed radius $1/16$ in the full five-dimensional coefficient box. Theorem 3 separates two finite Euler constructions from the completed zeta function by reflection and sign tests.

All polynomial coefficients are in increasing order unless a characteristic polynomial is displayed. Multiplicity always counts. The executable [finite certificates](verify_weil_li_polya.py) use integer and rational arithmetic. The arguments for arbitrary degree, all indices, and the analytic comparison are proofs below, independent of any cutoff in those certificates.

## 1. A rational finite Li criterion

### 1.1 Coordinates and the statement

Let $q>1$ be an integer, $m=2g>0$, and suppose

$$
 P(T)=\sum_{j=0}^m c_jT^j=\prod_{j=1}^m(1-\alpha_jT)
 \in\mathbb Q[T],\qquad c_0=1,\qquad
 P(T)=q^gT^{2g}P(1/(qT)).
$$

Thus $c_{m-j}=q^{g-j}c_j$ for $0\le j\le g$. The roots $\alpha$ of $X^mP(1/X)$ are nonzero and stable under conjugation and $\alpha\mapsto q/\alpha$. They group into $g$ pairs of product $q$. In fact the nonfixed orbits pair up and the multiplicity of $-\sqrt q$ is even by the positive product $q^g$. Even total degree then gives the same parity at $+\sqrt q$.

The **finite** coordinate includes the value at infinity.

$$
 z_j=\alpha_j^2/q,\qquad
 \rho_j=(1-z_j)^{-1}\in\mathbb P^1,\qquad
 1/\infty=0.
$$

The map $\alpha\mapsto q/\alpha$ takes $z$ to $z^{-1}$ and $\rho$ to $1-\rho$, fixing infinity. For finite $\rho$, $|z|=1$ is equivalent to $\Re\rho=1/2$ by $|\rho-1|=|\rho|$. Squaring avoids adjoining $\sqrt q$ and identifies opposite points. It preserves the circle test exactly. No logarithms, choices of branches or infinite families of zeros enter this definition.

Write $S_k=\sum_j\alpha_j^k$, $S_0=m$. Define

$$
 \lambda_n=\sum_j\left[1-(1-1/\rho_j)^n\right]=m-q^{-n}S_{2n},\qquad
 W_N=\left[q^{\min(i,j)} S_{|i-j|}\right]_{0\le i,j\le N}.
$$

**Theorem 1.** The following assertions are equivalent.

1. Every $|\alpha_j|=\sqrt q$.
2. Every $\lambda_n\ge0$ for $n\ge1$.
3. Every $W_N$ is positive semidefinite (PSD).
4. $W_{m-1}$ is PSD.
5. Both $g$ by $g$ Hankel matrices in §1.3 are PSD.

All the entries and sums are rational. On the circle $0\le\lambda_n\le2m$, with equality at zero exactly when every $z_j^n=1$. For integral $P$, each positive value is at least $q^{-n}$. The first negative index and the first negative minors off the circle are computable by terminating rational algorithms in §1.4.

**Why specify the coordinate?** If $\rho_j$ denotes the zero $1/\alpha_j$ of $P$, the expression instead gives

$$
 \lambda_n^{\rm raw}=\sum_{k=1}^n(-1)^{k+1}\binom nk S_k .
$$

In §1.5 the elliptic example has $\lambda_1^{\rm raw}=-3$. Even the alternative $\rho_j=\alpha_j$ gives $-3/5$ there at $n=1$. If $T=q^{-s}$, each nonzero $T$ has infinitely many lifts differing by $2\pi i/\log q$. A list of $m$ such $s$-values is not canonically determined. The $\lambda_n$ above belong to the specified rational transform of $P$. No claim about classical Li coefficients follows.

### 1.2 Newton recurrences and the Hermitian form

Comparing coefficients of $-TP'(T)=P(T)\sum_{k\ge1}S_kT^k$ gives

$$
 S_k=-\sum_{j=1}^{\min(m,k-1)}c_jS_{k-j}
      -\begin{cases}k c_k& k\le m,\\0& k>m.\end{cases}
$$

This proves rationality, and integrality of the traces for integral $P$. On the circle the real sum $\lambda_n$ is $\tfrac12\sum_j|1-z_j^n|^2$. This gives the bounds including the stated denominator bound. For an elliptic factor $1-aT+qT^2$ the circle condition is precisely $a^2\le4q$, including the repeated endpoint. In this case $S_0=2$, $S_1=a$, $S_k=aS_{k-1}-qS_{k-2}$ for $k\ge2$.

Put $\beta=\alpha/\sqrt q$ and $B_{ij}=\sum_\beta\beta^{j-i}$. Inversion symmetry makes this real symmetric Toeplitz. With $D_{ii}=q^{i/2}$, $W_N=DBD$. In particular, $\lambda_n$ is half the $B$-form on $e_0-e_{2n}$ at size $2n+1$. For $f(X)=\sum_{j=0}^N v_jX^j$ the exact involution form is

$$
 v^*W_Nv=\sum_\alpha \overline{f(q/\bar\alpha)}\, f(\alpha).
$$

Expanding gives the displayed entries, using $\sum\alpha^{-k}=q^{-k}S_k$. On the circle this is a sum of squared absolute values. Its rank is $\min(N+1,h)$ for $h$ distinct nodes, by the Vandermonde determinant.

Off the circle, $u\mapsto q/\bar u$ exchanges a pair of distinct nodes of equal multiplicity $b$. Prescribe $1,-1$ there and zero at all other distinct nodes. Interpolation gives a polynomial of degree at most $h-1$ and form value $-2b$. At $N\ge h-1$ the evaluation map is onto. Each such two-point orbit gives the block $\left(\begin{smallmatrix}0&b\\b&0\end{smallmatrix}\right)$ with one negative direction.

Fixed nodes contribute positive entries, and the kernel adds zeros. This proves (1) $\Leftrightarrow$ (3) $\Leftrightarrow$ (4), including multiplicities.

**Exact PSD and size bounds.** A real symmetric matrix $M$ is PSD precisely when all its principal minors are nonnegative. Necessity follows by restriction. For sufficiency expand

$$
 \det(tI+M)=\sum_{j=0}^d e_j(M)t^{d-j},\qquad
 e_j(M)=\sum_{|I|=j}\det M[I,I],\quad e_0=1 .
$$

Nonnegative coefficients exclude a positive root, hence a negative eigenvalue. For nonzero PSD $M$ of rank $r$ the product of its positive eigenvalues is $e_r$. Each is at most $\operatorname{tr} M$, so

$$
 v^*Mv\ \ge\ \frac{e_r(M)}{(\operatorname{tr}M)^{r-1}}
 \|\operatorname{proj}_{(\ker M)^\perp}v\|_2^2 .
$$

This computable rational constant also works for singular forms. For integral $W_N$ one may replace $e_r$ by 1 and use $\operatorname{tr}W_N=m\sum_{j=0}^N q^j$. On a nontrivial kernel the best uniform lower bound on unit vectors is zero.

### 1.3 Hankel formulation

For one value $x=\alpha+q/\alpha$ per reciprocal pair let $u_k=\sum_{\rm pairs}x^k$. The binomial theorem and inversion symmetry give

$$
 u_k=\tfrac12\sum_{j=0}^k\binom kj q^{\min(j,k-j)} S_{|2j-k|}.
$$

Take $0\le i,j<g$ and form

$$
 H_{ij}=u_{i+j},\qquad L_{ij}=4q u_{i+j}-u_{i+j+2}.
$$

On real coefficient vectors their quadratic forms are sums of $p(x)^2$ and $(4q-x^2)p(x)^2$. A nonreal node and its conjugate admit values $i,-i$ with zero elsewhere by interpolation at distinct nodes. Uniqueness makes the interpolant real and its degree is $<g$. Then $H$ has a negative direction. Once all nodes are real, interpolation at any one node shows that $L$ is PSD precisely when every $x^2\le4q$.

The factors $X^2-xX+q$ now give (1) $\Leftrightarrow$ (5). The second matrix matters already for a split real pair with $x^2>4q$.

### 1.4 First obstruction, including its order

Suppose a node is off the circle. By symmetry $R=\max_j|z_j|>1$. Choose $K\ge1$ with $R^K>2m$. Divide the unit $m$-cube into $6^m$ half-open cubes of width $1/6$. The $6^m+1$ vectors of fractional parts

$$
 \left(\ell K\arg(z_j)/(2\pi)\right)_{j=1}^m\bmod1,
 \qquad 0\le\ell\le6^m
$$

give two in the same cube. The positive difference of their indices times $K$ gives $K\le n\le K6^m$ with every $\cos(n\arg z_j)>1/2$. Hence $\sum_j z_j^n$ is real and exceeds $R^n/2>m$. This proves (2) $\Rightarrow$ (1) and termination. No angle or approximation to $R$ is required to run the algorithm.

* First test $W_{m-1}$. On success report no failure. Otherwise stream Newton traces until the first $S_{2n}>m q^n$. Its index $n^*$ is exact, including when an earlier value equals the threshold.
* The earliest indefinite truncation is obtained by enumerating the negative principal minors of $W_{m-1}$ and minimizing $(\max I,|I|,I)$ in lexicographic order on increasing tuples.

This gives the smallest order in the first bad truncation. If “minimal” means most negative in that truncation, minimize the actual determinant there as well. For arbitrary fixed $N$ the same finite comparison works in $W_N$.
* Across **all** truncations the smallest possible order is two. All diagonals are positive and at lag $k=2n^*$ one has

  $$
    \Delta_k=\det W[\{0,k\},\{0,k\}]=m^2q^k-S_k^2<0.
  $$

  Scan $1\le k\le2n^*$ for the first $\Delta_k<0$. Translating both indices by $j$ multiplies this determinant by $q^{2j}$, so no earlier pair can fail. There is no finite most negative value over unbounded $N$ for this congruence normalization.

For $r=e^\delta>1$ a split real pair $\pm\sqrt q\,r,\ \pm\sqrt q/r$ with common sign and no other nodes gives $n^*=1$, $\lambda_1=-(r-r^{-1})^2$, $\Delta_1=-q(r-r^{-1})^2$. A nonreal split preserving both symmetries requires the quartet

$$
 \sqrt q\,r^{\pm1}e^{\pm i\theta}
$$

with independent signs. Put $c=\cos\theta$, $C_0=1$, $C_1=c$, $C_{k+1}=2cC_k-C_{k-1}$. For this quartet alone the **exact threshold** is

$$
 n^*(\delta,\theta)=\min\{n\ge1:(r^{2n}+r^{-2n})C_{2n}>2\}.
$$

Indeed $C_k=\cos(k\theta)$ and $q^{-k/2}S_k=2(r^k+r^{-k})C_k$. For rational $r,c$ one can stop by $6K$ with $K$ the first integer $\ge1$ satisfying $r^{2K}>4$, using the same pigeonhole proof on just the phase $2\theta$. For the general rational $P$ the Newton algorithm works even without rational parameters. Arbitrary real parameters require exact comparisons to evaluate the minimum.

Remaining roots contribute additively to $\lambda_n$, so there is no universal two-parameter answer for an embedded split.

**Sharp rational examples.** Set $q=4$ and use

$$
 P_r(T)=\prod_{u\in\{r,r^{-1}\}} (1-4ucT+4u^2T^2)
$$

where the two factors are counted even at $r=1$. A mask means multiplication by $1+4T^2$, adding $\pm 2i$. These are formal reciprocal perturbations, with no asserted realization by curves. At $r=1$ every test passes. In the table $N$ is the first failing truncation. Its only negative principal minor uses the full index set $0,\ldots,N$.

| $r$ | $c$ | Mask | $N$ | $\det W_N$ | First bad lag | $n^*$ |
|---|---|---|---|---|---|---|
| $11/10$ | $3/5$ | no | 2 | $-351100689408/5719140625$ | 7 | 7 |
| $101/100$ | $3/5$ | no | 2 | $-16881600660838848/25405371337890625$ | 17 | 17 |
| $11/10$ | $3/5$ | yes | 4 | $-243927884650424123794633261056/19155446635260009765625$ | 10 | 10 |
| $6/5$ | $4/5$ | no | 2 | $-244346432/3515625$ | 4 | 5 |

A compact rational certificate for the last two columns uses $b_k=2(r^k+r^{-k})C_k$ with $2(-1)^{k/2}$ added at even $k$ in the masked row. For tabulated lag $l$ and index $n$, the exact negative values are $4^l(b_0^2-b_l^2)$ and $b_0-b_{2n}$. Start at $C_0,C_1$ and iterate the cosine recurrence through $2n$. The tests give $|b_j|\le b_0$ for $1\le j<l$ and $b_{2j}\le b_0$ for $1\le j<n$.

At $l$ and $n$ respectively these inequalities reverse strictly. The function `check_splits` evaluates these comparisons, prints the reduced fractions and independently checks the traces against Newton's recurrence. For the minors substitute $W_{ij}=2^{i+j}b_{|i-j|}$ and enumerate all nonempty subsets. For the positive real split at $11/10$, $\Delta_1=-441/3025$ and $\lambda_1=-441/12100$.

On that real pair replacing $1-(1-1/\rho)^n$ by $1-(1-\rho)^n$ would give $\sum\rho=1$ at $n=1$, even though the required sum $\sum1/\rho$ is negative.

**No fixed Li prefix suffices even at degree four.** Keep $c=3/5$. The phase $w=e^{i\theta}$ cannot be a root of unity. Otherwise $w+w^{-1}=6/5$ would satisfy a monic integer polynomial, since $w^j+w^{-j}$ is given by $p_0=2,p_1=X,p_{j+1}=Xp_j-p_{j-1}$ evaluated there and $p_j-2$ is monic for $j\ge1$. A rational root of a monic integer polynomial is integral by clearing denominators.

Thus at $r=1$ every Li sum of the quartet is strictly positive and every two-point determinant at positive lag is strictly positive. By continuity any prescribed finite list remains positive for rational $r>1$ close enough to 1. Both eventual failures still follow from §1.4.

### 1.5 Two actual curves and their numerators

Work over $\mathbb F_5$. Take the smooth projective models of

$$
 E:\ y^2=x^3+x+1,\qquad C:\ y^2=x^5+x^3+x+1 .
$$

A direct derivation avoids assuming a reciprocal completion from the first one or two counts. Let $f$ denote the monic right-hand side of degree $d=2g+1$. Both are squarefree. At a common zero of $f$ and $f'$ the cubic would have $x^2=3$ and $4x+1=0$, and the quintic would have $x^2=3$ and $3x+1=0$. Neither linear solution squares to 3. Thus the affine chart is smooth.

The chart $u=1/x$, $v=yu^{g+1}$ has $v^2=u(1+\cdots)$ and gives a single smooth rational point over infinity. The two charts give a finite double cover of the projective line and hence a projective curve.

For clarity, $dx/y$ is a local generator of regular differentials on the affine chart, since at a branch point $dx/y=2\,dy/f'(x)$. Its regular multiples there have coefficients $A(x)+yB(x)$ with $A,B$ polynomials. At infinity $v$ is a parameter, so $x,y,dx$ have orders $-2,-(2g+1),-3$. The two summands have different parity of orders, hence regularity requires $B=0$ and $\deg A\le g-1$.

The dimension of regular differentials is $g$, giving genera one and two. The rational point at infinity marks the elliptic curve.

Write $\chi_k$ for the quadratic character on $\mathbb F_{5^k}$, with $\chi_k(0)=0$. The number of points is $N_k=1+5^k+\sum_x\chi_k(f(x))$. Define the zeta numerator by

$$
 P(T)=(1-T)(1-5T)\exp\left(\sum_{k\ge1}N_k T^k/k\right).
$$

For a monic irreducible $\pi$ of degree $e$ and root $a$, let $\eta(\pi)=\chi_e(f(a))$ and extend multiplicatively to all monic polynomials. Each Frobenius orbit of length $e$ contributes $e\eta(\pi)^{k/e}$ to the character sum when $e\mid k$, and contributes nothing otherwise. Indeed over an extension of degree $l$ a quadratic character restricts to the $l$-th power, by raising to $(5^{el}-1)/2$.

Taking formal logarithms and then expanding the geometric series gives

$$
 P(T)=\prod_\pi(1-\eta(\pi)T^{\deg\pi})^{-1}
     =\sum_{h\ {\rm monic}}\eta(h) T^{\deg h}.
$$

For $A=\mathbb F_5[x]/(f)$ we can compute

$$
 \eta(h)=\chi_1(\det_{\mathbb F_5} M_h),\qquad M_h:b\mapsto hb,
$$

where the determinant is taken on the $d$-dimensional **base-field** vector space. Indeed diagonalization by evaluation at the distinct roots of $f$ gives the product of $h$ over those roots. For $h=\pi$ reversing the two root products introduces only $(-1)^{de}$, a square in $\mathbb F_5$. The reversed product is the norm of $f(a)$, whose quadratic character is $\chi_e(f(a))$ by the exponent formula.

Multiplicativity proves the identity.

For degree $k\ge d$, monic $h$ occupy each residue class modulo $f$ exactly $5^{k-d}$ times by division. The algebra $A$ is a product of finite fields by coprimality of the factors of $f$. Choose a unit nonsquare in one factor and 1 elsewhere. Its norm has character $-1$, so multiplication by this unit permutes residues and negates the sum. Thus every coefficient above $2g$ vanishes.

The remaining calculation enumerates $h=x^k+\sum_{j<k}b_jx^j$ for $b_j=0,\ldots,4$, reduces $x^jh$ modulo $f$ for $0\le j<d$ to obtain the multiplication matrix, and counts the signs of its determinant modulo 5. Residues $1,4$ give $+$ and $2,3$ give $-$.

| Curve | Counts $(+,0,-)$ in degrees $0,\ldots,2g$ | $(N_1,N_2)$ |
|---|---|---|
| $E$ | $(1,0,0),(4,0,1),(15,0,10)$ | $(9,27)$ |
| $C$ | $(1,0,0),(3,0,2),(14,1,10),(62,6,57),(310,30,285)$ | $(7,33)$ |

Subtracting the last count from the first gives

$$
 P_E=1+3T+5T^2,\qquad P_C=1+T+4T^2+5T^3+25T^4
       =P_E(T)\cdot(1-2T+5T^2).
$$

The traces $-3,2$ have squares below 20. This proves the circle condition for both examples directly. Comparing logarithms gives $N_k=1+5^k-S_k$. The two point counts are also checked by enumeration with $\mathbb F_{25}=\mathbb F_5[w]/(w^2-2)$.

| $P$ | $5^n\lambda_n$ for $n=1,\ldots,8$ | $\det W_0,\ldots,\det W_m$ | Rank and positive eigenvalue bound at $N=m$ |
|---|---|---|---|
| $P_E$ | 11, 99, 176, 99, 9251, 57024, 55451, 237699 | 2, 11, 0 | $2,\ 385/62$ |
| $P_C$ | 27, 163, 192, 2403, 15027, 64768, 364587, 689283 | 4, 79, 6750, 2750000, 0 | $4,\ 2609375/43307231$ |
| $P_E^2$ | twice the first row | 4, 44, 0, 0, 0 | $2,\ 22560/71$ |

The last row tests repeated nodes. Another endpoint is $q=4$, $P=(1-2T)^2$ with both $\rho=\infty$, identically zero Li sums and rank one.

### 1.6 A non-normal comparison

Take $A_k=aI+tJ_k$ where $J_k$ has ones on the superdiagonal and zeros elsewhere, $0<a<1$, and $t$ is real. All eigenvalues equal $a$ and every power trace is $ka^n$ at exponent $n$. One-step Euclidean amplification occurs precisely when $I-A_k^*A_k$ has a negative direction. With $b=1-a^2$ this tridiagonal matrix has diagonal $b,b-t^2,\ldots,b-t^2$ and adjacent entries $-at$.

Expanding its last row gives the nested Sylvester test

$$
 D_0=1,\quad D_1=b,\qquad D_k=(b-t^2)D_{k-1}-a^2t^2D_{k-2}.
$$

The first negative $D_k$ is the first amplification dimension. In fact prior to the first nonpositive determinant all elimination pivots $D_j/D_{j-1}$ are positive. A first zero makes the final pivot zero, still PSD, and forces the next determinant negative when $t\ne0$. At $t=0$ all pivots are positive. A negative compression remains available at every larger size even if a later determinant is positive.

For $a+|t|\le1$, the triangle inequality gives contraction in every size. Otherwise use a vector with entries of modulus one and successive ratio $\operatorname{sgn} t$. The squared output is $(k-1)(a+|t|)^2+a^2>k$ for large $k$, proving termination in that case. In particular $D_2=b^2-t^2$. At $a=1/2$ the first failure for $t=1/2,3/4,1$ occurs respectively never, at 3 and at 2.

This is a change of norm behavior with fixed spectrum. The Weil obstruction uses spectral moments and cannot detect this shear.

## 2. Jensen hyperbolicity and the finite multiplier test

### 2.1 A test valid on the boundary

For $a_0,\ldots,a_D>0$ rational, $d\ge1$ and $0\le n\le D-d$, put

$$
 J^{d,n}(X)=\sum_{j=0}^d\binom dj a_{n+j}X^j .
$$

Write $p$ for this polynomial divided by its leading coefficient, $r_1,\ldots,r_d$ for its roots, and $s_k=\sum r_i^k$ with $s_0=d$. Use §1.2 on $T^dp(1/T)$ to compute them. Define the Hermite matrix

$$
 M_{ij}=s_{i+j},\qquad 0\le i,j<d.
$$

**Theorem 2.** For each such window the following are equivalent.

1. $J^{d,n}$ has only real roots, allowing repetitions.
2. Every principal minor of $M$ is nonnegative.
3. The Bézout matrix of $p,p'$ with the sign below is PSD.
4. The Sturm count of distinct real roots equals $\deg(p/\gcd(p,p'))$.
5. The diagonal multiplier $\sum b_jX^j\mapsto\sum a_{n+j}b_jX^j$ preserves real-rootedness on real polynomials of degree at most $d$.

These conditions have a sharp barrier at degree four in §2.3.

For real $h$ of degree $<d$ the Hermite form is $\sum h(r_i)^2$. Real nodes give nonnegativity and rank equal to the number of distinct nodes. A conjugate nonreal pair gives a negative direction using the real interpolant with values $i,-i$ on that pair and zero at every other distinct root, exactly as in §1.3. This proves the first equivalence by the principal-minor criterion. From the square Vandermonde matrix,

$$
 \det M=\prod_{i<j}(r_i-r_j)^2,\qquad
 \operatorname{disc}(J^{d,n})=a_{n+d}^{2d-2}\det M .
$$

A positive determinant can conceal two conjugate pairs. Weak tests on leading minors can also fail. For $(1+X)^4+1$ the leading minors are $4,0,0,256$ while the minor at $\{0,2\}$ is $-16$. Conversely $(1+X)^d$ has a PSD matrix of rank one.

The Bézout matrix in the monomial bases has kernel

$$
 \frac{p(X)p'(Y)-p(Y)p'(X)}{X-Y}
   =\sum_i\frac{p(X)}{X-r_i}\frac{p(Y)}{Y-r_i}.
$$

This follows by subtracting the two logarithmic derivatives, counting each occurrence. The coefficients of $p(X)/(X-r_i)$ in descending order are a fixed triangular transform of $(1,r_i,\ldots,r_i^{d-1})$ with diagonal 1 by synthetic division. Reversing order if necessary gives an invertible rational congruence with $M$, also for multiple roots.

For the Sturm count set $F=p/\gcd(p,p')$, which removes all excess multiplicities in characteristic zero. Start with $F,F'$ and append negative remainders until a nonzero constant. At either infinity the signs are determined by degree and leading coefficient. The difference in sign variations $V(-\infty)-V(+\infty)$ counts the distinct real roots.

Indeed consecutive entries cannot vanish together by the Euclidean algorithm. At a zero of an interior entry its neighbors have opposite signs, so their two adjacent comparisons give a total of one variation on either side. At a zero of $F$ the first sign changes from opposite to equal to the sign of $F'$, dropping one variation. This proves (4) and explains the degree comparison in the presence of repeated roots.

### 2.2 Proof of the finite Pólya-Schur statement

Necessity follows by applying the multiplier to $(1+X)^d$. For sufficiency all the real zeros of $J^{d,n}$ must be strictly negative by positivity of its coefficients. Write $J^{d,n}=a_n\prod_{i=1}^d(1+t_iX)$ with $t_i>0$.

For any nonzero real-rooted $f(X)=\sum_{j=0}^d b_jX^j$ its symmetric polynomial affine in each variable with diagonal $f$ is

$$
 \mathcal P_f(z_1,\ldots,z_d)
 =\sum_{j=0}^d b_j\frac{e_j(z_1,\ldots,z_d)}{\binom dj}
$$

where $e_j$ is elementary symmetric. It never vanishes when every variable has positive imaginary part. To see this, separate one variable $w$ from $k$ remaining coincident slots $z$. Affineness and symmetry give the new expression $G(z)+(w-z)G'(z)/k$, with $G$ the previous diagonal in those $k$ slots. Fix the separated variables in the upper half-plane. Inductively $G$ has no root there and degree $l\le k$.

If $G'(z)=0$ the expression is nonzero. Otherwise with $y=\Im z>0$ and $S=G'(z)/G(z)$,

$$
 -\Im S\ \ge\ y\sum_{\gamma:G(\gamma)=0}|z-\gamma|^{-2}
 \ \ge\ y|S|^2/l,
$$

where the sum counts multiplicity. The only possible zero in $w$ is $z-k/S$, whose imaginary part is at most $y-ky/l\le0$. Induction from $G=f$ proves the assertion. Now $a_n\mathcal P_f(t_1X,\ldots,t_dX)$ has exactly the multiplied coefficients. It has no upper half-plane zeros and has real coefficients, so all its roots are real. This proves (5) in both directions. It is a statement about a specified finite degree.

### 2.3 Sharp full-box radius and strict separation

Use the sequence norm $\|a-A\|_\infty=\max_{0\le j\le4}|a_j-A_j|$, **before** inserting binomial coefficients. Put

$$
 A=(1,2,5/2,2,1),\qquad v=(-1,1,-1,1,-1).
$$

The largest closed box about $A$ in which **every** admissible Jensen window is hyperbolic has radius $1/16$. The following proof works for real perturbations as well as rational ones.

At the center $F=J_A^{4,0}=1+8X+15X^2+8X^3+X^4$. A perturbation of size $\epsilon$ changes $F(x)$ by at most $\epsilon(1+|x|)^4$. At $-4,-1,-1/4$ the center values are $-47,1,-47/256$. At radius $1/16$ the two negative signs remain strict since $47>625/16$. The value at $-1$ remains nonnegative. With strict positivity there, the signs at $-\infty,-4,-1,-1/4,0$ alternate, giving four distinct negative roots.

Equality at $-1$ requires every perturbation to saturate its bound with the adverse sign, hence $a=A+v/16$. At that corner

$$
 16J_a^{4,0}=(X+1)^2(15X^2+102X+15),
$$

whose remaining roots are distinct, real, negative and different from $-1$.

The derivative of $J^{d,n}$ is $dJ^{d-1,n+1}$, and $dJ^{d,n}-X(J^{d,n})'=dJ^{d-1,n}$. The second operation is differentiation of the reversed polynomial followed by reversal at degree $d-1$. Reversal preserves real-rootedness here since the endpoints are nonzero. Rolle's theorem, retaining a root of multiplicity $b-1$ at each $b$-fold root, gives all lower windows.

For $1/16<t<1$ the sequence $A+tv$ is positive and palindromic with $J(-1)=1-16t<0$. An all-real positive-coefficient palindromic quartic has negative roots in reciprocal pairs, with $-1$ of even multiplicity if present. Each pair contributes $(-1+u)(-1+1/u)=2-u-1/u\le0$ at $-1$ for $u>0$. Two pairs give a nonnegative product. This contradiction for arbitrarily close $t$ proves sharpness.

At $t=1/12$, multiply the sequence by 12 to get the **integer witness**

$$
 (11,25,29,25,11).
$$

The three Turán differences $a_{j+1}^2-a_ja_{j+2}$ are $306,216,306$. These are one quarter of the corresponding quadratic discriminants. The cubics have coefficients $(11,75,87,25)$ and the reverse. Their discriminants both equal $1670868>0$, certifying three distinct real roots each. Indeed one conjugate pair in a real cubic gives a negative discriminant by the squared difference formula. The quartic is

$$
 11+100X+174X^2+100X^3+11X^4 .
$$

Its Hermite minor at $\{1,2,3\}$ equals $-2759982336/161051$, and its full determinant is $-1579585536/161051$. Equivalently the discriminant is $-17375440896$. The diagonal operator therefore preserves all required lower degrees in their windows and fails on $(1+X)^4$.

### 2.4 Exact moment controls

In addition to the center, its boundary, the integer witness and the constant sequence of ones, use the following positive sequences at $0\le k\le4$.

* The Bernoulli proxy $|B_{2k+2}|/(2k+2)!$ is $(1/12,1/720,1/30240,1/1209600,1/47900160)$. It is determined by $B_0=1$ and $\sum_{j=0}^n\binom{n+1}{j}B_j=0$ for $n\ge1$.
* The finite Euler values are $P_3(2+k)$, with $P_X$ as in §3.
* The finite Dirichlet polynomial values are $(1+2^{-s})(1+3^{-s})$ at $s=2+k$.

These are finite inputs to the Jensen formula. Positive moments often have the opposite curvature to the quadratic requirement. For $a_j=\sum_i w_i u_i^j$ with positive weights and positive nodes,

$$
 a_ja_{j+2}-a_{j+1}^2=\sum_{i<l} w_iw_l(u_iu_l)^j(u_i-u_l)^2 .
$$

This is strictly positive for two distinct nodes, with the same proof for convergent positive sums by truncation. Both Euler examples have this form by §3. For the Bernoulli proxy the three strict signs follow directly from the five fractions. Any higher hyperbolic window would force a hyperbolic quadratic subwindow by §2.3. Thus all six windows of degrees two through four fail on each of these three inputs.

In all three quartics the full Hermite determinant is **positive** by the recurrence in §2.1, tested in `check_jensen`. In fact the Euler quartics are positive on the entire real axis by summing $w_i(1+u_iX)^4$.

| Sequence | Quadratics in order | Cubics in order | Quartic |
|---|---|---|---|
| $A$ | pass, pass, pass | pass, pass | pass |
| $A+v/16$ | pass, pass, pass | pass, pass | pass, rank 3 |
| $(11,25,29,25,11)$ | pass, pass, pass | pass, pass | fail |
| Ones | pass, pass, pass | pass, pass | pass, rank 1 |
| Each of the three moment controls | fail, fail, fail | fail, fail | fail |

## 3. Finite Euler data and the global boundary

**Theorem 3.** Let $X\ge2$ be finite, let $S$ be the primes $\le X$ and write $h=|S|$. Define

$$
 P_X(s)=\prod_{p\in S}(1-p^{-s})^{-1},\quad
 G(s)=\tfrac12 s(s-1)\pi^{-s/2}\Gamma(s/2),\quad
 \xi_X(s)=G(s)P_X(s),\quad \xi(s)=G(s)\zeta(s).
$$

The finite product obeys the exact identities below. Both $P_X(s)=P_X(1-s)$ and $\xi_X(s)=\xi_X(1-s)$ fail as function identities. At the center $\xi_X(1/2)<0<\xi(1/2)$. More strongly, every even Taylor coefficient of $\xi(1/2+z)$ is positive, whereas the even coefficients of $\xi_X(1/2+z)$ are eventually negative for every fixed $X$.

### 3.1 Exact finite identities and failure of reflection

For $s$ with $\Re s>0$ the geometric expansions converge absolutely and unique factorization gives

$$
 P_X(s)=\sum_{\substack{n\ge1\\p\mid n\Rightarrow p\in S}} n^{-s}.
$$

Here $p$ ranges over primes. A finite prime set still gives infinitely many terms. For an integer $L\ge1$ the genuinely finite Dirichlet polynomial is

$$
 D_{X,L}(s)=\prod_{p\in S}\sum_{j=0}^{L-1}p^{-js}
   =P_X(s)\prod_{p\in S}(1-p^{-Ls}).
$$

Also $P_X^{-1}=\sum_{A\subseteq S}(-1)^{|A|}(\prod_{p\in A}p)^{-s}$. The two algebraic identities follow by multiplication and hold meromorphically. At $X=3,L=2$ these involve the integers $1,2,3,6$. For example $D_{3,2}(2)=25/18$ and

$$
 P_3(2)=3/2,\qquad P_3(-1)=1/2.
$$

In general $P_X(2)>1$ while $|P_X(-1)|=1/\prod_{p\in S}(p-1)\le1$. This rational comparison tests bare reflection. The zeta functional equation concerns the **completion**, which needs a separate test.

The defining integral $\Gamma(t)=\int_0^\infty e^{-x}x^{t-1}dx$ is positive for real $t>0$. Integration by parts gives $\Gamma(t+1)=t\Gamma(t)$ and $\Gamma(1)=1$. Hence $G(s)=(s-1)\pi^{-s/2}\Gamma(1+s/2)$ is regular at 0 and 1 with $G(0)=-1$ and a simple zero at 1. Each $1-p^{-s}$ has a simple zero at 0 with derivative $\log p>0$. Thus $\xi_X$ has a pole of order $h$ at 0 and a simple zero at 1.

This precludes reflection. At $s=1/2$ the product and gamma factors are strictly positive while $s(s-1)=-1/4$. These signs and orders do not require evaluation of transcendental constants.

For the stronger assertion about $\xi_X$, its Laurent principal part at 0 is $\sum_{j=1}^h b_j s^{-j}$ with $b_h=-1/\prod_{p\in S}\log p<0$. Subtract this part. The remainder is analytic on a closed disk centered at $1/2$ of some radius $R>1/2$. Indeed the other possible denominator zeros are $2\pi i k/\log p$ with $k\ne0$, uniformly separated from 0 for this finite set. Choose $R$ also small enough that $\Re s>-2$.

The coefficient of $z^k$ in $\xi_X(1/2+z)$ is therefore

$$
 (-2)^k\sum_{j=1}^h 2^j b_j\binom{k+j-1}{j-1} + E_k,\qquad |E_k|\le M R^{-k}.
$$

Here $M$ is the maximum modulus of the remainder on that circle, by the Cauchy integral formula. The polynomial in $k$ following $(-2)^k$ has negative leading coefficient. Since $2R>1$, even coefficients are eventually negative and odd coefficients eventually positive. The size of this neighborhood can depend on $X$.

### 3.2 Why the global sign is opposite

We give the analytic argument explicitly to distinguish it from the rational computations. Set $\psi(x)=\sum_{n\ge1}e^{-\pi n^2x}$ and $\Theta(x)=1+2\psi(x)$ for $x>0$. The identity $\Theta(x)=x^{-1/2}\Theta(1/x)$ follows by periodizing $e^{-\pi xt^2}$ with period 1. Indeed its Fourier coefficient at integer $k$ is the integral over the real line against $e^{-2\pi i kt}$, equal to $x^{-1/2}e^{-\pi k^2/x}$.

For the integral as a function of frequency $u$, differentiation and integration by parts give $I'(u)=-2\pi uI(u)/x$, and squaring the Gaussian integral in polar coordinates gives $I(0)=x^{-1/2}$. Both periodization and Fourier series converge uniformly on a period. To see uniqueness, a continuous periodic difference with all coefficients zero has zero convolution with $m^{-1}|\sum_{j=0}^{m-1}e^{2\pi i jt}|^2$.

These kernels are nonnegative, integrate to 1 and tend uniformly to zero outside every neighborhood of the integers by geometric summation. Uniform continuity gives convergence of the convolutions to the difference. Thus it vanishes, proving the identity at $t=0$.

For $\Re s>1$ integrate termwise by absolute convergence and split the integral at 1. On $(0,1)$ substitute the theta identity and $x\mapsto1/x$ to obtain

$$
 \pi^{-s/2}\Gamma(s/2)\zeta(s)
 =\int_0^\infty\psi(x)x^{s/2}\frac{dx}{x}
 =\frac{1}{s(s-1)}
 +\int_1^\infty\psi(x)(x^{s/2}+x^{(1-s)/2})\frac{dx}{x}.
$$

The rational term integrates $(x^{-1/2}-1)/2$. The last integral is entire by exponential decay, including after any fixed number of differentiations on compact $s$-sets. Multiplication by $s(s-1)/2$ therefore gives the entire continuation of $\xi$ with $\xi(s)=\xi(1-s)$ and $\xi(0)=\xi(1)=1/2$.

For a positive kernel put $F(u)=e^{u/2}\psi(e^{2u})$. The function $e^{u/2}\Theta(e^{2u})=e^{u/2}+2F(u)$ is even, so $F'(0)=-1/4$. In the last integral set $x=e^{2u}$, $s=1/2+z$. Twice integrating by parts yields

$$
 \begin{aligned}
 \xi(1/2+z)
 &=\tfrac12+2(z^2-\tfrac14)\int_0^\infty F(u)\cosh(zu)\,du\\
 &=2\int_0^\infty (F''(u)-F(u)/4)\cosh(zu)\,du .
 \end{aligned}
$$

The boundary term $-2F'(0)$ is $1/2$ and all terms at infinity vanish by double exponential decay. With $y=\pi n^2 e^{2u}$ each summand of $F''-F/4$ is

$$
 e^{u/2-y}(4y^2-6y)>0\qquad (u\ge0).
$$

Only the elementary inequality $\pi>3/2$ is needed for this sign. Termwise differentiation and integration are justified by the same decay, uniformly for bounded $z$. Hence $[z^{2k}]\xi(1/2+z)$ is the integral of that strictly positive kernel times $2u^{2k}/(2k)!$, and all odd coefficients vanish. This argument uses no hypothesis about zeta zeros.

A rational bound at the center follows directly from the split integral. Use $\pi>3$ from the inscribed regular hexagon and $e^3>1+3=4$. Then

$$
 0<\int_1^\infty\psi(x)x^{-3/4}\,dx
 \le \sum_{n\ge1}\frac{e^{-\pi n^2}}{\pi n^2}
 <\frac13\sum_{n\ge1}4^{-n}=\frac19 .
$$

Consequently $\xi(1/2)=1/2-\tfrac14\int_1^\infty\psi(x)x^{-3/4}\,dx>17/36$.

**Connection of the proxy to moments.** The Bernoulli numbers in §2.4 give genuine normalized even zeta values. For completeness let $B_j(t)=\sum_{\ell=0}^j\binom j\ell B_\ell t^{j-\ell}$. Direct differentiation gives $B_j'=jB_{j-1}$. The recurrence gives $B_j(1)=B_j(0)$ for $j\ge2$ and $B_1(1)-B_1(0)=1$. Thus $B_j$ has integral zero on $[0,1]$ for $j\ge1$.

For nonzero integer $m$ integration by parts gives the Fourier coefficient $-j!/(2\pi i m)^j$, starting with $j=1$. For $j=2l\ge2$ the series is absolutely convergent, so the same uniqueness argument applied to the continuous periodic extension at 0 gives

$$
 |B_{2l}|/(2l)!=2\sum_{m\ge1}(2\pi m)^{-2l}=2\zeta(2l)/(2\pi)^{2l}.
$$

The rational recurrence alone suffices for the finite tests.

### 3.3 The NO_FORCED_LINK boundary

Finite prime data do determine the indicated geometric identities. On $\Re s\ge1+\epsilon$ the omitted positive-integer majorant is bounded by $\sum_{n>X}n^{-1-\epsilon}$, since every $n\le X$ has all its prime factors in $S$. Thus $P_X\to\zeta$ there. At the center every $\xi_X$ has negative value while $\xi$ has positive value. Even pointwise convergence of these completions to $\xi$ at that point is impossible.

**NO_FORCED_LINK.** The finite circle equivalence uses an inversion-stable multiset of specified degree and a chosen rational coordinate. The multiplier test concerns a specified window. Euler truncation supplies neither the global reflection identity nor convergence at the center. These facts disprove the indicated transfers.

They give no proof or disproof of the Riemann hypothesis over $\mathbb Q$, and no independence claim about what other arguments might prove.
