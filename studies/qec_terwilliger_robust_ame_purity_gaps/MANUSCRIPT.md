# Exact marginal purity gaps from swap inequalities

For each of 28 triples $(n,D,t)$, every pure state on $n$ sites of dimension $D$ has a reduced state on at most $\lfloor n/2\rfloor$ sites whose purity exceeds the maximally mixed value by at least a specified positive fraction. The integer $t$ counts the antisymmetric factors in a test on two copies of the state.

## 1. Marginal purity

Let $[n]=\{1,\ldots,n\}$, with $n\ge 2$ and $D\ge 2$. Write $\rho=|\psi\rangle\langle\psi|$ for a pure state of unit trace on $(\mathbb C^D)^{\otimes n}$. For $I\subseteq[n]$, let $I^c=[n]\setminus I$, $\rho_I=\operatorname{Tr}_{I^c}\rho$, and $q_I=\operatorname{Tr}(\rho_I^2)$. Set $q_\varnothing=1$, the purity on the one-dimensional empty subsystem.

Write $k=\lfloor n/2\rfloor$. An absolutely maximally entangled state, denoted by $\operatorname{AME}(n,D)$, has $\rho_I=\mathbb 1_{D^{|I|}}/D^{|I|}$ for every $|I|\le k$. Define the mean purity $p_j$, the comparison value $b_j$, and the mean excess $r_j$ by

$$
p_j=\frac{1}{\binom nj}\sum_{|I|=j}q_I,
\qquad
b_j=D^{-\min(j,n-j)},
\qquad
r_j=p_j-b_j.
$$

To see why the smaller side sets the baseline, arrange the coefficients of $|\psi\rangle$ across the cut $I\mid I^c$ in a matrix $M$. The two reductions are $MM^\dagger$ and the transpose of $M^\dagger M$. They have the same nonzero eigenvalues, by singular value decomposition, so $q_I=q_{I^c}$.

For a state $\sigma$ on $d$ dimensions, its eigenvalues $\lambda_a$ sum to one and

$$
\operatorname{Tr}(\sigma^2)-1/d
=\sum_{a=1}^d(\lambda_a-1/d)^2
=\operatorname{Tr}[(\sigma-\mathbb 1_d/d)^2].
$$

This quantity is nonnegative and vanishes exactly at maximal mixing. Applying it on the smaller side gives $r_j\ge 0$, $r_{n-j}=r_j$, and $r_0=r_n=0$. All $r_j$ vanish exactly for an AME state, since a finite mean of nonnegative terms vanishes only when each term vanishes.

## 2. Shadow positivity and its normalization

On two copies, let $F_i$ exchange the two factors belonging to site $i$. These operators commute, are self-adjoint, and satisfy $F_i^2=\mathbb 1$. Put $F_I=\prod_{i\in I} F_i$. For any two operators $A,B$ on the one-copy space,

$$
\operatorname{Tr}[(A\otimes B)F_I]
=\operatorname{Tr}[(\operatorname{Tr}_{I^c}A)(\operatorname{Tr}_{I^c}B)].
$$

Indeed, use the basis $|a,\alpha\rangle$ with $a$ indexing $I$ and $\alpha$ indexing $I^c$. The left-hand trace is

$$
\sum_{a,b,\alpha,\beta}
\langle a,\alpha|A|b,\alpha\rangle
\langle b,\beta|B|a,\beta\rangle.
$$

Summing over $\alpha$ and $\beta$ gives the two partial traces. In particular, taking $A=B=\rho$ yields $q_I$.

For a set $T$ of minus signs, define the weight of its swap test by

$$
W_T=\prod_{i\in T}(\mathbb 1-F_i)\prod_{i\notin T}(\mathbb 1+F_i).
$$

Each $(\mathbb 1\pm F_i)/2$ is an orthogonal projection. Their commuting product is an orthogonal projection, so $2^{-n}W_T$ is positive semidefinite.

For positive semidefinite $A,B$, the trace of $(A\otimes B)W_T$ is nonnegative, since it is the trace of the positive semidefinite operator $W_T^{1/2}(A\otimes B)W_T^{1/2}$. Expanding the product at $A=B=\rho$ gives the Rains shadow inequality

$$
\operatorname{Tr}[(\rho\otimes\rho)W_T]
=\sum_{I\subseteq[n]}(-1)^{|I\cap T|}q_I\ge 0.
$$

Use $S_\ell=\sum_{|T|=n-\ell}\operatorname{Tr}[(\rho\otimes\rho)W_T]$ for the shadow coefficient with $\ell$ plus signs. It is a sum of unnormalized expectations. The probability of exactly $t$ minus outcomes in the local two-copy swap measurements is $2^{-n}S_{n-t}$. Define the binary Krawtchouk entry of degree $j$ at $t$ by

$$
K_j(t;n)=\sum_h(-1)^h\binom th\binom{n-t}{j-h}
=[x^j](1-x)^t(1+x)^{n-t},
$$

where out-of-range binomial coefficients are zero. For fixed $T$ of size $t$, the coefficient counts all size-$j$ sets $I$ with sign $(-1)^h$ when $h=|I\cap T|$. Counting with $I$ fixed instead gives the sum $K_t(j;n)$ over $T$.

Let $A'_j=\sum_{|I|=j}q_I=\binom nj p_j$. Counting all pairs of sets of sizes $j,t$ both ways gives the duality and the shadow formula

$$
\binom nt K_j(t;n)=\binom nj K_t(j;n),
\qquad
S_\ell=\sum_{j=0}^n K_{n-\ell}(j;n)A'_j.
$$

Equivalently, the homogeneous polynomial identity is

$$
\sum_{\ell=0}^n S_\ell X^{n-\ell}Y^\ell
=\sum_{j=0}^n A'_j(Y+X)^{n-j}(Y-X)^j.
$$

This follows by summing the Krawtchouk generating function with degree $t=n-\ell$. Averaging over all $T$ of size $t$ and writing $c_j=K_j(t;n)$ gives the normalization used in the bound

$$
\frac{S_{n-t}}{\binom nt}
=\sum_{j=0}^n c_jp_j
=\frac{s}{D^k}+\sum_{j=1}^{n-1}c_jr_j,
\qquad
s=\sum_{j=0}^n c_j D^{k-\min(j,n-j)}.
$$

The integer $s$ is the ideal AME expectation multiplied by $D^k$. The two-copy probability has an additional factor $2^{-n}\binom nt$ relative to this averaged expectation. Each $c_j$ already counts the signed subsets of size $j$ for fixed $T$.

## 3. Quantitative exclusion theorem

**Theorem.** Suppose $0\le t\le n$ and the ideal scaled slack $s$ above is negative. Let $M_+=\sum_{j=1}^{n-1}\max(c_j,0)$. Then $M_+>0$, and every pure state on the indicated system satisfies

$$
\max_{1\le j<n} r_j\ \ge\ \frac{-s}{D^k M_+}\ >\ 0.
$$

There is a subset $I$ with $1\le |I|\le k$ such that $q_I-D^{-|I|}\ge -s/(D^k M_+)$.

**Proof.** For a pure state put $R=\max_{1\le j<n}r_j$. By positivity of the averaged test and by $0\le r_j\le R$,

$$
0< -s/D^k\le\sum_{j=1}^{n-1}c_jr_j
\le\sum_{j=1}^{n-1}\max(c_j,0) r_j\le M_+ R.
$$

All pure product states are among the states to which this calculation applies. Taking any one shows $M_+>0$, so division gives the stated bound for every pure state. Its right-hand side is strictly positive by $s<0$.

Since $r_j=r_{n-j}$, a maximum occurs at some $1\le j\le k$. At least one term of the mean defining $p_j$ is at least that mean. Its excess over $D^{-j}$ gives the required subset. For a product state $p_j=1$ in every shell, so its $R$ is $1-D^{-k}$. This also provides an upper check on every reported lower bound.

## 4. Exact identities checked in the table

Let $C_t(x)=(1-x)^t(1+x)^{n-t}$. Multiplication by $1+\epsilon x$ sends the coefficient at $j$ to the previous coefficient at $j$ plus $\epsilon$ times the previous coefficient at $j-1$. Starting at the constant one, this constructs the polynomial using $t$ factors with $\epsilon=-1$ and $n-t$ with $\epsilon=1$. The separate binomial sum in Section 2 computes the same coefficients directly.

Differentiating the factored expression gives

$$
(1-x^2) C_t'(x)=(n-2t-nx) C_t(x).
$$

Equating coefficients of $x^j$ with $c_{-1}=0$ and $c_0=1$ gives

$$
(j+1)c_{j+1}=(n-2t)c_j-(n-j+1)c_{j-1}
\qquad(0\le j<n).
$$

The constant and leading coefficients are $1$ and $(-1)^t$. The identities $x^n C_t(1/x)=(-1)^t C_t(x)$ and $C_{n-t}(x)=C_t(-x)$ give $c_{n-j}=(-1)^t c_j$ and $K_j(n-t;n)=(-1)^j K_j(t;n)$. In an odd sector, the coefficients cancel against any symmetric purity vector. The ideal slack there is zero. At $t=0$ the coefficients are nonnegative, so a negative slack must use positive even $t$.

For the rows below, $C_t(1)=0$, and $C_t(-1)$ is $2^n$ when $t=n$ and zero otherwise. The first evaluation agrees with the physical product state, for which $p_j=1$ and the expectation in any minus sector vanishes. Both endpoints are $1$, so an equivalent check on the mass is

$$
2M_+=\sum_{j=0}^{n}|c_j|-4.
$$

Indeed, $\sum_j c_j=0$ makes the total positive mass half the absolute mass, and both endpoints must be removed.

The matrix with entries $K_j(t;n)$ in row $t$, column $j$ also squares to $2^n$ times the identity. To see this, consider the transform

$$
(\mathcal T f)(u)=\sum_{v\in\{0,1\}^n}(-1)^{u\cdot v} f(v).
$$

For functions depending only on Hamming weight, the matrix of $\mathcal T$ is the Krawtchouk matrix, by the same intersection count. The sum of $(-1)^{(u+w)\cdot v}$ over $v$ factors as $\prod_i(1+(-1)^{u_i+w_i})$. It is $2^n$ if $u=w$ and zero otherwise, which proves the square identity.

Both calculations check the endpoint values, recurrence, binomial duality and scaled slack. They check the one-site swap factors, strict negativity of $s$, and positivity of the mass and gap. The oracle also checks the full transform square at each length. All signed coefficients are included in the certificate data.

## 5. The 28 bounds

The last column bounds $\max_j r_j$. In the first row, $C_{12}(x)=(1-x)^{12}$. The positive interior coefficients are at degrees $2,4,6,8,10$, of total mass $2(66+495)+924=2046$. Pairing complementary sizes gives

$$
s=2(3^6-12\cdot 3^5+66\cdot 3^4-220\cdot 3^3+495\cdot 3^2-792\cdot 3)+924=-480.
$$

The lower bound is $480/(3^6\cdot 2046)=80/248589$.

The rows follow one selection rule: $t=4\lfloor n/4\rfloor$ for each length $12\le n\le 25$, with the local dimensions $D\in\{2,3,4\}$ shown in the table. The table is not exhaustive.

The same rule yields 32 strict contradictions in total, and four of them are omitted here: $(n,D,t)=(12,2,12)$, $(14,2,12)$, $(16,2,16)$ and $(12,4,12)$. The largest bound recorded in the receipt is therefore a maximum over the 28 listed rows only.

| $n$ | $D$ | $t$ | $s$ | $M_+$ | Lower bound |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 12 | 3 | 12 | -480 | 2046 | 80/248589 |
| 13 | 2 | 12 | -36 | 922 | 9/14752 |
| 13 | 3 | 12 | -24 | 922 | 4/112023 |
| 14 | 3 | 12 | -96 | 592 | 2/26973 |
| 15 | 2 | 12 | -30 | 504 | 5/10752 |
| 16 | 3 | 16 | -6720 | 32766 | 1120/35829621 |
| 16 | 4 | 16 | -6714 | 32766 | 1119/357892096 |
| 17 | 2 | 16 | -372 | 12868 | 93/823552 |
| 17 | 3 | 16 | -380 | 12868 | 95/21106737 |
| 18 | 2 | 16 | -1116 | 7278 | 93/310528 |
| 18 | 3 | 16 | -1520 | 7278 | 760/71626437 |
| 19 | 2 | 16 | -244 | 5434 | 61/695552 |
| 19 | 3 | 16 | -120 | 5434 | 20/17826237 |
| 20 | 2 | 20 | -64412 | 524286 | 16103/134217216 |
| 20 | 3 | 20 | -95840 | 524286 | 47920/15479282007 |
| 20 | 4 | 20 | -107724 | 524286 | 8977/45812809728 |
| 21 | 2 | 20 | -4240 | 184754 | 265/11824256 |
| 21 | 3 | 20 | -4616 | 184754 | 2308/5454769473 |
| 22 | 2 | 20 | -12720 | 96898 | 795/12402944 |
| 22 | 3 | 20 | -18464 | 96898 | 9232/8582595003 |
| 23 | 2 | 20 | -2284 | 64598 | 571/33074176 |
| 23 | 3 | 20 | -2224 | 64598 | 1112/5721670953 |
| 24 | 2 | 24 | -935684 | 8388606 | 233921/8589932544 |
| 24 | 3 | 24 | -1394624 | 8388606 | 697312/2229024580623 |
| 24 | 4 | 24 | -1631844 | 8388606 | 135987/11728121233408 |
| 25 | 2 | 24 | -51448 | 2704154 | 6431/1384526848 |
| 25 | 3 | 24 | -56728 | 2704154 | 28364/718549152957 |
| 25 | 4 | 24 | -11688 | 2704154 | 1461/5671021969408 |

## 6. A rank-three projector with a negative signed moment

Let $X,Y,Z$ be the Hermitian Pauli matrices with $XY=iZ$, $YZ=iX$, and $ZX=iY$. Write tensor products as words and use $I$ for the one-qubit identity. Let $P$ be the projector onto the common $+1$ eigenspace of $XXXX$ and $ZZZZ$. They commute because there are four sites of anticommutation. Thus

$$
P=\tfrac14(\mathbb 1+XXXX)(\mathbb 1+ZZZZ).
$$

Only the identity has nonzero trace in its expansion, so $P$ has rank four.

Add the commuting generators $XXII$ and $ZZII$. The four generators are independent: their binary flip supports for the two $X$ generators and their binary sign supports for the two $Z$ generators are independent in each pair. The projector $Q$ onto joint eigenvalue $+1$ is the product of all four factors $(\mathbb 1+g)/2$. Only the identity term has nonzero trace, so $Q$ has rank one and $PQ=QP=Q$.

In the site pairing $12\mid34$, the line is spanned by

$$
|\Phi\rangle_{12}|\Phi\rangle_{34},
\qquad |\Phi\rangle=(|00\rangle+|11\rangle)/\sqrt{2}.
$$

This vector is fixed by all four generators. Hence $P-Q$ is an orthogonal projector of rank three and $\sigma=(P-Q)/3$ is its trace-one density operator. Every Pauli of weight one anticommutes with at least one parent generator, so its compression to $P$ vanishes.

For Hermitian Pauli representatives $E_u,E_v$ define $g_u=\operatorname{Tr}(\sigma E_u)$ and

$$
G_{uv}=g_ug_v\operatorname{Re}\operatorname{Tr}(\sigma E_u E_v).
$$

For real $a_u$, the quadratic form of $G$ is $\operatorname{Tr}[\sigma(\sum_u a_u g_u E_u)^2]\ge 0$, because the sum inside the square is Hermitian. Thus $G$ is positive semidefinite with diagonal entries $g_u^2\ge0$. Its individual off-diagonal entries can be negative.

Use the signs of the 16-element group of the line when choosing Pauli representatives on its labels. The signed group consists of all products of the four generators. The parent group has four of these elements. Orthogonality of distinct Pauli labels for the trace pairing gives

$$
g_u=\begin{cases}
1 & \text{on the parent group},\\
-1/3 & \text{on the other 12 line-group labels},\\
0 & \text{on all other labels}.
\end{cases}
$$

For the first line, the two trace terms in $\operatorname{Tr}[(P-Q)E_u]$ are $16/4$ and $16/16$. For the second they are $0$ and $16/16$. Changing the sign of any representative preserves $G_{uv}$, since that sign appears once in a scalar expectation and once in the product inside the trace.

Consider ordered pairs of words with a common support of exactly two sites and different nonidentity letters at both sites. There are $\binom42 6^2=216$ pairs. The only weight-two line labels are the three repeated letters on sites $12$ and the three on sites $34$. This follows because the line group is generated by the two independent Bell-pair groups, each of which has three nonidentity elements of weight two.

Both $g_u$ and $g_v$ can be nonzero only when $u,v$ are distinct repeated letters on the same Bell pair. There are $2\cdot 3\cdot 2=12$ such ordered pairs. Their signed product is the third repeated letter on that pair in the signed line group. Its expectation and both single expectations are $-1/3$. Each contribution is therefore $-1/27$, and the orbit mean is

$$
\frac{12(-1/27)+204\cdot 0}{216}=-1/486.
$$

One checker obtains the expectations from the signed Pauli groups and enumerates the pairs. The other builds the integer matrix $4(P-Q)$. For binary basis indices $a,b$, the parent part $4P$ has entry two when $a$ has even bit parity and $b$ equals $a$ or its four-bit complement, and zero otherwise.

The line part $4Q$ has entry one on rows and columns in $\{0,3,12,15\}$ and zero elsewhere. The oracle checks the projector equation and then takes the Pauli traces in this basis.

The swap inequality uses the expectation of the positive operator $W_T$. The signed moment uses a particular off-diagonal entry of a positive semidefinite matrix, where the sign can vary. Shadow positivity holds even for mixed density operators. The purity comparison in the exclusion theorem uses purity of the global state through complementary marginals.

## 7. Relation to known exclusions

Higuchi and Sudbery proved that $\operatorname{AME}(4,2)$ does not exist. Huber, Gühne and Siewert proved the seven-qubit exclusion. These two cases are outside the 28-row table. [Four-qubit result](https://arxiv.org/abs/quant-ph/0005013) and [seven-qubit result](https://arxiv.org/abs/1608.06228).

Scott's necessary length bound is $n\le2(D^2-1)$ for even $n$ and $n\le 2D(D+1)-1$ for odd $n$. It excludes 16 rows here, all 11 qubit rows and the qutrit rows at lengths $18,20,22,24,25$. [Scott's paper](https://arxiv.org/abs/quant-ph/0310137).

Rains established the generalized shadow inequalities. Huber, Eltschka, Siewert and Gühne used them for AME exclusions and list the other 12 cases in this table. Those are the qutrit lengths $12,13,14,16,17,19,21,23$ and the dimension-four lengths $16,20,24,25$. [Rains's paper](https://arxiv.org/abs/quant-ph/9704042) and [the AME shadow bounds](https://arxiv.org/abs/1708.06298).

The qualitative exclusions and the shadow method therefore precede this bundle. Its contribution is a self-contained derivation and two independent exact replays of the explicit quantitative marginal purity gaps from these 28 swap contradictions. Each fraction comes from the indicated sector alone.

## 8. Replay

Run the checks on a POSIX system with Python 3.10 or later. The programs use the standard library. The two arithmetic engines reconstruct all values before they compare the certificates. Run without a flag, each engine also checks the certificate digest against the manifest; the math modes `--pure-math` and `--math` omit that check.

```sh
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_bundle.py --check
python3 -I -O -B verify_bundle.py --check
python3 -I -B -W error verify_bundle.py --check
python3 -I -B verify_robust_ame.py
python3 -I -B independent_oracle.py
python3 -I -B verify_robust_ame.py --pure-math
python3 -I -B independent_oracle.py --math
python3 -I -B mutate_robust_ame.py
sha256sum -c SHA256SUMS.txt
```

The bundle verifier accepts `--root` for a copy elsewhere. With `--write` it regenerates the receipt and sums after the live checks pass.

The mutation suite tests altered arithmetic in both engines and altered certificates in both engines. It injects six exception classes per engine in the mathematics stage and three in the certificate stage. Negative controls cover a symlinked root, a symlinked parent, a temporary directory inside the bundle, a CRLF manifest and a wrong digest, plus one full-mode run per engine.

Input and path errors exit 5, a mathematical rejection exits 2, and a certificate rejection exits 3. In both stages a crash exits 4 and earns no rejection credit.
