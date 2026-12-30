# Finite rational lower bounds for real Grothendieck constants

30 December 2026 · CPU only · Orders 4 through 8

## Results

I obtain the following **strict lower bounds** from five finite integer games. Each decimal is rounded down. The exact reduced fraction in each gzip file is `result.ratio`, stored as a numerator and denominator.

| Order | Certified lower bound | Prior explicit benchmark, truncated | Gain exceeds | Sign witness divided by certified upper bound, rounded down | Certificate |
|---:|---:|---:|---:|---:|---|
| 4 | **1.506178283344** | 1.5055270762 | 0.0006512070 | 0.996415188 | [4](cert_dual_4.json.gz) |
| 4 | same | 1.5058448046 | 0.0003334786 | 0.996415188 | [4](cert_dual_4.json.gz) |
| 5 | **1.552402662600** | 1.5472527472 | 0.0051499153 | 0.996559574 | [5](cert_dual_5.json.gz) |
| 6 | **1.586313126012** | 1.5812812227 | 0.0050319033 | 0.996751740 | [6](cert_dual_6.json.gz) |
| 7 | **1.611161921979** | 1.6062745098 | 0.0048874121 | 0.996932777 | [7](cert_dual_7.json.gz) |
| 8 | **1.630132150095** | 1.6253906462 | 0.0047415038 | 0.997095250 | [8](cert_dual_8.json.gz) |

The bounds improve every explicit lower endpoint I could verify for these orders. **Priority remains provisional** pending independent review and any more recent results. There is no new order-3 result here. Earlier work already crossed $3/2$ in order 4 and hence in every higher order.

### Benchmark corrections

- The [Márton–Bene–Diviánszky–Vértesi IBB paper, Table 4](https://arxiv.org/html/2611.22893v1) gives the starting comparisons. [Pokutta's separate E₈ proof](https://lemmata.iol.berlin/modified-e8-bell/) already establishes $165/109$. [Pokutta's finite-order work](https://lemmata.iol.berlin/grothendieck-lower-bounds/) also strengthens the order-3 comparison.
- For order 4, the first comparison is $9624375\pi^2/63093368 < 1.505527076281$ from [Marseille Team Maths, Theorems 1.1 and 7.6](https://hexagonmath.org/pdf/2612.01243v1), with strict gain $> 0.000651207063$. The certificate uses the same cubic coefficient as Theorem 7.6 and a smaller bound on the loss.
- A later public claim opened 20 December 2026 ([OpenRSI-Foundation/physics-commons issue 4107](https://github.com/OpenRSI-Foundation/physics-commons/issues/4107)) gives $K_G(4) \ge 9563625\pi^2/62681888 < 1.505844804649$, marked pending expert review. Our bound still strictly exceeds it by $> 0.000333478695$.
- For 5 through 8, the benchmarks are respectively $704/455$, $2625\pi^2/16384$, $2048/1275$, and $205065\pi^2/1245184$, from [Bene and Vértesi, Theorem 1 and §8](https://hexagonmath.org/pdf/2612.03114v1). Their Corollary 2 proves that a strict improvement exists. The contribution here is quantitative, including a finite matrix in each dimension. Hexagon and Lemmata use their own identifiers. Looking up those numbers as arXiv IDs gives different papers.
- The kernel family comes from [Bene and Vértesi's earlier work](https://arxiv.org/abs/2609.35399). I used the pole and meridian reductions in the two Hexagon papers. Below I give the full argument used for verification, including the new parameter bounds. No earlier classical maximum or conjecture is an input.

### Scope and replay

The files describe **very large square matrices** of order $2(4096)^{d-1}$. The smallest has 137,438,953,472 rows. Each compressed file is below 255,000 bytes because the entries and vectors use products of small tables. Every entry can be decoded individually. The verifier sums the entire Cartesian product by distributivity. This gives an explicit mathematical game, with limited practicality as a laboratory experiment.

The proof uses a valid inequality on sign moments together with a rational positive semidefinite (PSD) residual. There is **no search over sign vectors** in the upper bound. The auxiliary rectangles cover two real scalar moments. As in a computer-assisted analysis proof, the mathematical reduction to the finite tests is proved in this report. The [standalone verifier](verify_grothendieck.py) checks the integer data, exact rational identities, PSD pivots, ranges, error budgets and all finite inequalities. It does not formalize calculus or Hilbert-space arguments. The sign witness gives a lower endpoint for the classical optimum. I do not claim equality with the certified upper endpoint.

Run in this directory with stock Python 3.10 or later.

```bash
python3 -I -B verify_grothendieck.py
python3 -I -O -B verify_grothendieck.py
python3 -I -B -W error verify_grothendieck.py
```

[run_parity.sh](run_parity.sh) runs all three, compares the byte streams and prints their hashes. All three modes produce byte-identical output with SHA-256:

```text
e8768581dd906055d5676ba28d09d0e0bb46eea29ea881165b5b450309acce0d
```

All **76/76** deterministic mutations were rejected, with zero survivors. These exercise the bound in both directions, the claimed ratio, vector and weight tables, matrix signs, witness rule, dimension, missing and extra cover branches, false support bounds, PSD coefficients and pivots, the order-4 strips, the parameter table cross-check, and invalid LDL inputs. There are no signed-permutation pruning nodes in this proof. The tests bypass file hashes.

The independent 32-by-32 check expands the three-node sums, compares every matrix entry and recomputes the numerator and sign value directly.

[build.py](build.py) regenerates the certificates with `python3 -B build.py`. In a clean directory the three replays together took about 21 seconds, and rebuilding all five gzip files gave byte-identical copies on this system.

The optional [division audit](audit_arithmetic.py) instruments the verifier in memory. Running `python3 -I -B -W error audit_arithmetic.py` exercised all 81 true-division sites with exact Fraction results.

### Independent blinded audit

A separate verifier written from the equations, sharing no code with the submitted verifier, confirmed all five bounds, the asymmetric sign handling for $a \ne b$, exhaustive small-game checks, and 227/227 independent mutations with zero counterexamples. That audit identified three issues, all fixed in this release. First, the tail check in `check_tail` now uses the stronger rational lower enclosure `mu_lo**2` instead of `mu_hi**2`, matching the statement in section 3; the stronger check holds with margins $8.4\times10^{-4}$, $3.2\times10^{-4}$, $1.1\times10^{-4}$, $5.8\times10^{-5}$ and $5.9\times10^{-5}$ for $d=4\ldots8$. Second, the order-4 comparison now includes both public benchmarks. Third, the verifier cross-checks certificate parameters against the exact table in section 3, and broken links to files outside this study folder were removed.

## 1. Explicit finite games

Write $N=2048$ and $L=W=10^{14}$. An index is
$$\ni=(\sigma_1,(i_2,\sigma_2),\ldots,(i_d,\sigma_d)),\qquad
0\le i_j<N,\quad \sigma_j\in\{-1,1\}.
$$
The two players have identical lists. At level $j$ use $x\in[0,1]$ and set
$$\nr(x)=\frac{1-x^2}{1+x^2},\qquad u(x)=\frac{2x}{1+x^2},\qquad
f_j(x)=\frac{r(x)^{j-2}}{1+x^2}.
$$
For $x=l/(2N)$, the stored entries are $r_l=\lfloor Lr(x)\rfloor$, $u_l=\lfloor Lu(x)\rfloor$ and $w_{jl}=\lfloor Wf_j(x)\rfloor$. The code regenerates them from integers. Start with $X_1=(\sigma_1)$ and at each level replace
$$\nX_{j-1}\longmapsto X_j=(r_l X_{j-1},\;\sigma_j u_l L^{j-2}).
$$
For the vector strategy use $l=2i_j+1$. These are the explicit $U_i=V_i$. Since $r_l^2+u_l^2\le L^2$ at every node, induction proves the norm bound $R=L^{d-1}$ for every vector in both lists and for every fine node below.

For the matrix, expand $i$ into nodes $\lambda$ by independently taking $l=2i_j,2i_j+1,2i_j+2$ with integer factors $w_{jl},4w_{jl},w_{jl}$ respectively. Let $w_\lambda$ be their product and $X_\lambda$ the vector from the same recursion. For $c=c_1/c_0$ in lowest terms define
$$\nM_{ij}=\sum_{\lambda\in i,\,\nu\in j} w_\lambda w_\nu
\big[c_0 R^4 (X_\lambda\cdot X_\nu)-c_1(X_\lambda\cdot X_\nu)^3\big].
$$
All entries are integers. Denote $T=\sum_\lambda w_\lambda$ over the full list, counting each occurrence at shared endpoints, and $D=c_0 R^6T^2$. Thus $M/D$ is the normalized product average of $t-ct^3$ on vectors divided by $R$, grouped by cells. The sign witness is exactly $a_i=b_i=\sigma_d$.

### Exact summation

The functions `entry` and `vector` give random access. At level $j$ the new dot product is $r_l r_{l'}$ times the old one plus $\sigma_j\sigma'_j u_l u_{l'}L^{2(j-2)}$. Expand its powers $h=0,1,2,3$ by the binomial theorem. A term using old power $p$ has the factor $\binom hp L^{2(j-2)(h-p)}$ and one copy on each side of the bin sum of $w r^p u^{h-p}$, with the Simpson multipliers included. In the sum over signs, even $h-p$ contributes a factor four and odd $h-p$ vanishes. For the final-sign witness these roles reverse at the last level.

For the numerator, multiply the expansion by the coarse dot product. Its first term uses the old numerator and two extra midpoint $r$ factors. Its second uses the old unsigned sum, $L^{2(j-2)}$ and two signed midpoint $u$ factors. This proves the recursion in `contraction` directly from $M,U,V$. With $Q=\sum M_{ij}U_i\cdot V_j$, the stored bound is $Q/(R^2 B)$ for the integer $B$ below. A second exact summation, `coordinate_check`, expands in Cartesian coordinates instead. In each linear sum paired with $U_a$, only the monomial $X_a$ survives the independent axis signs. In a cubic sum the surviving monomials are $X_a X_b^2$, with multiplicity three for $a\ne b$ and one for $a=b$. For the sign score only $a=d$ survives, with the coarse coordinate replaced by its sign. The code squares the factored one-player moment sums and checks agreement on all five full games.

The argument permits vectors in the unit ball by separate linearity in every vector, or by expressing each as a convex combination of unit vectors.

## 2. The dual inequality and transfer to this grid

Write $m_j(a)=\mathbb E[a(x)x^{\otimes j}]$ for first and third moments. Use either the sphere probability measure or the fine grid probability $w_\lambda/T$ with $x=X_\lambda/R$. A grid response is constant over the fine nodes belonging to each index. With $p=(a+b)/2$, $v=(a-b)/2$ and $\xi=1/100000$, use the cut functional
$$\n\mathcal C=\|m_1(p)\|^2-c\|m_3(p)\|^2
 -(1-\xi)\|m_1(v)\|^2+c\|m_3(v)\|^2.
$$
On the grid the identity
$$\n\mathcal C- a^\top M b/D
=\xi\|m_1(v)\|^2
$$
has, per coordinate of $(m_1(a),m_1(b))$, PSD matrix $\frac{\xi}{4}\begin{pmatrix}1&-1\\\\-1&1\end{pmatrix}$. The verifier checks its factorization, including the zero pivot. What follows certifies the single cut $\mathcal C\le U_*+E_{\rm grid}$ for every signing. Its multiplier is one. The two linear self terms and the cross term have nonnegative coefficients $\xi/4,\xi/4,1-\xi/2$ summing to one.

### Transfer error

A uniform direction in dimension $j$ is obtained from a uniform direction in dimension $j-1$ by the unrounded polar recursion, a uniform sign, and density proportional to $f_j$. This follows from $\theta=2\arctan x$, $r=\cos\theta$, $u=\sin\theta$ and surface element proportional to $r^{j-2}d\theta$. Lift arbitrary grid signs to constant responses on the corresponding polar cells. At endpoints each neighboring cell uses its own value when applying quadrature.

Fix all but one polar coordinate in a pair of directions. The dot product has form $A+B r+C u$, where the fixed part comes from the outer coordinates. It has magnitude at most one. Also $B^2+C^2\le1$ by orthogonal projection, since the two changing directions span an orthogonal pair of common length at most one. Derivatives of positive order $k$ have magnitude at most $2k!$, using $r+iu=2/(1-ix)-1$. The same derivative bound holds for $1/(1+x^2)=(1+r)/2$. These estimates also apply with other polar factors already rounded, by the norm bounds.

For a product of $p$ such factors the fourth derivative is bounded by
$$\nD_4(p)=24[z^4]\left(\frac{1+z}{1-z}\right)^p.
$$
Apply this with $p=j-1+h$ for the density times the $h$th power of the dot product, and $p=j-1$ for the density alone. The three-node rule integrates every cubic exactly. Taylor expansion at the midpoint bounds the difference of integral and rule by $D_4(p)/(720N^4)$ after summing all cells. Indeed the average fourth powers of displacement in one cell for the integral and the rule are $1/(80N^4)$ and $1/(48N^4)$, and the Taylor divisor is 24.

Let $m_j^{\rm grid}=\sum_{i=0}^{N-1}(w_{j,2i}+4w_{j,2i+1}+w_{j,2i+2})/(6NW)$. Both the numerator and mass lose at most $1/W$ from weight rounding. For the normalized error divide the sum of both errors by $m_j^{\rm grid}$, since the continuous conditional average has magnitude at most one. Rounding the two coordinates changes a dot power by at most $2h/L$. Telescope over the two input lists, one polar coordinate at a time. Thus
$$\nE_h=2\sum_{j=2}^d\left[
\frac{(D_4(j-1+h)+D_4(j-1))/(720N^4)+2/W}{m_j^{\rm grid}}+\frac{2h}{L}\right],
\qquad E_{\rm grid}=E_1+cE_3.
$$
The same bound works for the self terms with two independently sampled arguments. Even if a cell occurs on both sides, the quadrature is applied separately in each integration variable. This is why the linear coefficients summing to one matter. Given the sphere inequality $\mathcal C\le U_*$ proved next, the integer certificate uses
$$\nB=\left\lceil D(U_*+E_{\rm grid})\right\rceil .
$$

## 3. Sphere inequality

Throughout this part $n=d-1$, $e=1/n$, and $\mu=\mathbb E|x_d|$ for a uniform point on $S^{d-1}$. Use
$$\nS=(n+6)/2-s,\qquad c=\frac{(n+2)(n+4)}{6S},
\qquad
L_c=\mu^2\left(1-\frac{(3d+1)c}{(d+1)^2}\right).
$$
Here $s>0$ increases $c$ beyond the hemispherical threshold. We prove $G=S(L_c-\mathcal C)/\mu^2\ge -\delta$. In the code $U_*$ is the upper rational evaluation of $L_c+\mu^2\delta/S$, using `mu_bounds`. It follows from $\mu_1=1$, $\mu_2=2/\pi$ and $\mu_d=(d-2)\mu_{d-2}/(d-1)$. The verifier encloses $\pi$ by the alternating arctangent series and $\pi=16\arctan(1/5)-4\arctan(1/239)$.

| $d$ | $c$ | $s$ | $\delta$ | $\varepsilon$ | Tail starts at $X$ |
|---:|---:|---:|---:|---:|---:|
| 4 | 7000/5211 | 0.1575 | 0.0047100 | 0.51 | 0.32 |
| 5 | 1000/611 | 0.112 | 0.0046000 | 0.47 | 0.36 |
| 6 | 35/18 | 0.100 | 0.0043296 | 0.44 | 0.41 |
| 7 | 40000/17727 | 0.091 | 0.0040786 | 0.42 | 0.46 |
| 8 | 4125/1604 | 0.084 | 0.0038553 | 0.41 | 0.51 |

The verifier cross-checks every certificate against this table: the computed $c$, and the stored $s$, $\delta$, $\varepsilon$ and tail threshold must match exactly as rational numbers.

### Pole, deficits and projections

Only odd parts of $a,b$ affect the moments. Taking these parts preserves the range $[-1,1]$, and $|p|+|v|\le1$. Choose the last axis along $m_1(p)$, arbitrarily if zero. In the northern hemisphere write $x=(r w,u)$ with $r=\sqrt{1-u^2}$, $w\in S^{n-1}$. Expectation $E$ there uses uniform angular probability and $d\kappa=n\mu r^{n-2}du$ on $[0,1]$. For antipodally even quantities this is the full average. Put
$$\nU=1-p,\quad X=E[uU]/\mu,\quad Z=nE[u^3U]/\mu,\quad
T=E[ur^2ww^\top U],\quad
\rho=n\|T-\operatorname{tr}(T)I/n\|_F/\mu .
$$
Then $|v|\le U$, $0\le eZ\le X\le1$, $\operatorname{tr}T=\mu(X-eZ)$ and $|m_1(p)|=\mu(1-X)$. The all-vertical component of $m_3(p)$ is $\mu(2/(n+2)-eZ)$. For the hemisphere sign $a=b=\operatorname{sign}u$, the nonzero third moments are the all-vertical one $2\mu/(n+2)$ and the permutations of $\mu/(n+2)$ with two equal horizontal indices and one vertical index. This gives $L_c$.

Use $\pi_j$ for orthogonal harmonic projections on an angular sphere. On $S^{m-1}$ the operators with kernels $1,t,t^2,t^3$, $t=x\cdot y$, are
$$\n\pi_0,\quad \pi_1/m,\quad
\pi_0/m+2\pi_2/[m(m+2)],\quad
3\pi_1/[m(m+2)]+6\pi_3/[m(m+2)(m+4)].
$$
For completeness, integrating a product of $2k$ coordinates gives the sum over pairings of Kronecker deltas divided by $m(m+2)\cdots(m+2k-2)$. This follows by taking moments of a standard Gaussian and separating radius and direction. Odd moments vanish. `projector_check` uses that pairing recursion to verify the four self-adjoint kernels multiply as pairwise orthogonal projections and recover the stated powers. Thus Bessel's inequality applies without assumptions on higher harmonic components.

### Tail

On five consecutive points of a regular decagon the alternating vector annihilates restrictions of linear and cubic harmonics, by geometric summation at frequencies $\pm1,\pm3$. For any five numbers in $[-1,1]$, their squared projection onto its orthogonal complement is at most $24/5$. Convexity reduces this to 32 sign cases, checked directly. If $H=(\pi_1+\pi_3)f$ for $|f|\le1$, apply Cauchy–Schwarz to the five sampled values of $f,H$ and average over uniform rotations. This gives $\|H\|_2^2=\langle f,H\rangle\le\sqrt{24/25}\|H\|_2$.

Write $\alpha=(1-3c/(d+2))/d$, $\beta=6c/[d(d+2)(d+4)]$. Since $\alpha\ge\beta>0$ and $\alpha\ge\xi/d$, discard the nonpositive first-degree contribution of $v$ and third-degree contribution of $p$. By the parallelogram identity on the projections of $a,b$,
$$\n\mathcal C\le (24/25)\beta+(\alpha-\beta)d\mu^2(1-X)^2.
$$
`check_tail` compares this decreasing expression at the listed endpoint to a rational lower enclosure of $L_c+\mu^2\delta/S$, using `mu_lo` for the $\mu^2$ factor on the left side. The stronger check holds with wide margins for all five orders.

### A common inequality for the other ranges

Set $A=(1+4e)/3$, $B_0=(1+2e)(1+4e)$, $C=(1+3e)B_0/6$ and $V=S(1-\xi)$. Use $B_0$ here to distinguish a scalar from the integer local bound. For opposite horizontal directions let $v_\pm=v(\pm rw,u)$, $O=(v_+-v_-)/2$, $F=(v_++v_-)/2$, $J_0=\max(|O|,|F|)=(|v_+|+|v_-|)/2$. In particular $|O|+|F|\le1$. With angular average denoted by brackets, define
$$\nt=\sqrt n\,u/r,\qquad g=(1+et^2)^{-n/2-2},\qquad
W_j(w)=\int_0^\infty t^j g(t)
\begin{cases}O,&j=0,2,\\\\ F,&j=1,3\end{cases}dt .
$$
The measure identities $g\,dt=\sqrt n\,r^{n+1}du$, $tg\,dt=ur^2d\kappa/\mu$ and $t^3g\,dt=nu^3d\kappa/\mu$ give the budgets
$$\nY=\int tg J_0\,dt,\quad \bar Y=\langle Y\rangle\le X-eZ,\qquad
\left\langle\int t^3gJ_0\,dt\right\rangle\le Z.
$$

For a symmetric matrix $K$ write $K[f,h]=K_{11}\|f\|_2^2+2K_{12}\langle fh\rangle+K_{22}\|h\|_2^2$. Define
$$\nK=\operatorname{diag}((n+4)/2,B_0/2)-V(1,e)^\top(1,e),\quad
J=\operatorname{diag}(nB_0/2,B_0/6)-V(1,e)^\top(1,e).
$$
Then
$$\n\begin{aligned}
G&\ge (2-2s)X+(4e+s)X^2+(A-B_0X)Z+CZ^2+B_0\rho^2/2-\mathcal W,\\\\
\mathcal W&=\|\pi_3 W_0\|^2+K[\pi_1W_0,\pi_1W_2]
 +(1+4e)\|\pi_2W_1\|^2+J[\pi_0W_1,\pi_0W_3].
\end{aligned} \tag{1}
$$

To verify (1), keep the all-vertical and three single-vertical blocks of $m_3(p)$ in the positive squared norm in $G$. Writing $m=1-X$ and $r_3=2/(n+2)-eZ$, this retains at least $r_3^2+3e(m-r_3)^2+3e^2\rho^2$ after division by $\mu^2$. The four blocks of $m_3(v)/\mu$ in increasing number of vertical indices are
$$\n\sqrt n\langle w^{\otimes3}W_0\rangle,\quad
\langle w^{\otimes2}W_1\rangle,\quad
\langle wW_2\rangle/\sqrt n,\quad e\langle W_3\rangle.
$$
Their multiplicities are $1,3,3,1$. The first moment has components $\sqrt n\langle w(W_0+eW_2)\rangle$ and $\langle W_1+eW_3\rangle$ after the same normalization. Apply the angular projection identities above. `check_moments` checks the expansions as quadratic identities by evaluation on a unisolvent six-point set.

Two reusable bounds are
$$\n|\langle W_3\rangle|\le Z,\qquad
\|\pi_1W_2\|^2\le Z(X-eZ+\sqrt{1-e}\,\rho). \tag{2}
$$
For the latter, take $b=E[u^2rwv]$ and a unit direction $a_0$. Weighted Cauchy–Schwarz gives $|a_0\cdot b|^2\le\mu e Z\,a_0^\top T a_0$. The traceless part of $a_0a_0^\top$ has Frobenius norm $\sqrt{1-e}$. Apply the trace bound to $T$ and use $\|\pi_1W_2\|^2=n^2|b|^2/\mu^2$.

Whenever $\mathcal W$ is bounded by a main term plus $\lambda\|\pi_1W_2\|^2+\tau Z^2$ with nonnegative multipliers, (2) and completing the $\rho$ square replace $B_0$ in the mixed term by $B_0+\lambda$ and $C$ by
$$\nC'=C+e\lambda-\tau-(1-e)\lambda^2/(2B_0). \tag{3}
$$

## 4. Controlling small deficits

This section covers $0\le X\le0.19$, $0\le Z\le0.16$. The order-4 corner specified in §5 uses an additional estimate.

### A bound on two opposite meridians

Use $I(f)=\int_0^1 ur^n f\,du$ and $J_1(f)=\int_0^1r^{n+1}f\,du$. For $0\le f\le1$, set $a_0=(n+4)/3$, $b_0=1/(n+2)$. Then
$$\nJ_1(f)\le \psi(I(f)),\qquad \psi(q)=\sqrt{2q-a_0q^2},\quad 0\le q\le b_0.
$$
Indeed, at fixed $I$, an initial interval maximizes $J_1$ since the weight ratio $r/u$ decreases. On an interval ending at $u$, $I=(1-r^{n+2})/(n+2)$. The derivative of $2I-a_0I^2-J_1^2$ is $2r^{n+1}\chi$ with $\chi=u(1-a_0 I)/r-J_1$. As a function of $r$,
$$\nr^3\chi'=1-\frac{a_0}{n+2}-\frac{a_0(n+1)}{n+2}r^{n+2}+(a_0-1)r^{n+4}.
$$
It vanishes at $r=1$ and has derivative $-a_0(n+1)r^{n+1}(1-r^2)$ in $r$. Thus $\chi'\ge0$ in $u$ and $\chi(0)=0$, proving the bound.

Let $q_1=I(v_+^++v_-^+)$ and $q_2=I(v_+^-+v_-^-)$, where superscripts denote positive and negative parts. Write $j=(q_1+q_2)/2$, $l=(q_1-q_2)/2$. Then $Y=nj$, $W_1=nl$, and $W_0=\sqrt n\, J_1(O)$. Since $|z-z'|\le\min(z+z',2-z-z')$ for $z,z'\in[0,1]$ and $\psi$ increases,
$$\n2|J_1(O)|\le\sum_{i=1}^2\psi(\min(q_i,2b_0-q_i)).
$$
We claim
$$\nW_0^2+(1+4e)W_1^2\le 2Y-\varepsilon Y^2. \tag{4}
$$
If $q_1>b_0$, reflecting it to $2b_0-q_1$ leaves the upper bound on $|J_1(O)|$ unchanged. The expression $3a_0l^2+\varepsilon n j^2-2j$ increases by
$(q_1-b_0)[2-3a_0(b_0-q_2)-\varepsilon n(b_0+q_2)]$, nonnegative by the two endpoint checks in `pole_cut`. The same holds with indices exchanged. At most one needs reflection since $j\le b_0$.

Now suppose both $q_i\le b_0$ and $j>0$, and put $z=|l|/j$. Squaring the last estimate and using
$\sqrt{(2-a_0q_1)(2-a_0q_2)}\le2-a_0j$ yields
$$\nJ_1(O)^2\le 2j-a_0j^2-\tfrac12a_0l^2-j(1-\sqrt{1-z^2})(1-a_0j/2).
$$
Since $j(1+z)\le b_0$, it suffices for (4) that
$$\na_0-\varepsilon n-\tfrac52 a_0 z^2+
\big[(n+2)(1+z)-a_0/2\big]\,(1-\sqrt{1-z^2})\ge0.
$$
The verifier checks the sign before squaring, then the polynomial inequality on $[0,1]$. The case $j=0$ is immediate. A second useful consequence, by $1-\sqrt{1-z^2}\ge z^2/2+z^4/8$, is
$$\nW_0^2\le Y\left[2-AY-(1/2+AY/4)z^2-(1-AY/2)z^4/8\right] \tag{5}
$$
for the unreflected range $q_i\le b_0$.

### The small-deficit polynomial

Choose the least $\lambda,\tau$ making $\operatorname{diag}(1,\lambda)-K$ and $\operatorname{diag}(1+4e,\tau)-J$ PSD by the one-step Schur complements. The verifier checks both by exact LDL. Orthogonality, (4) and Jensen bound the main term of $\mathcal W$ by $2\bar Y-\varepsilon\bar Y^2$. Put $D_0=X-eZ$ and $j_0=D_0-\bar Y\ge0$. For $a=\varepsilon$ the resulting lower bound is
$$\n\begin{aligned}
G&\ge P_a(X,Z)+[2-a(D_0+\bar Y)]j_0,\\\\
P_a(X,Z)&=(4e+s)X^2-2sX+a(X-eZ)^2
 +Z[A+2e-(B_0+\lambda)X+C'Z]. \tag{6}
\end{aligned}
$$
`local` checks $C'\le0$ and concavity of $P_a$ in $Z$.

For $0.1\le X\le0.19$ it suffices to test $P_\varepsilon+\delta$ at $Z=0.16$ and $Z=X^2/(1+2eX)$. To see why the second endpoint works, the measure $u|v|d\kappa/\mu$ averaged over $w$ and pushed forward by $u^2$ has density at most $n/2$. Its mass dominates $\bar Y$, so filling from zero gives $Z\ge\bar Y^2$. Below that second endpoint $\sqrt Z\le X-eZ$. Substitute $\sqrt Z$ for $\bar Y$ in the increasing function $2\bar Y-\varepsilon\bar Y^2$. The resulting lower bound decreases up to the endpoint since its derivative is at most $A+2e+\varepsilon-1/\sqrt Z\le0$. At the endpoint using $X-eZ$ only weakens the bound. Concavity covers the remaining interval.

### A sharper estimate for $d\ge5$ and $X\le0.1$

In this region (6) holds with $a=A$. First, for $Y\le Y_c=2/(11A)$ there is no reflection since $2Y_c\le n/(n+2)$. In (5), $1/2+AY/4\ge3AY$, which absorbs $(1+4e)W_1^2$. For $Y>Y_c$ use (4) and
$$\n\varepsilon Y^2\ge A(2\bar Y Y-\bar Y^2).
$$
This follows from $\bar Y\le0.1$ and the check $\varepsilon\ge A(2r_0-r_0^2)$ at $r_0=0.1/Y_c\le1$. Averaging the tangent in both regions proves the claimed replacement.

Set $\phi(x)=x^2+(1-2e)x^3/3$. We have $Z\ge\phi(X-j_0)$. Indeed, for the measure just used let its mass be $m$ and its first moment times $n$ be $Z_v$. Its density at $z=u^2$ is at most $(n/2)(1-z)^{(n-2)/2}$. Filling this density from zero minimizes the moment. The derivative of the minimum $Z_v$ in the mass is $n[1-(1-m)^{2/n}]\ge2m+(1-2e)m^2$, by Taylor expansion with nonnegative remainder. Thus $Z_v\ge\phi(m)$ and $m=\bar Y+eZ_v$. Increasing $Z_v$ to $Z$ preserves the inequality because $e\phi'(1)\le1$ and $\bar Y+eZ=X-j_0\le1$.

If $Z<\phi(X)$, then $\phi(X)-Z\le\phi'(X)j_0$. Since $\partial_Z P_A\le A+2e$ on the region, the retained term in (6) covers the difference by $2-2A/10\ge(A+2e)\phi'(1/10)$. It now suffices to check $P_A+\delta$ at $\phi(X)$ and $0.16$. Both are univariate polynomial tests.

## 5. Extra order-4 estimate

Here $n=3$. For $X\le0.1$ and $0.011\le Z\le0.16$ the endpoint checks in (6) suffice. For $X\le0.1$, $Z\le0.011$ use the following sharper certificate. It exploits the restriction to a cubic harmonic on $S^2$. The identities are related to the covariance approach in Marseille Team Maths, section 7.5. We bound a scalar polynomial on each meridian and then use its fourth and sixth moments.

Set $h=\pi_3 W_0$, $N_h=\langle h^2\rangle$, $m=\pi_2(h^2)$, $D_h=\langle m^2\rangle$ and $Q_h=\pi_3(hm)$. Direct polynomial integration gives
$$\n\begin{aligned}
\langle h^4\rangle&=g_0N_h^2+g_1D_h,\qquad (g_0,g_1)=(315/143,63/143),\\\\
\langle h^6\rangle&=a_0N_h^3+a_1N_hD_h-a_2\|Q_h\|^2,\\\\
(a_0,a_1,a_2)&=(275625/46189,77175/3553,1587600/46189).
\end{aligned}
$$
`sphere_identities` verifies these for a general linear combination of seven independent harmonic cubics. They span since the Laplacian maps the ten cubics onto the three linears. Monomial averages on $S^2$ vanish for odd exponents and otherwise equal $\prod_i(\alpha_i-1)!!/(1+\sum_i\alpha_i)!!$. Polynomial packing is injective because the spatial exponents are at most 18 and each of the seven free coefficients has exponent at most 6. Also $\langle h,Q_h\rangle=D_h$, so $N_h\|Q_h\|^2\ge D_h^2$.

Change the first Schur complement to $\operatorname{diag}(0,\lambda)-K\succeq0$, retaining the same $\tau$ and recomputing (3). The main term of $\mathcal W$ is now at most
$$\n\langle 2hW_0-h^2+(1+4e)W_1^2\rangle .
$$
The certificate partitions $[0,0.1]$ into 20 strips $[l,u]$ in $X$. Each entry of `dual.strips` lists $1000u,1000P,10000b,10000c'$ as integers. On the strip let
$$\nH=A+eP-(B_0+\lambda)u+0.011C'\ge0 .
$$
We will use the pointwise inequality
$$\n2hW_0+(1+4e)W_1^2
\le PY+H\frac{Y^2}{1-AY}+\frac{2}{P}h^2-bh^4+c'h^6. \tag{7}
$$

**Paying for the meridian term.** For fixed $Y=n\int ur^n J_0\,du$, the minimum of $\int t^3gJ_0\,dt$ fills an initial interval since the ratio of weights increases. Its derivative in $Y$ is
$n[(1-(1+2e)Y)^{-2/(n+2)}-1]$. Integrating the series, the coefficient of $Y^2$ is one and the ratio of consecutive coefficients from degree $j$ to $j+1$ is $[2+(j-1)(n+2)]/[n(j+1)]\ge A$ for $j\ge2$. Continuity at the endpoint gives the lower bound $Y^2/(1-AY)$. Thus the first two terms on the right of (7) average to at most $P(X-eZ)+HZ$.

**Checking (7).** Write $q=1+4e$. As in (4), reflect $q_i>b_0$ if necessary. The expression $q W_1^2-PY$ increases under reflection since $P\ge qn/(n+2)$, and $Y$ decreases, decreasing its other cost as well. The same bound for $|W_0|$ holds in terms of these reflected parameters. Use (5) with them. For $Y>0$ put $R'=h^2/Y$, $z=|l'|/j$ with $l'$ the signed half-difference of the two meridian masses, and
$$\nV'=P+\frac{HY}{1-AY}+\frac{2R'}P-bR'^2Y+c'R'^3Y^2-qYz^2 .
$$
It is nonnegative since $P\ge 3q/5$ and $2/P-b^2/(4c')\ge1/2$. It suffices to verify
$$\nV'^2\ge4R'[2-AY-(1/2+AY/4)z^2-(1-AY/2)z^4/8].
$$
For $R'\ge32$ use $V'\ge R'/2$. For smaller $R'$, `profile4` multiplies the difference by $(1-AY)^2$ and checks all three degree-two Bernstein coefficients in $z^2\in[0,1]$ as bivariate polynomials on $0\le Y\le3/5$, $0\le R'\le32$. The first split at $R'=P^2/2$ puts a boundary zero at a corner. The case $Y=0$ follows from $W_0=W_1=0$ and the same coefficient bound.

**Averaging.** By (4), $N_h\le2X\le2u$. For $N_h>0$ use the moment identities and minimize over $D_h/N_h^2\ge0$ by completing a square. This gives
$$\nb\langle h^4\rangle-c'\langle h^6\rangle
\ge b g_0N_h^2-
\left[c'a_0+\frac{(c'a_1-bg_1/(2u))_+^2}{4c'a_2}\right]N_h^3.
$$
The inequality extends to zero. Substitution of (7) into (1) leaves the sum of this last lower bound, $(1-2/P)N_h$, and $(4e+s)X^2+(2-2s-P)X$. The remaining $Z$ term is nonnegative by the choice of $H$. The verifier minimizes the quadratic in $X$ on the strip and checks the resulting cubic plus $\delta$ on $[0,2u]$.

## 6. Intermediate range by a two-variable dual

This covers $X\le0.19$ with $Z\ge0.16$ and all $X$ between $0.19$ and the tail threshold. In `dual.rows`, entries are $1000$ times $(P,H-e,k,\theta,h_*)$. The first row applies up to $X=0.27$ and the second from there to the tail.

### Even and odd components

With measure $tg(1+et^2)dt$, the Gram matrix of $1/(1+et^2)$ and $t^2/(1+et^2)$ is
$$\nG_e=\begin{pmatrix}1/(1+4e)&2/B_0\\\\ 2/B_0&8/B_0\end{pmatrix}.
$$
Substitute $1/(1+et^2)$ in the three integrals, or start with the first entry and use the ratios $2n/(n+2)$ and $4$. By Bessel's inequality and $G_e^{-1}-J\succeq0$, the constant angular component costs at most the integral of the squared angular mean of $F$ against this measure. For the second-degree component, use Cauchy–Schwarz with $(1+4e)(G_e)_{11}=1$. By orthogonality the two even terms in $\mathcal W$ together are bounded by
$$\n\left\langle \int tg(1+et^2)F^2\,dt\right\rangle .
$$
For the odd part the verifier chooses $\lambda\ge0$ by the Schur complement so that
$$\n\begin{pmatrix}1+k\theta^2&-k\theta\\\\-k\theta&k+\lambda\end{pmatrix}-K\succeq0.
$$
Orthogonality gives the main odd term $\langle W_0^2+k(W_2-\theta W_0)^2\rangle$, with residual $\lambda\|\pi_1W_2\|^2$. Use (3) with $\tau=0$.

### Meridian support certificate

For every meridian it suffices to prove
$$\nW_0^2+k(W_2-\theta W_0)^2+
\int g\,[D_t F^2-C_tJ_0]dt\le h_*,
\qquad D_t=t(1+et^2),\quad C_t=t(P+Ht^2). \tag{8}
$$
By the two budgets, this bounds the combined main terms by $h_*+P(X-eZ)+HZ$.

Reverse the sign of $O$ if needed and put $y=W_0/\sqrt n\ge0$, $z=k(W_2-\theta W_0)/\sqrt n$. Then $y\le1$ and $|z|\le2$ since $\int g\,dt\le\sqrt n$, $\int t^2g\,dt=\frac{n}{n+1}\int g\,dt$ by integration by parts, and $k,\theta\in[0,1]$. For a rectangle with center $(y_0,z_0)$ and half-widths $a_y,a_z$, put
$$\nL_t=2\sqrt n\,[y_0+z_0(t^2-\theta)].
$$
Expanding both squares at the center upper bounds the left side of (8) by
$$\n\int g\max\left(0, |L_t|-C_t, (|L_t|-C_t)/2+D_t/4\right)dt
 + n(a_y^2+a_z^2/k-y_0^2-z_0^2/k). \tag{9}
$$
Indeed, after linearization maximize $L_t O+D_t F^2-C_t\max(|O|,|F|)$ subject to $|O|+|F|\le1$. On either triangle cut by $|O|=|F|$ in the first quadrant of absolute values the objective with the better sign is convex. The vertices are $(0,0),(1,0),(0,1),(1/2,1/2)$. The third value $D_t-C_t$ is nonpositive. This gives a pointwise valid cut, even for fractional responses.

### Certifying the integral in (9)

Return to $r=(1-x^2)/(1+x^2)$, $u=2x/(1+x^2)$ on $[0,1]$ with $t=\sqrt n\,u/r$. Including the Jacobian, the integrand is the maximum of zero and the four functions
$$\n\frac{2n r^{n-1}}{1+x^2}\left\{V_\pm,\quad V_\pm/2+u(r^2+u^2)/4\right\},
\quad
V_\pm=\pm 2r[y_0r^2+z_0(nu^2-\theta r^2)]-u(Pr^2+nHu^2).
$$
All samples are rational. Each smooth function is a sum of products of $m=n+3$ bounded factors with first and second derivatives bounded by 2 and 6 respectively. The latter follows directly from the angle $2\arctan x$, whose first two derivatives have absolute values at most 2. Thus an absolute second-derivative bound is
$$\nM_2=2n(4m^2+2m)(2|y_0-z_0\theta|+2n|z_0|+P+nH+1).
$$
On each mesh interval, bound **each** function by linear interpolation between its endpoints plus $M_2(x-l)(r'-x)/2$ for interval $[l,r']$. The interpolant of endpoint maxima dominates every one of these interpolants. This also controls switches of the maximizing vertex. The integrated allowance is $M_2/(12\cdot1536^2)$ for the uniform mesh. Four precomputed coefficients are floored at scale $10^{10}$, with extra allowance $5/10^{10}$ using $|y_0|+|z_0|\le3$. The code evaluates the scaled maximum by integers and adds the two allowances exactly.

The two prefix codes in each certificate recursively cover $[0,1]\times[-2,2]$ by bisecting the longer side. A one requires both children. A zero requires (9) to be at most $h_*$. The complete covers contain 38, 39, 46, 51 and 57 leaves for orders 4 through 8. A missing or trailing node fails verification.

### Closing the estimate

It remains to verify nonnegativity of
$$\n(4e+s)X^2+(2-2s-P)X+\delta-h_*+
[A+Pe-H-(B_0+\lambda)X]Z+C'Z^2.
$$
Here $C'>0$. Minimize in $Z$ over $[0.16,\infty)$ for the first part $X\le0.19$, and over $[0,\infty)$ for the rest. The minimizing point is the larger of the left endpoint and an affine function of $X$. `middle_quad` splits at their crossing and checks both univariate quadratics. This completes the coverage and the proof of the sphere bound used in §2.

## 7. Verification details and limitations

All polynomial range tests use nonnegative Bernstein coefficients, with exact interval subdivision as needed. For $p(t)=\sum a_k t^k$ on $[0,1]$ the degree-$m$ coefficients are $\sum_{k\le i}a_k\binom ik/\binom mk$. The Bernstein basis is nonnegative and sums to one. The bivariate checks apply the conversion on each axis, clear positive denominators, then bisect using integer-scaled de Casteljau operations. Rational PSD tests reject negative pivots and require a zero residual column at a zero pivot.

The files separate the numerical search from the proof.

- **Exact finite data.** The JSON files hold the full polar tables, matrix coefficients, sign rule, proof parameters, rational pivots, auxiliary covers and all reported integers. The same table defines both players. Scalars in `dual` outside its two tables are in units of $10^{-9}$. Integers in `pivots` occur as numerator-denominator pairs. The verifier reconstructs the PSD matrices from the dual parameters before comparing all pivots. The function `results` recomputes the values and checks $0<B_{\rm witness}\le B$ and $Q>0$. Hashes identify files and play no role in accepting a bound.
- **Analytical cut validity.** The arguments above prove why one cut and a PSD residual bound all sign assignments. In particular the transfer is uniform in the signs. The proof uses no claim that a numerically found extremizer is globally optimal.
- **Search.** I screened shifted Gram games on weighted Weyl orbits first. They fell short of the December cubic benchmarks. A four-thread C++ search compiled with `-O3 -march=native` then screened meridian parameters for the cubic construction. Only rationalized parameters that pass the verifier appear in the certificates. No GPU or Lean was used.
- **Audit boundary.** A reader should review the reduction in §§2–6 alongside the executable arithmetic. The certificate is a problem-specific lifted cut proof. It does not depend on a generic SDP solver or a branch-and-bound binary. The local bound has slack, and global priority cannot be inferred from the numerical replay alone.
